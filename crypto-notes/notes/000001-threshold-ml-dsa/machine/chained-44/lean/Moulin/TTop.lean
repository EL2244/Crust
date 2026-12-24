import Moulin.TRed
import Moulin.TCoins
import Moulin.TCost
import Moulin.TOr
import Moulin.JTop
/-! From refinement to security in the game with a clock. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim} {C : Clock}

theorem time_shadow {w : World Lang.Store} {s : Shadow} (h : s.w.procs = w.procs.map blankP) (T : Time) (c : Timed XQ) :
    inner C s.w T c = inner C w T c ∧ ∀ n, later C s.w T n c = later C w T n c := by
  cases c with
  | tick d => exact ⟨rfl, fun _ => rfl⟩
  | base c =>
    cases c with
    | call n e inp msg =>
      simp only [inner, later, h, List.getElem?_map]
      cases w.procs[n]? <;> cases T.procs[n]? <;> exact ⟨rfl, fun _ => rfl⟩
    | start p e other a b inp seed => exact ⟨rfl, fun n => by simp only [later, h, List.length_map, List.any_map]; rfl⟩
    | copy n kg => exact ⟨rfl, fun n => by simp only [later, h, List.length_map]⟩
    | _ => exact ⟨rfl, fun _ => rfl⟩
theorem sync_idle {s : Shadow} {T c} (h : Sync W s T c) {x : Timed XQ} (e : inner C s.w T x = none) :
    let T' := later C s.w T s.w.procs.length x; Sync W s T' { c with now := c.now + (T'.now - T.now) } := by
  have z : Sync W s T { c with now := c.now + (T.now - T.now) } := ⟨⟨by simp [h.now.1], h.now.2⟩, h.len, h.procs, h.draws, h.acts⟩
  cases x with
  | tick d =>
    simp only [later]
    split
    · next k => exact ⟨⟨by simp [h.now.1], k⟩, h.len, h.procs, h.draws, h.acts⟩
    · exact z
  | base x =>
    cases x with
    | call n en inp msg =>
      simp only [inner, later] at e ⊢
      split at e
      · split at e
        · next k => rw [if_pos k]; exact z
        · cases e
      · exact z
    | _ => cases e

theorem sim_time (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {α : Type}
    (f : α × World Lang.Store × Time → Rat) (f' : (((α × Shadow × Time) × CSt) × RWorld K) × BK → Rat)
    (hf : ∀ a w T s c t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → Sync W s T c →
      f (a, w, T) ≤ f' ((((a, s, T), c), t), b))
    (A : Prog (Timed XQ) Threshold.Ans α) : ∀ w T s c t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u →
    Sync W s T c → ∀ n k r g, A.Budget (·.cost Cmd.isCall) n → A.Budget (·.cost Cmd.isMake) k → A.Budget (·.cost Cmd.isKeyRun) r →
    A.Budget (·.cost Cmd.isKeygen) g → u.n + n ≤ L.n → u.k + k ≤ L.k → u.r + r ≤ L.r → u.g + g ≤ L.g →
    (under Ω (A.via (ticking C (stepP code W E pad)) (w, T))).E f ≤ (under Ω (playR codec L (setup W hW) E
      ((A.via (redT code room W (setup W hW) C E pad) (s, T)).via (clk C.model) c) t b)).E f' := by
  induction A with
  | ret a =>
    intro w T s c t b gs fs u h x _ _ _ _ _ _ _ _ _ _ _ _
    exact Rat.le_trans (le_of_eq' (under_ret ..)) (Rat.le_trans (hf a w T s c t b gs fs u h x)
      (le_of_eq' (under_ret Ω ((((a, s, T), c), t), b) f').symm))
  | ask x F ih =>
    intro w T s c t b gs fs u h y n k r g h1 h2 h3 h4 l1 l2 l3 l4
    have a1 := h1.1; have a2 := h2.1; have a3 := h3.1; have a4 := h4.1
    obtain ⟨e1, e2⟩ := time_shadow (C := C) h.shadow.2.2.2 T x
    simp only [via, ticking, redT, ← e1]
    cases e : inner C s.w T x with
    | none =>
      have := sync_idle y e
      rw [show w.procs.length = s.w.procs.length by rw [h.shadow.2.2.2, List.length_map], ← e2]
      exact ih _ w _ s _ t b gs fs u h this _ _ _ _ (h1.2 _) (h2.2 _) (h3.2 _) (h4.2 _) (by omega) (by omega) (by omega) (by omega)
    | some q =>
      obtain ⟨-, c1, c2, c3, c4⟩ := inner_cost e
      dsimp only at a1 a2 a3 a4
      obtain ⟨a, w', s', t', b', gs', fs', g1, g2, h'⟩ := follows (L := L) hR hE hp h q (by simp only [Lim.add, Lim.le]; omega)
      obtain ⟨st, s1, s2⟩ := red_thru (code := code) (room := room) (U := setup W hW) (E := E) (pad := pad) hW y e
      obtain ⟨c', p1, p2, p3⟩ := pass s2 g2
      have y' := p2.1 (p2.2.elim (fun z => (p3 (s1 z) (y.len.2.2.trans h.size.2.2.symm)).trans h'.size.2.2) id)
      dsimp only
      rw [Prog.map, Prog.map, bind_bind, bind_bind, via_bind, playR_bind, under_bind, under_bind, gives_under g1, gives_under p1]
      simp only [Prog.bind]
      rw [show w'.procs.length = s'.w.procs.length by rw [h'.shadow.2.2.2, List.length_map], ← e2]
      exact ih a w' _ s' c' t' b' gs' fs' _ h' y' _ _ _ _ (h1.2 a) (h2.2 a) (h3.2 a) (h4.2 a) (by simp only [Lim.add]; omega)
        (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega)
  | coin d F ih =>
    intro w T s c t b gs fs u h x n k r g h1 h2 h3 h4 l1 l2 l3 l4
    simp only [via, playR]
    rw [under_coin, under_coin]
    exact E_mono_supp fun y hy => ih y w T s c t b gs fs u h x n k r g (h1 y hy) (h2 y hy) (h3 y hy) (h4 y hy) l1 l2 l3 l4

theorem end_time (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w s T c t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (y : Sync W s T c) (o : Forgery) :
    (under Ω (onto (askE E pad) (wonT (codeMachine code) W C Orc.strict o (w, T)))).E ind ≤
      (under Ω ((either C.model (setup W hW) E (forgery o s, c) t).via (boxP codec L.k L.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  simp only [wonT, h.flag, Bool.false_eq_true, if_false]
  split
  · next k =>
    obtain ⟨v, hv⟩ := (show NoCoin (Orc.strict o.1.nat o.2.1.nat o.2.2.nat) from
      (verify_noCoin ..).bind fun _ => trivial).gives (oracleOf Ω E pad)
    rw [gives_under (gives_onto (gives_askE Ω E pad) (hv.map _))]
    by_cases e : v = some false
    · subst e; exact Rat.le_trans (le_of_eq' rfl) (E_nonneg _ z)
    obtain ⟨k1, k2⟩ := born h k.2.1
    have one : ind (v != some false) ≤ (1 : Rat) := (test_ind id _).2
    unfold either
    split
    · unfold rforged
      rw [if_pos ⟨k1, fun hs => k.2.2 (k2 ▸ signed h hs)⟩]
      rw [← k2] at hv
      obtain ⟨b', g⟩ := liftB_gives codec L.k L.r (strict_gives Ω hE hp _ _ _ hv e) b
      rw [show (forgery o s).2.1 = o.2.1.nat from rfl, show (forgery o s).2.2 = o.2.2.nat from rfl, gives_under g]
      have := ind_nonneg (decide (Coll b'.1.ro))
      simp only [ind, if_true] at *
      grind
    · next n =>
      have hc : Coll b.1.ro := Classical.byContradiction fun hc => n (k.1.imp (calm_window hW y) (borne h hc))
      rw [show (Prog.ret false : BP K Bool).via (boxP codec L.k L.r) b = .ret (false, b) from rfl, under_ret, decide_eq_true hc]
      exact Rat.le_trans one (by simp [ind])
  · exact Rat.le_trans (le_of_eq' (under_ret Ω false ind)) (E_nonneg _ z)

/-- The game of the model for one pad. -/
noncomputable def modelT (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (C : Clock) (L : Lim)
    (A : Prog (Timed XQ) Threshold.Ans Forgery) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (fun _ => True)
    (timed C.model fun E => (A.via (redT code room W U C E pad) (.init, {})).map fun r => forgery r.1 r.2.1)
    (either C.model U) E
attribute [local irreducible] rctrl boxP clk redT either in
theorem time_under (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A : Prog (Timed XQ) Threshold.Ans Forgery)
    (h1 : A.Budget (·.cost Cmd.isCall) L.n) (h2 : A.Budget (·.cost Cmd.isMake) L.k) (h3 : A.Budget (·.cost Cmd.isKeyRun) L.r)
    (h4 : A.Budget (·.cost Cmd.isKeygen) L.g) (Ω : Pt → Big) :
    (under Ω (gameT code W C E pad A)).E ind ≤
      (under Ω ((modelT code room W (setup W hW) C L A E pad).via (boxP codec L.k L.r) ({}, {}))).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have e : (modelT code room W (setup W hW) C L A E pad).via (boxP codec L.k L.r) ({}, {}) =
      (playR codec L (setup W hW) E ((A.via (redT code room W (setup W hW) C E pad) (.init, {})).via (clk C.model) {}) {} ({}, {})).bind
        fun r => (either C.model (setup W hW) E (forgery r.1.1.1.1 r.1.1.1.2.1, r.1.1.2) r.1.2).via
          (boxP codec L.k L.r) r.2 := by
    unfold modelT rprog playR timed Prog.map
    dsimp only
    rw [via_bind, via_bind, via_bind, via_bind, bind_bind]
    simp only [via, Prog.bind, if_true]
  rw [e, gameT, under_bind, under_bind]
  have y : Sync W .init {} {} := ⟨⟨rfl, Nat.two_pow_pos 64⟩, ⟨rfl, rfl, rfl⟩, fun _ _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => nomatch e⟩
  refine sim_time (hW := hW) (Ω := Ω) (L := L) (C := C) hR hE hp _ _ (fun o w T s c t b gs fs u h y => ?_) A (start _) {} .init {} {}
    ({}, {}) [] [] ⟨0, 0, 0, 0⟩ rel_init y L.n L.k L.r L.g h1 h2 h3 h4
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
  exact end_time hE hp h y o

theorem budget_below {α : Type} {f : RCmd K → Nat} {T : RC α} {n : Nat} (h : T.Budget f n) : (below T).Budget (CCmd.cost f) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem redT_budget {U : Setup} {f : RCmd K → Nat} {a b : Nat}
    (h : ∀ s q, (red code room W U E pad s q).Budget f (a * q.isXof + b * q.isCall)) (s) (x : Timed XQ) :
    (redT code room W U C E pad s x).Budget (CCmd.cost f) (a * x.cost Cmd.isXof + b * x.cost Cmd.isCall) := by
  unfold redT
  split
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · next q e => rw [(inner_cost e).1, (inner_cost e).2.1]; exact budget_map (budget_below (h ..)) _
theorem padT_within (hR : Refines code room Rep) (U : Setup) (A : Prog (Timed XQ) Threshold.Ans Forgery) {q n : Nat}
    (hq : A.Budget (·.cost Cmd.isXof) q) (hn : A.Budget (·.cost Cmd.isCall) n) (pad : Orc.Pad) :
    CWithin (fun E => (A.via (redT code room W U C E pad) (.init, {})).map fun r => forgery r.1 r.2.1) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * n) n :=
  fun E =>
  have key : ∀ {f : RCmd K → Nat} {a b : Nat}, (∀ s q, (red code room W U E pad s q).Budget f (a * q.isXof + b * q.isCall)) →
      ((A.via (redT code room W U C E pad) (.init, {})).map fun r => forgery r.1 r.2.1).Budget (CCmd.cost f) (a * q + b * n) :=
    fun {_ a b} h => budget_map (Prog.Budget.via (redT_budget h) ((hq.scale a).add (hn.scale b)) _) _
  ⟨(key fun s c => (red_costs hR U E pad s c).1).mono (by omega), (key fun s c => (red_costs hR U E pad s c).2.1).mono (by omega),
    (key fun s c => (red_costs hR U E pad s c).2.2.1).mono (by omega), (key fun s c => (red_costs hR U E pad s c).2.2.2).mono (by omega)⟩
theorem advT_within (hR : Refines code room Rep) (U : Setup) (A : Prog (Timed XQ) Threshold.Ans Forgery) {q n : Nat}
    (hq : A.Budget (·.cost Cmd.isXof) q) (hn : A.Budget (·.cost Cmd.isCall) n) :
    CWithin (advT code room W U C A) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * n) n := fun E =>
  have b := fun pad => padT_within (W := W) (C := C) hR U A hq hn pad E
  ⟨fun pad _ => (b pad).1, fun pad _ => (b pad).2.1, fun pad _ => (b pad).2.2.1, fun pad _ => (b pad).2.2.2⟩

attribute [local irreducible] rprog envLaw Orc.goodPads in
theorem to_modelT (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Timed XQ) Threshold.Ans Forgery) (L : Lim) {q : Nat}
    (h0 : A.Budget (·.cost Cmd.isXof) q) (h1 : A.Budget (·.cost Cmd.isCall) L.n) (h2 : A.Budget (·.cost Cmd.isMake) L.k)
    (h3 : A.Budget (·.cost Cmd.isKeyRun) L.r) (h4 : A.Budget (·.cost Cmd.isKeygen) L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameT code W C E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (fun _ => True) (timed C.model (advT code room W (setup W hW) C A)) (either C.model (setup W hW))
        (boxSys K codec L.k L.r) + ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameT code W C E pad A) ind ≤
      ((modelT code room W (setup W hW) C L A E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have b := (padT_within (W := W) (C := C) hR (setup W hW) A h0 h1 pad).timed C.model E
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (fun _ => True) _ _ (either C.model (setup W hW)) onlyH_either).2 E _ _ _
      b.2.1 b.2.2.1 b.2.2.2).2.2.1
    refine Rat.le_trans (runP_le _ _ _ _ (time_under (hW := hW) hR hE hp A h1 h2 h3 h4)) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameT code W C E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (fun _ => True) (timed C.model (advT code room W (setup W hW) C A)) (either C.model (setup W hW)) E).out
        (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold modelT rprog timed advT Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  unfold rplay
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem secureT_of (hR : Refines code room Rep) : SecureT code (reduceT code room) := by
  intro W C A q n k r g γ hW hC hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b := advT_within (W := W) (C := C) hR (setup W hW) A h0 h1
  have S := givenC (hopDraw K) (hopBox K) (SR.hopRef K) (SR.hopRefS K) holds1025 tier62
  have s1 := either_bound (U := setup W hW) (D := C.model) hC codec (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ G (by simp only [Lim.cap]; omega)
    (by dsimp only; omega) (by omega) (by omega) b
  have kp := S.2.2.1 C.model _ _ _ _ _ _ b
  have s2 := ((S.2.2.2.1 codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ _ _ _ _ (by dsimp only; omega)).1 false _ kp.2.1).2.1
  have s3 := S.2.2.2.2 codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (fun _ => True) _ _
    (either C.model (setup W hW)) _ _ _ _ onlyH_either kp.1
  simp only [reduceT, e]
  refine ⟨?_, fun sb M t => (s2 sb M t).mono (by omega), (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_time code W hW C _ (cost_le hR) A q n h0 h1
  have t2 := to_modelT (C := C) hR hW A ⟨n, k, r, g⟩ h0 h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) (a := q + 2 ^ 33 * (n + 1)) (x := q + 2 ^ 31 * n + 17) (n := n)
    (c := k * r) (by omega) (by omega) (by omega)
  have t4 := factor_le (m := q + 2 ^ 31 * n + 2 ^ 10) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameT code W C E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right t4 x0
  have t6 : (0 : Rat) ≤ 1 / 2 ^ 279 + ((q + 2 ^ 31 * n + 17 : Nat) : Rat) / 2 ^ 400 :=
    Rat.add_nonneg (by decide +kernel) (Rat.div_def .. ▸ Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel))
  rw [Rat.add_assoc] at s1
  replace s1 := more Rat.natCast_nonneg (seeds_le (a := q + 2 ^ 33 * (n + 1)) (n := n) rfl (by omega) (by omega) _ _) s1
  rw [← Rat.add_assoc] at s1
  simp only [storeLoss, if_true, roLoss, hard, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ n (k * r) = D at *
  generalize (1 + 1 / 2 ^ 125 : Rat) ^ (q + 2 ^ 31 * n + 2 ^ 10) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameT code W C E pad A) ind) = X at *
  exact final t1 t5 t6 (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
end Threshold.Moulin
