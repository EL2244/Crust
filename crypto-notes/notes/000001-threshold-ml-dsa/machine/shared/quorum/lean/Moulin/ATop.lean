import Moulin.AFit
import Moulin.NTop
import Model.PH.FitR
/-! From refinement to the statement on shares in phases. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}

/-- The last calls of the game. -/
noncomputable def lastA (code : Entry → Lang.Proc) (W : Num → Com) (s : List (Nat × Octets × Octets) × World Lang.Store) : Orc Bool :=
  (answers (codeMachine code) s.2 (s.1.take 128)).map fun l => decide (astray W s.2 (s.1.take 128) l)
theorem lastA_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w s t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (o : List (Nat × Octets × Octets)) :
    (under Ω (onto (askE E pad) (lastA code W (o, w)))).E ind ≤
      (under Ω ((playR codec L (setup W hW) E (replay ((o.take 128).filterMap (replyOf (setup W hW) s))) t b).bind fun r =>
        (if Borne (setup W hW) r.1.2 then runfit (setup W hW) E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  unfold lastA
  dsimp only
  generalize o.take 128 = o
  refine Rat.le_trans (le_of_eq' (gives_under (gives_onto (gives_askE Ω E pad) ((answers_gives _ code o).map _)) ind))
    (ind_le_of (E_nonneg _ z) fun c => ?_)
  obtain ⟨nb, nd, r, ns, p, c⟩ := (c.resolve_left (by rw [h.flag]; nofun)).resolve_left fun ⟨y, m, z⟩ =>
    let ⟨_, _, m2⟩ := List.mem_filterMap.1 m; heard_ne hR hE hp h m2 z
  obtain ⟨es, t', b', g, e, lg, ne, -, k⟩ := replay_gives (L := L) h o nd (.refl b) h.good fun _ _ _ _ => rfl
  rw [under_bind, gives_under g]
  have one : ∀ v : Bool, v = true ∨ Coll b'.1.ro → 1 ≤ (under Ω ((Prog.ret v : BP K Bool).via (boxP codec L.k L.r) b')).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := fun v k => by
    rw [show (Prog.ret v : BP K Bool).via (boxP codec L.k L.r) b' = .ret (v, b') from rfl, under_ret]
    have := ind_nonneg v; have := ind_nonneg (decide (Coll b'.1.ro))
    rcases k with rfl | k
    · simp only [ind, if_true] at *; grind
    · rw [decide_eq_true k] at *; simp only [ind, if_true] at *; grind
  dsimp only
  split
  · refine one _ (.inl (decide_eq_true fun f => ?_))
    have al : ∀ a, a = 1 ∨ a = 2 → Aligns W (o.filterMap (heardOf (oracleOf Ω E pad) code w)) r ns p a := fun a ha =>
      aligns h.good f ne (fun y m h2 z hz nz => let ⟨x, m1, m2⟩ := List.mem_filterMap.1 m; spoke hR hE hp h m2 (k x m1) h2 ha hz nz) r ns
    exact c.elim (· (al 1 (.inl rfl))) (· (al 2 (.inr rfl)))
  · next hb =>
    obtain ⟨_, _, _, _, q1, q2, q⟩ : Coll b.1.ro := Classical.byContradiction fun hc => hb (borne_of_log (borne h hc nb) lg)
    exact one _ (.inr ⟨_, _, _, _, e.ro _ _ q1, e.ro _ _ q2, q⟩)

noncomputable def gameA (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) : PP Bool :=
  (A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lastA code W r)
noncomputable def modelA (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => ((A.via (red code room W U E pad) .init).map fun r => (r.1.take 128).filterMap (replyOf U r.2)).bind replay)
    (runfit U) E
theorem modelA_eq (U : Setup) (A) : (modelA code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E (A.via (red code room W U E pad) .init) {} ({}, {})).bind fun x =>
      (playR codec L U E (replay ((x.1.1.1.take 128).filterMap (replyOf U x.1.1.2))) x.1.2 x.2).bind
        fun r => (if Borne U r.1.2 then runfit U E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  rw [← bind_bind, ← playR_bind codec L U E _ fun x : (List (Nat × Octets × Octets)) × Shadow => replay ((x.1.take 128).filterMap (replyOf U x.2))]
  unfold modelA rprog playR
  dsimp only
  rw [map_bind', via_bind]
theorem calls_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameA code W E pad A) ind ≤ runP ((modelA code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  rw [modelA_eq, gameA, under_bind, under_bind]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u h => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  dsimp only
  exact lastA_le hR hE hp h o
theorem to_calls (hW : ∀ d, (W d).Fit) (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) (q n : Nat)
    (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    (((A.via (step (codeMachine code) W) (start _)).bind (lastA code W)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      fac (q + C * n + C * 128) * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameA code W E pad A) ind) +
        1 / 2 ^ 278 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have hT : Budget (fun _ => 1) ((A.via (step (codeMachine code) W) (start _)).bind (lastA code W)) (q + C * n + C * 128) :=
    (Budget.via (Blk.step_budget _ W C hK) (hq.add (hn.scale C)) _).bind fun r => budget_map
      ((answers_budget _ _ hK _).mono (Nat.mul_le_mul_left _ (List.length_take_le ..))) _
  unfold Dist.Pr
  refine env_pt _ hT ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via]
  unfold runP gameA
  exact Blk.coins_le hW E pad A (lastA code W) _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
attribute [local irreducible] rprog in
theorem to_modelA (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) (L : Lim) {qH qR qM qA : Nat}
    (b : RWithin (fun E => (advA code room W (setup W hW) A E).bind replay) qH qR qM qA) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameA code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advA code room W (setup W hW) A E).bind replay) (runfit (setup W hW))
        (boxSys K codec L.k L.r) + ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameA code W E pad A) ind ≤
      ((modelA code room W (setup W hW) L A E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have s := (Orc.goodPads_supp hp).1
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _
      (fun E => ((A.via (red code room W (setup W hW) E pad) .init).map fun r => (r.1.take 128).filterMap (replyOf (setup W hW) r.2)).bind replay)
      (runfit (setup W hW))
      (fun _ _ _ => trivial)).2 E _ _ _ ((b E).2.1 pad s) ((b E).2.2.1 pad s) ((b E).2.2.2 pad s)).2.2.1
    refine Rat.le_trans (calls_le (hW := hW) hR hE hp A h1 h2 h3 h4) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameA code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advA code room W (setup W hW) A E).bind replay)
        (runfit (setup W hW)) E).out (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold modelA rprog advA Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem advA_budget {U : Setup} {A} {c : RCmd K → Nat} {n m : Nat} (h : ∀ a b x y z, c (.phase a b x y z) = m)
    (b : Budget c (.coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map id : RC _) n) :
    Budget c ((advA code room W U A E).bind replay) (n + m * 128) := fun pad hp => by
  have k := (b pad hp).bind (m := m * 128) fun r => (replay_budget h ((r.1.take 128).filterMap (replyOf U r.2))).mono
    (Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filterMap_le ..) (List.length_take_le ..)))
  dsimp only at k ⊢
  rw [map_bind'] at k ⊢
  exact k
theorem final'' {s F X a b r r' k l c D : Rat} (h1 : s ≤ F * X + a) (h2 : F * X ≤ 21 / 20 * X) (h3 : 0 ≤ a) (h4 : X ≤ r' + (k + l) + c)
    (h5 : r + l + c + (a + b) ≤ D) (h6 : r' ≤ r) (h7 : 0 ≤ b) : s ≤ 21 / 20 * (k + D) := by grind
theorem aligned_of (hR : Refines code room Rep) : Aligned code (reduceA code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : ∀ m, n ≤ m → RWithin (fun E => (advA code room W (setup W hW) A E).bind replay) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n)
      (2 * (n + 128)) m := fun m hm E =>
    have b := adv_budget code room W (setup W hW) _ hR.cost A id q n h0 h1 E
    ⟨advA_budget (m := 0) (fun _ _ _ _ _ => rfl) b.1, advA_budget (m := 0) (fun _ _ _ _ _ => rfl) b.2.1,
      (advA_budget (m := 1) (fun _ _ _ _ _ => rfl) b.2.2.1).mono (by omega), (advA_budget (m := 0) (fun _ _ _ _ _ => rfl) b.2.2.2).mono hm⟩
  have s1 := add_left_le (to_store (hops2 K) true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (by dsimp only; omega) G _
    (runfit (setup W hW)) (fun _ _ _ => trivial) (b (n + 128) (by omega))) (fit_ref _ _ _ _ _ _ (by dsimp only; omega) _)
  have s3 := kemCalls K codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ (runfit (setup W hW))
    _ _ _ _ (fun _ _ _ => trivial) (b n (Nat.le_refl n))
  simp only [reduceA, e]
  refine ⟨?_, (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_calls hW _ hR.cost_le A q n h0 h1
  have t2 := to_modelA hR hW A ⟨n, k, r, g⟩ (b n (Nat.le_refl n)) h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * (n + 128))) (a := q + 2 ^ 33 * (n + 129)) (x := 0) (n := n + 128)
    (c := k * r) (by omega) (by omega) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameA code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right (factor_le (m := q + 2 ^ 31 * n + 2 ^ 31 * 128) (by omega)) x0
  simp only [rsucc, storeLoss, if_true, roLoss, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ (n + 128) (k * r) = D at *
  generalize fac (q + 2 ^ 31 * n + 2 ^ 31 * 128) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameA code W E pad A) ind) = X at *
  unfold lastA at t1
  exact final'' t1 t5 (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_add_right ..)) (by decide +kernel)) (by decide +kernel)
end Threshold.Moulin
