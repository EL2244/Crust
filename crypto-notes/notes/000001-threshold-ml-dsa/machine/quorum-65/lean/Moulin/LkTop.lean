import Moulin.LkEnd
import Model.PH.ShutR
/-! From refinement to the statement on encrypted shares of responses. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}

/-- The last calls of the game. -/
noncomputable def lastL (code : Entry → Lang.Proc) (W : Num → Com) (s : List Try × World Lang.Store) : Orc Bool :=
  (tries (codeMachine code) s.2 .free (fun g x => tab 61 (encRespPt g x)) (s.1.take 128)).map fun l =>
    decide (s.2.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ s.2.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g)
theorem lastL_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w s t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (o : List Try) :
    (under Ω (onto (askE E pad) (lastL code W (o, w)))).E ind ≤
      (under Ω ((if Borne (setup W hW) t then rlock (setup W hW) E () t else .ret false).via (boxP codec L.k L.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  unfold lastL
  dsimp only
  generalize o.take 128 = o
  refine Rat.le_trans (le_of_eq' (gives_under (gives_onto (gives_askE Ω E pad) ((tries_gives _ code _ _ o).map _)) ind))
    (ind_le_of (E_nonneg _ z) fun c => ?_)
  obtain ⟨nb, r, ns, p, g, c⟩ := (c.resolve_left (by rw [h.flag]; nofun)).resolve_left fun ⟨y, m, z⟩ =>
    let ⟨_, _, m2⟩ := List.mem_filterMap.1 m; (tried hR hE hp h (.inr rfl) m2).2.2.2.1 z
  have one : ∀ v : Bool, v = true ∨ Coll b.1.ro → 1 ≤ (under Ω ((Prog.ret v : BP K Bool).via (boxP codec L.k L.r) b)).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := fun v k => by
    rw [show (Prog.ret v : BP K Bool).via (boxP codec L.k L.r) b = .ret (v, b) from rfl, under_ret]
    have := ind_nonneg v; have := ind_nonneg (decide (Coll b.1.ro))
    rcases k with rfl | k
    · simp only [ind, if_true] at *; grind
    · rw [decide_eq_true k] at *; simp only [ind, if_true] at *; grind
  split
  · exact one _ (.inl (decide_eq_true fun f => c (encResps hR hE hp h f o r ns p g)))
  · next hb => exact one _ (.inr (Classical.byContradiction fun hc => hb (borne h hc nb)))

noncomputable def gameK (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) : PP Bool :=
  (A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lastL code W r)
noncomputable def modelK (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => (A.via (red code room W U E pad) .init).map fun _ => ()) (rlock U) E
theorem modelK_eq (U : Setup) (A) : (modelK code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E ((A.via (red code room W U E pad) .init).bind fun _ => .ret ()) {} ({}, {})).bind
      fun r => (if Borne U r.1.2 then rlock U E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  unfold modelK rprog playR Prog.map
  rw [via_bind]
theorem gameK_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameK code W E pad A) ind ≤ runP ((modelK code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  rw [modelK_eq, gameK, under_bind, under_bind, playR_bind, under_bind]
  simp only [playR_ret, under_ret]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u h => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  exact lastL_le hR hE hp h o
attribute [local irreducible] rprog in
theorem to_modelL (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (L : Lim) {qH qR qM qA : Nat}
    (b : RWithin (advL code room W (setup W hW) A) qH qR qM qA) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameK code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (advL code room W (setup W hW) A) (rlock (setup W hW))
        (boxSys K codec L.k L.r) + ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameK code W E pad A) ind ≤
      ((modelK code room W (setup W hW) L A E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have s := (Orc.goodPads_supp hp).1
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _
      (fun E => (A.via (red code room W (setup W hW) E pad) .init).map fun _ => ())
      (rlock (setup W hW))
      (fun _ _ _ => trivial)).2 E _ _ _ ((b E).2.1 pad s) ((b E).2.2.1 pad s) ((b E).2.2.2 pad s)).2.2.1
    refine Rat.le_trans (gameK_le (hW := hW) hR hE hp A h1 h2 h3 h4) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameK code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (advL code room W (setup W hW) A)
        (rlock (setup W hW)) E).out (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold modelK rprog advL Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem locked_of (hR : Refines code room Rep) : Locked code (reduceL code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : ∀ m, n ≤ m → RWithin (advL code room W (setup W hW) A) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * (n + 128)) m := fun m hm E =>
    have b := adv_budget code room W (setup W hW) _ hR.cost A (fun _ => ()) q n h0 h1 E
    ⟨b.1, b.2.1, b.2.2.1.mono (by omega), b.2.2.2.mono hm⟩
  have s1 := add_left_le (to_store (hops2 K) true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (by dsimp only; omega) G _
    (rlock (setup W hW)) (fun _ _ _ => trivial) (b (n + 128) (by omega))) (encResp_ref _ _ _ _ _ _ (by dsimp only; omega) _)
  have s3 := kemCalls K codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ (rlock (setup W hW))
    _ _ _ _ (fun _ _ _ => trivial) (b n (Nat.le_refl n))
  simp only [reduceL, e]
  refine ⟨?_, (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_last hW _ hR.cost_le A (lastL code W) (m := (2 ^ 31 + 61) * 128) h0 h1 fun hK r => budget_map
    ((tries_budget _ _ hK (fun _ _ => by simp only [tab, List.length_map, List.length_range]; exact Nat.le_refl _) _).mono
      (Nat.mul_le_mul_left _ (List.length_take_le ..))) _
  have t2 := to_modelL hR hW A ⟨n, k, r, g⟩ (b n (Nat.le_refl n)) h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * (n + 128))) (a := q + 2 ^ 33 * (n + 129)) (x := 0) (n := n + 128)
    (c := k * r) (by omega) (by omega) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameK code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right (factor_le (m := q + 2 ^ 31 * n + (2 ^ 31 + 61) * 128) (by omega)) x0
  simp only [rsucc, storeLoss, if_true, roLoss, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  unfold gameK at t2 t5 x0
  generalize delta γ _ (n + 128) (k * r) = D at *
  generalize fac (q + 2 ^ 31 * n + (2 ^ 31 + 61) * 128) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad =>
    runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lastL code W r)) ind) = X at *
  unfold lastL at t1
  exact final'' t1 t5 (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_add_right ..)) (by decide +kernel)) (by decide +kernel)
end Threshold.Moulin
