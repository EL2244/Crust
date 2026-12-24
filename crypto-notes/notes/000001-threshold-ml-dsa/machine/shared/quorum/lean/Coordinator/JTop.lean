import Coordinator.JTopA
import Model.PH.Mild
import Model.TheoremK
set_option exponentiation.threshold 400
/-! From a claim under each oracle to the bound on the stage. -/
namespace Threshold.Moulin.Out
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {α β δ τ : Type}

/-- lost is a test bad on the result of core. tail: commands of the model after the play, with the rare test fin. ghost: points to ask. -/
structure Scheme (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (tail : (Num → Com) → Setup → α × Shadow → RC β)
    (fin : Setup → Env → β → RWorld K → BP K Bool) (m : Nat) (lost : (Num → Com) → α → World Lang.Store → Player τ → Orc Bool)
    (core : (Num → Com) → α → World Lang.Store → Player τ → Orc δ) (bad : (Num → Com) → α → World Lang.Store → δ → Bool)
    (ghost : (Num → Com) → α → World Lang.Store → δ → PP Unit) : Prop where
  eq : ∀ W a w B, lost W a w B = (core W a w B).map (bad W a w)
  cost : ∀ W a w B q n, (∀ d, (W d).Fit) → B.Budget Move.isXof q → B.Budget Move.isCall n →
    (core W a w B).Budget (fun _ => 1) (q + 2 ^ 33 * (n + 128))
  few : ∀ W a w x, (∀ d, (W d).Fit) → (ghost W a w x).Budget (fun _ => 1) (2 ^ 30)
  short : ∀ W U a, (tail W U a).Budget RCmd.isHash 0 ∧ (tail W U a).Budget RCmd.isRo 0 ∧ (tail W U a).Budget RCmd.isMsg (256 - m) ∧
    (tail W U a).Budget RCmd.isKeyed 0
  mild : m ≤ 256 ∧ ∀ U, Mild U (fin U) m
  rare : ∀ W U cap np nk cm, np ≤ 2 ^ 120 → ∀ (A : RAdv K (α × Shadow)) qR qM, (∀ E, ((A E).bind (tail W U)).Budget RCmd.isRo qR) →
    (∀ E, ((A E).bind (tail W U)).Budget RCmd.isMsg qM) →
    rplay U cap np false (Borne U) (fun E => (A E).bind (tail W U)) (fin U) (boxESys K codec nk cm) ≤ consLoss cap qR qM
  claim : ∀ W hW E pad Ω L, envLaw.Supp E → Orc.goodPads.Supp pad → ∀ a w s t b gs fs u,
    Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → ∃ y t' b' v b'',
      Gives Ω (playR codec L (setup W hW) E (tail W (setup W hW) (a, s)) t b) ((y, t'), b') ∧ Ext b b' ∧
      Gives Ω ((fin (setup W hW) E y t').via (boxP codec L.k L.r) b') (v, b'') ∧
      (Borne (setup W hW) t → Borne (setup W hW) t') ∧ ∀ B, Always (oracleOf Ω E pad) (fun x => bad W a w x = true →
        Clash Ω (asks Ω (ghost W a w x)) ∨ Coll b'.1.ro ∧ Coll b''.1.ro ∨ ¬ w.NoGood W ∧ (v = true ∨ Coll b''.1.ro)) (core W a w B)

variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad} {L : Lim} {tail : (Num → Com) → Setup → α × Shadow → RC β}
  {fin : Setup → Env → β → RWorld K → BP K Bool} {m : Nat} {lost : (Num → Com) → α → World Lang.Store → Player τ → Orc Bool}
  {core : (Num → Com) → α → World Lang.Store → Player τ → Orc δ} {bad : (Num → Com) → α → World Lang.Store → δ → Bool}
  {ghost : (Num → Com) → α → World Lang.Store → δ → PP Unit} {A : Prog (Cmd XQ) Threshold.Ans α} {B : α → World Lang.Store → Player τ}
theorem model_le (hR : Refines code room Rep) (h : Scheme Rep tail fin m lost core bad ghost) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h1 : A.Budget Cmd.isCall L.n) (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP ((whole code W E pad A fun r => core W r.1 r.2 (B r.1 r.2)).bind fun x =>
      (probe (ghost W x.1.1 x.1.2 x.2) []).map fun c => bad W x.1.1 x.1.2 x.2 && !c) ind ≤
    runP ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (redT tail code room W (setup W hW) A pad) (fin (setup W hW)) E).via
      (boxP codec L.k L.r) ({}, {})) fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [rprog_eq, redT, whole, map_bind', playR_bind, bind_bind, bind_bind, under_bind, under_bind]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u r => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  obtain ⟨y, t', b', v, b'', g1, x1, g2, bo, al⟩ := h.claim W hW E pad Ω L hE hp o w s t b gs fs u r
  dsimp only [id]
  rw [map_bind', under_bind, under_bind, gives_under g1]
  refine Always.E_le (Always.onto (gives_askE Ω E pad) ((al (B o w)).mono fun x k => ?_)) (E_nonneg _ z)
  rw [gives_under ((probe_gives Ω _).map _)]
  dsimp only
  by_cases c : (bad W o w x && !decide (Clash Ω (asks Ω (ghost W o w x)))) = true
  case neg => rw [Bool.not_eq_true] at c; rw [c]; exact E_nonneg _ z
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c
  have k := (k c.1).resolve_left c.2
  have one : ∀ a d e : Bool, d = true ∨ e = true → ind a ≤ ind d + ind e := fun a d e f => by
    rcases f with rfl | rfl
    · exact Rat.le_trans (ind_le_one a) (le_add_nn (ind_nonneg _))
    · exact Rat.le_trans (ind_le_one a) (le_add_nn' (ind_nonneg _))
  split
  · rw [gives_under g2]
    exact one _ _ _ (k.elim (fun k => .inr (decide_eq_true k.2)) fun k => k.2.imp_right decide_eq_true)
  · next nb =>
    rw [show (Prog.ret false : BP K Bool).via (boxP codec L.k L.r) b' = .ret (false, b') from rfl, under_ret]
    refine one _ _ _ (.inr (decide_eq_true (k.elim (·.1) fun k => Classical.byContradiction fun n => nb (bo (borne r ?_ k.1)))))
    exact fun ⟨_, _, _, _, q1, q2, q⟩ => n ⟨_, _, _, _, x1.ro _ _ q1, x1.ro _ _ q2, q⟩
attribute [local irreducible] rprog in
theorem to_modelT (hR : Refines code room Rep) (h : Scheme Rep tail fin m lost core bad ghost) (hW : ∀ d, (W d).Fit) {qH qR qM qA q x : Nat}
    (b : RWithin (fun E => (advT code room W (setup W hW) A E).bind (tail W (setup W hW))) qH qR qM qA) (h0 : A.Budget Cmd.isXof q)
    (h1 : A.Budget Cmd.isCall L.n) (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g)
    (hx : ∀ a w, (core W a w (B a w)).Budget (fun _ => 1) x) :
    (envLaw.E fun E => Orc.goodPads.E fun pad =>
      runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lost W r.1 r.2 (B r.1 r.2))) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advT code room W (setup W hW) A E).bind (tail W (setup W hW)))
        (fin (setup W hW)) (boxSys K codec L.k L.r) +
        (((qR + 2 ^ 15 * (qM + m) : Nat) : Rat) ^ 2 / 2 ^ 512 + (((q + (2 ^ 31 + 2) * L.n + x + 2 ^ 30 : Nat) : Rat) / 2 ^ 256 +
      ((q + (2 ^ 31 + 2) * L.n + x + 2 ^ 30 : Nat) : Rat) ^ 2 / 2 ^ 512)) := by
  have nn : ∀ a k : Nat, 0 ≤ (a : Rat) ^ 2 / 2 ^ k := fun a k => div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))
  generalize hc : ((qR + 2 ^ 15 * (qM + m) : Nat) : Rat) ^ 2 / 2 ^ 512 + (((q + (2 ^ 31 + 2) * L.n + x + 2 ^ 30 : Nat) : Rat) / 2 ^ 256 +
      ((q + (2 ^ 31 + 2) * L.n + x + 2 ^ 30 : Nat) : Rat) ^ 2 / 2 ^ 512) = c
  have c0 : 0 ≤ c := hc ▸ Rat.add_nonneg (nn ..) (Rat.add_nonneg (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))) (nn ..))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad →
      runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lost W r.1 r.2 (B r.1 r.2))) ind ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (redT tail code room W (setup W hW) A pad) (fin (setup W hW)) E).out
        (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have s := (Orc.goodPads_supp hp).1
    have f := ((h.mild.2 (setup W hW)).counts codec L.cap L.n false (Borne (setup W hW)) (redT tail code room W (setup W hW) A pad)
      ((b E).2.1 pad s) ((b E).2.2.1 pad s) ((b E).2.2.2 pad s)).1.2.2.1
    have p := probe_le _ (fun x => ghost W x.1.1 x.1.2 x.2) (whole_budget (W := W) (E := E) (pad := pad) hR h0 h1 fun r => hx r.1 r.2)
      fun x => h.few W _ _ _ hW
    have u := split_le (whole code W E pad A fun r => core W r.1 r.2 (B r.1 r.2)) (fun x => bad W x.1.1 x.1.2 x.2) fun x => ghost W x.1.1 x.1.2 x.2
    have v := Rat.le_trans (model_le (hW := hW) (B := B) hR h hE hp h1 h2 h3 h4) (le_of_eq' (E_add ..))
    simp only [h.eq]
    rw [← unbox, ← hc, whole_eq]
    exact add_three (Rat.le_trans u (Rat.add_le_add_right.2 v)) (coll_le codec L.k L.r _ _ f) p
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad =>
      runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lost W r.1 r.2 (B r.1 r.2))) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advT code room W (setup W hW) A E).bind (tail W (setup W hW)))
        (fin (setup W hW)) E).out (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold rprog advT redT Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
theorem sq_half {a b : Nat} (h : a ≤ b) : (a : Rat) / 2 ^ 256 + (a : Rat) ^ 2 / 2 ^ 512 ≤ (b : Rat) / 2 ^ 256 + (b : Rat) ^ 2 / 2 ^ 512 := by
  refine Rat.le_trans (Rat.add_le_add_left.2 (sq_div_le h)) (Rat.add_le_add_right.2 ?_)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (by decide +kernel)
theorem finalG {s F X a b r r' g k l c e e' D : Rat} (h1 : s ≤ F * X + a) (h2 : F * X ≤ 21 / 20 * X) (h3 : 0 ≤ a)
    (h4 : X ≤ r' + g + (k + l) + (c + e)) (h5 : r + l + c + (a + b) ≤ D) (h6 : r' ≤ r) (h7 : 0 ≤ b) (h8 : e ≤ e') :
    s ≤ 21 / 20 * (g + k + D + e') := by
  grind
theorem bounded_by (hR : Refines code room Rep) (h : Scheme Rep tail fin m lost core bad ghost) :
    Bounded code (reduceG tail fin code room) lost := by
  intro W A B q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 hB
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have hm := h.mild.1
  have b : ∀ x, n ≤ x → RWithin (fun E => (advT code room W (setup W hW) A E).bind (tail W (setup W hW))) (q + 2 ^ 31 * n)
      (q + 2 ^ 31 * n) (2 * n + (256 - m)) x := fun x hx E =>
    have b := adv_budget code room W (setup W hW) _ hR.cost A id q n h0 h1 E
    have s := h.short W (setup W hW)
    ⟨b.1.bind fun a => (s a).1, b.2.1.bind fun a => (s a).2.1, b.2.2.1.bind fun a => (s a).2.2.1, (b.2.2.2.bind fun a => (s a).2.2.2).mono hx⟩
  have s1 := add_left_le ((h.mild.2 _).to_store (hops2 K) codec (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (by dsimp only; omega) G _
    (b (n + 128) (by omega))) (Rat.le_trans (h.rare W _ _ _ _ _ (by dsimp only; omega) _ _ _ (fun E => (b n (Nat.le_refl n) E).2.1)
      fun E => (b n (Nat.le_refl n) E).2.2.1) (show _ ≤ _ + _ * tieLoss (2 * q + 2 ^ 34 * (n + 129)) from consLoss_le _ (by omega)))
  have s3 := (h.mild.2 (setup W hW)).kem codec (Lim.cap ⟨n, k, r, g⟩) n false (Borne (setup W hW)) _ (b n (Nat.le_refl n))
  simp only [reduceG, e]
  refine ⟨?_, (budget_two s3.1 s3.2).mono (by omega)⟩
  have hx := fun a w => h.cost W a w (B a w) q n hW (hB a w).1 (hB a w).2
  have t1 := to_stage hW _ hR.cost_le h0 h1 (fun s => lost W s.1 s.2 (B s.1 s.2)) fun s => by rw [h.eq]; exact budget_map (hx ..) _
  have t2 := to_modelT (L := ⟨n, k, r, g⟩) hR h hW (b n (Nat.le_refl n)) h0 h1 h2 h3 h4 hx
  rw [show 2 * n + (256 - m) + m = 2 * (n + 128) by omega] at s1 t2
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * (n + 128))) (a := 2 * q + 2 ^ 34 * (n + 129)) (x := 0) (n := n + 128)
    (c := k * r) (by omega) (by omega) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad =>
      runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lost W r.1 r.2 (B r.1 r.2))) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right (factor_le (m := q + 2 ^ 31 * n + (q + 2 ^ 33 * (n + 128))) (by omega)) x0
  simp only [rsucc, storeLoss, if_true, roLoss, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ (n + 128) (k * r) = D at *
  generalize fac (q + 2 ^ 31 * n + (q + 2 ^ 33 * (n + 128))) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad =>
    runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lost W r.1 r.2 (B r.1 r.2))) ind) = X at *
  exact finalG t1 t5 (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_add_right ..)) (by decide +kernel)) (by decide +kernel) (sq_half (by omega))

theorem cons_ge (cap : Caps) (qR qM : Nat) : cap.run * (1 / 2 ^ 384) ≤ consLoss cap qR qM := le_add_nn (Rat.mul_nonneg Rat.natCast_nonneg
  (Rat.add_nonneg (SB.w_nonneg _) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))))
/-- The case of an event ev on the world of the model. -/
structure Plan (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (tail : (Num → Com) → Setup → α × Shadow → RC β)
    (ev : Setup → β → RWorld K → Prop) (lost : (Num → Com) → α → World Lang.Store → Player τ → Orc Bool)
    (core : (Num → Com) → α → World Lang.Store → Player τ → Orc δ) (bad : (Num → Com) → α → World Lang.Store → δ → Bool)
    (ghost : (Num → Com) → α → World Lang.Store → δ → PP Unit) : Prop where
  eq : ∀ W a w B, lost W a w B = (core W a w B).map (bad W a w)
  cost : ∀ W a w B q n, (∀ d, (W d).Fit) → B.Budget Move.isXof q → B.Budget Move.isCall n →
    (core W a w B).Budget (fun _ => 1) (q + 2 ^ 33 * (n + 128))
  few : ∀ W a w x, (∀ d, (W d).Fit) → (ghost W a w x).Budget (fun _ => 1) (2 ^ 30)
  short : ∀ W U a, (tail W U a).Budget RCmd.isHash 0 ∧ (tail W U a).Budget RCmd.isRo 0 ∧ (tail W U a).Budget RCmd.isMsg 256 ∧
    (tail W U a).Budget RCmd.isKeyed 0
  rare : ∀ W U cap np nk cm, np ≤ 2 ^ 120 → ∀ A : RAdv K (α × Shadow),
    rplay U cap np false (Borne U) (fun E => (A E).bind (tail W U)) (finT ev U) (boxESys K codec nk cm) ≤ cap.run * (1 / 2 ^ 384)
  claim : ∀ W hW E pad Ω L, envLaw.Supp E → Orc.goodPads.Supp pad → ∀ a w s t b gs fs u,
    Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → ∃ y t' b',
      Gives Ω (playR codec L (setup W hW) E (tail W (setup W hW) (a, s)) t b) ((y, t'), b') ∧ Ext b b' ∧
      (Borne (setup W hW) t → Borne (setup W hW) t') ∧ ∀ B, Always (oracleOf Ω E pad) (fun x => bad W a w x = true →
        Clash Ω (asks Ω (ghost W a w x)) ∨ Coll b'.1.ro ∨ ¬ w.NoGood W ∧ ev (setup W hW) y t') (core W a w B)
theorem bounded_of (hR : Refines code room Rep) {ev} (h : Plan Rep tail ev lost core bad ghost) : Bounded code (reduceT tail ev code room) lost :=
  bounded_by (m := 0) hR ⟨h.eq, h.cost, h.few, h.short, ⟨by decide, fun _ => mild_ret _⟩, fun W U cap np nk cm sm A _ _ _ _ =>
    Rat.le_trans (h.rare W U cap np nk cm sm A) (cons_ge ..), fun W hW E pad Ω L hE hp a w s t b gs fs u r =>
    let ⟨y, t', b', g, x, bo, al⟩ := h.claim W hW E pad Ω L hE hp a w s t b gs fs u r
    ⟨y, t', b', _, b', g, x, rfl, bo, fun B => (al B).mono fun _ k z => (k z).imp_right fun k =>
      k.imp (fun k => ⟨k, k⟩) fun k => ⟨k.1, .inl (decide_eq_true k.2)⟩⟩⟩
end Threshold.Moulin.Out
