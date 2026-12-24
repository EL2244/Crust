import Aggregate.Inner.Proof.Machine.R7
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]

theorem bind_of_imp {S T : Type} {κ : ENNReal} {In : Prop} {Out : S → Prop} {R : T → Prop}
    {p : Prot S} {q : S → Prot T} (h : ¬ In → Doomed κ Out p)
    (hq : ∀ s, (Out s → In) → Doomed κ R (q s)) : Doomed κ R (p.bind q) := by
  by_cases hi : In
  · exact Doomed.bind (R := fun _ => False) (fun s _ => hq s fun _ => hi) (doomed_of_false κ p)
  · exact Doomed.bind (fun s hs => hq s fun o => absurd o hs) (h hi)

theorem bind_all {S T : Type} {κ : ENNReal} {R : T → Prop} {p : Prot S} {q : S → Prot T}
    (hq : ∀ s, Doomed κ R (q s)) : Doomed κ R (p.bind q) :=
  Doomed.bind (R := fun _ => False) (fun s _ => hq s) (doomed_of_false κ p)

theorem dcheck {S : Type} {κ : ENNReal} {R : S → Prop} {b : Prop} {_ : Decidable b} {k : Prot S}
    (h : b → Doomed κ R k) : Doomed κ R (check b k) := doomed_check.2 h

theorem ncheck {S : Type} {κ : ENNReal} {R : S → Prop} {b : Prop} {_ : Decidable b} {k : Prot S}
    (hb : b) (h : ¬ Doomed κ R k) : ¬ Doomed κ R (check b k) := nd_check hb h

def Rm.Start (M : Rm K) (t : Items K) (a b : Tab K) (ch : ℕ → E) : Prop :=
  extHalves M.lr (fun k => ch 13 ^ 2 ^ k) (ch 13 ^ 2 ^ M.lr) (M.summand ch a b) = 0 ∧
  (∀ π ρ, Rm.In M.ck M.lck ρ → M.Rt ch b π ρ = 1) ∧ (M.r8 t (ch 12)).Holds M.β M.grp b ∧
  M.rankSum (ch 9) (ch 10) (ch 11) b = 0

section Fit
variable {P : Parts K E} {M : Rm K} {xlink : (ℕ → E) → E → E → Prot (LinkOut E)}

omit [CharP E 2] in
theorem holds_grp (hF : M.Fits P xlink) (c : Claim E) (b : Tab K) :
    c.Holds P.β P.g₁ b ↔ c.Holds M.β M.grp b := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := hF
  unfold Claim.Holds
  rw [h1, h4, h5]
  rfl

omit [CharP E 2] in
theorem machineTrue_iff (hF : M.Fits P xlink) (l : Link E) (c c0 c1 c2 c3 c4 c5 : Claim E)
    (w0 w1 w2 w3 : Leaving E) (a b : Tab K) :
    P.MachineTrue ⟨l, c, ![c0, c1, c2, c3, c4, c5], ![w0, w1, w2, w3]⟩ a b ↔
      l.Holds P.β P.n P.lr0 10 a ∧ c.Holds P.β P.g₁ b ∧
      (M.Both b (c0, c1) ∧ c2.Holds M.β M.grp b ∧ c3.Holds M.β M.grp b ∧ M.Both b (c4, c5)) ∧
      w0.Holds P.data ∧ w1.Holds P.data ∧ w2.Holds P.data ∧ w3.Holds P.data := by
  have e : ∀ c : Claim E, c.Holds M.β M.grp b ↔ c.Holds P.β P.g₁ b := fun c => (holds_grp hF c b).symm
  simp [Parts.MachineTrue, Rm.Both, Fin.forall_fin_succ, e, and_assoc]

theorem linkIn_iff (hF : M.Fits P xlink) (η : ℕ → E) (a b : Tab K) (o : B2 E) :
    P.LinkInTrue (fun π y => M.Rt η b π (M.we + y)) (fun π y => M.Rt η b π (M.wk + y)) a b
      (fun k => if k < 11 then o.pt k else o.pt M.lr) o.ll o.nl ↔
    o.ll = extHalves 11 o.pt (o.pt M.lr) (M.LN η a b 0) ∧
      o.nl = extHalves 11 o.pt (o.pt M.lr) (M.LN η a b 1) := by
  obtain ⟨h1, h2, h3, h4, -, hW, -⟩ := hF
  have e : ∀ k0 < 2, extHalves 11 (fun k => if k < 11 then o.pt k else o.pt M.lr) (o.pt M.lr)
      (listProd (P.data.tab 4) (planeRoot M.β M.n M.lr0 M.hc (fun π y => M.Rt η b π (M.we + y))
        (fun π y => M.Rt η b π (M.wk + y)) a b) k0) =
      extHalves 11 o.pt (o.pt M.lr) (M.LN η a b k0) := fun k0 hk => by
    refine sum_congr rfl fun ρ hρ => ?_
    rw [show planeRoot M.β M.n M.lr0 M.hc (fun π y => M.Rt η b π (M.we + y))
        (fun π y => M.Rt η b π (M.wk + y)) a b = fun π x u => mono η (M.rootVec a b π x u) from
        by funext π x u; exact M.planeRoot_eq η a b π x u,
      M.listProd_eq η a b (fun x y => (hW.2.2 x y).2.2.2) hk 0 (mem_range.1 hρ),
      M.listProd_eq η a b (fun x y => (hW.2.2 x y).2.2.2) hk 1 (mem_range.1 hρ),
      eqv_congr (p' := o.pt) fun k hk => if_pos hk]
  unfold Parts.LinkInTrue
  simp only [h1, h2, h3, h4, Nat.add_sub_cancel, lt_irrefl, if_false]
  rw [e 0 (by norm_num), e 1 (by norm_num)]

omit [CharP E 2] in
theorem omega_empty (hF : M.Fits P xlink) :
    ∀ c < 64, ∀ o < 32, 25 ≤ o → ∀ x < 512, P.data.tab 4 (o + 32 * c) x = 0 :=
  fun c hc o ho h x _ => by
    rw [(hF.2.2.2.2.2.1.2.2 _ _).2.2.2, omega_high c hc o ho h]; simp

end Fit

theorem Rm.chance_start (M : Rm K) (hM : M.Ok) (hC : M.Count) {W : ℕ} {κ : ℚ}
    (hL : M.Lines (Fintype.card E) W κ) {t : Items K} {a b : Tab K} (h : ¬ M.Rows t a b) :
    chance {d : Fin 14 → E | (∀ i < 9, point d i ≠ 0) ∧ M.Start t a b (point d)} ≤
      ((W + 2 ^ 23 + 2 * 2 ^ M.n + 38 + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) : ℕ) : ℚ) /
        Fintype.card E := by
  have up : ∀ {x : ℕ}, x ≤ W + 2 ^ 23 + 2 * 2 ^ M.n + 38 + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) →
      (x : ℚ) / Fintype.card E ≤ _ := fun hx =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 hx) (by positivity)
  have z1 := Nat.two_pow_pos M.n
  have z2 := Nat.two_pow_pos M.lclear
  have z3 := Nat.two_pow_pos M.lr
  obtain ⟨π, h⟩ := not_forall.1 h
  by_cases h1 : ∀ ρ < 2 ^ M.lr, M.RowTrue a b π ρ
  swap
  · obtain ⟨ρ, hρ, hf⟩ : ∃ ρ < 2 ^ M.lr, ¬ M.RowTrue a b π ρ := by simpa using h1
    have c1 := chance_mono_eq (E := E) (fun u => (M.sides_le hM hL a b π ρ u).1)
      (fun u => (M.sides_le hM hL a b π ρ u).2) hf
    have c2 : chance {d : Fin 14 → E | M.summand (point d) a b π ρ ≠ 0 ∧ extHalves M.lr
        (fun k => point d 13 ^ 2 ^ k) (point d 13 ^ 2 ^ M.lr) (M.summand (point d) a b) = 0} ≤
        ((2 ^ (M.lr + 1) : ℕ) : ℚ) / Fintype.card E := by
      refine chance_le_of_lines 13 _ (by positivity) fun d => ?_
      have e : ∀ r, M.summand (point (Function.update d 13 r)) a b = M.summand (point d) a b :=
        fun r => by
          funext π ρ
          rw [point_update, M.summand_eq hM, M.summand_eq hM, mono_update_high _ (by decide),
            mono_update_high _ (by decide)]
      by_cases hz : M.summand (point d) a b π ρ = 0
      · refine le_trans (chance_mono (B := ∅) fun r hr => hr.1 ?_) (by rw [chance_empty]; positivity)
        rwa [e]
      · refine le_trans (chance_mono fun r hr => ?_) (chance_pow_point ⟨π, ρ, hρ, hz⟩)
        have := hr.2
        rwa [e, point_update, show Function.update (point d) ((13 : Fin 14) : ℕ) r 13 = r from
          Function.update_self ..] at this
    refine le_trans (chance_mono fun d hd => ?_) ((chance_union_le _ _).trans
      ((add_le_add c1 c2).trans (le_trans (le_of_eq ?_) (up (x := W + 2 ^ (M.lr + 1)) (by omega)))))
    · by_cases hz : M.summand (point d) a b π ρ = 0
      · exact Or.inl ⟨hd.1, by rw [M.summand_eq hM] at hz; exact CharTwo.add_eq_zero.1 hz⟩
      · exact Or.inr ⟨hz, hd.2.1⟩
    · push_cast; ring
  by_cases h2 : ∀ ρ, Rm.In M.ck M.lck ρ → ∀ u < 9, M.tau b π ρ u = 0
  swap
  · obtain ⟨ρ, hρ, hf⟩ : ∃ ρ, Rm.In M.ck M.lck ρ ∧ ¬ ∀ u < 9, M.tau b π ρ u = 0 := by
      simpa using h2
    refine le_trans (chance_mono fun d hd => ?_) ((chance_mono_eq (E := E) (W := 2 ^ 23)
      (y := fun _ => 0) (fun u => (M.tau_le b π ρ u).trans (by norm_num)) (fun _ => by norm_num)
      hf).trans (up (by omega)))
    exact ⟨hd.1, by rw [mono_zero]; exact hd.2.2.1 π ρ hρ⟩
  by_cases h3 : ∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j
  swap
  · obtain ⟨j, hj, hf⟩ : ∃ j < 2 ^ M.lclear, ¬ M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j := by
      simpa using h3
    haveI : CharP K 2 := (algebraMap K E).charP_iff_charP 2 |>.2 inferInstance
    refine le_trans (chance_le_of_lines 12 _ (by positivity) fun d => ?_)
      (up (x := 2 ^ (M.lclear + 1)) (by omega))
    refine le_trans (chance_mono fun r hr => ?_) (chance_pow_point (T := fun π j =>
      algebraMap K E (M.c3 b π 3 (j / 8) (j % 8) + M.clearWord t π j)) ⟨π, j, hj, fun e =>
        hf (CharTwo.add_eq_zero.1 ((map_eq_zero _).1 e))⟩)
    have := (M.r8_holds hM t b _).1 hr.2.2.2.1
    rwa [point_update, show Function.update (point d) ((12 : Fin 14) : ℕ) r 12 = r from
      Function.update_self ..] at this
  obtain ⟨x, hx, w, hw, hf⟩ : ∃ x < 2 ^ M.n, ∃ w < 5, M.c3 b π 2 x w ≠
      if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * M.slotOf x) w else 0 := by
    by_contra hc
    push Not at hc
    exact h ⟨h1, h2, h3, hc⟩
  exact le_trans (chance_mono fun d hd => hd.2.2.2.2)
    ((M.chance_rank hM hC b hx hw hf).trans (up (by omega)))

attribute [local irreducible] Rm.r1 Rm.r2 Rm.r3 Rm.r45 Rm.r6 Rm.r7 in
theorem machine_sound_of (h2 : R2Owes K E) (h3 : R3Owes K E) (h45 : R45Owes K E) (h6 : R6Owes K E)
    (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (W : ℕ) (κ : ℚ)
    (hM : M.Ok) (hF : M.Fits P xlink) (hL : M.Lines (Fintype.card E) W κ)
    (hX : P.XLinkOk κ xlink) : P.MachineOk κ ∧ P.CountOk κ := by
  have hW := hF.2.2.2.2.2.1
  have hm := hF.2.2.2.2.2.2.1
  have hn := hF.2.1
  have hg : M.grind % 64 ≤ 56 := (Nat.mod_le _ _).trans hM.sizes.2.2.2.2.2.2.2.2.2.2.2
  have hκ := hL.2.2.2.2.1
  refine ⟨fun hC t a b hb hR => ?_, fun hC t => ?_⟩
  · have hC := hF.2.2.2.2.2.2.2.2.1 hC
    rw [hF.2.2.2.2.2.2.2.1] at hR
    rw [hm]
    refine doomed_ground_of hg _ (M.chance_start hM hC hL hR) hL.2.2.2.1 fun d hd => ?_
    refine dcheck fun hp => ?_
    have hS : ¬ M.Start t a b (point d) := fun h => hd ⟨hp.1, h⟩
    refine bind_of_imp ((r1_owes M (point d) _ a b hM).1 κ hκ) fun o i1 => ?_
    refine bind_of_imp (hX hW.1.2.2.2 hW.2.1.2.2.2 (omega_empty hF)
      (fun π y => M.Rt (point d) b π (M.we + y)) (fun π y => M.Rt (point d) b π (M.wk + y))
      a b _ _ _ hb) fun lo iL => ?_
    refine bind_of_imp ((h2 M P.data (point d) b _ _ hM hW).1 κ hκ) fun g i2 => ?_
    refine bind_of_imp ((h3 M P.data (point d) b _ _ hM hW).1 κ hκ) fun c i3 => ?_
    refine bind_of_imp ((h45 M P.data (point d) b o lo c hM hW hL.2.2.2.2.2).1 κ hκ) fun f i45 => ?_
    refine bind_of_imp ((h6 M (point d) b f.2.1 f.2.2.1 hM).1 κ hκ) fun x i6 => ?_
    refine bind_of_imp ((r7_owes M b (point d 9) (point d 10) (point d 11) hM hC hp.2).1 κ hκ) fun r i7 => ?_
    refine doomed_ret.2 fun hT => hS ?_
    obtain ⟨t1, t2, ⟨u1, u2, u3, u4⟩, w0, w1, w2, w3⟩ := (machineTrue_iff hF ..).1 hT
    obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := i45 ⟨u2, i6 u1, w1⟩
    obtain ⟨l1, l2⟩ := (linkIn_iff hF _ a b o).1
      (iL ⟨t1, t2, w3, by rw [hn]; exact v5, by rw [hn]; exact v6⟩)
    exact ⟨i1 ⟨i2 ⟨i3 ⟨v1, v2, w2⟩, w0⟩, l1, l2, v3, v4⟩, v7, u3, (i7 u4).2⟩
  · have hC := mt hF.2.2.2.2.2.2.2.2.2 hC
    rw [hm]
    refine doomed_ground_of hg
      {d | M.s ≤ 2 ^ M.n ∧ point d 9 ^ (16 + M.bm.card) = point d 9 ^ M.s} ?_ hL.2.2.2.1
      fun d hd => dcheck fun _ => bind_all fun _ => bind_all fun _ => bind_all fun _ =>
        bind_all fun _ => bind_all fun _ => bind_all fun _ =>
        Doomed.bind (fun _ h => (h trivial).elim) (M.r7_refuses hM _ _ hd _)
    by_cases hs : M.s ≤ 2 ^ M.n
    · have hne : 16 + M.bm.card ≠ M.s := fun e => hC ⟨e.symm, hs⟩
      have hb : M.bm.card ≤ 2 ^ M.n := (card_le_card hM.stmt.2).trans (card_range _).le
      refine chance_le_of_lines 9 _ (by positivity) fun d => ?_
      refine le_trans (chance_mono fun r hr => ?_) (chance_two {0} (fun _ => 16 + M.bm.card)
        (fun _ => M.s) (fun _ => (1 : E)) (fun _ => 1) (k := M.s) (fun _ _ => by
          have := Nat.two_pow_pos (M.lclear + 1); have := Nat.two_pow_pos (M.lr + 1); omega)
        (by simp [hne]))
      have := hr.2
      rw [point_update, show Function.update (point d) ((9 : Fin 14) : ℕ) r 9 = r from
        Function.update_self ..] at this
      simp [this, CharTwo.add_self_eq_zero]
    · exact le_trans (chance_mono (B := ∅) fun d hd => hs hd.1) (by rw [chance_empty]; positivity)

omit [CharP E 2] [Algebra K E] in
theorem chance_no_pole : 1 - 10 / (Fintype.card E : ℚ) ≤
    chance {d : Fin 14 → E | (∀ i < 9, point d i ≠ 0) ∧ point d 9 ≠ 1} := by
  have h := chance_le_card_mul (range 10)
    (fun i => {d : Fin 14 → E | point d i = if i < 9 then 0 else 1})
    (B := {d : Fin 14 → E | (∀ i < 9, point d i ≠ 0) ∧ point d 9 ≠ 1}ᶜ)
    (p := ((1 : ℕ) : ℚ) / Fintype.card E) (fun d hd => by
      by_contra hc
      push Not at hc
      exact hd ⟨fun i hi => by simpa [hi] using hc i (mem_range.2 (by omega)),
        by simpa using hc 9 (by simp)⟩) fun i hi => by
      have hi := mem_range.1 hi
      refine chance_le_of_lines ⟨i, by omega⟩ _ (by positivity) fun d => chance_of_ncard _ ?_
      simp [point_update]
  rw [chance_compl, card_range] at h
  push_cast at h
  have e : (10 : ℚ) * (1 / Fintype.card E) = 10 / Fintype.card E := by ring
  linarith

end Aggregate.Iop.Inner
