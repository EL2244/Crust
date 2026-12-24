import Aggregate.Inner.Proof.Machine.Join
import Aggregate.Inner.Proof.Machine.ModRank
import Aggregate.Inner.Proof.Machine.R2
import Aggregate.Inner.Proof.Machine.R3
import Aggregate.Inner.Proof.Machine.R45
import Aggregate.Inner.Proof.Machine.R6
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Mod.Mach

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]

omit [Algebra K E] [Fintype E] [CharP E 2] [Field E] in
theorem old_lines {c : ℕ} {M : Rm K} {Q W : ℕ} {κ : ℚ} (h : Lines c M Q W κ) :
    ∃ κ', M.Lines Q W κ' :=
  ⟨max _ _, h.1, h.2.1, h.2.2.1, le_max_left _ _, le_max_right _ _, h.2.2.2.2.2⟩

def Start (c : ℕ) (M : Rm K) (t : Items K) (a b : Tab K) (ch : ℕ → E) : Prop :=
  extHalves M.lr (fun k => ch 13 ^ 2 ^ k) (ch 13 ^ 2 ^ M.lr) (M.summand ch a b) = 0 ∧
  (∀ π ρ, Rm.In M.ck M.lck ρ → M.Rt ch b π ρ = 1) ∧ (M.r8 t (ch 12)).Holds M.β M.grp b ∧
  rankSum c M (ch 9) (ch 10) (ch 11) b = 0

section Fit
variable {c : ℕ} {P : Parts K E} {M : Rm K} {xlink : (ℕ → E) → E → E → Prot (LinkOut E)}

omit [CharP E 2] in
theorem holds_grp (hF : Fits c M P xlink) (x : Claim E) (b : Tab K) :
    x.Holds P.β P.g₁ b ↔ x.Holds M.β M.grp b := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := hF
  unfold Claim.Holds
  rw [h1, h4, h5]
  rfl

omit [CharP E 2] in
theorem machineTrue_iff (hF : Fits c M P xlink) (l : Link E) (c c0 c1 c2 c3 c4 c5 : Claim E)
    (w0 w1 w2 w3 : Leaving E) (a b : Tab K) :
    P.MachineTrue ⟨l, c, ![c0, c1, c2, c3, c4, c5], ![w0, w1, w2, w3]⟩ a b ↔
      l.Holds P.β P.n P.lr0 10 a ∧ c.Holds P.β P.g₁ b ∧
      (M.Both b (c0, c1) ∧ c2.Holds M.β M.grp b ∧ c3.Holds M.β M.grp b ∧ M.Both b (c4, c5)) ∧
      w0.Holds P.data ∧ w1.Holds P.data ∧ w2.Holds P.data ∧ w3.Holds P.data := by
  have e : ∀ c : Claim E, c.Holds M.β M.grp b ↔ c.Holds P.β P.g₁ b := fun c => (holds_grp hF c b).symm
  simp [Parts.MachineTrue, Rm.Both, Fin.forall_fin_succ, e, and_assoc]

theorem linkIn_iff (hF : Fits c M P xlink) (η : ℕ → E) (a b : Tab K) (o : B2 E) :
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
theorem omega_empty (hF : Fits c M P xlink) :
    ∀ c < 64, ∀ o < 32, 25 ≤ o → ∀ x < 512, P.data.tab 4 (o + 32 * c) x = 0 :=
  fun c hc o ho h x _ => by
    rw [(hF.2.2.2.2.2.1.2.2 _ _).2.2.2, omega_high c hc o ho h]; simp

end Fit

theorem chance_start (c : ℕ) (M : Rm K) (hM : M.Ok) (hC : Count c M) {W : ℕ} {κ : ℚ}
    (hL : Lines c M (Fintype.card E) W κ) {t : Items K} {a b : Tab K} (h : ¬ Rows c M t a b) :
    chance {d : Fin 14 → E | (∀ i < 9, point d i ≠ 0) ∧ Start c M t a b (point d)} ≤
      ((W + 2 ^ 23 + 2 * 2 ^ M.n + (2 ^ c + 22) + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) : ℕ) : ℚ) /
        Fintype.card E := by
  have up : ∀ {x : ℕ}, x ≤ W + 2 ^ 23 + 2 * 2 ^ M.n + (2 ^ c + 22) + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) →
      (x : ℚ) / Fintype.card E ≤ _ := fun hx =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 hx) (by positivity)
  have z0 := Nat.two_pow_pos c
  have z1 := Nat.two_pow_pos M.n
  have z2 := Nat.two_pow_pos M.lclear
  have z3 := Nat.two_pow_pos M.lr
  obtain ⟨π, h⟩ := not_forall.1 h
  by_cases h1 : ∀ ρ < 2 ^ M.lr, M.RowTrue a b π ρ
  swap
  · obtain ⟨ρ, hρ, hf⟩ : ∃ ρ < 2 ^ M.lr, ¬ M.RowTrue a b π ρ := by simpa using h1
    have c1 := chance_mono_eq (E := E) (fun u => (M.sides_le hM (old_lines hL).choose_spec a b π ρ u).1)
      (fun u => (M.sides_le hM (old_lines hL).choose_spec a b π ρ u).2) hf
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
    have : CharP K 2 := (algebraMap K E).charP_iff_charP 2 |>.2 inferInstance
    refine le_trans (chance_le_of_lines 12 _ (by positivity) fun d => ?_)
      (up (x := 2 ^ (M.lclear + 1)) (by omega))
    refine le_trans (chance_mono fun r hr => ?_) (chance_pow_point (T := fun π j =>
      algebraMap K E (M.c3 b π 3 (j / 8) (j % 8) + M.clearWord t π j)) ⟨π, j, hj, fun e =>
        hf (CharTwo.add_eq_zero.1 ((map_eq_zero _).1 e))⟩)
    have := (M.r8_holds hM t b _).1 hr.2.2.2.1
    rwa [point_update, show Function.update (point d) ((12 : Fin 14) : ℕ) r 12 = r from
      Function.update_self ..] at this
  obtain ⟨x, hx, w, hw, hf⟩ : ∃ x < 2 ^ M.n, ∃ w < 5, M.c3 b π 2 x w ≠
      if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * slotOf c M x) w else 0 := by
    by_contra hc
    push Not at hc
    exact h ⟨h1, h2, h3, hc⟩
  exact le_trans (chance_mono fun d hd => hd.2.2.2.2)
    ((chance_rank c M hM hC b hx hw hf).trans (up (by omega)))

omit [Fintype E] in
theorem start_of_rows (c : ℕ) (M : Rm K) (hM : M.Ok) (hC : Count c M) {t : Items K} {a b : Tab K}
    (h : Rows c M t a b) (ch : ℕ → E) : Start c M t a b ch := by
  have : CharP K 2 := (algebraMap K E).charP_iff_charP 2 |>.2 inferInstance
  refine ⟨sum_eq_zero fun ρ hρ => ?_, fun π ρ hρ => ?_, (M.r8_holds hM t b _).2
    (sum_eq_zero fun j hj => ?_), rankSum_zero c M hM hC b (fun π => (h π).2.2.2) _ _ _⟩
  · have e : ∀ π, M.summand ch a b π ρ = 0 := fun π => by
      rw [M.summand_eq hM, CharTwo.add_eq_zero]
      exact mono_congr _ ((h π).1 ρ (mem_range.1 hρ))
    simp [e]
  · rw [Rm.Rt, mono_congr _ ((h π).2.1 ρ hρ), mono_zero]
  · simp [(h 0).2.2.1 j (mem_range.1 hj), (h 1).2.2.1 j (mem_range.1 hj), CharTwo.add_self_eq_zero]

attribute [local irreducible] Rm.r1 Rm.r2 Rm.r3 Rm.r45 Rm.r6 r7 in
theorem machine_sound_of (h2 : R2Owes K E) (h3 : R3Owes K E) (h45 : R45Owes K E) (h6 : R6Owes K E)
    (c : ℕ) (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (W : ℕ) (κ : ℚ)
    (hM : M.Ok) (hF : Fits c M P xlink) (hL : Lines c M (Fintype.card E) W κ)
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
    refine doomed_ground_of hg _ (chance_start c M hM hC hL hR) hL.2.2.2.1 fun d hd => ?_
    refine dcheck fun hp => ?_
    have hS : ¬ Start c M t a b (point d) := fun h => hd ⟨hp.1, h⟩
    refine bind_of_imp ((r1_owes M (point d) _ a b hM).1 κ hκ) fun o i1 => ?_
    refine bind_of_imp (hX hW.1.2.2.2 hW.2.1.2.2.2 (omega_empty hF)
      (fun π y => M.Rt (point d) b π (M.we + y)) (fun π y => M.Rt (point d) b π (M.wk + y))
      a b _ _ _ hb) fun lo iL => ?_
    refine bind_of_imp ((h2 M P.data (point d) b _ _ hM hW).1 κ hκ) fun g i2 => ?_
    refine bind_of_imp ((h3 M P.data (point d) b _ _ hM hW).1 κ hκ) fun c i3 => ?_
    refine bind_of_imp ((h45 M P.data (point d) b o lo c hM hW hL.2.2.2.2.2).1 κ hκ) fun f i45 => ?_
    refine bind_of_imp ((h6 M (point d) b f.2.1 f.2.2.1 hM).1 κ hκ) fun x i6 => ?_
    refine bind_of_imp ((r7_owes _ M b (point d 9) (point d 10) (point d 11) hM hC hp.2).1 κ hκ) fun r i7 => ?_
    refine doomed_ret.2 fun hT => hS ?_
    obtain ⟨t1, t2, ⟨u1, u2, u3, u4⟩, w0, w1, w2, w3⟩ := (machineTrue_iff hF ..).1 hT
    obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := i45 ⟨u2, i6 u1, w1⟩
    obtain ⟨l1, l2⟩ := (linkIn_iff hF _ a b o).1
      (iL ⟨t1, t2, w3, by rw [hn]; exact v5, by rw [hn]; exact v6⟩)
    exact ⟨i1 ⟨i2 ⟨i3 ⟨v1, v2, w2⟩, w0⟩, l1, l2, v3, v4⟩, v7, u3, (i7 u4).2⟩
  · have hC := mt hF.2.2.2.2.2.2.2.2.2 hC
    rw [hm]
    refine doomed_ground_of hg
      {d | M.s ≤ 2 ^ M.n ∧ point d 9 ^ (2 ^ c + M.bm.card) = point d 9 ^ M.s} ?_ hL.2.2.2.1
      fun d hd => dcheck fun _ => bind_all fun _ => bind_all fun _ => bind_all fun _ =>
        bind_all fun _ => bind_all fun _ => bind_all fun _ =>
        Doomed.bind (fun _ h => (h trivial).elim) (r7_refuses c M hM _ _ hd _)
    by_cases hs : M.s ≤ 2 ^ M.n
    · have hne : 2 ^ c + M.bm.card ≠ M.s := fun e => hC ⟨e.symm, hs⟩
      have hb : M.bm.card ≤ 2 ^ M.n := (card_le_card hM.stmt.2).trans (card_range _).le
      refine chance_le_of_lines 9 _ (by positivity) fun d => ?_
      refine le_trans (chance_mono fun r hr => ?_) (chance_two {0} (fun _ => 2 ^ c + M.bm.card)
        (fun _ => M.s) (fun _ => (1 : E)) (fun _ => 1) (k := M.s) (fun _ _ => by
          have := Nat.two_pow_pos (M.lclear + 1); have := Nat.two_pow_pos (M.lr + 1)
          have := Nat.two_pow_pos c; omega)
        (by simp [hne]))
      have := hr.2
      rw [point_update, show Function.update (point d) ((9 : Fin 14) : ℕ) r 9 = r from
        Function.update_self ..] at this
      simp [this, CharTwo.add_self_eq_zero]
    · exact le_trans (chance_mono (B := ∅) fun d hd => hs hd.1) (by rw [chance_empty]; positivity)

theorem machine_live_of (h2 : R2Owes K E) (h3 : R3Owes K E) (h6 : R6Owes K E)
    (h45 : ∀ (M : Rm K) (D : Data E) (η : ℕ → E) (b : Tab K) (o : B2 E) (lo : LinkOut E)
      (c : CellOut E) (δ : ℚ), M.Ok → M.Wired D → 0 ≤ δ → δ < 1 → M.R45In η b o lo c →
      ¬ Doomed (ENNReal.ofReal δ) (M.R45True D η b) (M.r45 o lo c))
    (c : ℕ) (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (δ : ℚ)
    (t : Items K) (a b : Tab K) (hM : M.Ok) (hF : Fits c M P xlink) (hX : P.XLinkLive δ xlink)
    (h0 : 0 ≤ δ) (hδ : δ < pass M.grind * (1 - 10 / Fintype.card E)) (hC : Count c M)
    (hb : On P.g₁ (P.ids₂ ∪ P.ids₃) b) (hR : Rows c M t a b) :
    ¬ Doomed (ENNReal.ofReal δ) (fun m => P.MachineTrue m a b) (P.machine t) := by
  have hW := hF.2.2.2.2.2.1
  have hn := hF.2.1
  have hg : M.grind % 64 ≤ 56 := (Nat.mod_le _ _).trans hM.sizes.2.2.2.2.2.2.2.2.2.2.2
  have p0 : 0 ≤ pass M.grind := by unfold pass; positivity
  have p1 : pass M.grind ≤ 1 := by
    unfold pass
    rw [div_le_one (by positivity), pow_add]
    have : (eighths (M.grind / 64) : ℚ) ≤ 256 := by exact_mod_cast OpFrame.eighths_le _
    have : (1 : ℚ) ≤ 2 ^ (M.grind % 64) := one_le_pow₀ (by norm_num)
    nlinarith
  have hδ1 : δ < 1 - 1 / (Fintype.card E : ℚ) := by
    have q0 : (0 : ℚ) ≤ 1 / Fintype.card E := by positivity
    have e : (10 : ℚ) / Fintype.card E = 10 * (1 / Fintype.card E) := by ring
    rw [e] at hδ
    by_cases hs : 0 ≤ 1 - 10 * (1 / (Fintype.card E : ℚ))
    · nlinarith
    · nlinarith
  rw [hF.2.2.2.2.2.2.1]
  refine nd_ground hg _ h0 (hδ.trans_le (mul_le_mul_of_nonneg_left chance_no_pole p0))
    fun d hd => ncheck hd ?_
  obtain ⟨s1, s2, s3, s4⟩ := start_of_rows c M hM hC hR (point d)
  refine nd_bind (fun o ⟨b1, b2, b3, b4, b5⟩ => ?_) ((r1_owes M (point d) _ a b hM).2 δ h0 hδ1 s1)
  refine nd_bind (fun lo ⟨l1, l2, l3, l4, l5⟩ => ?_) (hX hW.1.2.2.2 hW.2.1.2.2.2 (omega_empty hF)
    _ _ a b _ _ _ hb ((linkIn_iff hF (point d) a b o).2 ⟨b2, b3⟩))
  refine nd_bind (fun g ⟨g1, g2⟩ => ?_) ((h2 M P.data (point d) b _ _ hM hW).2 δ h0 hδ1 b1)
  refine nd_bind (fun c ⟨c1, c2, c3⟩ => ?_) ((h3 M P.data (point d) b _ _ hM hW).2 δ h0 hδ1 g1)
  refine nd_bind (fun f ⟨f1, f2, f3⟩ => ?_) (h45 M P.data (point d) b o lo c δ hM hW h0 (lt_one_of hδ1)
    ⟨c1, c2, b4, b5, by rw [← hn]; exact l4, by rw [← hn]; exact l5, s2⟩)
  refine nd_bind (fun x x1 => ?_) ((h6 M (point d) b _ _ hM).2 δ h0 hδ1 f2)
  refine nd_bind (fun r r1 => ?_) ((r7_owes _ M b _ _ _ hM hC hd.2).2 δ h0 hδ1 ⟨hC.2, s4⟩)
  exact fun h => doomed_ret.1 h ((machineTrue_iff hF ..).2 ⟨l1, l2, ⟨x1, f1, s3, r1⟩, g2, f3, c3, l3⟩)

end Aggregate.Iop.Mod.Mach

namespace Aggregate.Iop.Mod

theorem machine_sound : MachineStmt := fun K E _ _ _ _ _ _ c P M xlink W κ hM hF hL hX =>
  Mach.machine_sound_of (r2_owes Trees.denseWith_sound Trees.dense_live K E) (r3_owes K E)
    (r45_owes K E) (r6_owes K E) c P M xlink W κ hM hF hL hX

theorem machine_live : MachineLiveStmt :=
  fun K E _ _ _ _ _ _ c P M xlink δ t a b hM hF hX h0 hδ hC hb hR =>
    Mach.machine_live_of (r2_owes Trees.denseWith_sound Trees.dense_live K E) (r3_owes K E)
      (r6_owes K E) (fun _ _ _ _ _ _ _ _ hM hW h0 h1 hin => r45_live hM hW h0 h1 hin)
      c P M xlink δ t a b hM hF hX h0 hδ hC hb hR

end Aggregate.Iop.Mod
