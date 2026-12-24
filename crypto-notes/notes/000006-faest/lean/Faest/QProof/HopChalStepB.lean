import Faest.QProof.HopChalStep
import Faest.Proof.TreeLeaves
/-! The three resampling steps of one signature: bounds. -/
namespace Faest
open Prog hiding pure bind
namespace HC
variable {d : Nat} {C : Ctx}

theorem le_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

def Cov (LT : List Query) (t : Tag) (n : Nat) : Prop := ∀ inp : Bits, inp.length ≤ n → (⟨t, inp⟩ : Query) ∈ LT

section
variable (k : C.Key) (pk : PK C.P) (msg : Bits) (s : C.Log)
  (K : Option Bits → C.Log → Fn C.P.M → QState d → Rat)

theorem V3_upd {q : Query} (hq : q.tag ≠ .H23) (x a1 a2 w a) (H : Fn C.P.M) (ψ : QState d) :
    V3 k pk msg s K false x a1 a2 w (upd H q a) ψ = V3 k pk msg s K false x a1 a2 (w ++ [(q, a)]) H ψ := by
  unfold V3
  simp only [ev_gr, Bool.false_eq_true, ite_false, wr_append, wr_cons, wr_nil]
  exact ev_agree (readUntil_atMost (fun y => decide (y = q)) _ _ _ fun j _ _ => by
    simp only [decide_eq_false_iff_not]; intro e; exact hq (e ▸ rfl))
    (fun y hy => upd_ne _ _ (by simpa using hy)) _

theorem V2_upd (x a) (H : Fn C.P.M) (ψ : QState d) :
    V2 k pk msg s K false false x a [] (upd H (C.pt1 k pk x) a) ψ =
      V2 k pk msg s K false false x a [(C.pt1 k pk x, a)] H ψ := by
  unfold V2
  simp only [ev_rd, Bool.false_eq_true, ite_false, List.append_nil]
  rw [upd_ne _ _ (by intro e; cases congrArg Query.tag e), V3_upd _ _ _ _ _ (by intro e; cases e)]
  rfl
end

theorem free_one {m} {φ : PState m d} {X : List Query} (h : Free (· ∈ X) φ) {x} (hx : x ∈ X) (H a) :
    φ (upd H x a) = φ H := h.upd hx H a

theorem c_first (r iv uh) : (C.g1PreOf r iv uh).c.getD 0 0 = C.firstCorr r iv := by
  have : C.streams iv (C.leaves uh iv (C.fullKeys iv r)) = C.streams iv (C.leaves 0 iv (C.fullKeys iv r)) := by
    simp only [Ctx.streams_leaves, Ctx.leafAt, Ctx.leafCommit]
    split <;> rfl
  unfold Ctx.g1PreOf Ctx.firstCorr
  rw [this]; rfl

theorem p1 {g} (hg : C.Unguessable g) (k pk msg) (B : Fn C.P.M) (y : Query) :
    avg (fun ω => ind (y ∈ [C.pt1 k pk (xOf B pk msg ω)])) ≤ g / 2 ^ 128 := by
  have hg' : ∀ iv c, avg (fun r => ind (C.firstCorr r iv = c)) ≤ g := fun iv c => by
    have := hg iv c
    rw [prob_eq, expect_bind, expect_bits] at this
    simpa [Prog.expect] using this
  have g0 : 0 ≤ g := Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (hg' 0 0)
  have form : ∀ ω : BitVec 128 × C.Key, ∃ com c cm, c.getD 0 0 =
      C.firstCorr ω.2 ((B ⟨.H4, C.zH4 ω.1 (muOf B pk msg)⟩).setWidth 128) ∧
      C.pt1 k pk (xOf B pk msg ω) = ⟨.H21, C.z1 (muOf B pk msg) com c cm ω.1⟩ := fun ω => by
    obtain ⟨iv, uh, com, hs, h1, _, _, _, e⟩ := val_phD B (muOf B pk msg) ω.1 ω.2
    refine ⟨com, (C.g1PreOf ω.2 iv uh).c, C.cmultOf (C.g1PreOf ω.2 iv uh).ubar (hs.map (·.1)) (hs.map (·.2)),
      h1 ▸ c_first ω.2 iv uh, ?_⟩
    unfold xOf; rw [e]; rfl
  by_cases h : ∃ ω, y = C.pt1 k pk (xOf B pk msg ω)
  · obtain ⟨ω0, h0⟩ := h
    obtain ⟨com0, c0, cm0, _, e0⟩ := form ω0
    rw [avg_prod]
    refine Rat.le_trans (avg_mono (g := fun p => ind (p = ω0.1) * g) fun p => ?_) ?_
    · refine Rat.le_trans (avg_mono (g := fun r => ind (p = ω0.1) * ind (C.firstCorr r
        ((B ⟨.H4, C.zH4 p (muOf B pk msg)⟩).setWidth 128) = c0.getD 0 0)) fun r => ?_) ?_
      · rw [← ind_and]; refine ind_mono fun hy => ?_
        obtain ⟨com, c, cm, hc, e⟩ := form (p, r)
        rw [List.mem_singleton, h0, e0, e] at hy
        have := Ctx.z1_inj (congrArg Query.inp hy)
        exact ⟨this.2.2.2.2.symm, by rw [this.2.2.1, hc]⟩
      · rw [avg_mul_left]; exact Rat.mul_le_mul_of_nonneg_left (hg' _ _) (ind_nonneg _)
    · rw [avg_mul_right, avg_ind_eq, card_bitVec]; push_cast
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]; exact Rat.le_refl
  · rw [avg_congr (g := fun _ => 0) fun ω => ind_false fun hy => h ⟨ω, List.mem_singleton.1 hy⟩, avg_zero]
    rw [Rat.div_def]; exact Rat.mul_nonneg g0 (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))

theorem step1 {LT} (hn : LT.Nodup) (hT : ∀ x ∈ LT, isT .H21 x = true) (hc : Cov LT .H21 C.z1Len)
    {g r : Rat} {t : Nat} (hg : C.Unguessable g) (g0 : 0 ≤ g) (hr : g / 2 ^ 128 * t ≤ r * r) (k pk msg) :
    StepOK LT t (2 * r) d (C.hW false false false k pk) (C.hW true false false k pk) (.sign msg) := by
  intro s B φ K hφ hK
  simp only [Ctx.hW, ev_sgn, xOf_mix (Or.inl rfl) hT]
  unfold E0; rw [Es_avg, Es_avg]
  have mem : ∀ ω, C.pt1 k pk (xOf B pk msg ω) ∈ LT := fun ω => hc _ (Nat.le_of_eq (Ctx.z1_length ..))
  refine stepGen hn hφ (fun ω => [C.pt1 k pk (xOf B pk msg ω)]) (fun ω x hx => List.mem_singleton.1 hx ▸ mem ω)
    (by rw [Rat.div_def]; exact Rat.mul_nonneg g0 (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))))
    (fun y _ => p1 hg k pk msg B y) hr (fun ω H => V1 k pk msg s K false false false _ (mix LT B H))
    (fun ω H => V1 k pk msg s K true false false _ (mix LT B H)) (fun _ _ => qf1 _ _ _ _ hK ..)
    (fun _ _ => qf1 _ _ _ _ hK ..) fun ω φ' hf => ?_
  unfold V1
  simp only [ev_rd, Bool.false_eq_true, ite_false, ite_true, ← V2_upd]
  exact read_fresh (mem ω) B (free_one hf (List.mem_singleton.2 rfl)) fun a => V2 k pk msg s K false false _ a []

theorem step2 {LT} (hn : LT.Nodup) (hT : ∀ x ∈ LT, isT .H22 x = true)
    (hc : Cov LT .H22 C.z2Len) {r : Rat} {t : Nat} (hr : 1 / 2 ^ (8 * C.P.lam + 64) * t ≤ r * r) (k pk msg) :
    StepOK LT t (2 * r) d (C.hW true false false k pk) (C.hW true true false k pk) (.sign msg) := by
  intro s B φ K hφ hK
  simp only [Ctx.hW, ev_sgn, xOf_mix (Or.inr (Or.inl rfl)) hT, V1, ev_rd, ite_true]
  have pr : ∀ f : BitVec 128 × C.Key → C.Ans → Rat, (avg fun ω => avg fun a => f ω a) =
      avg fun p : (BitVec 128 × C.Key) × C.Ans => f p.1 p.2 := fun f => (avg_prod (fun p => f p.1 p.2)).symm
  simp only [pr]
  unfold E0; rw [Es_avg, Es_avg]
  have mem : ∀ x a, C.pt2 k pk x a ∈ LT := fun _ _ => hc _ (Nat.le_of_eq (Ctx.z2_length ..))
  refine stepGen hn hφ (fun p => [C.pt2 k pk (xOf B pk msg p.1) p.2])
    (fun ω x hx => List.mem_singleton.1 hx ▸ mem _ _) (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide))))
    (fun y _ => ?_) hr (fun p H => V2 k pk msg s K false false _ _ _ (mix LT B H))
    (fun p H => V2 k pk msg s K true false _ _ _ (mix LT B H)) (fun _ _ => qf2 _ _ _ _ hK ..)
    (fun _ _ => qf2 _ _ _ _ hK ..) fun p φ' hf => ?_
  · rw [avg_prod]
    refine avg_le fun ω => Rat.le_trans (avg_mono fun a => ind_mono fun hy => ?_)
      (le_eq' (avg_ind_setWidth_eq (Nat.le_refl C.P.M) (ofBits _ y.inp)))
    rw [List.mem_singleton.1 hy]; exact (Ctx.ofBits_z2 ..).symm
  · unfold V2
    simp only [ev_rd, Bool.false_eq_true, ite_false, ite_true, List.append_nil]
    refine (read_fresh (mem _ p.2) B (free_one hf (List.mem_singleton.2 rfl))
      fun a => V3 k pk msg s K false _ _ a _).trans (Es_congr fun H => avg_congr fun a => ?_)
    exact V3_upd k pk msg s K (by intro e; cases e) ..

theorem step3 {LT} (hn : LT.Nodup) (hT : ∀ x ∈ LT, isT .H23 x = true)
    (hc : Cov LT .H23 C.z3Len) {r : Rat} {t : Nat} (hr : 1 / 2 ^ (3 * C.P.lam + 64) * t ≤ r * r) (k pk msg) :
    StepOK LT t (2 * r) d (C.hW true true false k pk) (C.hW true true true k pk) (.sign msg) := by
  intro s B φ K hφ hK
  simp only [Ctx.hW, ev_sgn, xOf_mix (Or.inr (Or.inr rfl)) hT, V1, V2, ev_rd, ite_true]
  have pr : ∀ f : BitVec 128 × C.Key → C.Ans → C.Ans → Rat, (avg fun ω => avg fun a => avg fun b => f ω a b) =
      avg fun p : (BitVec 128 × C.Key) × C.Ans × C.Ans => f p.1 p.2.1 p.2.2 := fun f => by
    rw [avg_prod (α := BitVec 128 × C.Key)]; exact avg_congr fun ω => (avg_prod (fun p => f ω p.1 p.2)).symm
  simp only [pr]
  unfold E0; rw [Es_avg, Es_avg]
  have mem : ∀ x a j, C.pt3 k pk x a j ∈ LT := fun _ _ _ =>
    hc _ (Nat.le_of_eq (Ctx.z3_length7 _ _ _ (by simp [Ctx.aOf])))
  generalize hN : 2 ^ 32 = N
  refine stepGen hn hφ (fun p => (List.range N).map (C.pt3 k pk (xOf B pk msg p.1) p.2.2))
    (fun ω x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; exact mem ..)
    (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide))))
    (fun y _ => ?_) hr (fun p H => V3 k pk msg s K false _ _ _ _ (mix LT B H))
    (fun p H => V3 k pk msg s K true _ _ _ _ (mix LT B H)) (fun _ _ => qf3 _ _ _ _ hK ..)
    (fun _ _ => qf3 _ _ _ _ hK ..) fun p φ' hf => ?_
  · rw [avg_prod]
    refine avg_le fun ω => ?_
    rw [avg_prod]
    refine avg_le fun a1 => Rat.le_trans (avg_mono fun a => ind_mono fun hy => ?_)
      (le_eq' (avg_ind_setWidth_eq (m := C.P.M) (n := 3 * C.P.lam + 64) (by unfold Params.M; omega)
        (ofBits _ y.inp)))
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy; exact (Ctx.ofBits_z3 ..).symm
  · unfold V3
    simp only [ev_gr, Bool.false_eq_true, ite_false, ite_true, wr_nil, hN]
    refine (grind_fresh B _ N 0 (fun l H ψ => Z k pk msg s K _ _ _ l (wr _ H) ψ) fun j _ hj =>
      ⟨mem .., free_one hf (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩), fun i a b e => ?_⟩).trans
      (Es_congr fun H => ev_coins (sampleUntil_atMost _ _) _ _ _)
    have := ofNat32_inj (by omega) (by omega) (Ctx.z3_inj rfl (congrArg Query.inp e)).2.2
    omega

end HC
end Faest
