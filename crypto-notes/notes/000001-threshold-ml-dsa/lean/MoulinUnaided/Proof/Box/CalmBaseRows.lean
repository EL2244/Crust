import MoulinUnaided.Proof.Box.AlgField
import MoulinUnaided.Proof.Box.CalmBase
import MoulinUnaided.Proof.Box.WitBatch
import MoulinUnaided.Whole.KeyWhole
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games MoulinUnaided.Box.Wit
variable {G : Setup} {ι α M : Type} {P : Finset (Party G)} {h j : Party G}

theorem sum_least [AddCommMonoid M] (ne : P.Nonempty) (a : M) : ∑ j ∈ P, (if Least P j then a else 0) = a := by
  rw [sum_eq_single_of_mem (P.min' ne) (P.min'_mem ne) fun j hj e =>
    if_neg fun l => e (le_antisymm (l _ (P.min'_mem ne)) (P.min'_le j hj)),
    if_pos (show Least P (P.min' ne) from P.min'_le)]

structure Shared (P : Finset (Party G)) (x : Party G → Row ι Fp) (t v : ι → Fp) (α : Moulin.F) : Prop where
  tie : ∀ j ∈ P, (x j).tie = t
  mask : ∑ j ∈ P, (x j).mask = v - t
  key : ∑ j ∈ P, (x j).key = coords α
  prod : ∀ l k, ∑ j ∈ P, (x j).prod l k = coords α l * (v - t) k
variable [Fintype ι] {x : Party G → Row ι Fp} {t v : ι → Fp} {a : Moulin.F}
theorem Shared.base (S : Shared P x t v a) (hj : j ∈ P) (co : ι → Moulin.F) (c0 : Moulin.F) :
    ((x j).line co c0).base = c0 + ∑ k, t k • co k := by rw [Row.line_base, S.tie j hj]
theorem Shared.comb (S : Shared P x t v a) (co : ι → Moulin.F) (c0 : Moulin.F) :
    ∑ j ∈ P, ((x j).line co c0).comb = ∑ k, v k • co k - ∑ k, t k • co k := by
  show ∑ j ∈ P, ∑ k, (x j).mask k • co k = _
  rw [sum_comm, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [← sum_smul, ← Finset.sum_apply, S.mask, Pi.sub_apply, sub_smul]
omit [Fintype ι] in
theorem Shared.keys (S : Shared P x t v a) : ∑ j ∈ P, elem (x j).key = a := by rw [← map_sum, S.key, elem_vals]
theorem Shared.prods (S : Shared P x t v a) (co : ι → Moulin.F) (c0 : Moulin.F) :
    ∑ j ∈ P, ((x j).line co c0).prod = a * (∑ k, v k • co k - ∑ k, t k • co k) := by
  show ∑ j ∈ P, ∑ k, co k * elem ((x j).prod · k) = _
  rw [sum_comm, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, ← map_sum, show ∑ j ∈ P, ((x j).prod · k) = fun l => coords a l * (v - t) k from
    funext fun l => (Finset.sum_apply ..).trans (S.prod l k), elem_scaled, ← sub_smul, Pi.sub_apply, mul_smul_comm,
    mul_smul_comm, mul_comm]
theorem Shared.sent (S : Shared P x t v a) (ne : P.Nonempty) (co : ι → Moulin.F) (c0 : Moulin.F) :
    ∑ j ∈ P, ((x j).line co c0).sent (Least P j) = c0 + ∑ k, v k • co k := by
  rw [sum_congr rfl fun j hj => by rw [Line.sent, S.base hj], sum_add_distrib, sum_least ne, S.comb]
  ring
theorem Shared.sigma (S : Shared P x t v a) (co : ι → Moulin.F) (c0 z : Moulin.F) :
    ∑ j ∈ P, ((x j).line co c0).sigma z = a * (c0 + ∑ k, v k • co k - z) := by
  rw [sum_congr rfl fun j hj => by rw [Line.sigma, S.base hj], sum_sub_distrib, ← mul_sum, S.prods]
  show _ - _ * ∑ j ∈ P, elem (x j).key = _
  rw [S.keys]
  ring

def EntryShared (P : Finset (Party G)) (e : Party G → Loading Fp) (m : Auth Fp) : Prop :=
  ∑ j ∈ P, (e j).k = m ∧ ∀ b, ∃ t α, Shared P (fun j => (e j).key b) t (m.rowed b) α
theorem entry_sigma {y : Party G → Loading Fp} {m d : Auth Fp} (E : EntryShared P y m) {w tk}
    (hd : m + d = .of w tk (tagged tk w)) : ∑ j ∈ P, KeyRows.sigma (y j).key d = 0 := by
  unfold KeyRows.sigma
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  obtain ⟨t, α, S⟩ := E.2 b
  rw [S.sigma, sub_zero, show d.miss b + _ = (m + d).miss b from ?_, hd, (shifts w 0).1 tk b, mul_zero]
  simp only [Auth.miss, Auth.rowed, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← smul_mul_assoc, ← sum_mul,
    sum_thirds, Auth.add_v, Auth.add_tk, Auth.add_tg, Pi.add_apply, map_add, map_sub, tagged, elem_vals]
  ring
variable {O : Table} {s : State G} {key : StoredShare} {k : Pair}

theorem sum_on_apart {F ι : Type} [Field F] (hF : Wide F) (hG : G.Ok) (hC : Disjoint P G.C) {ρ : ℕ} {v : ι → F}
    {x : Party G → ι → F} (c : OnCurve ρ v x) (hP : P ⊆ G.on ρ) (ht : G.t ρ ≤ #P) : ∑ j ∈ P, weight F P j • x j = v :=
  funext fun p => by
    obtain ⟨f, a, b, e⟩ := c p
    rw [Finset.sum_apply, ← b, ← sum_weight ((node_injOn hF hG ρ).mono (coe_subset.2 hP)) f ?_]
    · exact sum_congr rfl fun j hj => by rw [e j (mem_sdiff.2 ⟨hP hj, disjoint_left.1 hC hj⟩)]; rfl
    · by_cases h0 : f = 0
      · have := (hG.2 ρ).2.1
        rw [h0, Polynomial.natDegree_zero]; omega
      · exact ((Polynomial.natDegree_lt_iff_degree_lt h0).2 a).trans_le ht
structure Leads (O : Table) (s : State G) (P : Finset (Party G)) (h : Party G) (key : StoredShare) (k : Pair) : Prop where
  ok : G.Ok
  apart : Disjoint P G.C
  lead : lead P = some h
  least : Least P h
  sub : P ⊆ G.on key.home
  card : G.t key.home ≤ #P
  whole : s.Whole (O (.a key.rho)) key k
theorem Leads.takes (T : Leads O s P h key k) : s.Takes P key :=
  ⟨T.sub, T.card, fun j hj => T.whole.1 j (sdiff_subset_sdiff T.sub subset_rfl hj)⟩
theorem Leads.all (T : Leads O s P h key k) : P \ G.C = P := honest_of T.apart
theorem Leads.ks (T : Leads O s P h key k) (π : Streams G (Vec 5 Fq)) :
    ∑ j ∈ P, (weight Fq P j • s.sq key j + pad π P j) = modq k.1 := by
  have := sum_pad π P
  rw [T.all] at this
  rw [sum_add_distrib, this, add_zero]
  exact @sum_on_apart G P Fq _ (@ZMod.instField q ⟨prime_q⟩) wideQ T.ok T.apart _ _ _ T.whole.2.2.2.2.2 T.sub T.card
theorem entry_sum_leads (T : Leads O s P h key k) : ∃ tk, ∀ π (y : Party G → Auth Fp),
    ∑ j ∈ P, y j + ∑ j ∈ P \ G.C, s.entry P key π j (y j) = whole (G.cls key.home).row k tk := by
  obtain ⟨tk, c⟩ := T.whole.2.2.2.2.1
  refine ⟨tk, fun π y => ?_⟩
  simp only [State.entry, sum_sub_distrib, sum_add_distrib, sum_pad, add_zero]
  rw [T.all, sum_on_apart wideP T.ok T.apart c T.sub T.card, add_sub_cancel]
end MoulinUnaided.Box.Calm
