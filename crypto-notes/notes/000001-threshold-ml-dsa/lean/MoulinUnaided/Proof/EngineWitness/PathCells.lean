import MoulinUnaided.Proof.EngineWitness.PathForm
open Common MoulinUnaided.Engine.Witness MoulinUnaided.Proof.Placing
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (duet duet_ok table key1 ones unit1 on_zero on_one zero_on card_one)
open Shared.Games
open Moulin.Engine (Task)

def cells (x : Engine.Spot) : Fp :=
  if ∃ k ∈ [Kind.keygen, .batch 1], ∃ s : Sign, s.Uses k ∧ (placing k).spot (.sign s) = x ∧ pattern s = false then -1
  else if x = (placing .keygen).spot (.source (.inl 0, 0)) then unity else 1
theorem spot_val {k : Kind} (hk : k.Valid) {x : Name} (hx : x.Uses k) : ((placing k).spot x).1.val = k.address x / 16384 :=
  Nat.mod_eq_of_lt ((address_lt hk hx).trans_le (counts hk).2.2)
attribute [local irreducible] placing Kind.address
theorem high_signs {s : Sign} (h : s.Uses (.batch 1)) : 6 ≤ ((placing (.batch 1)).spot (.sign s)).1.val := by
  have hk : (Kind.batch 1).Valid := ⟨le_rfl, by omega⟩
  have := (MoulinUnaided.Proof.Placing.sides hk (p := .sign s) ⟨h, h⟩).2
  rw [spot_val hk (x := .sign s) h]
  simp only [Pr.sides] at this
  generalize (Kind.batch 1).address (.sign s) / 16384 = a at this
  exact (by decide +kernel : ∀ p ∈ (Kind.batch 1).pairs, p.1 = p.2 → 6 ≤ p.1) _ this rfl
theorem low_signs {s : Sign} (h : s.Uses .keygen) : ((placing .keygen).spot (.sign s)).1.val < 6 := by
  rw [spot_val (k := .keygen) trivial (x := .sign s) h]
  exact (address_lt (k := .keygen) trivial (x := .sign s) h).trans_eq (by decide +kernel)
theorem low_source (i : Trit) : ((placing .keygen).spot (.source i)).1.val < 6 := by
  rw [spot_val (k := .keygen) trivial (x := .source i) rfl]
  exact (address_lt (k := .keygen) trivial (x := .source i) rfl).trans_eq (by decide +kernel)
theorem cells_source : Sources cells := fun i => by
  have ok := placingOk .keygen trivial
  refine (if_neg fun ⟨k', hk', s', h', e', _⟩ => ?_).trans (if_congr ⟨fun c => ?_, fun c => by rw [c]⟩ rfl rfl)
  · exact Name.source.inj (ok.apart (x₁ := .source i) (x₂ := .source _) rfl rfl c)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · exact nomatch ok.apart (x₁ := .sign s') (x₂ := .source i) h' rfl e'
    · exact (e' ▸ high_signs h').not_gt (low_source i)
theorem cells_sign {k} (hk : k ∈ [Kind.keygen, .batch 1, .reshare]) (s : Sign) (hs : s.Uses k) :
    cells ((placing k).spot (.sign s)) = sign (pattern s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, ← or_assoc] at hk
  obtain hk | rfl := hk
  swap
  · rcases s with _ | ⟨_ | _ | _⟩ | _ | _ | _ | _ <;> first | exact nomatch hs | exact (hs.elim fun _ e => nomatch e.1)
  cases e : pattern s
  · exact (if_pos ⟨k, by simpa using hk, s, hs, rfl, e⟩).trans (by simp [sign])
  refine (if_neg fun ⟨k', hk', s', h', e', p⟩ => ?_).trans ((if_neg fun c => ?_).trans (by simp [sign]))
  · rcases hk with rfl | rfl
    · exact nomatch (placingOk .keygen trivial).apart (x₁ := .sign s) (x₂ := .source _) hs rfl c
    · exact (high_signs hs).not_gt (c ▸ low_source _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  have same (ok : (placing k).Ok k) (c : k' = k) : False := by
    subst c
    cases ok.apart (x₁ := .sign s') (x₂ := .sign s) h' hs e'
    exact nomatch e.symm.trans p
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · exact same (placingOk _ trivial) rfl
  · exact (e' ▸ high_signs h').not_gt (low_signs hs)
  · exact (high_signs hs).not_gt (e' ▸ low_signs h')
  · exact same (placingOk _ ⟨le_rfl, by omega⟩) rfl
theorem no_wrap (g) : NoWrap key1.1 g 0 := by
  refine ⟨fun i => by simp only [key1]; split_ifs <;> norm_num, fun l => ?_⟩
  have := (g l 0).2
  simp only [weigh, key1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, Prod.snd_zero, Pi.zero_apply, add_zero]
  rw [Int.abs_eq_natAbs]
  show _ < 16476570255361
  omega
theorem lives_one (c : Class) (qm) : Lives (bits c.row key1) (opened ones key1 qm) := ⟨(Wit.passes_one c).2, fun i => by
  have := Wit.ring_one (F := ℤ) fun _ => (1 : Fq).valMinAbs
  simp only [Int.cast_id] at this
  simp only [opened, ones, this, sum_ite_eq', mem_univ, if_true]
  have h := (qm i).2
  rw [show (1 : Fq).valMinAbs = 1 by decide +kernel, show key1.2 i = 0 from rfl, add_zero,
    show (1 + q * (qm i).val : ℤ) = (1 + q * (qm i).val : ℕ) by push_cast; rfl, Int.cast_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by show _ < 16476570255361; simp only [q] at *; omega)]
  simp only [q] at *; omega⟩
theorem zero_dithers (G : Setup) (r : Row) : (0 : Party G → Tn → Pair) ∈ (dithers G r).support := by
  have ga (d) : (0 : ℤ) ∈ (Sampler.wide d).support := Small.Table.zero_mem_value
    Small.Table.zero_mem_draw _
  refine Wit.mem_each fun _ => (PMF.mem_support_map_iff ..).2 ⟨0, Wit.mem_each fun _ => Wit.mem_each fun _ => ?_, rfl⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, Wit.mem_each fun _ => ga _, (PMF.mem_support_bind_iff ..).2
    ⟨0, Wit.mem_each fun _ => ga _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
end Moulin.Proof.Wit
