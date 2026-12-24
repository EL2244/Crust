import Refine.SeedEngineFirm.Proof.Honest.Blame.Base
import Refine.SeedEngine.Proof.Terms.Pieces
import Fips204.Proof.Claims
/-! # Disputes on keys and sketches, and signatures of holders -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Blame
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngineFirm.Honest.Fit
open Common (Bytes)
variable {t : keys.Terms} {setup kid : Bytes} {seed : ℕ → Bytes} {A B H : ℕ} {k : ℕ → keys.Keys} {points : List Bytes}

theorem viewed_K : Viewed .K := ⟨⟨nofun, nofun⟩, nofun⟩
theorem key_lies (O : OneSetup t setup seed A k) (hB : B < 2 ^ t.n.val) : Lie t .K 1 A fun l => .k [keyPoint (k l) kid B] := fun i hi => by
  obtain ⟨g, a, -, b⟩ := (keysShared t setup seed A k kid O B hB).1
  obtain rfl : i = 0 := by omega
  exact ⟨g, a, b⟩
section
variable (h : Among t A) (O : OneSetup t setup seed A k) (hB : B < 2 ^ t.n.val) (hH : H < 2 ^ t.n.val)
  (hp : ∀ l ∈ members H ∩ members A, points[(listed H).idxOf l]! = kBytes (keyPoint (k l) kid B))
include hp in
theorem points_eq : ∀ l ∈ members H ∩ members A, keyPoints H points l = .k [keyPoint (k l) kid B] := fun l hl => by
  rw [keyPoints, hp l hl, Terms.kOf_kBytes]
include h O hB hH hp
/-- Points that fit hold those of A and give the key. -/
theorem opened_true {o} (ho : o ∈ openedKey t H points) :
    o.1 ∈ agreed t .K 1 H (keyPoints H points) ∧ Holds o.1 H A ∧ o.2 = kBytes (wholeKey t setup kid seed B) := by
  simp only [openedKey, Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at ho
  obtain ⟨-, S, hS, rfl⟩ := ho
  obtain ⟨a, b⟩ := keeps h.1 viewed_K hH h.2.2.1 (most_of h hH) (key_lies O hB) (points_eq hp) hS
  refine ⟨hS, a, congrArg kBytes ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := (keysShared t setup seed A k kid O B hB).1
  have c := (quorum_meets h.1 hH (most_of h hH) (agreed_spec hS).1).2.trans_le (card_le_card inter_subset_right)
  rw [b, (viewK h.1 (.inl rfl)).through_eq, ← g2]
  exact ((viewK h.1 (.inl rfl)).read h.2.2.1 c g1 g3 _).trans (congrArg g.eval (if_pos rfl : slotE t 0 = 0))
theorem opened_some (len : ∀ p ∈ points, p.length = 32) (many : 2 * t.f.val < #(members H ∩ members A)) : (openedKey t H points).isSome := by
  rw [openedKey, if_pos len, Option.isSome_map]
  exact exists_agreed ⟨h.1, hH, ⟨.inl (by simp [PlainRing]), viewed_K.1⟩, one_lt_cap⟩ (key_lies O hB) (points_eq hp) (few_of h hH) many
end

theorem keySpares : KeySpares := fun t setup seed A k kid s claims H points h O hB hH _ hp => by
  refine ⟨fun o ho => (opened_true h O hB hH hp ho).2, fun U hU l hl => ?_, opened_some h O hB hH hp⟩
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hU
  obtain ⟨a, b, c⟩ := opened_true h O hB hH hp ho
  have e : (signerSet (claims.filter (·.values ≠ spotValue setup o.2 s))).testBit l ↔ ∃ e ∈ claims, e.by' = l ∧ e.values ≠ trueValue t setup kid seed s := by
    simp only [testBit_signers, c, List.mem_filter, decide_eq_true_eq, trueValue, and_assoc]
    exact exists_congr fun _ => and_congr_right fun _ => and_comm
  rw [Nat.testBit_or, Bool.or_eq_true, e]
  exact ⟨.inr, fun m o => o.resolve_left fun u => disjoint_left.1 (off_misses a b) ((bit_iff h.1 hl).2 u) m⟩

theorem pointGuarded : PointGuarded := fun setup seed k b request y e h => by
  simp only [pointFor, e] at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  obtain ⟨l, hl, h⟩ := bind_ok h
  have c := (test_ok h).1
  obtain ⟨hl, two⟩ := Option.filter_eq_some_iff.1 (orElse_ok hl)
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (of_decide_eq_true two)
  have inf (e) (m : e ∈ [x, y]) : e.bytes <:+: request :=
    (List.infix_of_mem_flatten (List.mem_map_of_mem m)).trans ((entries_bytes hl).symm ▸ List.drop_suffix 147 request :
      [x, y].flatMap Entry.bytes <:+ request).isInfix
  refine ⟨s, orElse_ok hs, ?_⟩
  by_cases o : x.values = trueValue k.terms setup b.kid seed s
  · exact ⟨y, inf y (by simp), c.2.2 y (by simp), fun o' => c.2.1 (o.trans o'.symm)⟩
  · exact ⟨x, inf x (by simp), c.2.2 x (by simp), o⟩

theorem signsHold : SignsHold := fun seed pk p b tag on values n sig g e c ⟨_, _, s, _⟩ => by
  obtain ⟨k1, k2⟩ := Fips204.correct Fips204.ml87 (by simp [Fips204.Stock]) Fips204.real Mldsa.used pk p.key
  obtain ⟨-, l, pair⟩ := k1 seed g
  have v := (k2 l pair _ _ _ [] sig).2.2.1 (Option.join_eq_some_iff.1 s)
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  refine ⟨⟨lt, by rwa [getElem!_pos b.keys _ lt, e, c]⟩, by_contra fun ne => ?_⟩
  have : sig.length ≠ Fips204.ml87.sigLen := by rwa [show Fips204.ml87.sigLen = 4627 by decide]
  simp [Fips204.verify, Fips204.verifyInternal, Fips204.verifyMu, this] at v
  split at v <;> cases v

/-- A rising list is the list of its set. -/
theorem listed_eq {U : ℕ} {l : List ℕ} (s : l.Pairwise (· < ·)) (m : ∀ j, j ∈ l ↔ j ∈ members U) : listed U = l :=
  (listed_sorted U).eq_of_mem_iff s fun j => mem_listed'.trans (m j).symm
/-- The value beside a key, in a list of pairs with no repeated key. -/
theorem value_at {α β : Type} [Inhabited β] {l : List α} (f : α → ℕ) (g : α → β) (nd : (l.map f).Nodup) {a} (m : a ∈ l) :
    (l.map g)[(l.map f).idxOf (f a)]! = g a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  rw [← List.getElem_map (h := by simpa using hi) f, nd.idxOf_getElem]
  simp [hi]

theorem sketchSpares : SketchSpares := fun t setup seed A k kid ring pair H answers y h O ok six hB hH a hp o ho => by
  simp only [openedBy, Option.mem_def, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ho
  obtain ⟨⟨len, ck⟩, u, hu, S, hS, rfl⟩ := ho
  have hr : Viewed ring := viewed_ok ok ⟨by rintro rfl; simp [CheckRing] at ck, six⟩
  set good := ((listed H).zip answers).filter fun a => (maskIn ring a.2).isSome
  have sub : (good.map (·.1)).Sublist (listed H) := by
    conv_rhs => rw [← List.map_fst_zip (l₁ := listed H) (l₂ := answers) (by rw [listed_length, len])]
    exact List.filter_sublist.map _
  have nd := (listed_nodup H).sublist sub
  have bits (j) : (good.map fun a : ℕ × Bytes => 2 ^ a.1).sum.testBit j ↔ j ∈ good.map (·.1) := by
    rw [← List.mem_toFinset, ← testBit_sum, List.sum_toFinset _ nd, List.map_map]; rfl
  set G := (good.map fun a : ℕ × Bytes => 2 ^ a.1).sum
  have hG : G < 2 ^ t.n.val := lt_of_bits fun j c => members_lt hH (mem_listed'.1 (sub.subset ((bits j).1 c)))
  have eG : listed G = good.map (·.1) := listed_eq ((listed_sorted H).sublist sub) fun j => by
    rw [mem_members, bits, iff_and_self]
    exact fun c => (mem_listed.1 (sub.subset c)).1
  have GH : members G ⊆ members H := fun j c => mem_listed'.1 (sub.subset (eG ▸ mem_listed'.2 c))
  have inn (l) (hl : l ∈ members H ∩ members A) : (l, answers[(listed H).idxOf l]!) ∈ good := by
    have lt := List.idxOf_lt_length_of_mem (mem_listed'.2 (mem_inter.1 hl).1)
    refine List.mem_filter.2 ⟨List.mem_iff_getElem.2 ⟨(listed H).idxOf l, by simp [len, ← listed_length, lt], ?_⟩, by rw [(hp l hl).2]; rfl⟩
    rw [List.getElem_zip, List.getElem_idxOf, getElem!_pos answers _ (by rwa [len, ← listed_length])]
  have HG : members H ∩ members A ⊆ members G ∩ members A := fun l hl =>
    mem_inter.2 ⟨mem_listed'.1 (eG ▸ List.mem_map_of_mem (f := (·.1)) (inn l hl)), (mem_inter.1 hl).2⟩
  obtain ⟨a1, a2, a3⟩ := opened_true h O hB hG (fun l hl => by
    have hl := inter_subset_inter_right GH hl
    rw [eG, ← (hp l hl).1]
    exact value_at (·.1) (·.2.take 32) nd (inn l hl)) hu
  obtain ⟨b1, b2⟩ := keeps h.1 hr hG h.2.2.1 (most_of h hG) a (fun l hl => by rw [(hp l (inter_subset_inter_right GH hl)).2]; rfl) hS
  refine ⟨?_, a3, b2 _⟩
  have w := small_set h.1 hG (agreed_spec a1).1.1
  rw [members_less' ((inside_iff (Nat.and_le_left.trans_lt w.2)).2 ?_), members_and, disjoint_left]
  · exact fun l c m => (mem_sdiff.1 c).2 (have := HG (mem_inter.2 ⟨(mem_sdiff.1 c).1, m⟩); mem_inter.2 ⟨a2 this, b1 this⟩)
  · rw [members_and]
    exact inter_subset_left.trans (((inside_iff w.2).1 (agreed_spec a1).1.1).trans GH)

end Refine.SeedEngineFirm.Honest.Blame
