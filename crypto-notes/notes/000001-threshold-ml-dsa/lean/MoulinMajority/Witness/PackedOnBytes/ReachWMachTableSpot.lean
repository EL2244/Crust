import MoulinMajority.Proof.ByteApart
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Byte

def pick {X : Type} (P : X → Prop) (f : X → Stream) : Stream := if h : ∃ x, P x then f h.choose else 0
theorem pick_eq {X : Type} {P : X → Prop} (f : X → Stream) (one : ∀ x x', P x → P x' → x = x') {x : X} (hx : P x) : pick P f = f x := by
  have h : ∃ x, P x := ⟨x, hx⟩
  rw [pick, dif_pos h, one _ _ h.choose_spec hx]
theorem pick_none {X : Type} {P : X → Prop} (f : X → Stream) (no : ∀ x, ¬ P x) : pick P f = 0 := dif_neg fun h => no _ h.choose_spec

theorem ends_eq {a b y : Bytes} (ha : a <:+ y) (hb : b <:+ y) (e : a.length = b.length) : a = b :=
  (List.suffix_of_suffix_length_le ha hb e.le).eq_of_length e

def padEnd (x : Sit × Sit × Bool) : Bytes := encode [le 1 (Tri.point x.1), le 1 (Tri.point x.2.1), le 8 (modulus x.2.2)]
theorem padEnd_length : ∀ x, (padEnd x).length = 16 := by decide +kernel
theorem padEnd_inj : ∀ x x', padEnd x = padEnd x' → x = x' := by decide +kernel
theorem padEnd_one (y : Bytes) (x x' : Sit × Sit × Bool) (h : padEnd x <:+ y) (h' : padEnd x' <:+ y) : x = x' :=
  padEnd_inj _ _ (ends_eq h h' ((padEnd_length x).trans (padEnd_length x').symm))

def spotAt (x : Sit × Sit × Use × Bool) : StreamId := (x.2.2.1, x.2.2.2, .ofNat _ (Tri.point x.1), .ofNat _ (Tri.point x.2.1))
def Hit (w y : Bytes) (x : Sit × Sit × Use × Bool) : Prop := ∃ p, (spotAt x).input = some p ∧ label p.1 = w ∧ encode p.2 <:+ y

theorem number_inj : ∀ i j : Sit, Fin.ofNat (2 ^ 16) (Tri.point i) = Fin.ofNat (2 ^ 16) (Tri.point j) → i = j := by decide +kernel
theorem tag_ends : ∀ a a' : Use × Bool, (Spot.tag a).all (fun p => (Spot.tag a').all fun p' => decide (p.1 ≠ p'.1) ||
    decide ((encode p.2).length = (encode p'.2).length) || !(encode p.2).isSuffixOf (encode p'.2)) = true := by decide +kernel
theorem tag_labels : ∀ a : Use × Bool, (Spot.tag a).all (fun p =>
    decide (label p.1 ≠ label "audit" ∧ label p.1 ≠ label "source" ∧ label p.1 ≠ label "draw")) = true := by decide +kernel

theorem input_labels {x : StreamId} {p : String × List Bytes} (h : x.input = some p) :
    label p.1 ≠ label "audit" ∧ label p.1 ≠ label "source" ∧ label p.1 ≠ label "draw" := by
  rw [input_eq] at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  have := tag_labels (x.1, x.2.1)
  rw [ht] at this
  simpa using this

theorem encode_two (a b : ℕ) (l : List Bytes) : ∃ s : Bytes, s.length = 8 ∧ encode ([le 2 a, le 2 b] ++ l) = s ++ encode l :=
  ⟨encode [le 2 a, le 2 b], by simp [encode_cons, encode_nil, le_length, show lenBytes 2 = 1 by decide], List.flatMap_append⟩

theorem hit_one (w y : Bytes) (x x' : Sit × Sit × Use × Bool) (h : Hit w y x) (h' : Hit w y x') : x = x' := by
  obtain ⟨p, hp, hw, hy⟩ := h
  obtain ⟨p', hp', hw', hy'⟩ := h'
  have hl : label p.1 = label p'.1 := hw.trans hw'.symm
  have e1 : p.1 = p'.1 := List.inj_on_of_nodup_map labels_apart (input_ok hp).1 (input_ok hp').1 hl
  have e2 : encode p.2 = encode p'.2 := by
    refine ends_eq hy hy' ?_
    rw [input_eq] at hp hp'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 hp'
    obtain ⟨s, hs, es⟩ := encode_two (spotAt x).2.2.1 (spotAt x).2.2.2 t.2
    obtain ⟨s', hs', es'⟩ := encode_two (spotAt x').2.2.1 (spotAt x').2.2.2 t'.2
    dsimp only at hy hy' e1 ⊢
    rw [es] at hy ⊢
    rw [es'] at hy' ⊢
    have a := tag_ends ((spotAt x).1, (spotAt x).2.1) ((spotAt x').1, (spotAt x').2.1)
    have b := tag_ends ((spotAt x').1, (spotAt x').2.1) ((spotAt x).1, (spotAt x).2.1)
    rw [ht, ht'] at a b
    simp only [Option.all_some, e1, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, List.isSuffixOf_iff_suffix] at a b
    rw [List.length_append, List.length_append, hs, hs']
    rcases List.suffix_or_suffix_of_suffix ((List.suffix_append _ _).trans hy) ((List.suffix_append _ _).trans hy') with c | c
    · rw [a.resolve_right fun n => n c]
    · rw [b.resolve_right fun n => n c]
  have e := inputs_apart _ _ _ _ hp hp' hl e2
  obtain ⟨i, j, u, b⟩ := x
  obtain ⟨i', j', u', b'⟩ := x'
  simp only [spotAt, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, ei, ej⟩ := e
  rw [number_inj _ _ ei, number_inj _ _ ej]
end MoulinMajority.ByteMove.PkWit.R5
