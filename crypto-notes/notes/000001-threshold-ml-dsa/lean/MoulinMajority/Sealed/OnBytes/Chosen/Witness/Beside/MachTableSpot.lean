import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.RunWalkAll
/-! # The run beside a corrupt member: MachTableSpot -/
noncomputable section
namespace MoulinMajority.Beside.ByteMove.Run
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Byte
def padEnd (x : Sit × Sit × Bool) : Bytes := encode [le 1 (Tri.point x.1), le 1 (Tri.point x.2.1), le 8 (modulus x.2.2)]
theorem padEnd_length : ∀ x, (padEnd x).length = 16 := by decide +kernel
theorem padEnd_inj : ∀ x x', padEnd x = padEnd x' → x = x' := by decide +kernel
theorem padEnd_one (y : Bytes) (x x' : Sit × Sit × Bool) (h : padEnd x <:+ y) (h' : padEnd x' <:+ y) : x = x' :=
  padEnd_inj _ _ (ends_eq h h' ((padEnd_length x).trans (padEnd_length x').symm))
def spotAt (x : Sit × Sit × Use × Bool) : StreamId := (x.2.2.1, x.2.2.2, .ofNat _ (Tri.point x.1), .ofNat _ (Tri.point x.2.1))
def Hit (w y : Bytes) (x : Sit × Sit × Use × Bool) : Prop := ∃ p, (spotAt x).input = some p ∧ label p.1 = w ∧ encode p.2 <:+ y
theorem number_inj : ∀ i j : Sit, Fin.ofNat (2 ^ 16) (Tri.point i) = Fin.ofNat (2 ^ 16) (Tri.point j) → i = j := by decide +kernel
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
end MoulinMajority.Beside.ByteMove.Run
