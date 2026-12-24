import MoulinUnaided.Whole.Committee
open Common Moulin.Proof MoulinUnaided.Whole.Parts.Shapes
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Function

theorem readable_length {w : ℕ} {b : Bytes} (h : (readCommittee w b).isSome) : b.length ≤ 3 + w * 128 + 96 := by
  match b, h with
  | t :: n :: mark :: rest, h =>
    simp only [readCommittee] at h
    rcases hm : (if mark = 32 then some Class.c32 else if mark = 128 then some Class.c128 else none) with _ | c
    · simp [hm] at h
    · rw [hm] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hc
      · obtain ⟨-, -, h3, -, h5, -⟩ := hc
        simp only [List.length_cons]
        have : w * (n : ℕ) ≤ w * 128 := Nat.mul_le_mul_left _ h3
        omega
      · simp at h
theorem readable_finite (w : ℕ) : {b : Bytes | (readCommittee w b).isSome}.Finite :=
  (List.finite_length_le (Fin 256) (3 + w * 128 + 96)).subset fun _ h => readable_length h
theorem read_zero (w : ℕ) (l : Bytes) : readCommittee w (0 :: l) = none := by
  rcases l with _ | ⟨a, _ | ⟨c, rest⟩⟩
  · rfl
  · rfl
  · simp only [readCommittee]
    split_ifs <;> simp

variable {H : Type} (w : ℕ) (p : H → Bytes) (index : Bytes → ℕ) (number : ℕ → Shape → ℕ)
def fitOf (b : Bytes) : Option Committee := (readCommittee w b).filter fun r => Fit (r.shape p)
def numOf (b : Bytes) : ℕ := Nat.pair ((fitOf w p b).elim 0 fun r => number (index b) (r.shape p)) 0
def rosterOf (n : ℕ) : Bytes :=
  if h : ∃ b, (fitOf w p b).isSome ∧ numOf w p index number b = n then h.choose else 0 :: List.replicate n 0
variable {w p index number}
theorem fitOf_some {b : Bytes} {r : Committee} : fitOf w p b = some r ↔ readCommittee w b = some r ∧ Fit (r.shape p) := by
  simp [fitOf, Option.filter_eq_some_iff]
variable {m : ℕ} (hn : ∀ k < m, ∀ k' < m, ∀ s s' : Shape, Fit s → Fit s' → number k s = number k' s' → k = k' ∧ s = s')
  (hi : ∀ b, (readCommittee w b).isSome → index b < m) (hinj : Set.InjOn index {b | (readCommittee w b).isSome})
include hn hi hinj
theorem numOf_injOn : Set.InjOn (numOf w p index number) {b | (fitOf w p b).isSome} := by
  intro b hb b' hb' e
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (show (fitOf w p b).isSome from hb)
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (show (fitOf w p b').isSome from hb')
  have e' := (Nat.pair_eq_pair.1 (show Nat.pair _ 0 = Nat.pair _ 0 from e)).1
  simp only [hr, hr', Option.elim] at e'
  obtain ⟨h1, h2⟩ := fitOf_some.1 hr
  obtain ⟨h1', h2'⟩ := fitOf_some.1 hr'
  have rb : (readCommittee w b).isSome := by simp [h1]
  have rb' : (readCommittee w b').isSome := by simp [h1']
  exact hinj rb rb' (hn _ (hi _ rb) _ (hi _ rb') _ _ h2 h2' e').1
theorem rosterOf_num {b : Bytes} (h : (fitOf w p b).isSome) : rosterOf w p index number (numOf w p index number b) = b := by
  have ex : ∃ b', (fitOf w p b').isSome ∧ numOf w p index number b' = numOf w p index number b := ⟨b, h, rfl⟩
  rw [rosterOf, dif_pos ex]
  exact numOf_injOn hn hi hinj ex.choose_spec.1 h ex.choose_spec.2
omit hn hi hinj in
theorem rosterOf_cases (n : ℕ) : (fitOf w p (rosterOf w p index number n)).isSome ∨
    readCommittee w (rosterOf w p index number n) = none := by
  unfold rosterOf
  split_ifs with h
  · exact .inl h.choose_spec.1
  · exact .inr (read_zero w _)
omit hn hi hinj in
theorem fitOf_read {b : Bytes} (h : (fitOf w p b).isSome) : (readCommittee w b).isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  simp [(fitOf_some.1 hr).1]
omit hn hi hinj in
theorem rosterOf_injective : Function.Injective (rosterOf w p index number) := by
  intro n n' e
  unfold rosterOf at e
  by_cases h : ∃ b, (fitOf w p b).isSome ∧ numOf w p index number b = n <;>
    by_cases h' : ∃ b, (fitOf w p b).isSome ∧ numOf w p index number b = n' <;> simp only [h, h', dite_true, dite_false] at e
  · rw [← h.choose_spec.2, ← h'.choose_spec.2, e]
  · have := fitOf_read h.choose_spec.1
    rw [e, read_zero] at this
    simp at this
  · have := fitOf_read h'.choose_spec.1
    rw [← e, read_zero] at this
    simp at this
  · simpa using e
omit hn hi hinj in
theorem rosterOf_ne_one (n : ℕ) : rosterOf w p index number n ≠ [1] := by
  intro e
  unfold rosterOf at e
  split_ifs at e with h
  · have := fitOf_read h.choose_spec.1
    rw [e] at this
    simp [readCommittee] at this
  · simp at e

open MoulinUnaided.Whole.DigestLayer (Named Context) in
def bytesBy (r : ℕ → Bytes) (t : Named ℕ) : Named Bytes :=
  ⟨t.kind, t.K, r t.roster, t.S, t.name, t.new.map (Prod.map r id)⟩
open MoulinUnaided.Whole.DigestLayer (Named Context) in
def Outside (S : Type) (r : ℕ → Bytes) : Set (S × S × Context Bytes × Bytes × Bytes) :=
  {o | o.2.2.1 ∉ Set.range (Sum.map r (bytesBy r))}
omit hn hi hinj in
theorem exists_onto {X : Type} [Countable X] (T : Set X) (hT : T.Infinite) :
    ∃ out : Bytes → X, Function.Injective out ∧ Set.range out = T := by
  have : Infinite T := hT.to_subtype
  let _ : Encodable T := Encodable.ofCountable T
  let _ : Denumerable T := Denumerable.ofEncodableOfInfinite T
  let _ : Encodable Bytes := Encodable.ofCountable _
  let _ : Denumerable Bytes := Denumerable.ofEncodableOfInfinite _
  let e : Bytes ≃ T := (Denumerable.eqv _).trans (Denumerable.eqv T).symm
  refine ⟨fun b => (e b).1, fun a b h => e.injective (Subtype.ext h), Set.ext fun x => ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
  rintro ⟨b, rfl⟩
  exact (e b).2
omit hn hi hinj in
theorem outside_infinite {S : Type} (s : S) {r : ℕ → Bytes} (hr : ∀ n, r n ≠ [1]) : (Outside S r).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun ct : Bytes => (s, s, Sum.inl [1], ct, ([] : Bytes)))
    (fun a b h => by simpa using h) fun ct => ?_
  rintro ⟨c, hc⟩
  rcases c with n | t
  · exact hr n (Sum.inl_injective hc)
  · simp at hc
end MoulinUnaided.Whole.Committees.Wit
