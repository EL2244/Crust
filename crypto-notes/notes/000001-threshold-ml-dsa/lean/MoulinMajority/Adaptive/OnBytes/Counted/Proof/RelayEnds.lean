import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayGet
/-! # Lists at the two ends of an encapsulation -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}

abbrev capsule : Rep ((Party G × Bytes) × Party G × Bytes) := Cost.both (Cost.both seat (sized 520)) (Cost.both seat (sized (2 ^ 14)))
theorem ends_iff (l : s.caps.length = s.cts.length) (x : Party G) (n : ℕ) :
    Ends s x n ↔ ∃ z ∈ (s.caps.zip s.cts)[n]?, z.1.1 = x ∨ z.2.1 = x := by
  unfold Ends
  by_cases e : n < s.cts.length
  · have e' : n < s.caps.length := l ▸ e
    simp [List.getElem?_eq_getElem e, List.getElem?_eq_getElem e', List.getElem?_zip_eq_some, and_assoc]
  · have e := not_lt.1 e
    simp [List.getElem?_eq_none e, List.getElem?_eq_none (l.trans_le e), List.getElem?_eq_none (l := s.caps.zip s.cts) (i := n) (by simp; omega)]
/-- At most two hosts are ends of an encapsulation. -/
theorem ends_two (s : HiddenStore G) (n : ℕ) : ∃ T : List (Party G), T.length ≤ 2 ∧ ∀ x, Ends s x n → x ∈ T :=
  ⟨(s.caps[n]?.map (·.1)).toList ++ (s.cts[n]?.map (·.1)).toList, by cases s.caps[n]? <;> cases s.cts[n]? <;> simp,
    fun x e => by rcases e with ⟨y, a, rfl⟩ | ⟨y, a, rfl⟩ <;> simp [Option.mem_def.1 a]⟩
theorem weight_ends {s' : HiddenStore G} (n a a' : ℕ) (o : Option (Party G)) (e : s'.down = s.down)
    (h : ∀ x, mass s' x ≤ mass s x + (if Ends s x n then a else 0) + if o = some x then a' else 0) : weight s' ≤ weight s + 2 * a + a' := by
  obtain ⟨T, l, q⟩ := ends_two s n
  unfold weight; rw [e]
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have A := ((Finset.card_le_card (s := (Finset.univ.filter (· ∉ s.down)).filter (Ends s · n)) fun x u =>
    List.mem_toFinset.2 (q x (Finset.mem_filter.1 u).2)).trans (List.toFinset_card_le T)).trans l
  have B : ((Finset.univ.filter (· ∉ s.down)).filter (o = some ·)).card ≤ 1 := Finset.card_le_one.2 fun x u y u' =>
    Option.some.inj ((Finset.mem_filter.1 u).2.symm.trans (Finset.mem_filter.1 u').2)
  have := Nat.mul_le_mul_right a A; have := Nat.mul_le_mul_right a' B
  omega
/-- The value y is put in front of the lists at the hosts a and a'. -/
theorem twice_made : Made 200 fun g => ∀ (G : Setup) E (Y : Type) (r : Rep Y) (f : Party G → List Y) a a' y t u u' z, table (listOf r) f t → seat a u →
    seat a' u' → r y z → Ev E (pair (pair t z) (pair u u')) (fun x => if a = x ∨ a' = x then y :: f x else f x) (table (listOf r)) g 2800 := by
  apply Exists.intro; refine ⟨fun G E Y r f a a' y t u u' z h h₁ h₂ h₃ => ?_, ?_⟩
  · have T : Ev E (pair (pair t z) (pair u u')) f _ (.comp .fst .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have Z : Ev E (pair (pair t z) (pair u u')) y _ (.comp .snd .fst) 3 := ⟨_, _, rfl, h₃, le_rfl⟩
    have A : Ev E (pair (pair t z) (pair u u')) a _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h₁, le_rfl⟩
    have B : Ev E (pair (pair t z) (pair u u')) a' _ (.comp .snd .snd) 3 := ⟨_, _, rfl, h₂, le_rfl⟩
    have K := ev_push (g' := fun x => if x = a then y :: f x else f x) T A Z fun _ => by split_ifs <;> rfl
    exact ((inferInstance : Ev E _ (a = a') _ _ _).branch (fun _ => test_zero) (fun e => K.as fun _ q x => by simpa [← e, eq_comm] using q x)
      fun e => ev_push K B Z fun x => by by_cases q : x = a <;> by_cases q' : x = a' <;> simp_all [eq_comm]).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem ends_made : Made 300 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (Y : Type) (r : Rep Y) (f : Party G → List Y) n y w t u z,
    store β j p s w → table (listOf r) f t → hid n u → r y z →
    Ev E (pair (pair t z) (pair w u)) (fun x => if Ends s x n then y :: f x else f x) (table (listOf r)) g 3500 := by
  apply Exists.intro; refine ⟨fun G E β j p s Y r f n y w t u z h h₁ h₂ h₃ => ?_, ?_⟩
  · have S : Ev E (pair (pair t z) (pair w u)) s _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have N : Ev E (pair (pair t z) (pair w u)) n _ (.comp .snd .snd) 3 := ⟨_, _, rfl, h₂, le_rfl⟩
    simp only [ends_iff h.1.lens.1]
    exact (Ev.caseOption (fun o : Option ((Party G × Bytes) × Party G × Bytes) => fun x => if ∃ z ∈ o, z.1.1 = x ∨ z.2.1 = x then y :: f x else f x)
      (inferInstance : Ev E _ (s.caps.zip s.cts)[n]? _ _ _) (c' := .comp .fst .fst) (m' := 3) ⟨t, _, rfl, by simpa using h₁, le_rfl⟩
      fun q => (evAfter (k := 15) (c' := .pair (.comp .fst .fst) (.pair (.comp .fst (.comp .fst .snd)) (.comp .fst (.comp .snd .snd))))
        (twice_made.spec G E Y r f q.a.1.1 q.a.2.1 y t _ _ z h₁ q.ok.1.1 q.ok.2.1 h₃) rfl).as fun _ g => by simpa using g).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
/-- The value y is put in front of the lists at both ends of encapsulation n. -/
theorem ev_ends {Y : Type} {r : Rep Y} {g g' : Party G → List Y} {y : Y} (h : Ev E v s (store β j p) c m) (h' : Ev E v g (table (listOf r)) c' m')
    (h'' : Ev E v n hid c'' m'') (h₃ : Ev E v y r c₃ m₃) (e : ∀ x, g' x = if Ends s x n then y :: g x else g x) :
    Ev E v g' (table (listOf r)) (.comp ends_made.code (.pair (.pair c' c₃) (.pair c c''))) (m + m' + m'' + m₃ + 3504) :=
  funext e ▸ (((h'.two h₃).two (h.two h'')).comp fun _ ⟨_, _, e₀, ⟨_, _, e₁, a, a'⟩, _, _, e₂, b, b'⟩ =>
    e₀ ▸ e₁ ▸ e₂ ▸ ends_made.spec G E β j p s Y r g n y _ _ _ _ b a b' a').le (by omega)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
