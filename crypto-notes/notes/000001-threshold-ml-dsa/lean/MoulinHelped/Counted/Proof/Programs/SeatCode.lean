import MoulinHelped.Counted.Proof.Programs.AlgTab
open Common Cost Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}

class Fair (G : Setup) : Prop where
  ok : G.Ok
  seats : G.n < 2 ^ 256
  home : ∀ j : Party G, G.committee j < 2 ^ 256
instance [h : Lends E G k β π] : Fair G := ⟨h.ok.1, by have := h.caps; omega, h.small⟩
theorem size_le_of_lt {x d : ℕ} (h : x < 2 ^ d) : (code x).size ≤ d + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem lt_of_size {x d : ℕ} (h : (code x).size ≤ d + 1) : x < 2 ^ d := Nat.size_le.1 (Nat.le_of_succ_le_succ h)
theorem seat_size [h : Fair G] (j : Party G) : (code j).size ≤ 257 := size_le_of_lt (j.isLt.trans h.seats)
instance [Fair G] : _root_.Cost.Small (Party G) 257 := ⟨seat_size⟩
theorem point_le [h : Fair G] (j : Party G) : G.point j ≤ 128 := (h.ok.1 j).2
theorem card_on [h : Fair G] (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using h.ok.1 j) (h.ok.2 ρ).1.injOn
  simpa using this
theorem on_large [h : Fair G] {ρ : ℕ} (e : ¬ ρ < 2 ^ 256) : G.members ρ = ∅ :=
  eq_empty_of_forall_notMem fun j u => e (by have := h.home j; simp [Setup.members] at u; omega)
theorem f_facts [h : Fair G] {ρ : ℕ} (e : (G.members ρ).Nonempty) :
    1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ ∧ G.threshold ρ ≤ #(G.members ρ) ∧ 2 * G.f ρ + 1 ≤ #(G.members ρ) ∧ #(G.members ρ) ≤ 128 := by
  rcases (h.ok.2 ρ).2.2 with u | u
  · exact absurd u e.ne_empty
  · exact ⟨u.1.1, u.1.2, (le_max_left ..).trans u.2.1, (le_max_right ..).trans u.2.1, card_on ρ⟩
theorem t_le [h : Fair G] {ρ : ℕ} (e : (G.members ρ).Nonempty) : 2 ≤ G.threshold ρ ∧ G.threshold ρ ≤ 128 ∧ ρ < 2 ^ 256 := by
  have := f_facts e
  exact ⟨by omega, by omega, by by_contra g; exact e.ne_empty (on_large g)⟩

instance : Inj (Finset (Party G)) := ⟨fun s t h => by
  have := Inj.out (α := List (Party G)) h; rw [← sort_toFinset s (· ≤ ·), this, sort_toFinset]⟩
instance : Inj (Finset ℕ) := ⟨fun s t h => by
  have := Inj.out (α := List ℕ) h; rw [← sort_toFinset s (· ≤ ·), this, sort_toFinset]⟩
instance : Inj Moulin.Proof.Class := ⟨fun x y h => by cases x <;> cases y <;> first | rfl | simp [code] at h⟩
instance : _root_.Cost.Small Moulin.Proof.Class 2 := ⟨fun x => by cases x <;> decide⟩
instance : Inj KeyInfo := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
  have := Inj.out (α := ℕ × ℕ × ℕ × Shared.Gauss.Key × Vec 6 Fq) h; simp_all⟩
instance : Inj Size := ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by have := Inj.out (α := ℕ × ℕ × ℕ × Finset ℕ) h; simp_all⟩
instance : Inj (Task G) := ⟨fun x y h => by
  cases x <;> cases y
  all_goals first
    | (have := Inj.out (α := ℕ × ℕ) h; simp_all; done)
    | (have := Inj.out (α := ℕ × Finset (Party G) × KeyInfo × ℕ) h; simp_all; done)
    | (have := Inj.out (α := ℕ × Finset (Party G) × KeyInfo × Size) h; simp_all; done)
    | exact absurd (Val.num.inj (Val.pair.inj h).1) (by simp)⟩
instance : Inj Output := ⟨fun x y h => by cases x <;> cases y <;> simp_all [code]⟩
instance : Inj Use := ⟨fun x y h => by
  cases x <;> cases y
  all_goals first
    | rfl
    | (have := Inj.out (α := ℕ × Bool) h; simp_all)
    | (have := Inj.out (α := ℕ × Fin 32) h; simp_all)
    | (simp [code] at h)⟩
instance : _root_.Cost.Small Use 11 := ⟨fun x => by
  cases x with
  | point b => cases b <;> decide
  | deal b => cases b <;> decide
  | opening i => revert i; decide
  | rounding => decide
  | online => decide⟩
instance : _root_.Cost.Small StreamId 52 := ⟨fun x => by
  have h1 := Small.out x.1; have h2 := Small.out (α := Bool) x.2.1
  have h3 := size_le_of_lt x.2.2.1.isLt; have h4 := size_le_of_lt x.2.2.2.isLt
  change (code x.1).size + ((code x.2.1).size + ((code x.2.2.1.val).size + (code x.2.2.2.val).size + 1) + 1) + 1 ≤ 52; omega⟩
theorem list_size [Data α] : ∀ {l : List α}, (∀ x ∈ l, (code x).size ≤ b) → (code l).size ≤ l.length * (b + 1) + 1
  | [], _ => by simp [code, Val.size]
  | x :: l, h => by
    have := list_size (l := l) fun y e => h y (by simp [e]); have := h x (by simp)
    change (code x).size + (code l).size + 1 ≤ _; rw [List.length_cons, Nat.add_mul]; omega
theorem set_size [Fair G] (s : Finset (Party G)) : (code s).size ≤ #s * 258 + 1 := by
  have := list_size (l := s.sort (· ≤ ·)) fun j _ => seat_size j; rwa [length_sort] at this
theorem range_size {s : Finset ℕ} (h : s ⊆ range 64) : (code s).size ≤ 2 ^ 10 := by
  have := list_size (l := s.sort (· ≤ ·)) (b := 7) fun j e => size_le_of_lt (d := 6) (by simpa using h (by simpa using e))
  rw [length_sort] at this; have := card_le_card h; rw [card_range] at this; change (code (s.sort (· ≤ ·))).size ≤ _; omega

def place : ℕ → Val → Val | 0, w => w.fst | i + 1, w => place i w.snd
def placeCode : ℕ → Code | 0 => .fst | i + 1 => .comp (placeCode i) .snd
theorem run_place : ∀ (i : ℕ) (w : Val), run E (placeCode i) w = pure (place i w, 2 * i + 1)
  | 0, _ => rfl
  | i + 1, w => by
    simp only [placeCode, run]; show (run E (placeCode i) w.snd).bind _ = _; rw [run_place i]
    exact congrArg Prog.ret (Prod.ext rfl (by simp; omega))
instance {i : ℕ} : Sized (placeCode i) (2 * i + 1) := ⟨by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp [placeCode, Code.size]; omega⟩
theorem _root_.Cost.Ev.place (i : ℕ) {x : α} {y : γ} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} (h : Ev E v x r c m)
    (e : ∀ w, r x w → r' y (place i w)) : Ev E v y r' (.comp (placeCode i) c) (m + (2 * i + 1) + 1) :=
  h.comp fun w u => ⟨_, _, run_place i w, e w u, le_rfl⟩
theorem evEnd : Ev E v () (fun _ w => w = num 0) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem evTag (t : ℕ) : Ev E v () (fun _ w => w = num t) (.num t) (t.size + 1) := ⟨_, _, rfl, rfl, le_rfl⟩
theorem size_tuple : ∀ l : List Val, (tuple l).size = (l.map Val.size).sum + l.length + 1
  | [] => rfl
  | x :: l => by
    have := size_tuple l
    change x.size + (tuple l).size + 1 = _; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem size_split (h : w.fst ≠ num 0 ∨ w.snd ≠ num 0) : w.size = w.fst.size + w.snd.size + 1 := by
  cases w with
  | num n => simp [Val.fst, Val.snd] at h
  | pair x y => rfl
theorem size_num (n : ℕ) : (num n).size = n.size + 1 := rfl
class Solid (r : _root_.Cost.Rep α) : Prop where out : ∀ x w, r x w → w ≠ num 0
theorem bytes_ne (y : Bytes) : code y ≠ num 0 := fun h => by
  have : Nat.ofDigits 256 (y.map Fin.val ++ [1]) = 0 := Val.num.inj h
  rw [Nat.ofDigits_append] at this; simp [Nat.ofDigits_singleton] at this
instance : Solid (sized b : _root_.Cost.Rep Bytes) := ⟨fun y _ h => h.1 ▸ bytes_ne y⟩
instance {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} [h : Solid r] [g : Narrow' r a] [g' : Narrow' r' b] : Narrow' (_root_.Cost.both r r') (a + b + 1) :=
  ⟨fun _ _ u => by have := g.out _ _ u.1; have := g'.out _ _ u.2; rw [size_split (.inl (h.out _ _ u.1))]; omega⟩
theorem many_size {r : _root_.Cost.Rep α} [g : Narrow' r a] : ∀ {l : List α} {w}, many r n l w → w.size ≤ l.length * (a + 1) + 1
  | [], _, h => by rw [many_nil.1 h]; simp [Val.size]
  | x :: l, _, h => by
    obtain ⟨u, t, rfl, h1, h2⟩ := h.split
    have := many_size h2; have := g.out _ _ h1
    change u.size + t.size + 1 ≤ _; rw [List.length_cons, Nat.add_mul]; omega
instance {r : _root_.Cost.Rep α} [Narrow' r a] : Narrow' (many r n) (n * (a + 1) + 1) :=
  ⟨fun _ _ h => (many_size h).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.1))⟩
end MoulinHelped.Counted.Programs
