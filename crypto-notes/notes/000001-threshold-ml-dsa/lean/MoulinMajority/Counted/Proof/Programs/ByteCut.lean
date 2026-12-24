import MoulinMajority.Counted.Proof.Programs.ByteUnpack
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y B D N W : ℕ}

theorem pieces_snoc (n : ℕ) : ∀ (l : List ℕ) (d : Bytes), pieces (l ++ [n]) d = pieces l d ++ [(d.drop l.sum).take n]
  | [], _ => rfl
  | x :: l, d => by rw [List.cons_append, pieces, pieces, pieces_snoc n l, List.drop_drop]; rfl
theorem length_pieces : ∀ (l : List ℕ) (d : Bytes), (pieces l d).length = l.length
  | [], _ => rfl
  | x :: l, d => by rw [pieces, List.length_cons, length_pieces l]; rfl
theorem flatten_pieces : ∀ (l : List ℕ) (d : Bytes), (pieces l d).flatten.length ≤ d.length
  | [], _ => Nat.zero_le _
  | x :: l, d => by have := flatten_pieces l (d.drop x); simp [pieces] at *; omega
theorem pieces_made : Made 300 fun g => ∀ E a b k (l : List ℕ) (d : Bytes) u w, many (sized b) k l u → sized a d w →
    Ev E (pair u w) (pieces l d) (many (sized a) k) g (k * (32 * a + 8 * b + 2 * k + 400) + 64) := by
  apply Exists.intro; refine ⟨fun E a b k l x u w h h' => ?_, ?_⟩
  · have S : ∀ (s : Held (_root_.Cost.both (sized a : _root_.Cost.Rep Bytes) (many (sized a : _root_.Cost.Rep Bytes) k))) (y : Held (sized b : _root_.Cost.Rep ℕ)), Ev E (pair (pair (pair u w) s.w) y.w)
        (s.a.1.drop y.a, s.a.1.take y.a :: s.a.2) (_root_.Cost.both (sized a) (many (sized a) (k + 1))) _ _ := fun s y => Ev.into' inferInstance
    have A : Ev E (pair u w) (pieces l x).reverse (many (sized a) k) _ _ :=
      Ev.comp (e := ()) (c' := .snd) (m' := 1) (r := fun _ s => many (sized a) k (pieces l x).reverse s.snd)
        ((⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair u w) l _ .fst 1).walk (fun d => _root_.Cost.both (sized a) (many (sized a) k) (x.drop d.sum, (pieces d x).reverse))
          (x := ()) (s₀ := fun _ s => s = pair w (num 0)) (c' := .pair .snd (.num 0)) ⟨_, 3, rfl, rfl, le_rfl⟩
          (fun _ e => e ▸ ⟨h', many_nil.2 rfl⟩) (fun d y t e u s p q => (S ⟨_, s, q⟩ ⟨y, u, p⟩).as fun _ g => by
            rw [pieces_snoc, List.sum_append, ← List.drop_drop, List.reverse_append]
            exact ⟨by simpa using g.1, g.2.le (by have := done_lt e h.1; simp [length_pieces]; omega)⟩) fun _ p => p.2)
        fun _ p => ⟨_, _, rfl, p, le_rfl⟩
    have := (inferInstance : Ev E (pair u w) (pieces l x).reverse.reverse _ _ _)
    rw [List.reverse_reverse] at this
    refine this.le ?_
    have h1 := Nat.mul_le_mul_left k (wd_half a); have h2 : k * k.size ≤ k * k := Nat.mul_le_mul_left k (Nat.size_le.2 Nat.lt_two_pow_self)
    have h3 : k * (a / 2) ≤ k * a := Nat.mul_le_mul_left k (Nat.div_le_self ..)
    ring_nf at h1 h2 h3 ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
def Fits (x : Form × ℕ) (y : Bytes) : Prop := y.length = x.1.size + x.2 ∧ pack x.1 (unpack x.1 y) = y.take x.1.size
def cutTest (l : List (Form × ℕ)) (d : Bytes) (p : List Bytes) : Option (List Bytes) :=
  if p.flatten = d ∧ ∀ z ∈ l.zip p, Fits z.1 z.2 then some p else none
theorem cut_eq (l : List (Form × ℕ)) (d : Bytes) : cutBy l d = cutTest l d (pieces (l.map fun x => x.1.size + x.2) d) := by
  unfold cutBy cutTest
  simp only [List.forall₂_iff_zip, length_pieces, List.length_map, true_and, Prod.forall, Fits]
end MoulinMajority.Counted.Programs.Byte
