-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeShape`.
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeNum
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {α β : Type} (r : Row)

theorem Program.Uses.bind' {p : Program Affine α} {f : α → Program Affine β} {last : β → Prop} {s₁ s₂ w cl₁ cl₂ pr₁ pr₂ s w' cl pr : ℕ}
    {m₁ m₂ m : Bool → ℕ} (h : p.Uses (fun a => (f a).Uses last s₂ w cl₂ pr₂ m₂) s₁ w cl₁ pr₁ m₁) (hs : s₁ + s₂ ≤ s) (hw : w ≤ w')
    (hc : cl₁ + cl₂ ≤ cl) (hp : pr₁ + pr₂ ≤ pr) (hm : ∀ b, m₁ b + m₂ b ≤ m b) : (p.bind f).Uses last s w' cl pr m :=
  (Uses.bind h).mono hs hw hc hp hm fun _ h => h
theorem uses_need' {P : Prop} {last : Unit → Prop} {s w cl pr : ℕ} {m : Bool → ℕ} (h : P → last ()) :
    (need P : Program Affine Unit).Uses last s w cl pr m := by
  unfold need; split
  · exact h ‹_›
  · trivial

theorem uses_gram (s : ℕ → Affine) : (gram r s).Uses (fun _ => True) 2 128 129 1535 (fun b => if b then 128 else 1) := by
  unfold gram
  refine Program.Uses.bind' (s₁ := 1) (s₂ := 1) (w := 128) (cl₁ := 128) (cl₂ := 1) (pr₁ := 1408) (pr₂ := 127)
    (m₁ := fun b => if b then 128 else 0) (m₂ := fun b => if b then 0 else 1) ?_ le_rfl le_rfl le_rfl le_rfl
    (fun b => by cases b <;> simp)
  refine (uses_masked fun half => ?_).mono le_rfl le_rfl le_rfl (by simp) (fun b => by cases b <;> simp) fun _ h => h
  refine Program.Uses.bind' (s₁ := 1) (s₂ := 0) (w := 128) (cl₁ := 1) (cl₂ := 0) (pr₁ := 127) (pr₂ := 0)
    (m₁ := fun b => if b then 0 else 1) (m₂ := 0) ?_ le_rfl le_rfl le_rfl le_rfl (fun b => by simp)
  exact (uses_masked fun _ => trivial).mono le_rfl (by norm_num) le_rfl (by simp) (fun b => by cases b <;> simp) fun _ h => h
theorem uses_keyTest (c : ℕ → Num Affine) (x : ℕ → Affine) (hc : ∀ i, (c i).g = 22) :
    (keyTest r c x).Uses (fun _ => True) 6 84 156 156 (fun b => if b then 2 else 152) := by
  unfold keyTest
  refine Program.Uses.bind' (s₁ := 1) (s₂ := 5) (w := 84) (cl₁ := 2) (cl₂ := 154) (pr₁ := 0) (pr₂ := 156)
    (m₁ := 0) (m₂ := fun b => if b then 2 else 152) ?_ le_rfl le_rfl le_rfl le_rfl (fun b => by simp)
  refine (uses_tell fun o => ?_).mono le_rfl (by norm_num) le_rfl (by simp) (fun b => le_rfl) fun _ h => h
  refine Program.Uses.bind' (s₁ := 4) (s₂ := 1) (w := 84) (cl₁ := 152) (cl₂ := 2) (pr₁ := 152) (pr₂ := 4)
    (m₁ := fun b => if b then 0 else 152) (m₂ := fun b => if b then 2 else 0) ?_ le_rfl le_rfl le_rfl le_rfl
    (fun b => by cases b <;> simp)
  refine (uses_all (n := 4) (s := 4) (w := 21) (cl := 38) (pr := 38) (m := fun b => if b then 0 else 38)
    (l := fun _ _ => True) fun n _ => ?_).mono le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun b => by cases b <;> simp) fun l _ => ?_
  · have hl : ∀ k, ((c (n / 2)).segments k).length = 22 := fun k => by simp [Num.segments, hc]
    refine Program.Uses.map ((uses_rounds 4 _).mono le_rfl ?_ ?_ ?_ ?_ fun _ _ => trivial)
    · rw [hl]
    · rw [hl]; decide
    · rw [hl]; decide
    · intro b; rw [hl]; cases b <;> decide
  · exact (uses_masked fun _ => trivial).mono le_rfl (by norm_num) le_rfl (by simp) (fun b => by cases b <;> simp)
      fun _ h => h

def gateProg (b : ℕ → Affine) : Program Affine ((ℕ → Affine) × Fp) := do
  let p ← paired 22 b
  let lt ← Num.less ⟨22, b, p⟩ Moulin.P
  pure (p, (← revealBits 1 fun _ => lt) 0)
attribute [local irreducible] Num.less in
theorem uses_gate (b : ℕ → Affine) : (gateProg b).Uses (fun _ => True) 7 22 62 61 (fun b => if b then 0 else 61) := by
  unfold gateProg
  refine Program.Uses.bind' (s₁ := 1) (s₂ := 6) (w := 22) (cl₁ := 22) (cl₂ := 40) (pr₁ := 22) (pr₂ := 39)
    (m₁ := fun b => if b then 0 else 22) (m₂ := fun b => if b then 0 else 39) (uses_paired fun p => ?_) le_rfl le_rfl le_rfl
    le_rfl (fun b => by cases b <;> simp)
  refine Program.Uses.bind' (s₁ := 5) (s₂ := 1) (w := 22) (cl₁ := 39) (cl₂ := 1) (pr₁ := 39) (pr₂ := 0)
    (m₁ := fun b => if b then 0 else 39) (m₂ := 0) ((uses_less ⟨22, b, p⟩ Moulin.P fun lt => ?_).mono le_rfl (by norm_num)
      roundsCost_22.1.le roundsCost_22.1.le (fun b => by cases b <;> simp [roundsCost_22.1]) fun _ h => h)
    le_rfl le_rfl le_rfl le_rfl (fun b => by simp)
  exact Program.Uses.bind' (s₁ := 1) (s₂ := 0) (w := 22) (cl₁ := 1) (cl₂ := 0) (pr₁ := 0) (pr₂ := 0)
    (m₁ := 0) (m₂ := 0) ((uses_good fun y => trivial).mono le_rfl (by norm_num) le_rfl le_rfl (fun _ => le_rfl)
      fun _ h => h) le_rfl le_rfl le_rfl le_rfl (fun b => by simp)

theorem uses_trits (n : ℕ) (a : ℕ → Affine) : (trits n a).Uses (fun _ => True) 2 n (2 * n) (2 * n) (fun b => if b then 0 else n) := by
  unfold trits
  refine Program.Uses.bind' (s₁ := 1) (s₂ := 1) (w := n) (cl₁ := n) (cl₂ := n) (pr₁ := n) (pr₂ := n)
    (m₁ := fun b => if b then 0 else n) (m₂ := 0) (uses_times fun sq => ?_) le_rfl le_rfl (by omega) (by omega) (fun b => by simp)
  refine Program.Uses.bind' (s₁ := 1) (s₂ := 0) (w := n) (cl₁ := n) (cl₂ := 0) (pr₁ := n) (pr₂ := 0)
    (m₁ := 0) (m₂ := 0) ((uses_tell fun y => ?_).mono le_rfl le_rfl le_rfl (by simp) (fun _ => le_rfl) fun _ h => h)
    le_rfl le_rfl le_rfl le_rfl (fun b => by simp)
  exact Program.Uses.bind' (s₁ := 0) (s₂ := 0) (w := n) (cl₁ := 0) (cl₂ := 0) (pr₁ := 0) (pr₂ := 0)
    (m₁ := 0) (m₂ := 0) (uses_need' fun _ => trivial) le_rfl le_rfl le_rfl le_rfl (fun b => by simp)

attribute [local irreducible] Num.less trits in
theorem uses_making (e : ℕ → Affine) : (keygenProgram r (cell true) e).Uses (fun out => ∀ τ, out.revealed τ = none) 13 5764 16273 13321
    (fun b => if b then 4482 else 6151) := by
  unfold keygenProgram
  refine Program.Uses.bind' (s₁ := 7) (s₂ := 6) (w := 5764) (cl₁ := 16117) (cl₂ := 156) (pr₁ := 13165) (pr₂ := 156)
    (m₁ := fun b => if b then 4480 else 5999) (m₂ := fun b => if b then 2 else 152) ?_ le_rfl le_rfl le_rfl le_rfl
    (fun b => by cases b <;> simp)
  have hgates := uses_all (n := 6) (s := 7) (w := 22) (cl := 62) (pr := 61) (m := fun b => if b then 0 else 61)
    (l := fun _ (_ : (ℕ → Affine) × Fp) => True)
    (p := fun c => gateProg (after (30720 + 44 * c) fun i => bit (e i))) fun c _ => uses_gate _
  refine (Program.Uses.par (l₁ := fun _ => True) (w₁ := 5632) (cl₁ := 15745) (pr₁ := 12799) (m₁ := fun b => if b then 4480 else 5633)
    ?_ hgates).mono le_rfl (by norm_num) (by norm_num) (by norm_num) (fun b => by cases b <;> simp) fun z _ => ?_
  · refine Program.Uses.bind' (s₁ := 2) (s₂ := 2) (w := 5632) (cl₁ := 11264) (cl₂ := 4481) (pr₁ := 11264) (pr₂ := 1535)
      (m₁ := fun b => if b then 0 else 5632) (m₂ := fun b => if b then 4480 else 1)
      ((uses_trits 5632 _).mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) fun t _ => ?_) (by norm_num) le_rfl le_rfl le_rfl
      (fun b => by cases b <;> simp)
    exact (Program.Uses.par ((uses_masked (kept := true) (n := 4352) (p := []) (last := fun _ => True) fun _ => trivial).mono
      (s' := 2) (w' := 4352) (cl' := 4352) (pr' := 0) (m' := fun b => if b then 4352 else 0) (by norm_num) le_rfl le_rfl
      (by simp) (fun b => by cases b <;> simp) fun _ h => h) (uses_gram r _)).mono le_rfl (by norm_num) (by norm_num) (by norm_num)
      (fun b => by cases b <;> simp) fun _ _ => trivial
  obtain ⟨⟨tied, gm, x1⟩, gates⟩ := z
  refine Program.Uses.bind' (s₁ := 0) (s₂ := 6) (w := 5764) (cl₁ := 0) (cl₂ := 156) (pr₁ := 0) (pr₂ := 156)
    (m₁ := 0) (m₂ := fun b => if b then 2 else 152) (uses_need' fun _ => ?_) le_rfl le_rfl le_rfl le_rfl (fun b => by simp)
  refine Program.Uses.bind' (s₁ := 6) (s₂ := 0) (w := 5764) (cl₁ := 156) (cl₂ := 0) (pr₁ := 156) (pr₂ := 0)
    (m₁ := fun b => if b then 2 else 152) (m₂ := 0) ((uses_keyTest r _ _ fun _ => rfl).mono le_rfl (by norm_num) le_rfl
      le_rfl (fun _ => le_rfl) fun bits _ => ?_) le_rfl le_rfl le_rfl le_rfl (fun b => by simp)
  exact fun _ => rfl
end MoulinMajority.Adaptive
