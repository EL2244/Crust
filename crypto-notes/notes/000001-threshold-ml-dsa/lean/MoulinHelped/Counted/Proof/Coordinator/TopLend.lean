import MoulinHelped.Counted.Proof.Coordinator.Rep
import MoulinHelped.Counted.Proof.Forgery.AnsDefs
import MoulinHelped.Counted.Proof.Programs.TopLend
open Cost MoulinHelped.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted (Caps)
variable {G : Setup} (z : ℕ → Search G) {k : Kit G} {D : Val → PMF ℤ} (x : Caps) (y : Prices)

def bits : ℕ := Counted.bits x + 2 ^ 30
def price : ℕ := Counted.price x y.toPrices + 2 ^ 30
def search : ℕ := y.ψ * 2 ^ 26 + x.B + 1
theorem ev_box {α : Type} {E : Library} {ψ j n n' : ℕ} {v : Val} {a : α} {r : _root_.Cost.Rep α} (hj : j < 14) (h : Ev E v a r (.box j) n) (l : n ≤ n') :
    Ev (searching z E ψ) v a r (.box j) n' := by
  have e : run (searching z E ψ) (.box j) v = run E (.box j) v := by interval_cases j <;> rfl
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  exact ⟨w, m, e.trans h1, h2, h3.trans l⟩
abbrev paid (k : Kit G) (D : Val → PMF ℤ) (y : Prices) : Library := searching z { library k D y.toPrices with toll := toll y.toPrices } y.ψ
theorem price_le : price x y ≤ x.B + (2 ^ 20 + 2 ^ 30) + y.γ + y.σ + y.κ * kemBits + 2 := by
  simp only [price, Counted.price, Counted.bits]; generalize y.κ * kemBits = m; omega
variable {x}
theorem lends (h : Meets k D x) : Lends (paid z k D y) G k (bits x) (price x y) :=
  have l := Counted.lends y.toPrices h (toll y.toPrices)
  have q := base_le x y.toPrices
  have p : Counted.price x y.toPrices ≤ price x y := Nat.le_add_right ..
  { below := fun _ => ⟨rfl, rfl⟩
    bits := fun _ => ⟨rfl, rfl⟩
    ok := l.ok
    large := by have := h.caps; simp only [bits, price, Counted.bits] at *; omega
    caps := l.caps
    mat := l.mat
    seat := fun j => ev_box z (by norm_num) (l.seat j) p
    roster := fun ρ e => by
      refine ev_box z (n := price x y) (by norm_num) (ev_lent (f := fun ρ => (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·))) rfl ?_ ⟨rfl, ?_⟩) le_rfl
      · change y.σ + (code ρ).size + 1 ≤ _; simp only [price, bits] at *; omega
      · have c := h.caps
        have a1 := size_num (h.t ρ)
        have a2 : (code (G.params ρ)).size ≤ 2 := by cases G.params ρ <;> simp [code, Val.size]
        have a3 := size_list (l := (G.members ρ).sort (· ≤ ·)) (b := 257) fun j _ => size_num (n := j.val) (by have := j.isLt; omega)
        have := card_on h.ok.1 ρ
        rw [Finset.length_sort] at a3
        simp only [size_two]; omega
    bears := fun ρ e => ev_box z (n := price x y) (by norm_num) (ev_lent (f := fun ρ => G.f ρ % 256) rfl
      (by change y.σ + (code ρ).size + 1 ≤ _; simp only [price, bits] at *; omega) ⟨rfl, size_num (b := 8) (Nat.mod_lt _ (by norm_num))⟩) le_rfl
    small := l.small
    gen := fun s => ev_box z (by norm_num) (l.gen s) p
    short := l.short
    enc := fun a m e => ev_box z (by norm_num) (l.enc a m e) p
    dec := fun a c e e' => ev_box z (by norm_num) (l.dec a c e e') p
    key := fun a e => ev_box z (by norm_num) (l.key a e) p
    ct := fun a e => ev_box z (by norm_num) (l.ct a e) p }
theorem gauss (h : Meets k D x) : Gauss (paid z k D y) x.ε (price x y) :=
  have g := gauss_of y.toPrices h (toll y.toPrices)
  have p : Counted.price x y.toPrices ≤ price x y := Nat.le_add_right ..
  ⟨g.slack, fun Q R J => ⟨((g.wide Q R J).mono (fun _ _ => id) p).out⟩, fun Q R J c two u hu => ⟨((g.near Q R J c two u hu).mono (fun _ _ => id) p).out⟩,
    fun Q R J c two => ⟨((g.full Q R J c two).mono (fun _ _ => id) p).out⟩,
    fun Q R J f two a b => ⟨((g.excess Q R J f two a b).mono (fun _ _ => id) p).out⟩⟩
instance : Throws (paid z k D y) := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
instance : Tolls (paid z k D y) y.g := tolls (E := searching z (library k D y.toPrices) y.ψ) (y := y.toPrices)
theorem finset_inj : Function.Injective (code : Finset (Party G) → Val) := fun s t e => by
  have : s.sort (· ≤ ·) = t.sort (· ≤ ·) := Inj.out e
  rw [← sort_toFinset s (· ≤ ·), this, sort_toFinset]
theorem searches (E : Library) : Searches (searching z E y.ψ) z x.B (search x y) := by
  let _ : Inj (Finset (Party G)) := ⟨finset_inj⟩
  have fee (j : ℕ) (hj : j = 14 ∨ j = 15) (u v : Val) (e : u.size ≤ x.B) (e' : v.size ≤ 2 ^ 25) :
      (searching z E y.ψ).fee j (pair u v) + 1 ≤ search x y := by
    have := Nat.mul_le_mul_left y.ψ (e'.trans (show 2 ^ 25 ≤ 2 ^ 26 by norm_num))
    rcases hj with rfl | rfl <;> (change y.ψ * v.size + u.size + 1 ≤ _; simp only [search]; omega)
  refine ⟨fun i l n a b c => ?_, fun i U l a b c => ?_⟩
  · have := ev_lent (E := searching z E y.ψ) (j := 14) (a := (i, l, n)) (r := fun a w => w = code a)
      (f := fun x : ℕ × _ × ℤ => if Spare x.2.1 x.2.2 then (z x.1).cover x.2.1 x.2.2 else none) rfl
      (fee 14 (.inl rfl) _ _ a b) rfl
    rwa [if_pos c] at this
  · have := ev_lent (E := searching z E y.ψ) (j := 15) (a := (i, U, l)) (r := fun a w => w = code a)
      (f := fun x : ℕ × _ × _ => if Near x.2.2 then (z x.1).pairs x.2.1 x.2.2 else []) rfl
      (fee 15 (.inr rfl) _ _ a b) rfl
    rwa [if_pos c] at this
end MoulinHelped.Counted.Cheaters
