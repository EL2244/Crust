import Moulin.Counted.TopTools
import MoulinMajority.Counted.Proof.Programs.LawSplit
import MoulinMajority.Counted.Proof.Programs.TopStub
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open scoped ENNReal
variable {G : Setup} {I Q α I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V' : Z' → Type} {E : Library} {δ : ℝ≥0∞}

structure Lin where (a b t z : ℕ)
def Lin.at (l : Lin) (π g ζ : ℕ) : ℕ := l.a + l.b * π + l.t * g + l.z * ζ
def Lin.add (l : Lin) (a b : ℕ) : Lin := ⟨l.a + a, l.b + b, l.t, l.z⟩
def Lin.plus (l l' : Lin) : Lin := ⟨l.a + l'.a, l.b + l'.b, l.t + l'.t, l.z + l'.z⟩
def Lin.zero : Lin := ⟨0, 0, 0, 0⟩
structure Lins where (move «show» sec ora : Lin)
def Lins.at (l : Lins) (π g ζ : ℕ) : Fees := ⟨l.move.at π g ζ, l.show.at π g ζ, l.sec.at π g ζ, l.ora.at π g ζ⟩
def Price.on (p : Price) (l : Lins) : Lin :=
  ⟨p.a + p.move * l.move.a + p.show * l.show.a + p.sec * l.sec.a + p.ora * l.ora.a,
    p.b + p.move * l.move.b + p.show * l.show.b + p.sec * l.sec.b + p.ora * l.ora.b,
    p.move * l.move.t + p.show * l.show.t + p.sec * l.sec.t + p.ora * l.ora.t,
    p.move * l.move.z + p.show * l.show.z + p.sec * l.sec.z + p.ora * l.ora.z⟩
def Prices4.on (p : Prices4) (l : Lins) : Lins := ⟨p.move.on l, p.show.on l, p.sec.on l, p.ora.on l⟩
def lift : ℕ := 2 ^ 20 + 400
def Lins.up (l : Lins) : Lins := ⟨l.move.add lift 0, l.show.add lift 0, l.sec.add lift 0, l.ora.add lift 0⟩
theorem Lin.add_at (l : Lin) (a b π g ζ : ℕ) : (l.add a b).at π g ζ = l.at π g ζ + a + b * π := by simp only [Lin.add, Lin.at]; ring
theorem Lin.plus_at (l l' : Lin) (π g ζ : ℕ) : (l.plus l').at π g ζ = l.at π g ζ + l'.at π g ζ := by simp only [Lin.plus, Lin.at]; ring
theorem Price.on_at (p : Price) (l : Lins) (π g ζ : ℕ) : (p.on l).at π g ζ = p.at π (l.at π g ζ) := by
  simp only [Price.on, Lin.at, Price.at, Lins.at]; ring
theorem Prices4.on_at (p : Prices4) (l : Lins) (π g ζ : ℕ) : (p.on l).at π g ζ = p.at π (l.at π g ζ) := by
  simp only [Prices4.on, Lins.at, Prices4.at, Price.on_at]
def Fees.up (φ : Fees) : Fees := ⟨φ.move + lift, φ.show + lift, φ.sec + lift, φ.ora + lift⟩
theorem Lins.up_at (l : Lins) (π g ζ : ℕ) : l.up.at π g ζ = (l.at π g ζ).up := by simp [Lins.up, Lins.at, Fees.up, Lin.add_at]
theorem size_cap {M : Reduction} {N : ℕ} {c : Code} (hN : N < 2 ^ 290) (hc : c.size ≤ 2 ^ 18) : (M.limited' N c).size ≤ M.size + 2 ^ 19 := by
  have := Nat.size_le.2 hN; rw [Reduction.size_limited']; omega
theorem size_cut {M : Reduction} {c c' : Code} (hc : c.size ≤ 2 ^ 14) (hc' : c'.size ≤ 2 ^ 14) : (pieces M c c').size ≤ M.size + 2 ^ 18 := by
  rw [size_pieces]; omega

def joint (n : (z : Z) → Val → V z) (n' : (z : Z') → Val → V' z) : (z : Z ⊕ Z') → Val → Two V V' z | .inl z => n z | .inr z => n' z
theorem join_onto {U : Port Q R} {U' : Port Q' R'} {m : ℕ} {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} {e' : Z' → ℕ × Val}
    {n' : (z : Z') → Val → V' z} : (ontoPort E U 64 e n).join' (ontoPort E U' m e' n') = ontoPort E U' m (Sum.elim e e') (joint n n') := by
  unfold Port.join' ontoPort; congr 1 <;> funext x <;> rcases x with _ | _ | _ <;> rfl
def Tagged (U : Port Q R) (o : Q → Bool) : Prop := ∀ x u, U.call x u → ∃ v, u = .inl v ∧ (v.fst = num 0 ↔ o x)
theorem port_tagged {call : _root_.Cost.Rep Q} {reply : (x : Q) → _root_.Cost.Rep (R x)} {o fee} : Tagged (port call reply o fee) o :=
  fun _ _ ⟨v, a, _, b⟩ => ⟨v, a, b⟩
abbrev marker : Code := .ite .fst (.num 0) (.num 1)
theorem fits_marker {U : Port Q R} {o} (h : Tagged U o) {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} :
    Fits' E (ontoPort E U 64 e n) U o marker 64 where
  below x u hc := by
    obtain ⟨v, rfl, t⟩ := h x u hc
    refine ⟨v, rfl, hc, le_rfl, fun _ _ => id, ?_⟩
    by_cases e : v.fst = num 0
    · refine ⟨4, by omega, ?_⟩
      change Prog.bind (if v.fst = num 0 then _ else _) _ = _
      rw [if_pos e, t.1 e]; rfl
    · refine ⟨3, by omega, ?_⟩
      change Prog.bind (if v.fst = num 0 then _ else _) _ = _
      rw [if_neg e, show o x = false from Bool.eq_false_iff.2 fun g => e (t.2 g)]; rfl
  own z u hc := ⟨_, hc⟩
variable {M M' : Reduction} {o : Q → Bool} {N : ℕ} {rI : _root_.Cost.Rep I} {rα : _root_.Cost.Rep α} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'} {rI'' : _root_.Cost.Rep I''}
  {rα'' : _root_.Cost.Rep α''} {start start' out out' next f β : ℕ}
theorem counted {L : Layer I R α I' R' α'} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S} {d c} {fee : Q → ℕ}
    (C : CertTo' E δ M o N L { U with fee := fee } J S rI rα rI' rα' start (fun _ => out) fun _ => next) (hN : N < 2 ^ 290)
    (hd : Refuses E U o d c) (hf : ∀ x, fee x + 2 ^ 20 + 330 ≤ U.fee x) :
    Cert' E δ (M.limited' N c) o (limited' L o N d) U J (counting' N S) rI rα rI' rα' (start + 300) (fun _ => out + 6) fun _ => next := by
  have := Nat.size_le.2 hN
  have C' : CertTo' E δ M o N L { U with fee := fun x => fee x + 2 ^ 20 } J S rI rα rI' rα' start (fun _ => out) fun _ => next :=
    ⟨C.first, fun j hj x v s t k a b c => (C.ans j hj x v s t k a b c).mono fun _ _ _ ⟨a, b, c⟩ => ⟨a, b, c.trans (Nat.le_add_right ..)⟩,
      fun j hj x v s t k a b c => (C.host j hj x v s t k a b c).mono fun _ _ _ ⟨a, k', b, c⟩ => ⟨a, k', b, by simp only at c ⊢; omega⟩,
      C.last⟩
  exact (C'.limited (d := d) (c := c) fun x v a b => (hd x v a b).le (Nat.le_add_left ..)).more (fee := U.fee)
    (fun x => by have := hf x; simp only; omega) (by omega) fun _ => le_rfl
def Upper (E : Library) (δ : ℝ≥0∞) (β : ℕ) (M : Reduction) (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α')
    (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → _root_.Cost.Rep L.σ) (rα : _root_.Cost.Rep α) (rI' : _root_.Cost.Rep I') (rα' : _root_.Cost.Rep α') (f start out next : ℕ) : Prop :=
  Cert' E δ M ByteMove.isOra L (realPort β ⟨f, 0, 0, 0⟩) J S hostKeys rα rI' rα' start (fun _ => out) fun _ => next
theorem Upper.more {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {J S f' s' o'}
    (C : Upper E δ β M L J S rα rI' rα' f start out next) (h : f ≤ f') (h' : start ≤ s') (h'' : out ≤ o') :
    Upper E δ β M L J S rα rI' rα' f' s' o' next := Cert'.more C (fee := fun _ => f') (fun _ => h) h' fun _ => h''
theorem Upper.at {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {J J' S}
    (C : Upper E δ β M L J S rα rI' rα' f start out next) (h : J = J') : Upper E δ β M L J' S rα rI' rα' f start out next := h ▸ C
def below (M M' : Reduction) : Reduction := M.comp' M' marker (.num 0)
theorem size_below (M M' : Reduction) : (below M M').size ≤ M.size + 3 * M'.size + 100 := by
  simp only [below, Reduction.comp', handler', Reduction.size, Code.size, Nat.size_zero, Nat.size_one]; omega
theorem Upper.below {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
    {U : Port Q' R'} {U' : Port Q'' R''} {o' e n e' n' m S S' next'}
    (C : Upper E δ β M L (ontoPort E U 64 e n) S rα rI' rα' f start out next)
    (C' : Cert' E δ M' o' L' U (ontoPort E U' m e' n') S' rI' rα' rI'' rα'' start' (fun _ => out') fun _ => next')
    (tag : Tagged U o') (ho : out' ≤ next) :
    Upper E δ β (Programs.below M M') (L.comp L') (ontoPort E U' m (Sum.elim e e') (joint n n')) (twice' S S') rα rI'' rα'' (f + 21)
      (start + start' + 12) (out + 12) next' :=
  (Cert'.comp C (C'.more (fee := U.fee) (out' := fun _ => next) (fun _ => le_rfl) le_rfl fun _ => ho) (fits_marker tag)
    fun x v s t k hx hc _ => absurd hx hc.2.1).at join_onto
end MoulinMajority.Counted.Programs
