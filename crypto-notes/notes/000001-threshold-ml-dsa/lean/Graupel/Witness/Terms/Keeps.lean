import Graupel.Witness.RunBase
/-! # Graupel: facts that hold on each path of a program that makes allowed calls and gets allowed answers -/
noncomputable section
namespace Graupel.Control
open Classical Function Common
variable {Q Q' Z I I' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The calls that a program may make, and the answers that it may get. -/
structure Rule (R : Q → Type) where (may : Q → Prop) (gets : (x : Q) → R x → Prop)
/-- All calls and all answers. -/
def Rule.free : Rule R := ⟨fun _ => True, fun _ _ => True⟩
/-- The rule r beside a private oracle that answers by g. -/
def Rule.beside (r : Rule R) (g : (z : Z) → V z) : Rule (Two R V) :=
  ⟨Sum.elim r.may fun _ => True, fun | .inl x, y => r.gets x y | .inr z, y => y = g z⟩
/-- The program makes allowed calls alone, and each result after allowed answers meets P. -/
def Keeps (r : Rule R) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∀ b ∈ p.support, Keeps r (k b) P
  | .ask x k, P => r.may x ∧ ∀ y, r.gets x y → Keeps r (k y) P
variable {r : Rule R} {r' : Rule R'} {P P' : α → Prop}
theorem Keeps.mono {p : Prog Q R α} (h : Keeps r p P) (l : ∀ a, P a → P' a) : Keeps r p P' := by
  induction p with
  | ret a => exact l a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ⟨h.1, fun y u => ih y (h.2 y u)⟩
theorem Keeps.bind {p : Prog Q R α} {f : α → Prog Q R β} {P' : β → Prop} (h : Keeps r p P) (h' : ∀ a, P a → Keeps r (f a) P') :
    Keeps r (p >>= f) P' := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ⟨h.1, fun y u => ih y (h.2 y u)⟩
theorem Keeps.map {p : Prog Q R α} {f : α → β} {P' : β → Prop} (h : Keeps r p fun a => P' (f a)) : Keeps r (f <$> p) P' :=
  h.bind fun _ u => u
theorem keeps_call {x : Q} (h : r.may x) : Keeps r (call x : Prog Q R _) (r.gets x) := ⟨h, fun _ u => u⟩
theorem keeps_sample {p : PMF α} : Keeps r (sample p : Prog Q R α) (· ∈ p.support) := fun _ m => m
theorem keeps_all (all : ∀ x, r.may x) (p : Prog Q R α) : Keeps r p fun _ => True := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨all z, fun y _ => ih y⟩
theorem Keeps.via {p : Prog Q R α} {f : (x : Q) → Prog Q' R' (R x)} (hf : ∀ x, r.may x → Keeps r' (f x) (r.gets x))
    (h : Keeps r p P) : Keeps r' (p.via f) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact Keeps.bind (p := f z) (hf z h.1) fun y u => ih y (h.2 y u)
theorem Sure.keeps {g : (z : Z) → V z} {p : Prog Z V α} {f : (z : Z) → Prog Q R (V z)} (hf : ∀ z, Keeps r (f z) (· = g z))
    (h : Sure g p P) : Keeps r (p.via f) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact Keeps.bind (p := f z) (hf z) fun _ e => e ▸ ih _ h
theorem Keeps.serve {p : Prog Q R α} {f : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → Prop}
    (hf : ∀ x s, r.may x → J s → Keeps r' (f x s) fun y => r.gets x y.1 ∧ J y.2) (h : Keeps r p P) {s : σ} (j : J s) :
    Keeps r' (p.serve f s) fun y => P y.1 ∧ J y.2 := by
  induction p generalizing s with
  | ret a => exact ⟨h, j⟩
  | draw q k ih => exact fun b m => ih b (h b m) j
  | ask z k ih => exact Keeps.bind (p := f z s) (hf z s h.1 j) fun y u => ih y.1 (h.2 y.1 u.1) u.2
theorem keeps_private (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (t : (z : Z) → Option (V z))
    (h : ∀ g, (∀ z, ∀ v ∈ t z, g z = v) → Keeps (r.beside g) p P) : Keeps r (p.serve (keeps ν) t) fun y => P y.1 := by
  induction p generalizing t with
  | ret a => exact h (fun z => (t z).getD (ν z).support_nonempty.some) fun z v e => by simp [Option.mem_def.1 e]
  | draw q k ih => exact fun b m => ih b t fun g c => h g c b m
  | ask z k ih =>
    rcases z with x | z
    · exact ⟨(h (fun z => (t z).getD (ν z).support_nonempty.some) fun z v e => by simp [Option.mem_def.1 e]).1,
        fun y u => ih y t fun g c => (h g c).2 y u⟩
    · refine Keeps.bind (p := keeps ν (.inr z) t) (P := fun y : V z × ((z : Z) → Option (V z)) => ∀ g : (z : Z) → V z,
        (∀ z, ∀ v ∈ y.2 z, g z = v) → y.1 = g z ∧ ∀ z, ∀ v ∈ t z, g z = v) ?_ fun y u => ih y.1 y.2 fun g c => have w := u g c; (h g w.2).2 _ w.1
      simp only [keeps]
      split
      · rename_i u e
        exact fun g c => ⟨(c z _ e).symm, c⟩
      · rename_i e
        refine fun u _ g c => ⟨(c z _ (by simp)).symm, fun y w i => c y w ?_⟩
        rcases eq_or_ne y z with rfl | ne
        · rw [e] at i; cases i
        · show w ∈ update t z (some u) y
          rwa [update_of_ne ne]
/-- A layer around a program: the first step gives a rule for the program, a claim on its result and a claim on the state. -/
theorem Layer.keeps (L : Layer I R α I' R' α') {A : I → Prog Q R α} {i : I'} {P' : α' → Prop}
    (h : ∀ g, Keeps (r'.beside g) (L.first i) fun y => ∃ (r : Rule R) (P : α → Prop) (J : L.σ → Prop), Keeps r (A y.1) P ∧ J y.2 ∧
      (∀ x s, r.may x → J s → Keeps (r'.beside g) (L.host x s) fun y => r.gets x y.1 ∧ J y.2) ∧
      ∀ a s, P a → J s → Keeps (r'.beside g) (L.last a s) P') : Keeps r' (L.run A i) P' :=
  Keeps.map (keeps_private L.ν _ _ fun g _ => (h g).bind fun _ ⟨_, _, _, a, j, host, last⟩ =>
    (a.serve host j).bind fun _ u => last _ _ u.1 u.2)
theorem fixed_support {p : Closed α} (h : Keeps .free p P) : ∀ a ∈ (fixed (fun _ => ()) p).support, P a := by
  induction p with
  | ret a => exact fun _ m => (PMF.mem_support_pure_iff _ _).1 m ▸ h
  | draw q k ih =>
    intro a m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ih b (h b hb) a m
  | ask z k ih => exact z.elim
theorem odds_one {p : Closed Bool} (h : Keeps .free p (· = true)) : odds p = 1 := by
  rw [odds, (PMF.apply_eq_one_iff _ _).2 ((Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1
    fun a m => fixed_support h a m), ENNReal.toReal_one]
theorem odds_zero {p : Closed Bool} (h : Keeps .free p (· = false)) : odds p = 0 := by
  rw [odds, (PMF.apply_eq_zero_iff _ _).2 fun m => by simpa using fixed_support h _ m, ENNReal.toReal_zero]
/-- A program that always says true wins each game that returns its verdict. -/
theorem chance_true (Γ : Game Unit R Bool) (last : ∀ b s, Γ.last b s = .ret b) {D : Prog Q R Bool}
    (h : Keeps .free D (· = true)) : Γ.chance (fun _ => D) = 1 :=
  have all g : ∀ x, ((Rule.free (R := Nothing)).beside (V := Γ.V) g).may x := by rintro (_ | _) <;> trivial
  odds_one (Layer.keeps Γ fun g => (keeps_all (all g) _).mono fun _ _ => ⟨.free, _, fun _ => True, h, trivial,
    fun _ _ _ _ => (keeps_all (all g) _).mono fun _ _ => ⟨trivial, trivial⟩, fun _ _ e _ => by rw [last]; exact e⟩)
end Graupel.Control
