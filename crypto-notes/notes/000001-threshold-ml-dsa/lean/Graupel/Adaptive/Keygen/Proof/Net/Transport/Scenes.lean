import Graupel.Adaptive.Keygen.Proof.Net.Transport.Names
/-! # The maps and tests of a party in two setups -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Crs Scene Field Part Relation Slot Coin1 Coin2 Form FirstDraws O Var Got shownSide nth rounded Θ Γ)
open Graupel.Keygen.Program (layout)
variable {N : ℕ} {C : Finset Party}
attribute [local irreducible] Moulin.Engine.pos Moulin.Engine.cen Moulin.Engine.upload rounded Moulin.Engine.strand Moulin.Engine.low

/-- The parts of a scene that a run of key generation fills. -/
structure Known (N : ℕ) (C : Finset Party) where
  (s : Crs (setup N C)) (V : Field (setup N C) → O) (c1 : Coin1 (setup N C)) (c2 : Coin2) (lane : Fin 3 → Form × Moulin.Fp)
namespace Known
variable (X : Known N C)
/-- The scene in the setup with the set C, and the same scene in the setup with no such set. -/
def right : Scene (setup N C) := ⟨X.s, task _, layout (task _), X.V, X.c1, X.c2, X.lane⟩
def left : Scene (Base N) := ⟨string X.s, task _, layout (task _), X.V ∘ field, fun r k => X.c1 r (column k), X.c2, X.lane⟩
variable (w z : Part (setup N C) → O) (v : Slot (setup N C) → O) (B : Field (setup N C) → O) (γ : O)
theorem T_eq : X.left.T = X.right.T := rfl
theorem has (i) (s : Slot (Base N)) : X.left.Has i s ↔ X.right.Has i (slot s) := by cases s <;> exact Iff.rfl
theorem entry (r) (s : Slot (Base N)) : X.left.entry r s = X.right.entry r (slot s) := by cases s <;> rfl
theorem sum_has (i) (f : Slot (setup N C) → O) : ∑ s with X.left.Has i s, f (slot s) = ∑ s with X.right.Has i s, f s :=
  sum_equiv (slotE N ∅ C) (fun s => by simp only [mem_filter, mem_univ, true_and]; exact X.has i s) fun _ _ => rfl
theorem proj : X.left.proj (v ∘ slot) = X.right.proj v := funext₂ fun i r =>
  sum_equiv (slotE N ∅ C) (fun s => by simp only [mem_filter, mem_univ, true_and]; exact X.has i s) fun s _ => by
    rw [X.entry]; rfl
theorem proj_of {u : Slot (Base N) → O} {v} (e : ∀ s, u s = v (slot s)) : X.left.proj u = X.right.proj v :=
  (funext e : u = v ∘ slot) ▸ X.proj v
theorem weigh : X.left.weigh = X.right.weigh := rfl
theorem J_eq : X.left.J = X.right.J := rfl
theorem xi (c ym sk lk) : X.left.Ξ c ym (v ∘ slot) sk lk = X.right.Ξ c ym v sk lk := by
  unfold Scene.Ξ
  refine ite_congr rfl (fun _ => congrArg₂ (· + ·) rfl ?_) fun _ => rfl
  simp only [X.entry]
  exact X.sum_has _ fun s => Moulin.Engine.lift (fun n => ∑ r : Fin 256, X.right.η c r * X.right.entry r s n) (v s)
theorem hide : X.left.hide (w ∘ part) = X.right.hide w := rfl
theorem plain (l : Relation (Base N)) : X.left.plain (w ∘ part) l = X.right.plain w (relation l) := by cases l <;> rfl
theorem secret : X.left.secret (w ∘ part) = X.right.secret w ∘ slot := funext fun s => by cases s <;> rfl
theorem shown : shownSide (G := Base N) (B ∘ field) = shownSide B ∘ slot := funext fun s => by cases s <;> rfl
theorem map (l : Relation (Base N)) : X.left.map (w ∘ part) l = X.right.map w (relation l) := by
  cases l
  case cl c => exact congrArg (· - _) ((congrArg (X.left.Ξ c _ · _ _) (X.secret w)).trans (X.xi ..))
  all_goals rfl
theorem map_eq : X.left.map (w ∘ part) = X.right.map w ∘ relation := funext (X.map w)
theorem b_eq (l : Relation (Base N)) : X.left.b (B ∘ field) l = X.right.b B (relation l) := by
  cases l
  case cl c =>
    exact congrArg (_ - ·) (ite_congr rfl (fun _ => (congrArg (X.left.Ξ c _ · _ _) (shown B)).trans (X.xi ..)) fun _ => rfl)
  all_goals rfl
theorem mod_eq (l : Relation (Base N)) : l.mod = (relation (C' := C) l).mod := by cases l <;> rfl
theorem err (l : Relation (Base N)) : X.left.err γ (B ∘ field) (z ∘ part) l = X.right.err γ B z (relation l) := by
  unfold Scene.err
  rw [X.b_eq, X.map, mod_eq (C := C)]
  rfl
theorem err_of {y : Part (Base N) → O} (e : ∀ p, y p = z (part p)) (l : Relation (Base N)) :
    X.left.err γ X.left.V y l = X.right.err γ X.right.V z (relation l) := (funext e : y = z ∘ part) ▸ X.err z X.V γ l
theorem digits_of {y : Part (Base N) → O} (e : ∀ p, y p = z (part p)) (a : ℕ) :
    nth (fun g => rounded Θ (X.left.err γ X.left.V y (.ub g))) a = nth (fun g => rounded Θ (X.right.err γ X.right.V z (.ub g))) a :=
  congrArg (nth · a) (funext fun _ => congrArg (rounded Θ) (X.err_of z γ e _))
theorem answer_sk : X.left.answer γ .sk = X.right.answer γ .sk :=
  sum_congr rfl fun _ _ => congrArg (_ * ·) (X.digits_of _ γ (fun p => by cases p <;> rfl) _)
theorem answer_uk : X.left.answer γ .uk = X.right.answer γ .uk :=
  sum_congr rfl fun _ _ => congrArg (_ * ·) (X.digits_of _ γ (fun p => by cases p <;> rfl) _)
theorem answer_cn (g) : X.left.answer γ (.cn g) = X.right.answer γ (.cn g) :=
  congrArg (rounded Θ) (X.err_of _ γ (fun p => by cases p <;> rfl) _)
theorem answer_lk (r) : X.left.answer γ (.lk r) = X.right.answer γ (.lk r) :=
  congrArg (rounded Γ) (X.err_of _ γ (fun p => by
    cases p
    exacts [X.answer_sk γ, X.answer_uk γ, rfl, rfl, X.answer_cn γ _, rfl]) _)
theorem answer_at (p : Part (Base N)) : X.left.answer γ p = X.right.answer γ (part p) := by
  cases p
  exacts [X.answer_sk γ, X.answer_uk γ, rfl, rfl, X.answer_cn γ _, X.answer_lk γ _]
theorem answer : X.left.answer γ = X.right.answer γ ∘ part := funext (X.answer_at γ)
theorem e1 : X.left.E1 ↔ X.right.E1 := Iff.rfl
theorem binds (P T) : X.left.Binds P T γ (B ∘ field) (z ∘ part) ↔ X.right.Binds P T γ B z := by
  unfold Scene.Binds
  simp only [X.err]
  exact Iff.rfl
theorem e5 : X.left.E5 γ ↔ X.right.E5 γ := by
  refine and_congr (X.answer γ ▸ X.binds _ X.V γ ..) (and_congr (forall_congr' fun c => ?_) (forall_congr' fun r => ?_))
  · rw [X.err_of _ γ (X.answer_at γ)]; exact Iff.rfl
  · rw [X.err_of _ γ (X.answer_at γ), X.answer_lk]; exact Iff.rfl
theorem e6 (pr) : X.left.E6 pr ↔ X.right.E6 pr := Iff.rfl
theorem e7 : X.left.E7 ↔ X.right.E7 := Iff.rfl
theorem share (j σ) : X.left.share j σ = X.right.share j σ := rfl
theorem third (j y) : X.left.third j y = X.right.third j y := rfl
theorem dealing (j σ lo) : X.right.dealing j σ lo = 0 := rfl
theorem back (j) {r : Got (Base N)} {r' : Got (setup N C)} (e : r'.held = r.held) : X.left.back j r = X.right.back j r' := by
  funext x; unfold Scene.back; rw [e]; rfl
end Known
/-- The first draws in the setup with no corrupt set. -/
def drawsDown (x : FirstDraws (setup N C)) : FirstDraws (Base N) :=
  ⟨x.w ∘ part, x.e ∘ relation, x.nz, x.e0, x.e1, x.ym, x.cu, x.gm, x.loose⟩
theorem Known.phase (X : Known N C) (x : FirstDraws (setup N C)) : X.left.phase (drawsDown x) = X.right.phase x := rfl
theorem Known.first_at (X : Known N C) (x : FirstDraws (setup N C)) (f : Field (Base N)) :
    X.left.first (drawsDown x) 0 f = X.right.first x 0 (field f) := by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem Known.first (X : Known N C) (x : FirstDraws (setup N C)) : X.left.first (drawsDown x) = X.right.first x ∘ field :=
  funext (X.first_at x)
theorem step_field (f : Field (Base N)) : (field (C' := C) f).step = f.step := by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem stride_field (f : Field (Base N)) : (field (C' := C) f).stride = f.stride := by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _) <;> rfl
theorem of_field (j : Seat N) (f : Field (Base N)) : (field (C' := C) f).Of j ↔ f.Of j := by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _) <;> exact Iff.rfl
end Graupel.Adaptive.Keygen.Net
