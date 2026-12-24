import Graupel.Keygen.Joins.Statement.Counts
import Graupel.Keygen.Links.Proof.CommitteesFull
import MoulinUnaided.Proof.WireKeys.Streams
/-! # Counts on all paths, through the layers of a later game -/
noncomputable section
namespace Graupel.Keygen.Joins.Paths
open Classical Function Common Common.Threshold
open Links.Counts (Full Weighs)
variable {Q Q' O D α β : Type} {R : Q → Type} {R' : Q' → Type} {RO : O → Type} {k n : ℕ}

abbrev All (p : Prog Q R β) (n : ℕ) : Prop := p.Calls (fun _ => true) n
theorem one (x : Q) : All (call x : Prog Q R _) 1 := .call_one x
theorem All.via {p : Prog Q R β} {g : (x : Q) → Prog Q' R' (R x)} (h : All p n) (hg : ∀ x, All (g x) 1) : All (p.via g) n :=
  (Prog.Calls.via (k := 1) hg h).mono (one_mul n).le
theorem All.serve {σ : Type} {p : Prog Q R β} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : All p n) (hg : ∀ x s, All (g x s) 1) (s) :
    All (p.serve g s) n := (Prog.Calls.serve (k := 1) hg h s).mono (one_mul n).le
/-- Code whose draws can give every value, under primitives that cost no more than their weights. -/
theorem coded {w : Q → ℕ} {p : Prog Q R β} {g : (x : Q) → Prog Q' R' (R x)} (f : Full p) (h : Weighs w p n) (hg : ∀ x, All (g x) (w x)) :
    All (p.via g) n := by
  induction p generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (f b).2 (h b (f b).1)
  | ask x k ih => exact (hg x).bind_le (fun r => ih r (f r) (h.2 r)) (by have := h.1; omega)
theorem served {σ : Type} {w : Q → ℕ} {p : Prog Q R β} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (f : Full p) (h : Weighs w p n)
    (hg : ∀ x s, All (g x s) (w x)) (s) : All (p.serve g s) n := by
  induction p generalizing n s with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (f b).2 (h b (f b).1) s
  | ask x k ih => exact (hg x s).bind_le (fun r => ih r.1 (f r.1) (h.2 r.1) r.2) (by have := h.1; omega)

variable {F : Later O RO D α}
theorem kept (ρ : Routing O RO) (hρ : ∀ z, All (ρ.route z) 1) {p : Prog O RO β} (h : All p n) (t) :
    All ((p.via ρ.route).serve (keeps ρ.ν) t) n := by
  refine (h.via hρ).serve (fun x t => ?_) t
  rcases x with x | z
  · exact (one x).map
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ => trivial]
theorem over_moves {ρ : Routing O RO} (hρ : ∀ z, All (ρ.route z) 1) (h : F.Moves k) : (F.over ρ).Moves k :=
  fun x s => (kept ρ hρ (h x s.1) s.2).map
theorem over_ends {ρ : Routing O RO} (hρ : ∀ z, All (ρ.route z) 1) (h : F.Ends k) : (F.over ρ).Ends k :=
  fun a s => (kept ρ hρ (h a s.1) s.2).map
theorem drawn_moves {μ} (h : F.Moves k) : (F.drawn μ).Moves k := fun x _ b => (h x b).bind_le (b := 0) (fun _ => trivial) le_rfl
theorem drawn_ends {μ} (h : F.Ends k) : (F.drawn μ).Ends k := fun a _ b => h a b

section
variable {τ : Types} {S : Scheme τ O RO} (M : Model S)
theorem step_calls (none : S.Ask → False) {i r x} (h : ∀ c s, All (S.step i r x c s) k) (g) : All (M.answer (.step i r x) g) k := by
  refine .ite (fun c => ((h c _).serve (fun y _ => ?_) _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
  rcases y with y | y; exacts [(one y).map, (none y).elim]
theorem held_step (W : OnRequest.Rule S) (h : ∀ i r x c s, All (S.step i r x c s) k) (i r x c s) : All (W.scheme.step i r x c s) k := by
  dsimp only; split; exacts [(h ..).map, trivial]
variable (h : ∀ pub key msg σ, All (S.verify pub key msg σ) k)
include h
theorem valid_calls (w level f) : All (M.valid w level f) k := (h ..).bind_le (b := 0) (fun _ => trivial) le_rfl
theorem forged_calls (level P f g) : All (M.forged level P f g) k := (valid_calls M h ..).bind_le (b := 0) (fun _ => trivial) le_rfl
theorem more_calls (finished y g) (l : y.2.2.length ≤ n) : All (M.oneMore finished y g) (k * n) :=
  (MoulinUnaided.WireKeys.calls_mapM (fun _ => h ..) _).bind_le (b := 0) (fun _ => trivial) (by rw [mul_comm k]; exact Nat.mul_le_mul_right _ l)
end

section
open Turns.Keys (terms)
variable {E : Evaluator} {Aux Mark X Y : Type} {S : Scheme (terms Aux Mark) O RO} {P : Joins.Form E S X Y α} {l : Option ℕ}
/-- The counts of a form on its own oracles. -/
structure Cheap (P : Joins.Form E S X Y α) (l : Option ℕ) : Prop where
  none : S.Ask → False
  route : ∀ z, All (P.oracles.route z) 1
  down : ∀ z, All (P.oracles.down z) 1
  step : ∀ i r x c s, All (S.step i r x c s) 8960
  win : ∀ j ∈ l, ∀ y a g, All (P.win y (P.out a) g) j
theorem Cheap.held (h : Cheap P l) (W : OnRequest.Rule S) : Cheap (P.held W) l :=
  ⟨h.none, h.route, h.down, held_step W h.step, fun j m _ _ _ => h.win j m ..⟩
theorem Cheap.light (h : Cheap P l) (T N C c) : P.Light T N C c l := fun D => by
  have a : (P.signing T N C c D).Moves 8960 := by
    rintro (⟨i, r, x⟩ | z) ⟨u, g, y⟩
    exacts [.ite (step_calls _ h.none (h.step i r x) g).map trivial, (h.down z).map]
  have b j (m : j ∈ l) : (P.signing T N C c D).Ends j := fun _ _ => (h.win j m ..).map
  exact ⟨over_moves h.route a, fun j m => over_ends h.route (b j m), a, b⟩
end
end Graupel.Keygen.Joins.Paths
