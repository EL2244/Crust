import ExactSeeds.Robust.Proof.Base
import ExactSeeds.SlotRuns.Proof.VaultFront
/-! The order of acts over two sides that run alike under two hosts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open RobustTools (Checks)
open SlotRuns.Proof (Mirrors)
open SlotRuns.Proof.Mirrors (ret seq maps draw cases fold)

variable {Q Q' σ σ' α : Type} {R : Q → Type} {R' : Q' → Type}
  {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → σ' → PMF (R' x × σ')} {abs : σ → σ'}

/-- One program whose calls go to programs that run alike. -/
theorem mirrors_via {Q₀ : Type} {R₀ : Q₀ → Type} {k : (x : Q₀) → Prog Q R (R₀ x)} {k' : (x : Q₀) → Prog Q' R' (R₀ x)}
    (a : ∀ x, Mirrors h h' abs (k x) (k' x)) (p : Prog Q₀ R₀ α) : Mirrors h h' abs (p.via k) (p.via k') := by
  induction p with
  | ret b => exact ret _
  | draw l f ih => exact seq (draw l) ih
  | ask x f ih => exact seq (a x) ih

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {τ Q₀ : Type} {R₀ : Q₀ → Type}
/-- The message of an account over calls and draws that run alike. -/
theorem mirrors_talk (S : G.accounts.Statement) {o : ℕ → G.Dg → G.accounts.Part → Prog Q R (G.Dg × G.accounts.Coins)}
    {o' : ℕ → G.Dg → G.accounts.Part → Prog Q' R' (G.Dg × G.accounts.Coins)} (eo : ∀ r g e, Mirrors h h' abs (o r g e) (o' r g e))
    {d : G.accounts.Talk → Prog Q R G.accounts.Part} {d' : G.accounts.Talk → Prog Q' R' G.accounts.Part}
    (ed : ∀ t, Mirrors h h' abs (d t) (d' t)) (n : ℕ) (g t) : Mirrors h h' abs (Checks.talk S o d n g t) (Checks.talk S o' d' n g t) := by
  induction n generalizing g t with
  | zero => exact ret _
  | succ n ih => exact seq (ed t) fun e => seq (eo _ _ _) fun a => cases (ret _) (ih _ _)

/-- Two sides that run alike. -/
structure MirrorSides (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ' → PMF (R' x × σ')) (abs : σ → σ') (d : G.Side ρ Q R τ)
    (d' : G.Side ρ Q' R' τ) : Prop where
  rules : ∀ y x, Mirrors h h' abs (d.rules y x) (d'.rules y x)
  sends : ∀ m i u y x, Mirrors h h' abs (d.sends m i u y x) (d'.sends m i u y x)
  commits : ∀ m i u y x, Mirrors h h' abs (d.commits m i u y x) (d'.commits m i u y x)
  reveals : ∀ i g y x, Mirrors h h' abs (d.reveals i g y x) (d'.reveals i g y x)
  passes : ∀ i g y x, Mirrors h h' abs (d.passes i g y x) (d'.passes i g y x)
  proves : ∀ m i g y x, Mirrors h h' abs (d.proves m i g y x) (d'.proves m i g y x)
  answers : ∀ m i y g x, Mirrors h h' abs (d.answers m i y g x) (d'.answers m i y g x)

namespace MirrorSides
variable {d : G.Side ρ Q R τ} {d' : G.Side ρ Q' R' τ} (e : MirrorSides h h' abs d d')
include e
theorem closes (m i au n x) : Mirrors h h' abs (closes d m i au n x) (closes d' m i au n x) :=
  maps _ (cases (ret _) (maps _ (e.rules _ _)))
theorem speaks (pk : Online.Key) (m i n u l root x) :
    Mirrors h h' abs (speaks pk d m i n u l root x) (speaks pk d' m i n u l root x) := by
  unfold Engine.speaks
  refine seq (e.sends _ _ _ _ _) fun ⟨y, x⟩ => cases (seq (e.reveals _ _ _ _) fun ⟨a, x⟩ => ?_) (seq ?_ fun ⟨_, _⟩ => ret _)
  · cases a
    · exact e.closes _ _ _ _ _
    · exact ret _
  · cases u.check pk.2
    · exact ret _
    · exact e.commits _ _ _ _ _
variable {o : (z : G.Hash) → Prog Q R z.Ans} {o' : (z : G.Hash) → Prog Q' R' z.Ans} (eo : ∀ z, Mirrors h h' abs (o z) (o' z))
  (H : Bytes → Out) (pk : Online.Key)
include eo
theorem takes (m i n u q root x) : Mirrors h h' abs (takes o (fun y => pure (H y)) pk d m i n u q root x)
    (takes o' (fun y => pure (H y)) pk d' m i n u q root x) := by
  have ch (r : Request Γ) (v) : Mirrors h h' abs (challenges (fun y => pure (H y)) pk r v) (challenges (fun y => pure (H y)) pk r v) := by
    rw [challenges_eq (H := H) pk (fun _ => rfl), challenges_eq (H := H) pk (fun _ => rfl)]
    exact ret _
  unfold Engine.takes
  refine seq (eo _) fun y => cases (e.closes _ _ _ _ _) ?_
  cases u.task
  · exact seq (ch _ _) fun c => cases (e.closes _ _ _ _ _) (seq (fold (fun s z => e.rules (.reply i n z) s.2) _ _) fun ⟨_, _⟩ =>
      cases (ret _) (e.speaks pk _ _ _ _ _ _ _))
  · exact cases (e.closes _ _ _ _ _) (e.speaks pk _ _ _ _ _ _ _)

theorem front {up : (y : Q₀) → Prog Q R (R₀ y)} {up' : (y : Q₀) → Prog Q' R' (R₀ y)} (eu : ∀ y, Mirrors h h' abs (up y) (up' y)) (x s) :
    Mirrors h h' abs (Engine.front up o (fun y => pure (H y)) pk d x s) (Engine.front up' o' (fun y => pure (H y)) pk d' x s) := by
  obtain ⟨m, t⟩ := s
  rcases x with (y | z) | x
  · exact maps _ (eu y)
  · exact maps _ (eo z)
  rcases x with ⟨k, key⟩ | y | y | g | ⟨i, b, pass, pts⟩ | ⟨i, r, l⟩ | ⟨i, l⟩ | ⟨i, au, n, q, root, y⟩ | ⟨j, l⟩ | ⟨l, y⟩
  · exact cases (ret _) (ret _)
  · cases y <;> first | exact ret _ | exact maps _ (e.rules _ _)
  · exact cases (ret _) (maps _ (draw _))
  · simp only [Engine.front]
    cases m.offers g with
    | none => exact ret _
    | some y => exact seq (e.rules _ _) fun ⟨a, x⟩ => by cases a <;> exact ret _
  · exact seq (e.rules _ _) fun ⟨a, x⟩ => by cases a <;> exact ret _
  · refine cases (seq (e.rules _ _) fun ⟨a, x⟩ => ?_) (ret _)
    cases a <;> first | exact ret _ | exact seq (eo _) fun _ => e.speaks pk _ _ _ _ _ _ _
  · simp only [Engine.front]
    split
    · refine seq (e.rules _ _) fun ⟨a, x⟩ => ?_
      cases a <;> first | exact ret _ | exact seq (eo _) fun _ => e.speaks pk _ _ _ _ _ _ _
    · exact ret _
  · simp only [Engine.front]
    rcases (m.tasks au i)[n]? with _ | _ | u
    · exact ret _
    · exact ret _
    refine cases (seq ?_ fun ⟨_, _⟩ => cases (e.closes _ _ _ _ _) (cases (ret _) (e.takes eo H pk _ _ _ _ _ _ _)))
      (e.takes eo H pk _ _ _ _ _ _ _)
    cases y
    · exact ret _
    · exact e.passes _ _ _ _
  · simp only [Engine.front]
    refine cases (seq (eo _) fun st => ?_) (ret _)
    cases m.proved j st
    · refine seq (e.proves _ _ _ _ _) fun ⟨a, x⟩ => ?_
      cases a
      · exact ret _
      · exact seq (eo _) fun _ => ret _
    · exact ret _
  · exact cases (seq (eo _) fun _ => cases (maps _ (e.answers _ _ _ _ _)) (ret _)) (ret _)
end MirrorSides
end ExactSeeds.Robust.Proof
