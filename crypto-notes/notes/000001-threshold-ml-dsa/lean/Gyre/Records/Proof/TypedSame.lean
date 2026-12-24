import Gyre.Records.Statement.TypedGivers
import Gyre.Keyed.Proof.Walk
import Common.Tools.Coupled
/-! # The marked parties without their mark, and that the mark stays -/
noncomputable section
namespace Gyre.Records.Typed.Givers
open Common Classical
open Gyre.Engine (Setup Suite)
open Gyre.Reshare (pick)
open Gyre.Keyed (Digest Path)

theorem same : Same := by
  intro p π _ enc mat Γ H E pub x ⟨s, m⟩
  have plain (x) : (fun y => (y.1, y.2.1)) <$> ((fun y => (y.1, y.2, m)) <$> answer enc mat Γ H E pub x s) = answer enc mat Γ H E pub x s := by
    rw [Functor.map_map]; exact id_map _
  rcases x with x | mv
  · exact plain _
  cases mv
  case receive =>
    simp only [marked, answer, drive, _root_.map_bind]
    refine bind_congr fun a => ?_
    cases a
    · rfl
    simp only [_root_.map_bind]
    refine bind_congr fun got => ?_
    cases pick _ _ _
    · rfl
    · simp only [Functor.map_map]
  all_goals exact plain _
/-- A coupling may know that both values can occur. -/
theorem coupled_support {α β : Type} {Rel : α → β → Prop} {k ε} {l : PMF α} {l' : PMF β} (c : Coupled Rel k ε l l') :
    Coupled (fun a b => Rel a b ∧ a ∈ l.support ∧ b ∈ l'.support) k ε l l' := fun F F' top h => by
  have := c (fun a => if a ∈ l.support then F a else 0) (fun b => if b ∈ l'.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [top a, zero_le_one]) fun a b r => by
      split_ifs with u v
      exacts [h a b ⟨r, u, v⟩, le_top, bot_le, bot_le]
  rwa [mean_congr l fun a ha => if_pos ha, mean_congr l' fun a ha => if_pos ha] at this
variable {p : Setup} {α σ : Type} {π : Primitives} [Inhabited π.kem.EK] {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {enc : Use × Digest → Bytes} {pub : Public p.N π} {s : State p π × Prop}
theorem serve_same (c : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (s : State p π × Prop) :
    (fun y => (y.1, y.2.1)) <$> c.serve (marked enc mat Γ H E pub) s = c.serve (answer enc mat Γ H E pub) s.1 :=
  serve_abs Prod.fst (same p π enc mat Γ H E pub) c s
theorem path_marked {ok ans x} {post : Two In.Out (fun _ => Sent p π) x × State p π → Prop} (h : Path ok ans post (answer enc mat Γ H E pub x s.1)) :
    Path ok ans (fun y : Two In.Out (fun _ => Sent p π) x × State p π × Prop => post (y.1, y.2.1)) (marked enc mat Γ H E pub x s) := Path.map_iff.1 (same p π enc mat Γ H E pub x s ▸ h)
theorem marked_stays (h : s.2) (x) : Path (fun _ => True) (fun _ _ => True) (·.2.2) (marked enc mat Γ H E pub x s) := by
  have any {β : Type} (c : Code p π β) : Path (fun _ => True) (fun _ _ => True) (fun _ => True) c := by
    induction c with
    | ret => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨trivial, fun r _ => ih r⟩
  obtain ⟨s, m⟩ := s
  have plain (x) : Path (fun _ => True) (fun _ _ => True) (·.2.2) ((fun y => (y.1, y.2, m)) <$> answer enc mat Γ H E pub x s) := (any _).map fun _ _ => h
  rcases x with x | mv
  · exact plain _
  cases mv
  case receive =>
    simp only [marked]
    refine (any _).bind fun a _ => ?_
    cases a
    · exact h
    refine (any _).bind fun got _ => ?_
    split
    exacts [(any _).map fun _ _ => .inl h, Or.inl h]
  all_goals exact plain _
theorem serve_stays (g : (x : Service p.N π ⊕ In p π) → σ → PMF (Two Service.Reply In.Out x × σ))
    (c : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (h : s.2) (b) :
    ∀ r ∈ (lawWith g (c.serve (marked enc mat Γ H E pub) s) b).support, r.1.2.2 :=
  lawWith_serve_inv (Inv := fun t _ => t.2) (fun x _ _ k r hr =>
    ((marked_stays k x).holds (Inv := fun _ => True) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) trivial r hr).1) c h
end Gyre.Records.Typed.Givers
