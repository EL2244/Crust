import Refine.PingoHelped.Statement.Traces
import Refine.PingoHelped.Witness.Replies
/-! # A sequence of calls that binds a block -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Glaze (Runs)
open Refine.Pingo.Witness (Turns)

/-- The calls of l return in turn from the state p with their marks, and leave the state q. -/
inductive Leads [glaze_helped.Ext] : glaze_helped.session.Pool → List (Move × Bool) → glaze_helped.session.Pool → Prop
  | nil (p) : Leads p [] p
  | cons {c p r p' l q} : Move.run c p r p' → Leads p' l q → Leads p ((c, r) :: l) q
theorem Leads.plays [glaze_helped.Ext] {p l q m} (h : Leads p l q) (t : Plays Move.run q m) : Plays Move.run p (l ++ m) := by
  induction h with
  | nil => exact t
  | cons e _ ih => exact .cons e (ih t)
theorem said {α ρ : Type} {x : Result (core.result.Result α Abort × ρ)} {y p} (h : x = .ok (.Ok y, p)) : marked x true p := ⟨_, h, rfl⟩
/-- The premises of Traces hold together with a sequence of calls of the code from name on in which approve replies, and with one in which help replies.
Each leaves a ready pool, and goes on to a reply of answer if the rotations under the tr of this pool end and are not void. -/
theorem tracesMet (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : alloc.sync.Arc glaze_helped.key.Key) (K : Signer Γ) (O : Outside) (live : _),
    IsKey key.val K ∧ Meets key.val O live ∧ ∀ approves : Bool, ∃ request most fresh p out l x a q u y,
      glaze_helped.session.Pool.name key request most fresh = .ok (.Ok (p, out)) ∧ Plays Move.run p l ∧
        (if approves then Move.approve x a else .help x, true) ∈ l ∧ Leads p l q ∧ q.stage = .Ready u y ∧
        (Turns K.toSigner O (bytes y.tr.val) → ∃ z, Plays Move.run p (l ++ [(.answer z, true)])) := by
  obtain ⟨X, Γ, key, K, O, live, hk, hm, -, fresh, h⟩ := replies hw
  refine ⟨X, Γ, key, K, O, live, hk, hm, fun approves => ?_⟩
  obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, a, p₀, p₁, p, p₂, p₃, p₄, p₅, y₀, y₁, y₂, y₃, y₅, c₀, c₁, c, c₂, c₃, c₄, c₅, u, y, st, last⟩ := h approves (.repeat _ 0#u8)
  have tail : ∃ l, Leads p l p₅ ∧ (if approves then Move.approve r₅ a else .help r₅, true) ∈ l :=
    ⟨_, .cons (c := Move.roots r₂ (.repeat _ 0#u8)) (r := true) (p' := p₂) (by exact said c₂) (.cons (c := Move.toss r₃) (r := true) (p' := p₃) (by exact said c₃) (.cons (c := Move.ready r₄) (r := true)
      (p' := p₄) (by exact said c₄)
      (.cons (c := if approves then Move.approve r₅ a else .help r₅) (r := true) (p' := p₅) (by cases approves <;> exact said c₅) (.nil _)))), by simp⟩
  obtain ⟨l, t, m⟩ : ∃ l, Leads p₁ l p₅ ∧ (if approves then Move.approve r₅ a else .help r₅, true) ∈ l := by
    clear c₁
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl => exact tail
    | head g _ ih =>
      obtain ⟨x, y, g⟩ := g
      obtain ⟨l, t, m⟩ := ih
      exact ⟨_, .cons (c := Move.coins x) (r := true) (by exact said g) t, List.mem_cons_of_mem _ m⟩
  have t₀ : Leads p₀ ((Move.start r₁, true) :: l) p₅ := .cons (by exact said c₁) t
  refine ⟨r₀, _, fresh, p₀, y₀, _, r₅, a, p₅, u, y, c₀, by simpa using t₀.plays (.nil _), List.mem_cons_of_mem _ m, t₀, st, fun g => ?_⟩
  obtain ⟨r₆, y₆, p₆, c₆, -⟩ := last g
  exact ⟨r₆, t₀.plays (.cons (p' := p₆) (by exact said c₆) (.nil _))⟩

end Refine.PingoHelped.Witness
