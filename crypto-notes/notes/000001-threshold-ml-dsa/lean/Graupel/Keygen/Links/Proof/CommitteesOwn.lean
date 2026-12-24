import Graupel.Keygen.Links.Proof.CommitteesCalls
/-! # The calls of a move in the game with no hand-over -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs)
open Program (rest rules)
open Apart (leaves_all leaves_bind leaves_map leaves_mono leaves_serve)
open Effects

section
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
/-- No run on a task of more than 256 parties has passed its check. -/
def Fit (l : List (Moulin.Engine.Run G)) : Prop := ∀ a ∈ l, a.kept.isSome → #a.dg.1.old ≤ 256
theorem refused {c r held sum tags} {w : EngineWire.Whole Γ} {a} (ha : w.2.2.1.runs[c]? = some a) (big : 256 < #a.dg.1.old) :
    Leaves (fun u => u.2.2.2.1.runs = w.2.2.1.runs) (Named.lines (F := F) Φ ρ L s (.inl (.reply c r held sum tags)) w) := by
  have p (held) : Leaves (fun u => u.2.2.1.runs = w.2.2.1.runs)
      ((Named.pass (F := F) (.reply c r held sum tags)).serve (Named.carried ρ L s) w.2) := by
    have : (fun (x : Op F ⊕ EngineWire.Prim Γ) z => (Prog.ask (Sum.inl x) .ret : Prog _ (Asked F Γ) _).serve (Named.ground ρ s) z) =
      code ρ s := funext₂ fun _ _ => serve_call ..
    refine Eq.mpr (congrArg _ (serve_call ..)) (leaves_map ?_)
    rw [wiring, serve_via, this, EngineWire.wire, look, List.getElem?_map, ha]
    rcases w.2.1.nonces c with _ | ns
    · exact rfl
    · dsimp only [Option.map_some]
      rw [if_neg fun h => not_le.2 big ((card_le_card subset_union_left).trans h.2)]; exact rfl
  refine leaves_map ?_
  rw [Named.padding]
  split
  split_ifs
  · rw [serve_seq]
    refine leaves_bind (share_still L Φ ..) ?_
    rintro ⟨y, _⟩ rfl
    rw [serve_map]
    exact leaves_map (p _)
  all_goals rw [serve_map]; exact leaves_map (p _)
theorem fit_host (y) (t : EngineWire.Whole Γ × K.σ) (i : Fit t.1.2.2.1.runs) :
    Leaves (fun r => Fit r.2.1.2.2.1.runs) (Named.host (RX := RX) Φ ρ L s K y t) := by
  have keep {v : EngineWire.Desk G × EngineWire.Held Γ} {w} (e : sight v = w) (h : Fit w.2.2) : Fit v.2.1.runs := by subst e; exact h
  rcases y with y | y
  swap; · exact fun _ => i
  refine leaves_map (leaves_serve (P := fun r : _ × EngineWire.Whole Γ => Fit r.2.2.2.1.runs) ?_ _ _)
  rcases y with y | y
  swap; · exact leaves_mono (lines_small L Φ y _) fun _ q => keep q i
  have e := lines_effect (ρ := ρ) (s := s) L Φ y t.1
  cases y with
  | start j τ =>
    refine leaves_mono e fun r => ?_
    rintro (⟨-, q⟩ | ⟨-, a, q, -, -, k⟩)
    exacts [keep q i, keep q (List.forall_mem_append.2 ⟨i, by simp [k]⟩)]
  | begin c ns => exact leaves_mono e fun r q => q.elim (keep ·.2 i) (keep ·.2.2 i)
  | reply c r held sum tags =>
    by_cases big : ∃ a ∈ t.1.2.2.1.runs[c]?, 256 < #a.dg.1.old
    · obtain ⟨a, ha, big⟩ := big
      exact leaves_mono (refused Φ ρ L s ha big) fun _ q => q ▸ i
    refine leaves_mono e fun u => ?_
    rintro (⟨-, q⟩ | ⟨a, ha, ns, -, -, b, q, f⟩)
    exacts [keep q i, keep q fun d m => (List.mem_or_eq_of_mem_set m).elim (i d) fun e _ => not_lt.1 fun l =>
      big ⟨a, ha, by rwa [e, f.2.1] at l⟩]
  | _ => exact leaves_mono e fun _ q => keep q i
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {L : Limits} {n : ℕ} {X : Type} {RX : X → Type}
attribute [local irreducible] Named.host Program.held Program.unlisted constants
theorem leaves_own (s y) (t : Own.State J loads F Q) (i : Fit t.1.1.2.2.1.runs ∧ t.1.2.1.2.length ≤ Q) :
    Leaves (fun r => Fit r.2.1.1.2.2.1.runs ∧ r.2.1.2.1.2.length ≤ Q) (Own.host (RX := RX) J loads F Q L n s y t) := by
  have base (x u) (i : Fit u.1.2.2.1.runs ∧ u.2.1.2.length ≤ Q) := (fit_host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) x u i.1).and
    (leaves_host J.wider (rules T N C R n) L s (Own.Later J loads F Q) few_sessions x u i.2)
  unfold Own.host; split
  · split
    swap; · exact i
    split
    swap; · exact i
    refine both_ways (P := Leaves _) (fun _ => leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ?_) i
    refine both_ways (P := fun r : _ × Own.State J loads F Q => Fit r.2.1.1.2.2.1.runs ∧ r.2.1.2.1.2.length ≤ Q) (fun _ => ⟨i.1, ?_⟩) i
    have := i.2
    simp only [Own.seat, List.length_map]
    split_ifs with u
    exacts [by simpa using u.2, this]
  · exact i
  · split; exacts [leaves_map (base _ _ i), i]
  · exact leaves_map (base _ _ i)
variable (L n) in
/-- The game of Own, before its streams are named by sides. -/
def ownGame (A : Player J loads F Q RX) : Named.Open (Own.Later J loads F Q) J.engine RX Prop := constants >>= fun s =>
  (A ((), s)).serve (Own.host J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none) >>= fun r =>
    (· = true) <$> ((Own.Later J loads F Q).last r.1 r.2.1.2).via fun y => .ask (.inl y) .ret
/-- How both games name their streams. -/
def bySide : (y : (Own.Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R)) → Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain)
    (Two (Two Outer.Ans RX) fun _ => Broad) (Two (Own.Later J loads F Q).V (Two RX fun _ => Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl z) => .ask (.inl (.inr z)) .ret
  | .inr (.inr y) => .ask (.inr (y.1 = some (Cut.session y.2).2.2, .inl y.2)) fun r => .ret r.1
theorem via_congr {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {g g' : (x : Q) → Prog Q' R' (R x)} {p p' : Prog Q R α} (e : ∀ x, g x = g' x)
    (h : p = p') : p.via g = p'.via g' := by rw [h, funext e]
theorem reading_eq (A : Player J loads F Q RX) :
    reading L n A = (Cut.opened J.wider (rules T N C R n) L (Own.Later J loads F Q) (kept A)).via bySide ∧ Own.reading L n A = (ownGame L n A).via bySide := by
  refine ⟨via_congr (fun y => ?_) rfl, via_congr (fun y => ?_) rfl⟩ <;> rcases y with (_ | _ | _) | _ | _ <;> rfl
end Graupel.Keygen.Links.Counts
