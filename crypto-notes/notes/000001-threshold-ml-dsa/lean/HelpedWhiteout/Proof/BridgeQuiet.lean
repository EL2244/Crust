import HelpedWhiteout.Proof.BridgePair
/-! # Oracle calls, tags and their tests have one value under both hosts -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {α β : Type} {g : Table G} {c : Drawn G} {J : Core G} {l : List (Word G)}

theorem cellOf_word (u : Word G) : cellOf (.word u) = call (Sum.inl (Side.cell (.word u))) := if_pos (.inr ⟨u, rfl⟩)
theorem left_ask (y : Point G) : leftHost (.ask y) (c.left l J) = (·, c.left l J) <$> askCall c.key y := by
  simp only [leftHost, Law.nest, strictly, serve_map, serve_call, hiddenHost, Functor.map_map]; rfl
theorem right_ask (y : Point G) : rightHost (.ask y) (c.right l J) = (·, c.right l J) <$> askCall c.key y := by
  cases y with
  | keyed k x =>
    simp only [rightHost, Law.nest, outer, askCall, serve_map, Functor.map_map, Drawn.right]
    split_ifs with h
    exacts [by erw [if_pos h]; rfl, by erw [if_neg h]; rfl]
  | _ => rfl
theorem left_tag (u : Word G) : leftHost (.tag u) (c.left l J) = (·, c.left (u :: l) J) <$> cellOf (.word u) := by
  simp only [leftHost, Law.nest, strictly, serve_map, serve_call, hiddenHost, real, Common.via_map, via_call, Functor.map_map]; rfl
theorem right_tag (u : Word G) : rightHost (.tag u) (c.right l J) = (·, c.right (u :: l) J) <$> cellOf (.word u) := by
  rw [cellOf_word]; rfl
theorem left_check (u : Word G) (v) : leftHost (.check u v) (c.left l J) =
    (fun y : Tag => (y = v ∧ (¬ Known (Cell.word u).ends → u ∈ l), c.left l J)) <$> cellOf (.word u) := by
  simp only [leftHost, Law.nest, strictly, serve_map, serve_call, hiddenHost, real, Common.via_map, via_call, Functor.map_map]; rfl
theorem right_check (u : Word G) (v) : rightHost (.check u v) (c.right l J) =
    (fun y : Tag => (y = v ∧ (¬ Known (Cell.word u).ends → u ∈ l), c.right l J)) <$> cellOf (.word u) := by
  rw [cellOf_word]; rfl
theorem tied_same {D : α → Prop} (p : OnBoth G β) (f : β → α) :
    Tied g (Joined c D fun _ J' => J' = J) ((fun y => (f y, c.left l J)) <$> p) ((fun y => (f y, c.right l J)) <$> p) :=
  .map fun _ _ e => avg_le_avg fun a _ => e a a (.inr ⟨rfl, l, J, rfl, rfl, rfl⟩)

/-- The calls that reach the sessions' record. -/
def loud : Hook G → Bool | .ask _ | .tag _ | .check .. => false | _ => true
theorem pair_quiet {p : Code G α} (h : Law.Calls loud p 0) : Pair g c p J Never fun _ J' => J' = J := by
  induction p with
  | ret a => exact .pure rfl
  | draw q k ih => exact .draw fun x m => ih x (h x m)
  | ask x k ih =>
    refine Pair.bind (p := call x) (P := fun _ J' => J' = J) (.call fun l => ?_) fun a _ e => e ▸ ih a (by simpa using h.2 a)
    cases x with
    | ask y => rw [left_ask, right_ask]; exact tied_same _ id
    | tag u => rw [left_tag, right_tag]; exact tied_same _ id
    | check u v => rw [left_check, right_check]; exact tied_same _ _
    | _ => exact absurd h.1 (by simp [loud])
/-- A quiet first part leaves the joint state as it was. -/
theorem Pair.after {p : Code G α} {f : α → Code G β} {D : β → Prop} {S : β → Core G → Prop} (h : Law.Calls loud p 0)
    (h' : ∀ a, Pair g c (f a) J D S) : Pair g c (p >>= f) J D S := (pair_quiet h).bind fun a _ e => e ▸ h' a
theorem quiet_ask (y : Point G) : Law.Calls loud (call (Hook.ask y) : Code G _) 0 := calls_call _ le_rfl
theorem quiet_tags (S : Finset (Party G)) (u : Party G → Word G) :
    Law.Calls loud (row S fun j => (call (Hook.tag (u j)) : Code G Tag)) 0 := calls_row (k := 0) S fun _ => calls_call _ le_rfl
theorem quiet_allTrue (S : Finset (Party G)) (u : Party G → Word G) (tag) : Law.Calls loud (allTrue S u tag) 0 :=
  calls_add (n := 0) (m := 0) (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial) fun _ => trivial
end HelpedWhiteout.Bridge
