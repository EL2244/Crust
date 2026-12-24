import Refine.MoulinBlock.Lists.Statement
import Refine.MoulinBlock.Proof.Joint
import Block.Requests.Plain.Main
/-! # The machines with lists on code follow the model -/
noncomputable section
namespace Refine.MoulinBlock.Lists
open Common Common.Threshold Common.Channels _root_.Moulin Classical Function Refine.Feed
open Refine.MoulinUnaided (Setup)
open _root_.Block (τ Caps In Machine)
open _root_.Block.Requests hiding State step aside round caught
open _root_.Block.Joined (Members Lives layout)
open _root_.Block.Listed (Attacker rest gate)
open _root_.MoulinBlock.Engine (Rest Tossed)
open Joint (both_map both_ite real_eq)
open IdealSigner (Oracle)
variable [g : Grade] (σ : Setup) (T : Joint.Tossing) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ}
abbrev E : Env Oracle Oracle.Answer := .random Oracle.law
def Link (i : ℕ) (s : Block.Requests.State) (s' : Held) : Prop := Played.Link i s.1 s'.1 ∧ s.2 = s'.2
variable {i n : ℕ} {s : Block.Requests.State} {s' : Held}
theorem one (ok : σ.lenient) {m : Machine} {m' : State} (h : Played.Link i m m') (k x) :
    Near E Block.ora (Played.Both i) (m.step i k x) (Played.step σ i k m'.1 m'.2 x) := by
  obtain ⟨m', κ⟩ := m'; obtain ⟨rfl, h⟩ := h; exact Played.near_step σ (fun h => near_fed _ h) h ok x
theorem held_eq (p : Stepped) : caught p = (fun r => (r.2, r.1.2)) <$> p.serve catcher [] :=
  congrArg (fun h => _ <$> Prog.serve h p []) (funext₂ fun x _ => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl)
theorem near_round (ok : σ.lenient) (h : Link i s s') (o x notes) : Near E (fun z => .ask (.inl (.inl z)) .ret) (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
    (Block.Requests.round i n s o x notes) (round σ i n s' o x notes) := by
  have t (l) {m m'} (h : Played.Link i m m') : Near E call (fun y y' => y.1 = y'.1 ∧ Played.Link i y.2 y'.2)
      (turns (fun a m => Block.Requests.caught (m.step i (run n a) (x a))) l m) (turns (fun a m => caught (Played.step σ i (run n a) m.1 m.2 (x a))) l m') := by
    induction l generalizing m m' with
    | nil => exact .pure ⟨rfl, h⟩
    | cons a l ih =>
      refine Near.bind (Rel := fun y y' => y.1 = y'.1 ∧ Played.Link i y.2 y'.2) ?_ ?_
      · dsimp only
        rw [caught_eq, held_eq]
        exact ((one σ ok h _ (x a)).serve catcher (ora' := call) (fun _ _ => rfl) []).bind fun _ _ r => .pure ⟨r.2, r.1.2⟩
      rintro ⟨y, m⟩ ⟨_, m'⟩ ⟨rfl, h⟩
      refine (ih h).bind ?_
      rintro ⟨z, m⟩ ⟨_, m'⟩ ⟨rfl, h⟩
      exact .pure ⟨rfl, h⟩
  unfold Block.Requests.round round
  refine Near.bind ((t o.list h.1).via (ora' := fun z => (.ask (.inl (.inl z)) .ret : Party' _)) _ fun _ => rfl) ?_
  rintro ⟨l, m⟩ ⟨_, m'⟩ ⟨rfl, k⟩
  dsimp only
  cases placeOf o (sends l)
  · exact .pure ⟨rfl, k, h.2⟩
  · cases follows l
    exacts [.ask _ fun _ => .pure ⟨rfl, k, by rw [h.2]⟩, .ask _ fun _ => .ask _ fun _ => .pure ⟨rfl, k, by rw [h.2]⟩]
theorem near_aside (ok : σ.lenient) (h : Link i s s') (x) : Near E (fun z => .ask (.inl (.inl z)) .ret) (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
    (Block.Requests.aside i n s x) (aside σ i n s' x) :=
  ((one σ ok h.1 _ x).via wide fun _ => rfl).bind fun _ _ r => .pure ⟨by dsimp only; rw [r.1], r.2, h.2⟩
theorem follows' (ok : σ.lenient) : Feed.Follows E (onLists σ Q) Link :=
  Feed.Follows.onBoard (P := protocol' Q) (fun _ _ => ⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩) fun i n x _ s s' h => by
    have still := Near.pure (E := E) (ora := fun z => (.ask (.inl (.inl z)) .ret : Party' _)) (Rel := fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
      (a := (((none : Option (ℕ × LateSeed × (Fin 21 → Fq))), ([] : List (Note τ'))), s)) (a' := ((none, []), s')) ⟨rfl, h⟩
    rcases x with (⟨c, x | x⟩ | ⟨a, c, x | x⟩ | ⟨a, S, msg, x | ⟨sid, l⟩⟩ | r | r | (x | x)) | x | y
    any_goals exact still
    any_goals exact near_aside σ ok h _
    · simp only [Block.Requests.step, step, h.1.1]
      split_ifs
      exacts [near_round σ ok h _ _ _, still]
    · simp only [Block.Requests.step, step, ← h.2]
      cases s.2 n
      exacts [still, near_round σ ok h _ _ _]
theorem model_with : modelWith (onLists σ Q) (model' Q) = counted σ Q := by
  simp only [modelWith, model', counted, started_back]; rfl
abbrev Joins (w : Config (lists Q)) (w' : Config (onLists σ Q).scheme) : Prop := Linked Link w w'
theorem answer_eq (ok : σ.lenient) (x : Move (lists Q)) {w w'} (l : Joins σ Q w w') :
    Both E (fun r r' => r.1 = r'.1 ∧ Joins σ Q r.2 r'.2) ((model' Q).answer x w) (answer σ Q x w') := by
  have key (y) := answer_both (M := model' Q) (follows' σ Q ok) (fun _ _ k => k) y l
  rw [model_with] at key
  cases x with
  | oracle z => have := key (.oracle z); rwa [Code.pass, serve_call] at this
  | step i n x => have := key (.step i n x); rwa [Code.pass, serve_call] at this
  | ideal c x => have := key (.ideal c x); rwa [Code.pass, serve_call] at this
  | corrupt i => rw [Model.answer, if_neg fun k => k.1]; exact .pure ⟨rfl, l⟩
theorem gate_eq (ok : σ.lenient) (live) (x : Move (lists Q)) {w w'} (l : Joins σ Q w w') :
    Both E (fun r r' => r.1 = r'.1 ∧ Joins σ Q r.2 r'.2) (gate Q live (model' Q).answer x w) (gate Q live (answer σ Q) x w') := by
  cases x <;> simp only [gate]
  any_goals exact answer_eq σ Q ok _ l
  all_goals split_ifs <;> first | exact answer_eq σ Q ok _ l | exact .pure ⟨rfl, l⟩
omit g in
theorem sameGame : SameGame := by
  intro wide _ σ T Q Z C R n A ok
  unfold forged Block.Listed.Plain.joined
  rw [show Joint.layoutOf σ T = layout (Z := Z) (C := C) (R := R) from funext (Joint.layout_eq wide σ T Z C R)]
  let L (w : (Config (lists Q) × Lives) × Tossed (Z.setup C R)) (w' : (Config (onLists σ Q).scheme × Lives) × Tossed (Z.setup C R)) :=
    Joins σ Q w.1.1 w'.1.1 ∧ w.1.2 = w'.1.2 ∧ w.2 = w'.2
  have he (v e w w') (l : L w w') : Both E (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2)
      ((rest Q Z C R).handOver v e w) ((later σ Q Z C R).handOver v e w') := by
    obtain ⟨⟨c, a⟩, t⟩ := w; obtain ⟨⟨c', _⟩, _⟩ := w'; obtain ⟨j, rfl, rfl⟩ := l
    simp only [Rest.handOver, if_true]
    refine both_map (Rel := fun r r' => Joins σ Q r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2) ?_ fun _ _ e => ⟨rfl, e.1, e.2, rfl⟩
    rw [← j.shared]
    split_ifs
    · exact both_map (Rel := Eq) (.refl _) fun _ _ e => by subst e; exact ⟨⟨j.log, j.state, rfl⟩, rfl⟩
    · exact .pure ⟨j, rfl⟩
  refine real_eq { Block.Listed.after Q Z C R with last := fun f w => (decide ·) <$> Block.Listed.Plain.won _ f w.1.1 } L (.pure ⟨rfl, ?_⟩) ?_ he ?_ _ _
  · exact ⟨⟨congrArg (Log.mk (S := lists Q) ()) (List.map_map (g := backEvent) (f := .corrupt)).symm,
      fun _ => ⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩, rfl⟩, rfl, rfl⟩
  · rintro (x | ⟨_ | v, ⟨ρ, y⟩ | ⟨a, u, out⟩⟩) w w' l
    · obtain ⟨⟨c, a⟩, t⟩ := w; obtain ⟨⟨c', _⟩, _⟩ := w'; obtain ⟨j, rfl, rfl⟩ := l
      exact both_map (both_map (Rel' := fun r r' => r.1 = r'.1 ∧ Joins σ Q r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2) (gate_eq σ Q ok a x j)
        fun _ _ e => ⟨e.1, e.2, rfl⟩) fun _ _ e => ⟨e.1, e.2.1, e.2.2, rfl⟩
    · exact both_ite (by rw [l.2.2]) (both_map (Rel := Eq) (.refl _) fun _ _ e => by subst e; exact ⟨rfl, l.1, l.2.1, by rw [l.2.2]⟩)
        (.pure ⟨rfl, l⟩)
    · exact .pure ⟨rfl, l⟩
    · exact .pure ⟨rfl, l⟩
    · exact both_ite (and_congr Iff.rfl (by rw [l.2.2])) (Both.right _ fun _ => he _ _ _ _ l) (.pure ⟨rfl, l⟩)
  · intro a w w' l
    show Both _ _ (_ <$> Block.Listed.Plain.won _ a w.1.1) (_ <$> Block.Listed.Plain.won _ a w'.1.1)
    simp only [Block.Listed.Plain.won, l.1.log, Log.Born, party_back, started_back, noted_back, answered_back, corrupt_back]
    exact .refl _
omit g in
theorem priced : Priced := fun w =>
  have carry [Grade] {κ e} (h : Block.Listed.Plain.Whole κ e) : Whole κ e := fun σ T Q Z C R n A k M r m ok =>
    sameGame w σ T Q Z C R n A ok ▸ h Q Z C R n A k M r m
  ⟨@carry ⟨.small⟩ _ _ Block.Listed.Plain.priced.1, @carry ⟨.large⟩ _ _ Block.Listed.Plain.priced.2⟩
end Refine.MoulinBlock.Lists
