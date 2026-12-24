import Refine.MoulinBlock.Active.Free.Statement
import Refine.MoulinBlock.Active.Proof.Same
import Block.Active.Free.Proof.Couple
/-! # The machines on code follow the model's behind the tests -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Classical Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.EngineWire (Limits)
open _root_.MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few sided)
open _root_.MoulinBlock.Active.Free (Heard Barred cited opened taken)
open Refine.MoulinUnaided (Setup)
open IdealSigner (Oracle)
open Refine.Feed
section
variable [Grade] {S : Setup} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin Z.n}
abbrev Tied (g : _root_.MoulinBlock.Active.Free.State Q T L n) (g' : Parties S Q T L n) : Prop :=
  Linked (c := machines S Q T L n) (fun i s s' => Rel i s.1 s'.1 ∧ s.2 = s'.2) g g'
abbrev Close {β γ : Type} (Rel : β → γ → Prop) (p : Heard T κ σ X β) (q : Heard T κ σ X γ) : Prop :=
  Near (.random Oracle.law) (fun z => .ask (.inl (.inl (.inl z))) .ret) Rel p q
variable (ok : S.lenient)
include ok
theorem read_close (x) {g g'} (e : Tied (S := S) (Q := Q) (T := T) (L := L) (n := n) g g') : Close (κ := κ) (σ := σ) (X := X) (fun r r' => r.1 = r'.1 ∧ Tied r.2 r'.2)
    (reading (board Q T L n) x g) ((machines S Q T L n).reading (capped _ Q) x g') := by
  rw [← ruled_alike]
  rcases x with (z | ⟨i, k, x⟩ | i | ⟨d, x⟩) | y
  · exact Near.ask _ fun _ => .pure ⟨rfl, e⟩
  · have := (Feed.step_near (E := .random Oracle.law) (c := machines S Q T L n) (M := wired (board Q T L n)) (fun z => .ask (.inl (.inl z)) .ret)
      (fun i k x r s s' e => unkeyed_near (P := heard Q T L n) (Γ := T.suite) (Rel := Rel) (first := fun _ m => ((m.1, fun _ => none), m.2))
        (step := fun i k x _ m => step S Q T i k x m) (fun z => .ask (.inl z) .ret) (step_near S Q T L n ok) i k x r s s' e) i k x e).via
      (naming (RX := _root_.MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (some i)) (ora' := fun z => .ask (.inl (.inl (.inl z))) .ret) fun _ => rfl
    refine Near.of_left (.of_eq (Eq.symm ?_)) this
    show _ = ((call (Move.step (S := Unkeyed (heard Q T L n) T.suite) i k x)).serve _ g).via _
    rw [serve_call]; congr 1
  · exact .pure ⟨rfl, e⟩
  · refine Near.of_left (.of_eq (Eq.symm ?_)) ((ideal_near (E := .random Oracle.law) (c := machines S Q T L n) (M := wired (board Q T L n))
      (fun z => .ask (.inl (.inl z)) .ret) d x e).via (naming (τ := τ) (O := Ora (Z.setup C R)) (RO := Ora.Ans _) (Γ := T.suite) none) fun _ => rfl)
    show _ = ((call (Move.ideal (S := Unkeyed (heard Q T L n) T.suite) d x)).serve _ g).via _
    rw [serve_call]; congr 1
  · exact Near.ask _ fun _ => .pure ⟨rfl, e⟩
omit ok in
theorem serve_close {Y s s' : Type} {RY : Y → Type} {h : (y : Y) → s → Heard T κ σ X (RY y × s)} {h' : (y : Y) → s' → Heard T κ σ X (RY y × s')}
    {I : s → s' → Prop} (one : ∀ y g g', I g g' → Close (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (h y g) (h' y g')) (p : Prog Y RY β) {g g'} (e : I g g') :
    Close (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (p.serve h g) (p.serve h' g') := by
  induction p using Prog.induction_do generalizing g g' with
  | hp a => exact .pure ⟨rfl, e⟩
  | hs β l k ih => exact Near.right (sample l) fun b => ih b e
  | hc x k ih =>
    rw [serve_seq, serve_seq, serve_call, serve_call]
    refine (one x _ _ e).bind ?_
    rintro ⟨a, g⟩ ⟨_, g'⟩ ⟨rfl, e⟩
    exact ih a e
abbrev Three (z : ℕ × Known T σ × _root_.MoulinBlock.Active.Free.State Q T L n) (z' : ℕ × Known T σ × Parties S Q T L n) : Prop :=
  z.1 = z'.1 ∧ z.2.1 = z'.2.1 ∧ Tied z.2.2 z'.2.2
theorem onward_close (y : Moved Q T L n κ σ X) (u w) {g g'} (e : Tied (S := S) g g') : Close (fun r r' => r.1 = r'.1 ∧ Three r.2 r'.2)
    (_root_.MoulinBlock.Active.Free.onward party y u w g) (onward S party y u w g') := by
  have same : onward S party y u w g' = (fun r => (r.1.1, u, r.1.2, r.2)) <$>
      (Keyed.raised (screen party y w)).serve ((machines S Q T L n).reading (capped _ Q)) g' := by
    unfold onward Keyed.raised
    refine congrArg (fun f => _ <$> Prog.serve _ (Prog.via f _) _) (funext fun y => ?_)
    cases y <;> rfl
  rw [same]
  exact (serve_close (fun x _ _ e => read_close ok x e) (Keyed.raised (screen party y w)) e).bind fun _ _ e =>
    .pure ⟨congrArg (·.1) e.1, rfl, congrArg (·.2) e.1, e.2⟩
set_option maxHeartbeats 1000000 in
theorem testing_close (y : Moved Q T L n κ σ X) (z z') (e : Three (S := S) z z') : Close (fun r r' => r.1 = r'.1 ∧ Three r.2 r'.2)
    (_root_.MoulinBlock.Active.Free.testing party y z) (testing S party y z') := by
  obtain ⟨u, w, g⟩ := z; obtain ⟨_, _, g'⟩ := z'; obtain ⟨rfl, rfl, e⟩ := e
  rcases y with (_ | ⟨i, k, x⟩ | _ | ⟨c, (_ | _ | _ | ((_ | ⟨j, t⟩ | _ | _ | ⟨k, v, t⟩ | _ | _) | _) | _) | _⟩) | y
  · exact onward_close ok _ _ _ e
  · exact Near.ite (fun _ => .pure ⟨rfl, rfl, rfl, e⟩) fun _ => onward_close ok _ _ _ e
  iterate 5 exact onward_close ok _ _ _ e
  · rw [_root_.MoulinBlock.Active.Free.testing, testing]
    cases cited j t with
    | none => exact onward_close ok _ _ _ e
    | some old =>
      dsimp only
      rw [show (g'.state (Z.card j)).1.1.1 = (g.state (Z.card j)).1.1 from (e.state _).1.1.1]
      exact Near.ite (fun _ => Near.ite (fun _ => onward_close ok _ _ _ e) fun _ => .pure ⟨rfl, rfl, rfl, e⟩) fun _ => .pure ⟨rfl, rfl, rfl, e⟩
  · exact onward_close ok _ _ _ e
  · exact Near.ite (fun _ => onward_close ok _ _ _ e) fun _ => .pure ⟨rfl, rfl, rfl, e⟩
  · exact onward_close ok (.inl (.ideal c (.inl (.engine (.inl (.pass k (k, v.2) t)))))) _ _ e
  all_goals exact onward_close ok _ _ _ e
theorem readers_close (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    Close Eq (_root_.MoulinBlock.Active.Free.readers party win A) (readers S party win A) := by
  refine Near.right _ ?_
  rintro ⟨pub, st, z⟩
  refine (serve_close (testing_close ok) _ ⟨rfl, rfl, congrArg (Log.mk pub) (List.map_map (g := backEvent) (f := .corrupt)).symm,
    fun i => ⟨⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => nomatch (show (none : Option Kept) = some _ from h)⟩, rfl⟩, rfl⟩, rfl⟩).bind ?_
  rintro ⟨a, u, w, g⟩ ⟨_, _, _, g'⟩ ⟨rfl, -, -, e⟩
  have : plain g.log = (machines S Q T L n).plain g'.log := by
    rw [e.log]; simp only [plain, Code.plain, backLog, List.map_map]; congr 2; funext x; cases x <;> rfl
  show Near _ _ Eq ((logged win a (plain g.log)).via _) ((logged win a ((machines S Q T L n).plain g'.log)).via _)
  rw [this]; exact .refl _
omit ok in
theorem game_eq (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : game S party win A = sided (Q := Q) (readers S party win A) := by
  unfold game sided
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with ((_ | (_ | _) | _) | _) | _ <;> rfl
end
theorem unvoided_near {O K Y Z X' K₀ : Type} {RO : O → Type} {π : _root_.MoulinUnaided.KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id)
    [Inhabited Y] [AddCommGroup K] (F₀ : K₀ → Half κ σ (_root_.MoulinUnaided.KeyChain.Context π κ σ Z) → K) (F : K → X' ⊕ π.Lab → Y × K) (hashed : π.H → X')
    {D D' : _root_.MoulinUnaided.Crossed.Reader π κ σ O RO Z K Y} {E : Env O RO} (h : Near E (fun z => .ask (.inl (.inl z)) .ret) Eq D D') :
    E.Pr (_root_.MoulinUnaided.Crossed.unvoided party F₀ F hashed D) = E.Pr (_root_.MoulinUnaided.Crossed.unvoided party F₀ F hashed D') := by
  have two : Near E (fun z => .ask (.inl (.inl z)) .ret) Eq (Prod.fst <$> D.serve (_root_.MoulinUnaided.Crossed.gate party) (fun _ => none, False))
      (Prod.fst <$> D'.serve (_root_.MoulinUnaided.Crossed.gate party) (fun _ => none, False)) :=
    (h.serve (_root_.MoulinUnaided.Crossed.gate party) (ora' := fun z => .ask (.inl (.inl z)) .ret) (fun _ _ => rfl) _).bind fun _ _ e => .pure e.1
  exact Near.pr (Near.right _ fun ⟨keys, cap⟩ => two.via _ fun _ => rfl)
theorem sameGame : SameGame := fun S Q Z C R T L n α K₀ X κ σ _ party F₀ Ψ win A ok => by
  unfold chance _root_.MoulinBlock.Active.Free.chance
  rw [game_eq, _root_.MoulinBlock.Active.Free.game_eq]
  exact (unvoided_near _ _ _ _ ((readers_close ok win A).via _ fun _ => rfl)).symm
end Refine.MoulinBlock.Active.Free
