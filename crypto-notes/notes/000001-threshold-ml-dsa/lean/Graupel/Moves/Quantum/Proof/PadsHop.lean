import Graupel.Moves.Proof.PadHop
import Graupel.Moves.Quantum.Proof.ToolSteady
/-! # Across resharing with calls in superposition: pads show nothing but sums -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
variable {Q Q' π π' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} {L : Line}
namespace PadHop

/-! ## The code with waiting values and its additions, over two routines on pads -/
section
variable {j : Judge (Two R (Table'.Ans (L := L))) (Two R' (Table'.Ans (L := L)))} (P : Setting E) {Low : π → π' → j.W → Prop}
  (cells : ∀ p p' (z : Table' L), (∀ c y, z ≠ .pad c y) → j.Still (fun _ => Low p p') 0 (table z) (table z))
/-- The states agree beside the routines on pads. -/
abbrev Like (Low : π → π' → j.W → Prop) (s : Waiting L π Unit) (s' : Waiting L π' Unit) (w : j.W) : Prop := s.Same s' ∧ Low s.pads s'.pads w
include cells
theorem fresh_still (p p' x) : j.Still (fun _ => Low p p') 0 (fresh x ()) (fresh x ()) := by
  rcases x with ⟨y, _ | _⟩ | _
  exacts [.map _ (cells _ _ _ nofun), .map _ ((Still.sample (c := 0) (fun _ _ _ _ r => r) _).bind (c' := 0) fun _ => cells _ _ _ nofun),
    .map _ (.sample (fun _ _ _ _ r => r) _)]
theorem claim_keeps (m : Memory E L) (y s s' w) (r : Like Low s s' w) : j.J w (claim P fresh m y s) (claim P fresh m y s') (Like Low) := by
  obtain ⟨s1, s2, s3, s4, s5, p, _⟩ := s; obtain ⟨_, _, _, _, _, p', _⟩ := s'; obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩ := r
  unfold claim; split_ifs; swap; · exact j.ret ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
  have ls : ∀ k k' : ℕ, ∀ w, k ≤ k' → Low p p' w → Low p p' w := fun _ _ _ _ r => r
  refine j.bind (Still.map _ (Still.each0 ls fun _ => .ite (Still.behind ls (fun z => cells p p' (.own (.inr z)) nofun) s1 _ _) (.pure ls _)) 0 w r) ?_
  rintro a _ w ⟨rfl, r⟩
  refine j.bind (fresh_still cells p p' _ 0 w r) ?_
  rintro c _ w ⟨rfl, r⟩
  exact j.ret ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
theorem claims_keep (m : Memory E L) : ∀ (l : List (Job L × ByParty Digest)) s s' w, Like Low s s' w →
    j.J w (l.foldlM (fun s y => claim P fresh m y s) s) (l.foldlM (fun s y => claim P fresh m y s) s') (Like Low)
  | [], _, _, _, r => j.ret r
  | y :: l, s, s', w, r => j.bind (claim_keeps P cells m y s s' w r) (claims_keep m l)
theorem extra_adds : Adds j (waitingExtra P fresh (fun p _ => table (.coin p)) (fun _ _ => pure) fun _ => pure)
    (waitingExtra P fresh (fun p _ => table (.coin p)) (fun _ _ => pure) fun _ => pure) (fun _ _ => Like Low) 0 0 0 where
  coin m s s' p k w r := by
    show j.J w ((keptAt P m s.kept p).elim _ _) ((keptAt P m s'.kept p).elim _ _) _
    rw [← r.1.2.2.2.2]
    exact j.mono (Still.elim (cells s.pads s'.pads (.coin p) nofun) (fun _ => .pure (fun _ _ _ _ r => r) _) k w r.2)
      fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  before _ _ := goes_pure
  after x m _ s s' w r := by
    cases x
    case reveal => exact j.bind (claims_keep P cells m _ s s' w r) fun _ _ _ r => j.ret r
    case bare => exact j.bind (claims_keep P cells m _ s s' w r) fun _ _ _ r => j.ret r
    all_goals exact j.ret r
theorem code_follows (κ : Dealt L) {pad : (x : Pads.Call (pads L P) L.Place) → π → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (x.Reply × π)}
    {pad' : (x : Pads.Call (pads L P) L.Place) → π' → Prog (Q' ⊕ Table' L) (Two R' Table'.Ans) (x.Reply × π')}
    (hp : ∀ x p p' w, Low p p' w → j.J w (pad x p) (pad' x p') fun a b w' => a.1 = b.1 ∧ Low a.2 b.2 w') :
    Follows j (waiting P κ pad fresh) (waiting P κ pad' fresh) (fun _ _ => Like Low) .zero :=
  waiting_follows κ (Low := fun _ a a' w => Low a.1 a'.1 w) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h => cells _ _ z (by rintro c y rfl; cases h)) (fun x _ p _ p' _ w r => hp x p p' w r)
    fun x k p _ p' _ w r => j.mono (fresh_still cells p p' x k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
end

/-! ## The hop -/
variable (L) (S : Source) (F : Primitives E) (rel : Bool) (B : Asker L S E) (T : Table)
/-- The same steps over the games on pads. The names of inputs read the hash alone, so any table T gives the same games. -/
def boxed : Layer (Public engine) (Asked E L S) Output Unit (Pads.Call.Reply (pads L ⟨F, T⟩) L.Place) Bool :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z))
    (fun P κ => waiting ⟨F, P.T⟩ κ (fun x _ => (·, ()) <$> call (Sum.inl x)) fresh)
    (fun P => waitingExtra P fresh (fun p _ => table (.coin p)) (fun _ _ => pure) fun _ => pure) (.start () ()) fun s => ¬ s.seals.clash
/-- The tables of a game with its own pads, among those of the layer and a box. -/
def padPart (s₀ : π) (good pad) : Up.Part (padded L S F rel s₀ good pad)
    (laws (Table'.law (L := L)) fun _ : L.Place × Edge => unif Pads) where
  e | .pad c z => .inr (c, z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad .. | .place _ | .deal _ => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
theorem real_le : (realPads L S F rel).chance B ≤ (Pads.real _ _).chance ((boxed L S F rel T).run B) := by
  have := side_countable L
  rw [← chance_comp]
  refine Up.compare' (padPart L S F rel _ _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    (fix_bottom ..).trans_le (le_of_le_of_eq ?_ (congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).symm)
  refine vault_le S F rel bottom _ _ _ rfl rfl (fun _ s s' w => s.Same s' ∧ s.pads = w.2) ?_ ?_ ?_
    (fun κ => code_follows _ (j := simJudge _ _) (Low := fun p _ (w : _ × _) => p = w.2) (fun _ _ z h => ?a) κ ?_)
    (fun κ => extra_adds _ (j := simJudge _ _) (Low := fun p _ (w : _ × _) => p = w.2) fun _ _ z h => ?b) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ B
  case a | b => exact side_same z (by cases z <;> first | rfl | exact absurd rfl (h _ _))
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  · exact fun _ _ _ z => side_same (Table'.deal z) rfl
  · refine fun _ s s' _ t b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← show _ = t from r.2]; tauto
  · rintro x p _ ⟨u, t⟩ rfl
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = w.2) (Judge.mono _
      (still_padReal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun c z => ?_) x p 0 _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => e
    exact still_pure (g (.inr (c, z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
theorem ideal_le : (Pads.ideal _ _).chance ((boxed L S F rel T).run B) ≤ (idealPads L S F rel).chance B := by
  have := side_countable L
  rw [← chance_comp]
  refine Up.compare' (ν := laws (Table'.law (L := L)) fun _ : L.Place × Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    (padPart L S F rel _ _ _) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  refine vault_le S F rel _ bottom _ _ rfl rfl (fun _ s s' w => s.Same s' ∧ w.1 = s'.pads) ?_ ?_ ?_
    (fun κ => code_follows _ (j := simJudge _ _) (Low := fun _ (p : Ideal E L) (w : _ × _) => w.1 = p) (fun _ _ z h => ?a) κ ?_)
    (fun κ => extra_adds _ (j := simJudge _ _) (Low := fun _ (p : Ideal E L) (w : _ × _) => w.1 = p) fun _ _ z h => ?b)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ B
  case a | b => exact side_same z (by cases z <;> first | rfl | exact absurd rfl (h _ _))
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  · exact fun _ _ _ z => side_same (Table'.deal z) rfl
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, show t = _ from r.2]; tauto
  · rintro x _ p ⟨t, u⟩ rfl
    refine Judge.mapL _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (still_padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun c z => ?_) x _ 0 _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => e
    exact still_pure (g (.inr (c, z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
end PadHop
theorem padding : Padding := fun L S _ F rel B _ =>
  let T : Table := .above (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some.table
  (PadHop.real_le L S F rel B T).trans ((Pads.uniform _ _ _).trans (PadHop.ideal_le L S F rel B T))
end Graupel.Reshare.Moves.Wide.Steady
