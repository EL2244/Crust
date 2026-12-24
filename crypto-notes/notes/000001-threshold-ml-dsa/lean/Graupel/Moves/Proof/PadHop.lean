import Graupel.Moves.Proof.NatVault
import Graupel.Moves.Proof.PadBox
import Graupel.Moves.Proof.PadWait
/-! # Across resharing: pads show nothing but sums -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
variable {E : Evaluator} (L : Line) (S : Source) (F : Primitives E) (rel : Bool) (B : Asker L S E) {π : Type} (T : Table)

/-- The same steps over the games on pads. The names of inputs read the hash alone, so any table T gives the same games. -/
def boxed : Layer (Public engine) (Asked E L S) Output Unit (Pads.Call.Reply (pads L ⟨F, T⟩) L.Place) Bool :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z))
    (fun P κ => waiting ⟨F, P.T⟩ κ (fun x _ => (·, ()) <$> call (Sum.inl x))
      (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
    (.start () (.start _)) fun s => ¬ s.seals.clash ∧ ¬ s.coins.bad
/-- The tables of a game with its own pads, among those of the layer and a box. -/
def padPart (s₀ : π) (good pad) : Up.Part (padded L S F rel s₀ good pad)
    (laws (Table'.law (L := L)) fun _ : L.Place × Edge => unif Pads) where
  e | .pad c z => .inr (c, z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad .. | .place _ | .deal _ => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
theorem side_countable : ∀ z : Table' L ⊕ L.Place × Edge, Countable (Two Table'.Ans (fun _ => Pads) z)
  | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Pads)
theorem real_le : (realPads L S F rel).chance B ≤ (Pads.real _ _).chance ((boxed L S F rel T).run B) := by
  have := side_countable L
  rw [← chance_comp]
  refine Up.compare' (padPart L S F rel _ _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    (fix_bottom ..).trans_le (le_of_le_of_eq ?_ (congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).symm)
  refine vault_le S F rel bottom _ _ _ rfl rfl (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ s.pads = w.2) ?_ ?_ ?_ (fun κ => ?_) ?_ B
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  · exact fun _ _ _ z => side_same (Table'.deal z) rfl
  rotate_right; · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine fun _ s s' _ t b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show _ = t from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.2 = a'.2 ∧ a.1 = w.2) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k p c _ _ ⟨u, t⟩ ⟨rfl, rfl⟩
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = w.2) (Judge.mono _
      (still_padReal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun c z => ?_) x p k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure (g (.inr (c, z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · rintro x k p c _ _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => p = w.2) (fun _ _ _ _ r => r)
      (fun z => side_same (Table'.coin z) (by rfl)) (fun a u => side_same (Table'.fresh (a, u)) (by rfl)) x c k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
theorem ideal_le : (Pads.ideal _ _).chance ((boxed L S F rel T).run B) ≤ (idealPads L S F rel).chance B := by
  have := side_countable L
  rw [← chance_comp]
  refine Up.compare' (ν := laws (Table'.law (L := L)) fun _ : L.Place × Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    (padPart L S F rel _ _ _) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  refine vault_le S F rel _ bottom _ _ rfl rfl (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ w.1 = s'.pads) ?_ ?_ ?_ (fun κ => ?_) ?_ B
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  · exact fun _ _ _ z => side_same (Table'.deal z) rfl
  rotate_right; · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, show t = _ from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a (a' : Ideal E L × _) (w : _ × _) => a.2 = a'.2 ∧ w.1 = a'.1)
    (o := 0) (fun _ _ _ _ _ _ r => r) (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k _ c p _ ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.mapL _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (still_padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun c z => ?_) x _ k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure (g (.inr (c, z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · rintro x k _ c p _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = p) (fun _ _ _ _ r => r)
      (fun z => side_same (Table'.coin z) (by rfl)) (fun a u => side_same (Table'.fresh (a, u)) (by rfl)) x c k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
theorem padding : Padding := fun L S _ F rel B _ =>
  let T : Table := .above (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some.table
  (real_le L S F rel B T).trans ((Pads.uniform _ _ _).trans (ideal_le L S F rel B T))
end Graupel.Reshare.Moves.Wide
