import EarnedProperties.Keygen.Statement
import EarnedProperties.Proof.Tools
/-! # The code of key generation is the same in two worlds with the same primitives -/
noncomputable section
namespace EarnedProperties.Seeds
open Classical Finset Function Common RimeCapped
open RimeCapped.Keygen RimeEarned RimeEarned.Keys
variable {ρ : Row} {pr : Price} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {c c' : World ρ.T} {α β γ δ ι : Type}

variable (c') in
/-- A call of an oracle, under the other type. -/
def across (z : Ora (Form pr S W D c)) : X (Form pr S W D c') z.Ans := cast (ora_ans c' z) <$> call (oraAt c' z)
/-- The code p' does what p does, and gives the result under the map f. -/
def Maps (f : α → β) (p : Y (Form pr S W D c) α) (p' : Y (Form pr S W D c') β) : Prop := (Option.map f <$> p.run).via (across c') = p'.run
namespace Maps
variable {f : α → β} {g : γ → δ} {p q : Y (Form pr S W D c) α} {p' q' : Y (Form pr S W D c') β}
theorem pure {a : α} {b : β} (e : f a = b) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') f (pure a) (pure b) := e ▸ rfl
theorem fail : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') f failure failure := rfl
theorem bind {k : α → Y (Form pr S W D c) γ} {k' : β → Y (Form pr S W D c') δ} (h : Maps f p p') (h' : ∀ a, Maps g (k a) (k' (f a))) :
    Maps g (p >>= k) (p' >>= k') := by
  unfold Maps at *
  rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM, ← h, via_map, via_map, via_bind, _root_.map_bind, bind_map_left]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => rfl
  | some a => exact (via_map ..).symm.trans (h' a)
theorem same {p : Y (Form pr S W D c) α} {p' : Y (Form pr S W D c') α} {k : α → Y (Form pr S W D c) γ} {k' : α → Y (Form pr S W D c') δ} (h : Maps id p p')
    (h' : ∀ a, Maps g (k a) (k' a)) : Maps g (p >>= k) (p' >>= k') := h.bind h'
theorem map {p : Y (Form pr S W D c) α} {p' : Y (Form pr S W D c') α} (j : α → γ) (h : Maps id p p') : Maps id (j <$> p) (j <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.same fun _ => pure rfl
theorem discard (h : Maps f p p') : Maps id (discard p) (discard p') := by
  show Maps id ((fun _ => ()) <$> p) ((fun _ => ()) <$> p')
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ => pure rfl
theorem ask (z : Ora (Form pr S W D c)) : Maps (cast (ora_ans c' z).symm) (OptionT.lift (call z)) (OptionT.lift (call (oraAt c' z))) := by
  show ((Option.map _ <$> (call z >>= fun a => Pure.pure (some a))).via (across c')) = call (oraAt c' z) >>= fun a => Pure.pure (some a)
  simp only [_root_.map_bind, map_pure, via_bind, via_call, via_pure, across, bind_map_left, Option.map_some, cast_cast, cast_eq]
theorem hash (x : Point (At S W c)) : Maps (pr := pr) (D := D) (cast (ora_ans (pr := pr) (D := D) c' (.h x)).symm) (H x) (H (pointAt c' x)) := ask (.h x)
theorem expand (x : Key) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (expandA x) (expandA x) := ask (.a x)
theorem draw (l : PMF α) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (OptionT.lift (sample l)) (OptionT.lift (sample l)) := rfl
theorem ite {b b' : Prop} {d : Decidable b} {d' : Decidable b'} (e : b ↔ b') (h : Maps f p p') (h' : Maps f q q') : Maps f (@ite _ b d p q) (@ite _ b' d' p' q') := by
  by_cases x : b
  · rwa [if_pos x, if_pos (e.1 x)]
  · rwa [if_neg x, if_neg (mt e.2 x)]
theorem test {b b' : Prop} (e : b ↔ b') : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (Keygen.test b) (Keygen.test b') := ite e (pure rfl) fail
theorem need (o : Option α) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (Keygen.need o) (Keygen.need o) := by cases o <;> rfl
theorem elim (o : Option ι) {k : ι → Y (Form pr S W D c) α} {k' : ι → Y (Form pr S W D c') β} (h : Maps f p p') (h' : ∀ a, Maps f (k a) (k' a)) :
    Maps f (o.elim p k) (o.elim p' k') := by cases o; exacts [h, h' _]
theorem mapM {k : ι → Y (Form pr S W D c) α} {k' : ι → Y (Form pr S W D c') α} (h : ∀ a, Maps id (k a) (k' a)) : ∀ l : List ι, Maps id (l.mapM k) (l.mapM k')
  | [] => pure rfl
  | a :: l => by simp only [List.mapM_cons]; exact (h a).same fun _ => (mapM h l).same fun _ => pure rfl
theorem all {k : ι → Y (Form pr S W D c) Unit} {k' : ι → Y (Form pr S W D c') Unit} (h : ∀ a, Maps id (k a) (k' a)) : ∀ l : List ι, Maps id (all l k) (all l k')
  | [] => pure rfl
  | a :: l => (h a).same fun _ => all h l
theorem mapM' {k : ι → Y (Form pr S W D c) α} {k' : ι → Y (Form pr S W D c') α} {l l' : List ι} (e : l = l') (h : ∀ a, Maps id (k a) (k' a)) :
    Maps id (l.mapM k) (l'.mapM k') := e ▸ mapM h l
theorem all' {k : ι → Y (Form pr S W D c) Unit} {k' : ι → Y (Form pr S W D c') Unit} {l l' : List ι} (e : l = l') (h : ∀ a, Maps id (k a) (k' a)) :
    Maps id (Keygen.all l k) (Keygen.all l' k') := e ▸ all h l
end Maps

/-! ## States under the other type -/
section
variable (c')
def runAt : Run (At S W c) → Run (At S W c')
  | .one x y z => .one x y z
  | .two x y z u v => .two x y z u (secondAt c' v.1, v.2)
  | .three x y z u v r s p m => .three x y z u v r s p (thirdAt c' m)
  | .four x y z u r s e p g m => .four x y z u r s (fun j => thirdAt c' (e j)) p g m
def groupAt (g : Group (At S W c)) : Group (At S W c') := ⟨g.gid, g.rho, g.A, g.img, g.vs⟩
def heldAt (a : Held (At S W c)) : Held (At S W c') := ⟨⟨a.i, a.ks, a.E⟩, a.rootKey, a.pairKeys⟩
end
theorem second_iff {x y : SecondEntry (At S W c) × W.identity.Sig} : x = y ↔ (secondAt c' x.1, x.2) = (secondAt c' y.1, y.2) :=
  ⟨fun e => e ▸ rfl, fun e => congrArg (fun z => (secondAt c z.1, z.2)) e⟩
theorem third_iff {x y : ThirdEntry (At S W c)} : x = y ↔ thirdAt c' x = thirdAt c' y := ⟨fun e => e ▸ rfl, congrArg (thirdAt c)⟩
theorem desc_iff {x y : Description (At S W c)} : descAt c' x = descAt c' y ↔ x = y := ⟨congrArg (descAt c), fun e => e ▸ rfl⟩
theorem message_back (m : Message (At S W c)) : messageAt c (messageAt c' m) = m := by cases m <;> rfl

/-! ## The routines -/
section
variable {key seed : Key} {sid : Rime.Dig} {C : PieceSet (At S W c)} {i j : Fin ρ.T} {p : Description (At S W c)}
theorem tries_maps : ∀ l seen, Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (pieceTries key sid C l seen) (pieceTries key sid C l seen)
  | [], _ => .fail
  | r :: l, seen => by
    rw [pieceTries, pieceTries]
    exact .same (.hash _) fun _ => .same (.need _) fun _ => .same (.hash _) fun _ => .ite .rfl (.pure rfl) (tries_maps l _)
theorem piece_maps : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (piece seed sid C) (piece seed sid C) := .same (.hash _) fun _ => tries_maps _ _
theorem pieceAt_maps (b) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (pieceAt seed sid C b) (pieceAt seed sid C b) :=
  .same (.need _) fun _ => .same (.hash _) fun _ => .same (.hash _) fun _ => .need _
theorem keyId_maps : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (keyId key sid i j) (keyId key sid i j) := .same (.hash _) fun _ => .pure rfl
theorem load_maps (P : Public (At S W c)) (x : Bytes) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (heldAt c') (load P i x) (load (publicAt c' P) i x) := by
  unfold load
  repeat' first
    | intro _
    | with_reducible first
      | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
      | exact .fail | exact .expand _ | exact .need _ | exact .draw _
      | exact keyId_maps | exact pieceAt_maps _
    | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
    | exact Maps.hash _ | dsimp only | exact keyId_maps | exact pieceAt_maps _ | apply Maps.same | apply Maps.mapM'
theorem check_maps (r : RecoveryData (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (groupAt c') (check p r) (check (descAt c' p) (dataAt c' r)) := by
  unfold check
  repeat' first
    | intro _
    | with_reducible first
      | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
      | exact .fail | exact .expand _ | exact .need _ | exact .draw _
    | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
    | exact Maps.hash _ | dsimp only | apply Maps.same | apply Maps.mapM'
theorem unbox_maps (g : Rime.Dig) (n : ℕ) (b : Box) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (unbox seed g n b) (unbox seed g n b) := by
  unfold unbox
  repeat' first
    | intro _
    | with_reducible first
      | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
      | exact .fail | exact .expand _ | exact .need _ | exact .draw _
    | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
    | exact Maps.hash _ | dsimp only | apply Maps.same | apply Maps.mapM'
theorem recover_maps (r : RecoveryData (At S W c)) :
    Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (Prod.map (groupAt c') (heldAt c')) (recover p seed i r) (recover (descAt c' p) seed i (dataAt c' r)) :=
  (check_maps r).bind fun _ => (unbox_maps ..).same fun _ => (load_maps ..).bind fun _ => .pure rfl
theorem unboxed_maps (r : RecoveryData (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (unboxed p seed i r) (unboxed (descAt c' p) seed i (dataAt c' r)) :=
  (check_maps r).bind fun _ => unbox_maps ..
theorem sign_maps (x : String) (m : Rime.Dig) (r : Key) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (identitySign seed x m r) (identitySign seed x m r) := by
  unfold identitySign
  repeat' first
    | intro _
    | with_reducible first
      | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
      | exact .fail | exact .expand _ | exact .need _ | exact .draw _
    | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
    | exact Maps.hash _ | dsimp only | apply Maps.same | apply Maps.mapM'
theorem seeds_maps (rs : Rime.Dig) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (dealSeeds rs i j) (dealSeeds rs i j) := .mapM' rfl fun _ => by exact .hash _
theorem view_maps (V : Rime.Dig) (k : ℕ) (e : Fin ρ.T → Entry (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id (view V k e) (view V k fun j => entryAt c' (e j)) :=
  .same (.mapM' rfl fun _ => by exact .hash _) fun _ => .hash _
theorem start_maps : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (Prod.map (messageAt c') (runAt c')) (Keygen.start p seed i) (Keygen.start (descAt c' p) seed i) := by
  unfold Keygen.start
  repeat' first
    | intro _
    | with_reducible first
      | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
      | exact .fail | exact .expand _ | exact .need _ | exact .draw _
      | exact seeds_maps _
    | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
    | exact Maps.hash _ | dsimp only | exact seeds_maps _ | apply Maps.same | apply Maps.mapM'
theorem dealer_at (U : PieceSet (At S W c)) : dealer (G := At S W c') U = dealer (G := At S W c) U := rfl
theorem step_maps (a : Run (At S W c)) (r : Reply (At S W c)) :
    Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (Prod.map (messageAt c') (Option.map (runAt c'))) (a.step p seed i r) ((runAt c' a).step (descAt c' p) seed i (replyAt c' r)) := by
  cases a <;> cases r <;> first | exact .fail | skip
  all_goals
    rw [runAt, replyAt, Run.step, Run.step]
    repeat' first
      | intro _
      | with_reducible first
        | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
        | exact .fail | exact .expand _ | exact .need _ | exact .draw _
        | exact seeds_maps _ | exact keyId_maps | exact piece_maps | exact sign_maps .. | exact view_maps .. | exact unbox_maps .. | exact (load_maps ..).discard
      | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
      | exact Maps.hash _ | dsimp only | (rw [dealer_at (c := c) (c' := c')]; cases dealer _) | exact seeds_maps _ | exact keyId_maps | exact piece_maps | exact sign_maps .. | exact view_maps .. | exact unbox_maps .. | exact (load_maps ..).discard | apply Maps.same | apply Maps.mapM'
theorem spill_maps (a : Run (At S W c)) (r : Reply (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (messageAt c') (a.spill i r) ((runAt c' a).spill i (replyAt c' r)) := by
  cases a <;> cases r <;> first | exact .pure rfl | skip
  all_goals
    rw [runAt, replyAt, Run.spill, Run.spill]
    repeat' first
      | intro _
      | with_reducible first
        | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
        | exact .fail | exact .expand _ | exact .need _ | exact .draw _
        | exact view_maps ..
      | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
      | exact Maps.hash _ | dsimp only | exact view_maps .. | apply Maps.same | apply Maps.mapM'
theorem root_maps (z : Root (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id z.value (Root.value (z.map (descAt c') id)) := by cases z <;> exact .hash _
theorem trail_maps (z : Trail (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id z.value (trailAt c' z).value := by
  cases z
  exacts [root_maps _, (root_maps _).same fun _ => .hash _, .same (.hash _) fun _ => .hash _]
theorem away_maps (x : Away (At S W c)) : Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') (cast (away_reply c' x).symm) (x.answer seed) ((awayAt c' x).answer seed) := by
  cases x
  all_goals
    show Maps (pr := pr) (S := S) (W := W) (D := D) (c := c) (c' := c') id _ _
    simp only [awayAt, Away.answer]
    repeat' first
      | intro _
      | with_reducible first
        | apply Maps.same | apply Maps.map | apply Maps.mapM' | apply Maps.all' | apply Maps.elim | apply Maps.ite | apply Maps.pure | apply Maps.test
        | exact .fail | exact .expand _ | exact .need _ | exact .draw _
        | exact root_maps _ | exact trail_maps _ | exact sign_maps ..
      | exact rfl | exact Iff.rfl | exact second_iff | exact third_iff | exact and_congr_right' (and_congr_right' third_iff)
      | exact Maps.hash _ | dsimp only | exact root_maps _ | exact trail_maps _ | exact sign_maps .. | apply Maps.same | apply Maps.mapM'
end
end EarnedProperties.Seeds
