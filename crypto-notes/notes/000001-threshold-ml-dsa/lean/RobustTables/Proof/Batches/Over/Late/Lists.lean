import RobustTables.Proof.Batches.Over.Late.Steps

/-! # After the message: disputes, sums and points on a showing, and the calls of the book -/
noncomputable section
namespace RobustTables.Batch.Over.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (Chal coupled_maps coupled_binds)
open RobustTables.After (Wires Lates secs secsOf padded lockOf bodyOf streamOf tagsOf)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {ε : ℝ}
  {E : Extra (F.setting C C')} {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
open RobustTables.After (Gives Hasher rearBy wireBy)
open MoulinTables.Run.Late (Lite Keeps)

theorem bodyView_total (v : View p) (i : ℕ) : (bodyView v i).total ≤ v.total := by
  unfold bodyView
  cases e : ((List.range' 1 v.steps.length).map (upTo v)).find? fun u => decide (Released u i) with
  | none => exact le_rfl
  | some u =>
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    exact After.upTo_total v n
variable (hR : F.R.Ok ε) (sh : Shared g)
include hR sh

/-! ## Disputes -/
theorem steps_dispute (j n h dl ch) : Steps X N g key c υ ω (.dispute j n h dl ch) := steps_pure fun s _ _ _ M m V R => by
  generalize lay M m (mineAt s (actor (.dispute j n h dl ch : Y.firm.Step))) = W at R ⊢
  have hW := held_eq R (some j)
  have seen : W.seen j n = (mineAt s (some j)).seen j n := by rw [hW]
  show ∃ y a b, Gives _ (step C {j} N _ _ (mineAt s (some j), _)) (y, a) ∧ _
  cases ho : (mineAt s (some j)).seen j n with
  | none =>
    refine ⟨none, _, _, ?_, ?_, went_refl R (some j)⟩
    · simp only [step, ho]; exact .pure _
    · simp only [step, seen, ho]; exact .pure _
  | some o =>
    have kept : Kept s.held.desk.book j n o := R.desks.lists j n o (.inr ho)
    have rd := reads_kept R kept (D := (mineAt s (some j)).desk) (D' := W.desk) rfl rfl o.chals
    have c₁ : ((j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent) ↔
        (j, n) ∈ (mineAt s (some j)).holds ∧ (mineAt s (some j)).answered j n = none ∧ h ≤ o.sent := by rw [hW]
    have c₂ (q : h ≤ o.sent) : After.Dispute.Passes C'.1 (wires g.right) j h ch o W.desk ↔
        After.Dispute.Passes {j} (wires g.left) j h ch o (mineAt s (some j)).desk := by
      have := sent_le kept
      rw [After.Dispute.Passes, After.Dispute.Passes, ← After.secs_list (wires g.right) (After.bodyView_list o.view (h - 1)),
        chain_eq (rd.list (After.bodyView_list o.view (h - 1))) _ ((Ends.done_le _).trans (bodyView_total ..)) ((Nat.mod_le ..).trans (by omega))]
    have pd : After.padSum C (wires g.left) (lates g.left) = After.padSum C (wires g.right) (lates g.right) := by
      funext v e
      rw [After.padSum, pad_eq _ (Shared.wires sh), Shared.lates sh]; rfl
    have op : After.Dispute.opens C C'.1 (wires g.right) (lates g.right) j h o key W.desk V =
        After.Dispute.opens C {j} (wires g.left) (lates g.left) j h o (key.1, 0) (mineAt s (some j)).desk { shifts := s.shifts } := by
      rw [After.Dispute.opens, After.Dispute.opens, pd, terms, terms, terms_eq hR rd _ le_rfl]
    have sk : After.Dispute.sketches C (wires g.right) (lates g.right) j h dl o = After.Dispute.sketches C (wires g.left) (lates g.left) j h dl o := by
      funext l
      simp only [After.Dispute.sketches, After.sketchOf, pd]
      rw [Shared.lates sh]
    by_cases q : ((j, n) ∈ (mineAt s (some j)).holds ∧ (mineAt s (some j)).answered j n = none ∧ h ≤ o.sent) ∧
        After.Dispute.Passes {j} (wires g.left) j h ch o (mineAt s (some j)).desk
    · refine ⟨_, _, _, fun t => (After.Dispute.law_step ho _ t).trans (if_pos q), fun t => (After.Dispute.law_step (seen.trans ho) _ t).trans
        ((if_pos ⟨c₁.2 q.1, (c₂ q.1.2.2).2 q.2⟩).trans ?_), went_of R (Run.Late.keeps_leave (lists_kept R) j n fun _ => False) rfl rfl⟩
      rw [op, sk]
      conv_lhs => rw [hW]
      rfl
    · exact ⟨_, _, _, fun t => (After.Dispute.law_step ho _ t).trans (if_neg q), fun t => (After.Dispute.law_step (seen.trans ho) _ t).trans
        (if_neg fun z => q ⟨c₁.1 z.1, (c₂ z.1.2.2).1 z.2⟩), went_refl R (some j)⟩

/-! ## Showings -/
section Showing
variable {β : Type} {s : Home Y} {e : Eng E} {r : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p} (R : Rel X g key c υ ω (s, e) (r, G, W, V))
include R
omit hR sh in
theorem showing (j n) (i : Fin 16) (k) (f f' : Open p → Y.firm.Held → Y.firm.Rear (β × Y.firm.Held))
    (hf : ∀ o D, Kept s.held.desk.book j n o → i.val < o.sent → (D.desk.named = fun y => some (s.mine j y)) →
      ∃ y H, Gives (hostOf g.left) (f o D) (y, H) ∧ Gives (hostOf g.right) (f' o (other W D)) (y, other W H) ∧ H.toCore = D.toCore) :
    ∃ y a b, Gives (hostOf g.left) (onShowing C {j} N (key.1, 0) j n i k (mineAt s (some j)) { shifts := s.shifts } f) (y, a) ∧
      Gives (hostOf g.right) (onShowing C C'.1 N key j n i k W V f') (y, b) ∧ Went s.held.desk.book W V a b := by
  have hW := held_eq R (some j)
  have iff (o) : After.Showing.Passes C'.1 (wires g.right) W.toCore W.holds j n i k o ↔
      After.Showing.Passes {j} (wires g.left) (mineAt s (some j)).toCore (mineAt s (some j)).holds j n i k o := by
    have seen : W.seen j n = (mineAt s (some j)).seen j n := by rw [hW]
    have hs : W.holds = (mineAt s (some j)).holds := by rw [hW]
    simp only [After.Showing.Passes, seen, hs]
    refine and_congr_right fun ho => and_congr_right fun q => ?_
    have kept : Kept s.held.desk.book j n o := R.desks.lists j n o (.inr ho)
    have := accept_eq (reads_kept R kept (D := (mineAt s (some j)).desk) (D' := W.desk) rfl rfl []) (q.2.trans_le (sent_le kept))
      (wires g.left (.kitKeys (position o.view i).kit))
    exact ⟨fun z => z.trans this.symm, fun z => z.trans this⟩
  by_cases q : ∃ o, After.Showing.Passes {j} (wires g.left) (mineAt s (some j)).toCore (mineAt s (some j)).holds j n i k o
  · obtain ⟨o, q⟩ := q
    obtain ⟨a, b⟩ := shown_eq R (wires g.left) j n i k
    obtain ⟨y, H, u, u', z⟩ := hf o { mineAt s (some j) with toCore := After.Showing.past {j} (wires g.left) (mineAt s (some j)).toCore j n i k }
      (R.desks.lists j n o (.inr q.1)) q.2.1.2 rfl
    refine ⟨some y, _, _, fun t => (After.Showing.left_pass q _ f t).trans (u.map _ t), fun t => (After.Showing.left_pass ((iff o).2 q) _ f' t).trans ?_,
      went_of R b (congrArg (·.desk.book) z) (congrArg (·.seen) z)⟩
    refine Eq.trans (congrArg (fun D => lawWith _ (_ <$> f' o D) t) ?_) (u'.map _ t)
    simp only [After.Showing.past, a]
    conv_lhs => rw [hW]
  · exact ⟨none, _, _, After.Showing.left_fail (fun o z => q ⟨o, z⟩) _ f, After.Showing.left_fail (fun o z => q ⟨o, (iff o).1 z⟩) _ f', went_refl R (some j)⟩
omit sh in
theorem placesAt_eq {j n o} (k : Kept s.held.desk.book j n o) {i} (hi : i < o.sent) {D : Y.firm.Held} (a : D.desk.named = fun y => some (s.mine j y))
    {v : View p} (hv : v.list = o.view.list) (U ch) :
    placesAt C'.1 key (other W D).desk V v i ch j = placesAt {j} (key.1, 0) D.desk U v i ch j :=
  (places_eq hR ((reads_kept R k (D := D.desk) (D' := (other W D).desk) a rfl []).list hv) (hi.trans_le (sent_le k)) _ _ ch).symm
end Showing
theorem steps_lanes (j n i k t) : Steps X N g key c υ ω (.lanes j n i k t) := steps_pure fun s _ _ _ M m V R => by
  generalize lay M m (mineAt s (actor (.lanes j n i k t : Y.firm.Step))) = W at R ⊢
  simp only [step]
  refine showing R j n i k _ _ fun o D kept hi a => ?_
  let y := laneSums (lates g.left (.inl (.lanes (bodyView o.view i) i t)))
    (placesAt {j} (key.1, 0) D.desk { shifts := s.shifts } (bodyView o.view i) i (o.chals.getD i 0) j)
  refine ⟨y, { D with told := update D.told j (insert (.lanes (bodyView o.view i) i (o.chals.getD i 0) t y) (D.told j)) }, ?_, ?_, rfl⟩
  · exact (After.gives_asked _ _ _ _).bind (.pure _)
  · refine (After.gives_asked _ _ _ _).bind ?_
    rw [placesAt_eq hR R kept hi a (After.bodyView_list ..) { shifts := s.shifts }, ← Shared.lates sh]
    exact .pure _
omit sh in
theorem steps_places (j n i k) : Steps X N g key c υ ω (.places j n i k) := steps_pure fun s _ _ _ M m V R => by
  generalize lay M m (mineAt s (actor (.places j n i k : Y.firm.Step))) = W at R ⊢
  simp only [step]
  refine showing R j n i k _ _ fun o D kept hi a => ⟨_, D, .pure _, ?_, rfl⟩
  rw [placesAt_eq hR R kept hi a rfl { shifts := s.shifts }]
  exact .pure _

/-! ## Calls of the book -/
section Book
omit hR sh
theorem booked_eq (o : Ora Y) (key : Key) (D : Finset p.Party) (x : Call p) (W : Desk F.R) (V) :
    fixed (rear o) (lift (booked C N key D x (W, V))) = lawWith (Ends.beside o.H (Ends.half key)) (Book.step C D N x W.book) V := by
  rw [fixed_lift, booked, Run.Late.fixed_serve]
  congr 1
  funext z V
  rcases z with z | z
  · rfl
  · simp only [Ends.beside, Ends.half]; split_ifs; exacts [fixed_sample .., rfl]
theorem lite_key {α : Type} (h : Bytes → Out) (key key' : Key) {x : MoulinTables.Code p α} (l : Lite x) (V : Vault p) :
    lawWith (Ends.beside h (Ends.half key)) x V = lawWith (Ends.beside h (Ends.half key')) x V := by
  induction x generalizing V with
  | ret a => rfl
  | draw μ k ih => exact congrArg μ.bind (funext fun b => ih b (l b) V)
  | ask z k ih =>
    have e : Ends.beside h (Ends.half key) z V = Ends.beside h (Ends.half key') z V := by
      rcases z with z | z
      · rfl
      · by_cases s : Wire.Stays z
        · obtain ⟨κ, l, i, rfl⟩ := l.1 s; rfl
        · simp only [Ends.beside, Ends.half, if_neg s]
    simp only [lawWith, e]
    exact congrArg _ (funext fun r => ih _ (l.2 _) _)
theorem step_free {x : Call p} (h : Frame.Late x) (D D' : Finset p.Party) (B : Book p) : Book.step C D N x B = Book.step C D' N x B := by
  unfold Book.step
  cases B.key with
  | none => rfl
  | some k => cases x <;> first | rfl | exact h.elim
/-- The sender, label and challenges of the message that a call sends. -/
def sends (B : Book p) : (x : Call p) → x.Reply → Option (p.Party × Label p × List Chal)
  | .list j l, some _ => some (j, .list l, [])
  | .step j n .., some _ => (B.lists j n).map fun o => (j, .step o.view, o.chals)
  | _, _ => none
theorem note_eq {x : Call p} (lt : Frame.Late x) (W : Y.firm.Core) (m) (B : Book p) (M) (y : x.Reply) : W.note m (Run.Late.remade M B) x y =
    (⟨{ W.desk with book := Run.Late.remade M B }, fun j c => if (sends B x y).isSome ∧ listOf x = some (j, c) then B.lists j c else W.seen j c⟩, sends B x y) := by
  cases x with
  | list | step => cases y <;> rfl
  | plus | take | close | spend | restart => rfl
  | _ => exact lt.elim
end Book

theorem steps_call {x : Call p} (lt : Frame.Late x) (m) : Steps X N g key c υ ω (.call x m) := by
  rintro ⟨s, e⟩ ⟨r, G, W, V⟩ R
  dsimp only
  generalize ha : actor (.call x m : Y.firm.Step) = a
  have hW := held_eq R a
  have hb : W.desk.book = Run.Late.remade W.desk.book.made s.held.desk.book := congrArg (·.desk.book) hW
  have hc : W.desk.committed = (mineAt s a).desk.committed := congrArg (·.desk.committed) hW
  have ad : W.desk.Admits x ↔ (mineAt s a).desk.Admits x := by cases x <;> simp only [Desk.Admits, hc]
  simp only [step, ad]
  split_ifs with w
  swap
  · exact .pure ⟨rfl, went_refl R a⟩
  have af : Run.Late.After x := .inl lt
  have eL : fixed (rear g.left) (lift (booked C N (key.1, 0) a.toFinset x ((mineAt s a).desk, { shifts := s.shifts }))) =
      lawWith (Ends.beside g.right.H (Ends.half key)) (Book.step C C'.1 N x s.held.desk.book) { shifts := s.shifts } := by
    rw [booked_eq, step_free lt _ C'.1, lite_key _ _ key (Run.Late.lite_step _ _ _ af _), Shared.H sh]; rfl
  have eR : fixed (rear g.right) (lift (booked C N key C'.1 x (W.desk, V))) =
      (lawWith (Ends.beside g.right.H (Ends.half key)) (Book.step C C'.1 N x s.held.desk.book) { shifts := s.shifts }).map
        fun r => ((r.1.1, Run.Late.remade W.desk.book.made r.1.2), { V with shifts := r.2.shifts }) := by
    rw [booked_eq, hb, Run.Late.step_made _ _ _ af s.held.desk.book, lawWith_map,
      Run.Late.lite_law _ _ (Run.Late.lite_step _ _ _ af _) { shifts := s.shifts } V R.desks.shifts, PMF.map_comp]; rfl
  rw [fixed_bind, fixed_bind, eL, eR, PMF.bind_map]
  refine coupled_binds _ fun z hz => ?_
  obtain ⟨⟨y, B⟩, U⟩ := z
  have go := Ends.goes (Ends.fair_half key) R.fronts.dealer.2.2 x _ hz
  have k := Run.Late.keeps_goes (lists_kept R) af go
  have n₁ := note_eq lt (mineAt s a).toCore m B B.made y
  have n₂ := note_eq lt W.toCore m B W.desk.book.made y
  have seen (j n o) (q : (if (sends B x y).isSome ∧ listOf x = some (j, n) then B.lists j n else s.held.seen j n) = some o) : Kept B j n o := by
    split_ifs at q
    exacts [k.lists j n o q, kept_marks (R.desks.lists j n o (.inr q)) k.marks]
  change (mineAt s a).toCore.note m B x y = _ at n₁
  simp only [comp_apply, n₁, n₂]
  rcases q : sends B x y with _ | ⟨j, l, chals⟩ <;> rw [q] at seen
  · refine .pure ⟨rfl, rfl, ?_, k, seen⟩
    conv_lhs => rw [hW]
  · have back {z} (h : B.mark j z ≠ none) := (k.marks j z).1 h
    obtain ⟨rfl, v, n, hl, ht, rd⟩ : a = some j ∧ ∃ (v : View p) (n : ℕ), (l = .list v.list ∨ l = .step v) ∧ v.total ≤ n ∧
        ∀ D D' : Desk F.R, (D.named = fun y => some (s.mine j y)) → D'.named = W.desk.named →
          Reads C' g.right key V j (D.setting chals) (D'.setting chals) v n := by
      cases x with
      | list j' l' =>
        cases y with
        | none => cases q
        | some y =>
          cases q
          have u : s.held.desk.book.Lists j l' := by
            dsimp only at go
            generalize B = B' at go
            cases go <;> assumption
          exact ⟨ha.symm, { list := l' }, 0, .inl rfl, le_rfl, fun _ _ a b => reads_of R (by simp [u.coin]) (fun y hy => by simp [u.items y hy])
            u.valid.2.2.2.1 (Nat.zero_le _) a b _⟩
      | step j' n toss reply more =>
        cases y with
        | none => cases q
        | some y =>
          obtain ⟨o, ho, q⟩ := Option.map_eq_some_iff.1 q
          cases q
          exact ⟨ha.symm, o.view, _, .inr rfl, le_rfl, fun _ _ a b =>
            reads_kept R (kept_marks (k.lists j n o ho) fun _ _ => (k.marks _ _).symm) a b _⟩
      | _ => cases q
    have rd' := rd { (mineAt s (some j)).desk with book := B } { W.desk with book := Run.Late.remade W.desk.book.made B } rfl rfl
    have rd'' : Reads C' g.right key { V with shifts := U.shifts } j _ _ v n :=
      ⟨rd'.key, rd'.chals, rd'.coin, rd'.short, rd'.items⟩
    dsimp only
    rw [fixed_bind, fixed_bind, fixed_gives (After.gives_send _ _ _ _ _ _ _ _ _), fixed_gives (After.gives_send _ _ _ _ _ _ _ _ _), PMF.pure_bind, PMF.pure_bind,
      show (some j).toFinset = {j} from rfl, sent_eq hR rd'' _ _ (Shared.wires sh) ht hl, Shared.lates sh]
    refine .pure ⟨rfl, rfl, ?_, k, seen⟩
    conv_lhs => rw [hW]

end RobustTables.Batch.Over.Late

namespace RobustTables.Batch.Over
open Late
/-- **The moves after the message.** -/
theorem simLate : SimLate := fun _ _ _ _ _ _ _ _ _ J _ _ _ _ _ x sh h => by
  have hR := J.fine.ok.rings
  cases x with
  | move x =>
    cases x with
    | late x =>
      by_cases s : Stays (.late x)
      swap
      · exact agree_gone s
      refine agree_of s ?_
      cases x with
      | hash z => exact steps_hash sh z
      | ask z => exact steps_ask sh z
      | masks d => exact steps_masks sh d
      | pads l e => exact steps_pads sh l e
      | call x m => exact steps_call hR sh s m
      | «show» j n i k => exact steps_show j n i k
      | dispute j n m dl ch => exact steps_dispute hR sh j n m dl ch
      | sign j n l => exact steps_sign j n l
      | pair j l d ψ ψ' => exact steps_pair sh j l d ψ ψ'
      | lanes j n i k t => exact steps_lanes hR sh j n i k t
      | places j n i k => exact steps_places hR j n i k
      | dismiss j n => exact steps_dismiss j n
      | probe | judge => exact s.elim
    | _ => exact h.elim
  | _ => exact h.elim
end RobustTables.Batch.Over
