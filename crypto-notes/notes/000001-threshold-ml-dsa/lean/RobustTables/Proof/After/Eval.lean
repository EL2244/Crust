import RobustTables.Proof.After.Trail

/-! # After the message: code under fixed tables -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {τ : Type}

/-! ## Rules -/
section
variable {Q Z σ α β : Type} {A : Q → Type} {V : Z → Type} {H : (x : Q) → σ → PMF (A x × σ)}
theorem law_lift (g : (z : Z) → V z) (c : Prog Q A α) (t : σ) : lawWith (beside H g) (lift c) t = lawWith H c t := by
  rw [lift, lawWith_via]
  exact congrArg (fun k => lawWith k c t) (funext fun x => funext fun s => lawWith_call (beside H g) (.inl x) s)
namespace Gives
theorem pure (v : α) : Gives H (Pure.pure v) v := fun _ => rfl
/-- The form for rewriting. -/
theorem seq {c : Prog Q A α} {v} (h : Gives H c v) (f : α → Prog Q A β) (t : σ) : lawWith H (c >>= f) t = lawWith H (f v) t := by
  rw [lawWith_seq, h, PMF.pure_bind]
theorem law_map {c : Prog Q A α} {v} (h : Gives H c v) (f : α → β) (t : σ) : lawWith H (f <$> c) t = .pure (f v, t) := by
  rw [lawWith_map, h, PMF.pure_map]
theorem bind {c : Prog Q A α} {f : α → Prog Q A β} {v w} (h : Gives H c v) (h' : Gives H (f v) w) : Gives H (c >>= f) w :=
  fun t => (h.seq f t).trans (h' t)
theorem map {c : Prog Q A α} {v} (h : Gives H c v) (f : α → β) : Gives H (f <$> c) (f v) := h.law_map f
theorem ite {P : Prop} [Decidable P] {c c' : Prog Q A α} {v v'} (h : P → Gives H c v) (h' : ¬ P → Gives H c' v') :
    Gives H (if P then c else c') (if P then v else v') := by
  split_ifs with e
  exacts [h e, h' e]
theorem of_eq {c : Prog Q A α} {v w} (h : Gives H c v) (e : v = w) : Gives H c w := e ▸ h
theorem each {n : ℕ} {f : Fin n → Prog Q A α} {v : Fin n → α} (h : ∀ i, Gives H (f i) (v i)) : Gives H (Common.each n f) v := by
  induction n with
  | zero => exact (pure _).of_eq (Subsingleton.elim _ _)
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind ((pure _).of_eq (Fin.cons_self_tail v)))
theorem mapM {l : List β} {f : β → Prog Q A α} {v : β → α} (h : ∀ b ∈ l, Gives H (f b) (v b)) : Gives H (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact pure _
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b List.mem_cons_self).bind ((ih fun b m => h b (List.mem_cons_of_mem _ m)).bind (pure _))
theorem lift {c : Prog Q A α} {v} (h : Gives H c v) (g : (z : Z) → V z) : Gives (beside H g) (RobustTables.lift c) v :=
  fun t => (law_lift g c t).trans (h t)
theorem own (g : (z : Z) → V z) (z : Z) : Gives (beside H g) (RobustTables.own z) (g z) := fun t => lawWith_call (beside H g) (.inr z) t
end Gives
end

variable (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (G : Hasher τ) (γ : Wires X) (α : Lates X) (c : Cells p)
/-! ## Code on messages -/
theorem gives_look (z : Table X.R) : Gives (wireBy G γ) (look z) (γ z) := fun t => lawWith_call (wireBy G γ) (.inr z) t
theorem gives_secretsOf (l : Label p) : Gives (wireBy G γ) (secretsOf l) (secsOf γ l) := by
  cases l with
  | step v =>
    refine (gives_look G γ _).bind ?_
    refine (Gives.each fun i => gives_look G γ (.kitKeys (position v i).kit)).bind ?_
    exact .pure _
  | _ => exact .pure _
theorem gives_locked (σ o j) (l : Label p) : Gives (wireBy G γ) (locked C' σ o (secsOf γ l) j l) (lockOf C' γ σ o j l) := by
  cases l with
  | step v => exact Gives.each fun i => .ite (fun _ => (gives_look G γ _).map _) fun _ => .pure _
  | _ => exact .pure _
theorem gives_streams (σ j) (l : Label p) : Gives (wireBy G γ) (streams C' σ (secsOf γ l) j l) (streamOf C' γ σ j l) := by
  cases l with
  | step v => exact (Gives.each (v := bodyOf C' γ σ j v) fun i => .ite (fun _ => gives_look G γ _) fun _ => .pure _).map _
  | _ => exact .pure _
theorem gives_sendLow (σ o j) (l : Label p) :
    Gives (wireBy G γ) (Wire.send C C' σ o 0 j l) ((paddedLow C C' γ σ o j l, lockOf C' γ σ o j l) + streamOf C' γ σ j l) :=
  (gives_secretsOf G γ l).bind ((gives_look G γ _).bind ((gives_locked C' G γ σ o j l).bind ((gives_streams C' G γ σ j l).bind (.pure _))))
/-- A step of the book that is a value. -/
theorem gives_booked {F : Finset p.Party} {x : Call p} {W : Desk X.R} {r} (h : Book.step C F Q x W.book = pure r) (V : Vault p) :
    Gives (wireBy G γ) (booked C Q key F x (W, V)) (r, V) := by
  rw [booked, h]; exact .pure _
theorem step_reclaim {B : Book p} {j n i o} (h : B.lists j n = some o) (hi : i < o.sent) :
    Book.step C univ Q (.reclaim j n i) B = pure ((), reclaimed B j n i o) := by
  unfold Book.step reclaimed
  cases e : B.key with
  | none => simp only [if_true]
  | some k => simp only [Book.act, h, hi, mem_univ, true_or, and_self, if_true, reduceCtorEq, if_false]
theorem gives_show (W : Desk X.R) (V : Vault p) (j n i k) : Gives (wireBy G γ) (Wire.move C C' Q key (.show j n i k) (W, V))
    ((shown C' γ W j n i k).1, { W with book := (shown C' γ W j n i k).2 }, V) := by
  simp only [Wire.move, shown, Desk.kitAt]
  cases h : W.book.lists j n with
  | none => exact .pure _
  | some o =>
    by_cases hi : i < o.sent
    · simp only [Option.bind_some, hi, if_true, Option.elim_some, true_and]
      refine (gives_look G γ _).bind ?_
      split_ifs with e
      · exact (gives_booked C Q key G γ (step_reclaim C Q h hi) V).map _
      · exact .pure _
    · simp only [Option.bind_some, hi, if_false, Option.elim_none, false_and]
      exact .pure _
theorem gives_close {W : Desk X.R} (h : W.book.key ≠ none) (V : Vault p) (j n named) :
    Gives (wireBy G γ) (Wire.move C C' Q key (.call (.close j n) named) (W, V)) (((), none), { W with book := W.book.leave j n fun _ => False }, V) := by
  have e : Book.step C C' Q (.close j n) W.book = pure ((), W.book.leave j n fun _ => False) := by
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 h
    unfold Book.step
    rw [e]; rfl
  rw [Wire.move, if_pos (show W.Admits (.close j n) from trivial)]
  refine (gives_booked C Q key G γ e V).bind ?_
  exact .pure _

/-! ## Code after the message -/
theorem gives_asked (z : X.Late) : Gives (rearBy G γ α) (asked z) (α (.inl z)) := Gives.own α (.inl z)
theorem gives_masksOf (d : X.Dispute) : Gives (rearBy G γ α) (masksOf d) (α (.inr d)) := Gives.own α (.inr d)
theorem gives_secrets (v : View p) : Gives (rearBy G γ α) (secrets v) (secs γ v) := (gives_secretsOf G γ (.step v)).lift α
theorem gives_padsAt (l : Label p) : Gives (rearBy G γ α) (padsAt C l) (pad C γ α l) :=
  ((gives_look G γ (.pads l)).lift α).bind ((gives_asked G γ α (.known l)).bind (.pure _))
theorem sum_apply {ι β A : Type} [AddCommMonoid A] (l : List β) (f : β → ι → A) (i : ι) : (l.map f).sum i = (l.map fun b => f b i).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
theorem gives_pairPads (j : p.Party) (v : View p) : Gives (rearBy G γ α) (pairPads C j v) fun i => padSum C γ α v s(j, i) :=
  ((Gives.mapM (v := fun l i => spread l (l.gather j fun _ => pad C γ α l s(j, i))) fun l _ => (gives_padsAt C G γ α l).map _).map List.sum).of_eq
    (funext fun i => by rw [sum_apply, padSum_eq]; rfl)
theorem gives_tags {Z σ : Type} {Y : Z → Type} {H : (x : Z) → σ → PMF (Y x × σ)} {tag : View p → Fin 16 → X.Keyed → Prog Z Y Tag} {f}
    (h : ∀ v i k, Gives H (tag v i k) (f v i k)) (σ : Setting X.R) (s j l) : Gives H (tags C' tag σ s j l) (tagsOf C' σ j f s l) := by
  cases l with
  | step v =>
    refine Gives.of_eq (v := if sent v < done v then (f v (.ofNat 16 (sent v)) (.chain (σ.chain C' v s (.ofNat 16 (sent v)) j)),
      (tagsOf C' σ j f s (.step v)).2) else (0, (tagsOf C' σ j f s (.step v)).2)) (.ite (fun _ => (h _ _ _).bind ?_) fun _ => (Gives.pure _).bind ?_) ?_
    on_goal 3 => simp only [tagsOf]; split_ifs <;> rfl
    all_goals
      refine Gives.bind (v := (tagsOf C' σ j f s (.step v)).2) (Gives.each fun i => .ite (fun _ => ?_) fun _ => .pure _) ?_
      · refine (h _ _ _).bind ?_
        refine (h _ _ _).bind ?_
        exact .pure _
      · exact .pure _
  | _ => exact .pure _
theorem gives_send (σ o j) (l : Label p) : Gives (rearBy G γ α) (Firm.send C C' σ o j l)
    ((padded C C' γ α σ o j l, lockOf C' γ σ o j l) + streamOf C' γ σ j l, tagsOf C' σ j (fun v i k => α (.inl (.tag v i j k))) (secsOf γ l) l) :=
  ((gives_secretsOf G γ l).lift α).bind ((gives_padsAt C G γ α l).bind (((gives_locked C' G γ σ o j l).lift α).bind
    (((gives_streams C' G γ σ j l).lift α).bind ((gives_tags C' (fun v i k => gives_asked G γ α (.tag v i j k)) σ _ j l).bind (.pure _)))))
theorem gives_holds (W : Desk X.R) (V j) (a : X.Aft) : Gives (rearBy G γ α) (a.holds C' key W V j) (Holds C' key γ α W V j a) := by
  cases a with
  | lanes v i c s y => exact (gives_asked G γ α (.lanes v i s)).map _
  | row d mine ψ => exact (gives_secrets G γ α _).bind ((gives_asked G γ α (.weights d)).bind ((gives_masksOf G γ α d).bind (.pure _)))

/-! ## Code of the translator -/
theorem gives_drawnLate (z : X.Late) : Gives (codeBy C C' Q ν key G γ α c) (drawnLate z) (α (.inl z)) := (Gives.own α (.inl z)).lift c
theorem gives_drawnMasks (d : X.Dispute) : Gives (codeBy C C' Q ν key G γ α c) (drawnMasks d) (α (.inr d)) := (Gives.own α (.inr d)).lift c
theorem gives_ownTag (j v i) (k : X.Keyed) :
    Gives (codeBy C C' Q ν key G γ α c) (ownTag C' j v i k) (if j ∈ C' then α (.inl (.tag v i j k)) else c (v, i, j, k.kind)) :=
  .ite (fun _ => gives_drawnLate C C' Q ν key G γ α c (.tag v i j k)) fun _ => Gives.own (V := fun _ : Spot p => Tag) c _
theorem law_low (x : X.Low) (u : Spare × X.Core × Vault p) (t : τ) : lawWith (codeBy C C' Q ν key G γ α c) (low x) (u, t) =
    (lawWith (wireBy G γ) (lowMove C' (moveWith ν C C' Q key) key x u) t).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [Firm.low, law_lift, law_lift]
  exact lawWith_call (lowBy C C' Q ν key G γ) (.inr x) (u, t)
theorem law_low_of (x : X.Low) {u u' : Spare × X.Core × Vault p} {r}
    (h : Gives (wireBy G γ) (lowMove C' (moveWith ν C C' Q key) key x u) (r, u')) (t : τ) :
    lawWith (codeBy C C' Q ν key G γ α c) (low x) (u, t) = .pure (r, u', t) := by rw [law_low, h, PMF.pure_map]
theorem gives_hash (z : Wire.Hash X.R) : Gives (codeBy C C' Q ν key G γ α c) (low (.wire (.hash z))) (γ (.hash z)) := fun ⟨⟨U, D, V⟩, t⟩ =>
  law_low_of C C' Q ν key G γ α c (.wire (.hash z)) (u := (U, D, V)) (((gives_look G γ (.hash z)).map (·, D.desk, V)).map
    fun r => (r.1, U, D.after r.2.1 (.hash z) r.1, r.2.2)) t
variable (U : Spare) (D : X.Core) (V : Vault p) (t : τ)
theorem law_core : lawWith (codeBy C C' Q ν key G γ α c) (low .core) ((U, D, V), t) = .pure (D.still, (U, D, V), t) :=
  law_low_of C C' Q ν key G γ α c .core (.pure _) t
theorem law_probe (v i j) (k : X.Keyed) : lawWith (codeBy C C' Q ν key G γ α c) (low (.probe v i j k)) ((U, D, V), t) =
    .pure (j ∉ C' ∧ k.Right C' (D.desk.setting []) (secs γ v) v i j, (U, D, V), t) :=
  law_low_of C C' Q ν key G γ α c (.probe v i j k)
    (((gives_secretsOf G γ (.step v)).map fun s => j ∉ C' ∧ k.Right C' (D.desk.setting []) s v i j).map (·, U, D, V)) t
theorem law_show (j n i k) : lawWith (codeBy C C' Q ν key G γ α c) (low (.wire (.show j n i k))) ((U, D, V), t) =
    .pure ((shown C' γ D.desk j n i k).1, (U, { D with desk := { D.desk with book := (shown C' γ D.desk j n i k).2 } }, V), t) :=
  law_low_of C C' Q ν key G γ α c (.wire (.show j n i k)) (u := (U, D, V))
    ((gives_show C C' Q key G γ D.desk V j n i k).map fun r => (r.1, U, D.after r.2.1 (.show j n i k) r.1, r.2.2)) t
theorem law_close (h : D.desk.book.key ≠ none) (j n named) : lawWith (codeBy C C' Q ν key G γ α c) (low (.wire (.call (.close j n) named))) ((U, D, V), t) =
    .pure (((), none), (U, { D with desk := { D.desk with book := D.desk.book.leave j n fun _ => False } }, V), t) := by
  refine law_low_of C C' Q ν key G γ α c (.wire (.call (.close j n) named)) ?_ t
  rw [lowMove, if_pos (show U.Lets (.close j n) ∧ D.desk.Admits (.close j n) from ⟨trivial, trivial⟩)]
  refine ((gives_close C C' Q key G γ h V j n named).map _).of_eq ?_
  simp [Core.after, Spare.after]
theorem law_peek {j n o} (h : D.seen j n = some o) (hj : j ∉ C') {i : Fin 16} (hi : i.val < o.sent) (k) :
    lawWith (codeBy C C' Q ν key G γ α c) (low (.peek j n i k)) ((U, D, V), t) =
      .pure (if k = (D.desk.at' (some (.kit (position o.view i).kit))).accept C' (γ (.kitKeys (position o.view i).kit)) j then
        some ((V.nonces (position o.view i).attempt).mask + modq (scale (o.chals.getD i 0) key.2.1)) else none, (U, D, V), t) := by
  refine law_low_of C C' Q ν key G γ α c (.peek j n i k) (Gives.map ?_ (·, U, D, V)) t
  rw [peeked, h, Option.elim_some, if_pos ⟨hj, hi⟩]
  exact (gives_look G γ _).bind (.ite (fun _ => .pure _) fun _ => .pure _)

/-! ## The two games on a move after the message -/
theorem left_late (x : X.Step) (hx : ∀ y named, x ≠ .call y named) (W : X.Held) : left C C' Q ν key G γ α (.inr (.late x)) ((U, W, V), t) =
    (lawWith (rearBy G γ α) (step C C' Q key x (W, V)) t).map fun r => (r.1.1, (U, r.1.2), r.2) := by
  have e : midMove C C' Q ν key (.late x) (U, W, V) = (fun r => (r.1, U, r.2)) <$> step C C' Q key x (W, V) := by
    cases x with
    | call y named => exact (hx y named rfl).elim
    | _ => rfl
  show (lawWith (rearBy G γ α) (midMove C C' Q ν key (.late x) (U, W, V)) t).map _ = _
  rw [e, lawWith_map, PMF.map_comp]; rfl
theorem right_late (x : X.Step) (s : X.Held × Mail X) (u : Below X τ) : right C C' Q ν key G γ α c (.inr (.late x)) (s, u) =
    (lawWith (codeBy C C' Q ν key G γ α c) (afterStep C C' x s) u).map fun r => (r.1.1, r.1.2, r.2) := rfl

/-! ## The table of the middle game -/
theorem pad_turned (l e) : pad C γ (turned C C' γ α c) l e = pad C γ α l e := rfl
theorem turned_meets (d : X.Dispute) {e} (h : Meets C e) : turned C C' γ α c (.inr d) e = α (.inr d) e := if_pos h
/-- The sketch of an honest pair is the drawn value. -/
theorem sketch_turned (d : X.Dispute) {e} (h : ¬ Meets C e) : sketchOf C γ (turned C C' γ α c) d e = α (.inr d) e := by
  have a : padSum C γ (turned C C' γ α c) d.view e = gathered e.out.1 d.view fun l _ => γ (.pads l) e :=
    congrArg (gathered e.out.1 d.view) (funext fun l => funext fun _ => if_neg h)
  have b : turned C C' γ α c (.inr d) e =
      sketch d (α (.inl (.weights d))) (gathered e.out.1 d.view fun l _ => γ (.pads l) e) (α (.inr d) e) := if_neg h
  rw [sketchOf, a, b]
  exact sub_sub_cancel _ _
theorem tag_turned (σ : Setting X.R) (v i j) (k : X.Keyed) : turned C C' γ α c (.inl (.tag v i j k)) =
    if j ∉ C' ∧ k.Right C' σ (secs γ v) v i j then c (v, i, j, k.kind) else α (.inl (.tag v i j k)) :=
  if_congr (and_congr_right fun hj => right_out hj _ σ v _ i k) rfl rfl

end RobustTables.After
