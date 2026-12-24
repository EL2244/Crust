import Refine.Pingo.Proof.Steps.Stands
/-! # Steps that read -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
variable {α β γ δ : Type}

/-- The call x on the reader r, which has s left, computes the reading p. -/
def Reading (R : α → β → Prop) (x : Result (core.result.Result α Abort × wire.Reader)) (r : wire.Reader) (p : P β) (s : Bytes) : Prop :=
  Runs x (p s).run fun a y => a.2.b = r.b ∧ match a.1, y with
    | .Ok u, .ok v => R u v.1 ∧ Left a.2 v.2
    | .Err e, .error e' => e = e'
    | _, _ => False
/-- The call x computes the value of p, which reads nothing. -/
def Doing (R : α → β → Prop) (x : Result (core.result.Result α Abort)) (p : P β) : Prop :=
  ∀ s, Runs x (p s).run (Res fun u v => R u v.1 ∧ v.2 = s)

theorem run_pure (a : β) (s : Bytes) : ((pure a : P β) s).run = some (.ok (a, s)) := rfl
theorem run_throw (e : Abort) (s : Bytes) : ((throw e : P β) s).run = some (.error e) := rfl
theorem run_bind (p : P β) (f : β → P δ) (s : Bytes) : ((p >>= f) s).run = (p s).run >>= fun
    | .ok v => (f v.1 v.2).run | .error e => some (.error e) := by
  show ((p s).run >>= ExceptT.bindCont _) = _
  congr 1; funext y; cases y <;> rfl
theorem run_map (f : β → δ) (p : P β) (s : Bytes) : ((f <$> p) s).run = (p s).run.map fun
    | .ok v => .ok (f v.1, v.2) | .error e => .error e := by
  rw [← bind_pure_comp, run_bind]
  rcases (p s).run with _ | _ | _ <;> rfl
theorem run_get (s : Bytes) : ((get : P Bytes) s).run = some (.ok (s, s)) := rfl
theorem run_need (c : Prop) (e) (s : Bytes) : (need c e s).run = some (if c then .ok ((), s) else .error e) := by
  unfold need; split <;> rfl
theorem run_orElse (e) (x : Option β) (s : Bytes) : (orElse e x s).run = some (x.elim (.error e) fun a => .ok (a, s)) := by
  cases x <;> rfl
theorem run_ends (x : Option β) (s : Bytes) : (ends x s).run = x.map fun a => .ok (a, s) := by cases x <;> rfl
theorem run_done (s : Bytes) : (done s).run = some (if s = [] then .ok ((), s) else .error .Malformed) := by
  unfold done; split <;> rfl
theorem run_take (n) (s : Bytes) : (take n s).run = some (if n ≤ s.length then .ok (s.take n, s.drop n) else .error .Malformed) := by
  unfold take; split <;> rfl
theorem run_num (s : Bytes) : (num s).run = some (if 2 ≤ s.length then .ok (number (s.take 2), s.drop 2) else .error .Malformed) := by
  rw [num, run_map, run_take]; split <;> rfl
theorem run_within (b : Bytes) (p : P β) (s : Bytes) : (within b p s).run = (p b).run.map fun
    | .ok v => if v.2 = [] then .ok (v.1, s) else .error .Malformed | .error e => .error e := by
  have : (within b p s).run = (Except.map fun r => (r.1, s)) <$> ((p >>= fun x => done >>= fun _ => pure x) b).run := by
    unfold within
    generalize ((p >>= fun x => done >>= fun _ => pure x) b) = z
    rcases z with _ | _ | _ <;> rfl
  rw [this, run_bind]
  rcases (p b).run with _ | _ | v
  · rfl
  · rfl
  · show _ <$> ((done >>= fun _ => pure v.1) v.2).run = some _
    rw [run_bind, run_done]; dsimp only; split <;> rfl
/-- The two outcomes of a read that ended. -/
theorem Reading.out {R : α → β → Prop} {r : wire.Reader} {a : core.result.Result α Abort × wire.Reader} {y : Except Abort (β × Bytes)}
    (h : a.2.b = r.b ∧ match a.1, y with | .Ok u, .ok v => R u v.1 ∧ Left a.2 v.2 | .Err e, .error e' => e = e' | _, _ => False) :
    a.2.b = r.b ∧ ((∃ u v s', a.1 = .Ok u ∧ y = .ok (v, s') ∧ R u v ∧ Left a.2 s') ∨ ∃ e, a.1 = .Err e ∧ y = .error e) := by
  obtain ⟨x, r'⟩ := a
  refine ⟨h.1, ?_⟩
  rcases x with u | e <;> rcases y with e' | ⟨v, s'⟩
  · exact h.2.elim
  · exact .inl ⟨u, v, s', rfl, rfl, h.2⟩
  · exact .inr ⟨e, rfl, by cases h.2; rfl⟩
  · exact h.2.elim
/-- A read, and then the rest g on each outcome. -/
theorem Reading.bind {R : α → β → Prop} {x r p s} (h : Reading R x r p s) {f : core.result.Result α Abort × wire.Reader → Result γ}
    {g : Except Abort (β × Bytes) → Option δ} {Q : γ → δ → Prop}
    (ok : ∀ u r' v s', r'.b = r.b → R u v → Left r' s' → (p s).run = some (.ok (v, s')) → Runs (f (.Ok u, r')) (g (.ok (v, s'))) Q)
    (err : ∀ e r', r'.b = r.b → Runs (f (.Err e, r')) (g (.error e)) Q) : Runs (x >>= f) ((p s).run >>= g) Q := by
  refine Runs.bind h ?_
  rintro ⟨a, r'⟩ y hy ha
  obtain ⟨hb, ⟨u, v, s', h1, rfl, h3, h4⟩ | ⟨e, h1, rfl⟩⟩ := Reading.out ha <;> cases h1
  · exact ok u r' v s' hb h3 h4 hy
  · exact err e r' hb
/-- The same where the rest gives its value by a map. -/
theorem Reading.map {R : α → β → Prop} {x r p s} (h : Reading R x r p s) {f : core.result.Result α Abort × wire.Reader → Result γ}
    {g : Except Abort (β × Bytes) → δ} {Q : γ → δ → Prop}
    (ok : ∀ u r' v s', r'.b = r.b → R u v → Left r' s' → (p s).run = some (.ok (v, s')) → f (.Ok u, r') ⦃ a => Q a (g (.ok (v, s'))) ⦄)
    (err : ∀ e r', r'.b = r.b → f (.Err e, r') ⦃ a => Q a (g (.error e)) ⦄) : Runs (x >>= f) ((p s).run.map g) Q := by
  rw [Option.map_eq_bind]
  exact h.bind ok err
theorem Reading.mono {R R' : α → β → Prop} {x r p s} (h : Reading R x r p s)
    (h' : ∀ u v s', (p s).run = some (.ok (v, s')) → R u v → R' u v) : Reading R' x r p s := by
  refine Runs.mono h fun a y hy ha => ?_
  obtain ⟨hb, ⟨u, v, s', h1, rfl, h3, h4⟩ | ⟨e, h1, rfl⟩⟩ := Reading.out ha <;> refine ⟨hb, ?_⟩ <;> rw [h1]
  exact ⟨h' u v s' hy h3, h4⟩
/-- A loop on 0..n whose turn k runs g k and may refuse. I ys s x holds when ys is read and s is left. -/
theorem mapM_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (g : ℕ → P β) (I : List β → Bytes → σ → Prop)
    (post : γ → Except Abort (List β × Bytes) → Prop) (n : Usize) (x : σ) (s : Bytes) (h0 : I [] s x)
    (hs : ∀ (k : Usize) it it' x ys s, k.val < n.val → nextOf it = ok (some k, it') → ys.length = k.val → I ys s x →
      Runs (body (it, x)) (g k.val s).run fun r q => match q with
        | .ok v => ∃ x', r = .cont (it', x') ∧ I (ys ++ [v.1]) v.2 x'
        | .error e => ∃ y, r = .done y ∧ post y (.error e))
    (hd : ∀ it it' x ys s, nextOf it = ok (none, it') → ys.length = n.val → I ys s x →
      body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y (.ok (ys, s)) ⦄) :
    Runs (loop body (⟨0#usize, n⟩, x)) (((List.range n.val).mapM g) s).run post := by
  have key : ∀ m (it : Span) x ys s, it.end = n → it.start.val + m = n.val → ys.length = it.start.val → I ys s x →
      Runs (loop body (it, x)) (((ys ++ ·) <$> (List.range' it.start.val m).mapM g) s).run post := by
    intro m
    induction m with
    | zero =>
      intro it x ys s h1 h3 h4 h5
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [loop_turn]
      refine Runs.step (spec_mono (hd it it' x ys s e (by omega) h5) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Runs.ok (y := Except.ok (ys ++ [], s)) (by simpa using h)
    | succ m ih =>
      intro it x ys s h1 h3 h4 h5
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [loop_turn, List.range'_succ, List.mapM_cons, map_bind, run_bind]
      refine Runs.bind (hs _ it it' x ys s (by omega) e h4 h5) ?_
      rintro _ (e | ⟨v, s'⟩) - h
      · obtain ⟨y, rfl, h⟩ := h
        exact Runs.ok h
      · obtain ⟨x', rfl, h⟩ := h
        have := ih it' x' (ys ++ [v]) s' (e2.trans h1) (by omega) (by simp; omega) h
        rw [e1] at this
        simpa using this
  have := key n.val ⟨0#usize, n⟩ x [] s rfl (by simp) rfl h0
  rwa [show (fun z : List β => [] ++ z) = id from rfl, id_map, show (0#usize).val = 0 from rfl, ← List.range_eq_range'] at this
/-- A list of the places of a finite type is read as a list of numbers. -/
theorem mapM_finRange {n : ℕ} (g : Fin n → P β) (g' : ℕ → P β) (h : ∀ i : Fin n, g i = g' i.val) :
    (List.finRange n).mapM g = (List.range n).mapM g' := by
  rw [← List.map_coe_finRange_eq_range, List.mapM_map]
  congr 1; funext i; exact h i

variable {r : wire.Reader} {s : Bytes}
theorem reading_of {R : α → β → Prop} {n keep x} {p : P β} (h : x ⦃ y r' => Read R n keep r s y r' ⦄)
    (hp : (p s).run = some (if n ≤ s.length then (keep (s.take n)).elim (.error .Malformed) fun y => .ok (y, s.drop n) else .error .Malformed)) :
    Reading R x r p s := by
  unfold Reading
  rw [hp]
  refine spec_mono h ?_
  rintro ⟨y, r'⟩ hy
  obtain ⟨hb, ⟨a, y, c, e, rfl, h2, l⟩ | ⟨c, e, rfl, l⟩ | ⟨c, rfl, rfl⟩⟩ := Read.cases hy
  · rw [if_pos c, e]; exact ⟨hb, h2, l⟩
  · rw [if_pos c, e]; exact ⟨hb, rfl⟩
  · rw [if_neg (by omega)]; exact ⟨hb, rfl⟩
theorem take_length {n : ℕ} {v s'} (h : (take n s).run = some (.ok (v, s'))) : v.length = n ∧ v = s.take n ∧ s' = s.drop n ∧ n ≤ s.length := by
  rw [run_take] at h
  split at h <;> cases h
  exact ⟨by simp; omega, rfl, rfl, ‹_›⟩
theorem take_reads (h : Left r s) (n : Usize) : Reading (fun a b => bytes a.val = b ∧ b.length = n.val) (wire.Reader.take r n) r (take n.val) s :=
  (reading_of (take_spec h n) (run_take ..)).mono fun _ _ _ e h => ⟨h, (take_length e).1⟩
theorem array_reads (h : Left r s) (N : Usize) : Reading (fun a b => bytes a.val = b) (wire.Reader.array N r) r (take N.val) s :=
  reading_of (array_spec h N) (run_take ..)
theorem number_reads (h : Left r s) : Reading (fun a b => a.val = b ∧ b < 2 ^ 16) (wire.Reader.number r) r num s :=
  (reading_of (number_spec' h) (run_num s)).mono fun _ _ _ e h => ⟨h, by
    rw [run_num] at e
    split at e <;> cases e
    have := number_lt (s.take 2)
    rwa [List.length_take, min_eq_left ‹_›] at this⟩
theorem field_reads (h : Left r s) : Reading Is (wire.Reader.field r) r element' s :=
  reading_of (field_spec' h) (by rw [element', run_bind, run_take]; split; exacts [run_orElse .., rfl])
theorem score_reads (h : Left r s) : Reading (fun a b => a.val = b ∧ b < 2 ^ 13) (wire.Reader.score r) r score' s := by
  have e : (score' s).run = some (if 2 ≤ s.length then (getScore (s.take 2)).elim (.error .Malformed) fun y => .ok (y, s.drop 2)
      else .error .Malformed) := by
    rw [score', run_bind, run_num]
    split
    · show ((need _ _ >>= fun _ => pure _) _).run = _
      rw [run_bind, run_need, getScore]; split <;> rfl
    · rfl
  refine (reading_of (score_spec h) e).mono fun _ _ _ e' h => ⟨h, ?_⟩
  rw [e, getScore] at e'
  split_ifs at e' <;> cases e'
  assumption

variable [Ext]
theorem arrays_reads (h : Left r s) (N n : Usize) : Reading (fun a b => a.val.map (bytes ·.val) = b ∧ b.length = n.val)
    (session.arrays N r n) r (many n.val (take N.val)) s := by
  unfold session.arrays session.arrays_loop
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × alloc.vec.Vec (Std.Array U8 N)) => x.1.b = r.b ∧ Left x.1 s ∧ x.2.val.map (bytes ·.val) = ys)
    _ n _ s ⟨rfl, h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3⟩
    have : out.val.length = k.val := by rw [← hl, ← h3]; simp
    simp only [session.arrays_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (take N.val s).run)]
    refine (array_reads h2 N).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      exact ⟨_, rfl, b1.trans h1, b3, by simp [ho, b2, ← h3]⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3⟩
    simp only [session.arrays_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl⟩, h2⟩
theorem scores_reads (h : Left r s) (n : Usize) : Reading (fun a b => nats a.val = b ∧ b.length = n.val ∧ ∀ o ∈ b, o < 2 ^ 13)
    (session.scores r n) r (many n.val score') s := by
  unfold session.scores session.scores_loop
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × alloc.vec.Vec U16) => x.1.b = r.b ∧ Left x.1 s ∧ nats x.2.val = ys ∧ ∀ o ∈ ys, o < 2 ^ 13)
    _ n _ s ⟨rfl, h, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3, h4⟩
    have : out.val.length = k.val := by rw [← hl, ← h3]; simp
    simp only [session.scores_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (score' s).run)]
    refine (score_reads h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, b1.trans h1, b3, by rw [ho, nats_append, ← h3, ← b2.1]; rfl, fun o ho => ?_⟩
      rcases List.mem_append.1 ho with m | m
      exacts [h4 o m, List.mem_singleton.1 m ▸ b2.2]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3, h4⟩
    simp only [session.scores_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl, h4⟩, h2⟩
theorem folding_reads (h : Left r s) : Reading (fun a b => Holds a.val b) (session.read_folding r) r (many 19 element') s := by
  unfold session.read_folding session.read_folding_loop
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  rw [show many 19 element' = many params.FOLD.val element' by rw [f]]
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × Std.Array field.Fe 19#usize) => x.1.b = r.b ∧ Left x.1 s ∧ Holds (x.2.val.take ys.length) ys)
    _ _ _ s ⟨rfl, h, by simp [Holds]⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3⟩
    simp only [session.read_folding_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (element' s).run)]
    refine (field_reads h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, b1.trans h1, b3, ?_⟩
      have l : out.val.length = 19 := by simp
      have : o.val.take (ys ++ [v]).length = out.val.take ys.length ++ [u] := by
        rw [ho, List.length_append, List.length_singleton, hl, Array.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.take_set_of_le]
      rw [this]; exact h3.snoc b2
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3⟩
    simp only [session.read_folding_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp; omega)] at h3, h2⟩
theorem other_reads (h : Left r s) (mine : Bool) (own : Slice U8) (n : Usize) : Reading (fun a b => bytes a.val = b)
    (session.read_other mine own r n) r (if mine then pure (bytes own.val) else take n.val) s := by
  unfold session.read_other
  cases mine
  · simp only [Bool.false_eq_true, if_false]
    unfold Reading
    rw [← Option.map_id' (x := (take n.val s).run)]
    refine (take_reads h n).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq, spec_ok]
      exact ⟨b1, b2.1, b3⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨b1, trivial⟩
  · simp only [if_true, to_vec_eq, bind_tc_ok]
    exact Runs.ok (y := Except.ok _) ⟨rfl, rfl, h⟩

end Refine.Pingo
