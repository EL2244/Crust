import MoulinHelped.Sealed.OnBytes.Witness
import Common.Hops.Proof.Eval
/-! # A false sum of tags, a false verdict and erasure -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type}

theorem fixed_through {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} (r : (z : Z) → Prog Z' W' (W z)) (g : (z : Z') → W' z) (h : ∀ z, NoDraw (r z))
    (p : Prog Z W α) : fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (h z), PMF.pure_bind]; exact ih _)
theorem calm_mapM {Z : Type} {W : Z → Type} {f : α → Prog Z W β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem still_oracle (N : Setting G V) (z : Oracle G) : NoDraw (N.oracle z) := by
  have one (x : Point G) : NoDraw ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) := by
    cases N.input x <;> exact fun _ => trivial
  rcases z with z | x
  · exact fun _ => trivial
  cases x
  case streams rk a b =>
    have s (u h) : NoDraw ((streamIn rk a b u h).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f : Octets G (Option Drawn)) := by
      cases streamIn rk a b u h
      exacts [trivial, fun _ => trivial]
    show NoDraw (if _ then _ else _)
    split
    · exact noDraw_bind (p := spare _) (fun _ => trivial) fun _ =>
        noDraw_bind (calm_mapM (fun u => noDraw_bind (noDraw_map _ (s u false)) fun _ => noDraw_map _ (s u true)) _) fun _ => trivial
    · exact fun _ => trivial
  case keyed k u =>
    cases u
    case pad =>
      show NoDraw (if _ then _ else _)
      split
      exacts [fun _ _ => trivial, fun _ => trivial]
    all_goals exact one _
  case dither =>
    show NoDraw (if _ then _ else _)
    split
    · exact noDraw_each fun _ _ => trivial
    · exact fun _ => trivial
  all_goals exact one _
theorem fixed_mapM' {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (v : α → β) (h : ∀ a, fixed g (f a) = .pure (v a)) :
    ∀ l : List α, fixed g (l.mapM f) = .pure (l.map v)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, fixed_mapM' g f v h l, PMF.pure_bind]; rfl
theorem reply_drops (D : Form G V) (o : (z : Oracle G) → Oracle.Ans G z) (a : Proc G) (i keys hedge l r handed tags y list own) (deep : a.depth ≠ 1)
    (ne : y ≠ total ((others (taggers a.t a.depth) i).map fun j => o (.inr (.keyed (keys j) (.mark .view j i a.th))))) :
    fixed o ((a.reply i D l r handed tags (some y) list own).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false })) := by
  have h (x) : fixed o ((want (.hash x)).via (Want.real i keys hedge)) = .pure (o (.inr (.hash x.raw))) := rfl
  have d (w) : fixed o ((a.drop w).via (Want.real i keys hedge)) = .pure (some (w, { a with live := false })) := rfl
  have u : fixed o (((some y).elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y) : Steps G Bool).via (Want.real i keys hedge)) = .pure false := by
    show fixed o ((Want.due a.th _ y).real i keys hedge >>= _) = _
    rw [fixed_bind, Want.real, fixed_map, fixed_mapM' o _ (fun j => o (.inr (.keyed (keys j) (.mark .view j i a.th)))) fun _ => rfl, PMF.pure_map, PMF.pure_bind,
      decide_eq_false ne]
    rfl
  rw [Proc.reply, Hop.via_bind, fixed_bind, h, PMF.pure_bind]
  split_ifs
  · exact d _
  · rw [Hop.via_bind, fixed_bind, u, PMF.pure_bind]
    beta_reduce
    rw [if_pos (Or.inl Bool.false_ne_true)]; exact d _
theorem needsSum : NeedsSum := by
  intro G V N o a i keys hedge l armed y s lv wt rd dp hi hs ne
  rw [fixed_through _ _ (still_oracle N)]
  generalize e : (fun z => Hop.eval o (N.oracle z)) = o'
  have tag (j) (m : j ∈ others s i) : o' (.inr (.keyed (keys j) (.mark .view j i a.th))) =
      fun k : Fin 48 => (o (.inr (.inl (prfIn (keys j) "view tag" [num j, num i, List.ofFn a.th]))) : Stream) ⟨k, k.2.trans (by norm_num)⟩ := by
    have mj : j ∈ G.members N.home := hs (mem_of_mem_erase ((mem_sort _).1 m))
    have : N.input (.keyed (keys j) (.mark .view j i a.th)) = some (prfIn (keys j) "view tag" [num j, num i, List.ofFn a.th]) :=
      if_pos ⟨by simp [mj, hi], by simp, by simp⟩
    subst e
    show Hop.eval o ((N.input _).elim _ _) = _
    rw [this]
    funext k
    exact dif_pos (k.2.trans (by norm_num))
  rw [← List.map_congr_left tag] at ne
  have drop : fixed o' ((a.take i N.form l armed .drop).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false })) := by
    rw [Proc.take, if_neg (not_not.2 lv), if_pos (.inr wt)]; rfl
  have m48 : (if a.depth ≤ 1 then 0 else 48) = 48 := if_neg (by omega)
  have go (u : Stream) (c : Bytes × Bytes) (list own) : fixed o' ((a.take i N.form l armed
      (match N.form.wire.common a.t a.depth a.rid u c.1, N.form.wire.own a.t a.depth i (lastEntry i a.memory) c.2 with
        | some r, some x => .reply r x.1 x.2 (some (block 48 ((y.drop (y.length - 64 * #s - 48)).take 48) 0)) list own
        | _, _ => .drop)).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false })) := by
    split
    · rw [Proc.take, if_neg (not_not.2 lv), if_pos wt]
      refine reply_drops _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) fun c => ne (Eq.trans (funext fun k => ?_) c)
      simp only [block, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 48 * 0 + k.val < 48 by omega)]
    · exact drop
  simp only [Proc.reads, if_neg rd, m48, length_sort]
  split
  · exact drop
  rw [if_neg (by omega)]
  split
  · exact go _ _ _ _
  · exact go _ _ _ _
theorem pack_zero (n : ℕ) : pack [(false, 1280 * n)] 0 = List.replicate (7040 * n) 0 := by
  have : Form.size [(false, 1280 * n)] = 7040 * n := by simp only [Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; simp; omega
  simp only [pack, this, List.append_nil, le]
  rw [sum_eq_zero fun i _ => by simp]
  simp [List.map_const']
theorem needsVerdict : NeedsVerdict := by
  intro G V N o d p a i keys hedge l k b m x next s z v f next' place y u hp lv hb hm hx hw hl hs dp ln fs si hi hS rd n lane pad hn hf own ne
  rw [replied, fixed_through _ _ (still_oracle N)]
  generalize e : (fun z => Hop.eval o (N.oracle z)) = o'
  have lanes (j) (mj : j ∈ others a.t.signers i) : o' (.inr (.keyed (keys j) (.pad (a.phase k).2 (Sessions.pairOf i j)))) = lane j := by
    have mj : j ∈ G.members N.home := hS (mem_of_mem_erase ((mem_sort _).1 mj))
    subst e
    show Hop.eval o (if _ then _ else _) = _
    rw [if_pos ⟨by
      simp only [Sessions.pairOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(min_choice i j).elim (·.symm ▸ hi) (·.symm ▸ mj), (max_choice i j).elim (·.symm ▸ hi) (·.symm ▸ mj)⟩, by simp, by simp⟩]
    rfl
  have pd : fixed o' (padOf i a.t.signers fun j => at' (.keyed (keys j) (.pad (a.phase k).2 (Sessions.pairOf i j)))) = .pure pad := by
    rw [padOf, fixed_map, fixed_mapM' o' _ (fun j => let w : Lane := o' (.inr (.keyed (keys j) (.pad (a.phase k).2 (Sessions.pairOf i j)))); if i < j then nth w else -nth w) fun j => rfl,
      PMF.pure_map, List.map_congr_left fun j mj => by rw [lanes j mj]]
  have vd : fixed o' ((want (.verdict (a.phase k).2 a.t.signers n m (cut n u))).via (Want.real i keys hedge)) = .pure false := by
    show fixed o' ((Want.verdict (a.phase k).2 a.t.signers n m (cut n u)).real i keys hedge >>= _) = _
    rw [fixed_bind, Want.real, fixed_map, pd, PMF.pure_map, PMF.pure_bind, decide_eq_false fun e => ne (e place own)]
    rfl
  have st : (faceAt b).step = .accept v := by rw [faceAt, hl]; exact hs
  have reads : a.reads i N.form l (.online k y) = pure (.sum k u) := by
    simp only [Proc.reads, hb, hw, hl, hm, st, Option.isSome_some, if_true]
    rw [if_neg Bool.false_ne_true, show N.form.wire = N.wire from rfl, rd]; rfl
  let b' : Sessions.Phase G := { b with transcript := ⟨b.transcript.task, { sum := cut n u } :: b.transcript.past⟩, wait := none }
  let a' : Proc G := { a with memory.phases := update a.memory.phases (k + 1) (some b') }
  have takes : fixed o' ((a.take i N.form l d.armed (.sum k u)).via (Want.real i keys hedge)) = .pure (some (.summed 0, a')) := by
    obtain ⟨x₁, x₂⟩ := x
    rw [Proc.take, if_neg (not_not.2 lv)]
    unfold Proc.sum
    simp only [hb, hm, hx, hw, hl]
    rw [show next { sum := cut (sizeOf a.t (attemptsOf b) s.step) u } 0 = _ from hn]
    rw [Hop.via_bind, fixed_bind, show fixed o' (Prog.via (Want.real i keys hedge) (Prog.via (fun x => want (Want.ora x)) (Sessions.asked (.send f next')))) =
      .pure (.send f next') from rfl, PMF.pure_bind]
    dsimp only
    obtain ⟨tv, e⟩ : ∃ tv, f.step = .release tv := by revert hf; cases f.step <;> simp
    rw [if_pos (by rw [e]), Hop.via_bind, fixed_bind, vd, PMF.pure_bind, if_pos Bool.false_ne_true]
    rfl
  have face : faceAt b' = { faceAt b with past := { sum := cut n u } :: b.transcript.past } := by simp only [faceAt, b', hl]
  have tk : (faceAt b).task = b.transcript.task ∧ (faceAt b).past = b.transcript.past := by simp only [faceAt, hl, and_self]
  have word : N.wire.clear (faceAt b') i { sum := 0 } 0 = List.replicate (7040 * (List.range 32).countP (v · ≠ none)) 0 := by
    have d3 : (faceAt b').depth = 3 := by
      rw [face, Face.depth, List.findIdx_cons, ← tk.2, show List.findIdx _ _ = 2 from dp]; rfl
    have g3 : (faceAt b').past.getD 3 {} = b.transcript.past.getD 2 {} := by rw [face]; rfl
    have ne0 : (b.transcript.past.getD 2 {}).request.1.length ≠ 0 := by
      have two : List.findIdx (fun r : Broadcast G => decide (r.request.1 ≠ [])) b.transcript.past = 2 := tk.2 ▸ dp
      have := List.findIdx_getElem (p := fun r : Broadcast G => decide (r.request.1 ≠ [])) (xs := b.transcript.past) (w := by rw [two]; exact ln)
      simp only [two] at this
      rw [List.getD_eq_getElem _ _ ln]; simpa using this
    have l3 : 3 < (faceAt b').past.length := by rw [face]; exact Nat.succ_lt_succ ln
    have s3 : (faceAt b').step = .accept v := by rw [face]; exact st
    have t3 : (faceAt b').task = b.transcript.task := by rw [face]; exact tk.1
    show body (linkOf (faceAt b') i) _ _ _ = _
    simp only [body, linkOf, d3, if_pos l3, g3, s3, t3, Link.fields, if_neg ne0, fs, if_true, fastRounds, Nat.sub_zero]
    have rc : b.transcript.task.receivers = ∅ := by revert si; cases b.transcript.task <;> simp [Task.signers, Task.receivers]
    simp [Field.senders, si, pack_zero, rc]
  refine ⟨if a'.depth = 0 then none else some (a'.t, a'.rid, a.age), { d with procs := update d.procs p (some { a' with age := if a'.depth = 0 then 0 else a.age + 1 }) }, ?_,
    _, update_self .., lv, fun c u => ?_⟩
  · simp only [Desk.step, Desk.give, hp, Option.elim_some, reads, Hop.via_bind, fixed_bind]
    rw [show fixed o' (Prog.via (Want.real i keys hedge) (pure (Input.sum k u) : Steps G (Input G V))) = .pure (.sum k u) from rfl, PMF.pure_bind, takes, PMF.pure_bind]
    refine (PMF.pure_bind ..).trans (congrArg PMF.pure ?_)
    simp only [Desk.face, update_self, Option.elim_some, Feed.slot, faceOf, a', printed, Option.any_some, Proc.falls, Bool.false_eq_true, if_false]
    rw [← word]; rfl
  · simp only [a', update_self, Option.mem_def, Option.some.injEq] at u
    subst u; rfl
theorem erases : Erases := by
  intro G V N o d p a i keys hedge l k y hp
  refine ⟨fun b lv hb hw hl kind no => ?_, fun q z mz cz a' ma => ?_⟩
  · obtain ⟨next, hw⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨⟨s, m⟩, hl⟩ : ∃ x, b.log.head? = some x := by cases e : b.log; exacts [(hl e).elim, ⟨_, rfl⟩]
    have reads : a.reads i N.form l (.online k y) = pure (.spoil k) := by
      simp only [Proc.reads, hb, hw, hl]
      split_ifs at kind ⊢ with q r
      · exact (kind r).elim
      · rw [show N.form.wire.sum (faceAt b) i (unframe y).1 (unframe y).2 = none from congrArg (Option.map _) no]; rfl
      · exact (kind ‹_›).elim
      · rw [show N.form.wire.entries (faceAt b) i (m.entry i) (unframe y).1 (unframe y).2 = none from
          (ite_eq_left_iff.2 fun _ => congrArg (Option.map _) no)]
    refine ⟨if a.depth = 0 then none else some (a.t, a.rid, a.age), { d with procs := update d.procs p (some { a with live := false, age := if a.depth = 0 then 0 else a.age + 1 }) }, ?_,
      _, update_self .., Bool.false_ne_true⟩
    simp only [replied, Desk.step, Desk.give, hp, Option.elim_some, reads, pure_bind, Proc.take, if_neg (not_not.2 lv), Proc.spoil, hb, Option.map_some]
    rfl
  · simp only [replied, Desk.step, hp, Option.elim_some, Hop.via_bind, fixed_bind] at mz
    obtain ⟨x, mx, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    obtain ⟨w, mw, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    cases (PMF.mem_support_pure_iff ..).1 mz
    obtain ⟨j, ej⟩ : ∃ j, w.1.1 = .complaint j := by revert cz; dsimp only; cases w.1.1 <;> simp [printed]
    have kinds : x = .pass ∨ x = .spoil k ∨ ∃ e t b, x = .online k e t ∧ a.memory.phases (k + 1) = some b := by
      cases (PMF.mem_support_pure_iff ..).1 mx
      simp only [q, Option.isSome_none, Bool.false_eq_true, if_false]
      repeat' split
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨_, _, _, rfl, ‹_›⟩)
    obtain rfl | rfl | ⟨e, t, b, rfl, hb⟩ := kinds
    · simp only [Desk.give, hp, Proc.take, ite_self, pure_bind] at mw
      cases (PMF.mem_support_pure_iff ..).1 mw; cases ej
    · simp only [Desk.give, hp, Proc.take, Proc.spoil] at mw
      split at mw
      · cases (PMF.mem_support_pure_iff ..).1 mw; cases ej
      · cases e : a.memory.phases (k + 1) <;> rw [e] at mw <;> cases (PMF.mem_support_pure_iff ..).1 mw <;> cases ej
    · simp only [Option.any_some, Proc.falls, hb, ej, Bool.true_or, if_true, Desk.erase, update_self, Option.mem_def, Option.map_eq_some_iff] at ma
      obtain ⟨_, -, rfl⟩ := ma; exact Bool.false_ne_true
theorem via_each' {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} (r : (z : Z) → Prog Z' W' (W z)) {n : ℕ} (f : Fin n → Prog Z W β) :
    (each n f).via r = each n fun j => (f j).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih]; rfl
theorem complains : Complains := by
  intro G V N o d p a i keys hedge l k y b s m x tags j hp lv q bt hb pi hw hl rd e own mj name entry sd nm ne' z mz
  have ne : fixed o (N.value (.keyed (keys j) (.echo j i (a.phase k).2 (N.wire.said (faceAt b) j (if s.spread ∨ s.lists then e j else 0))))) ≠ .pure (tags j) := by
    rw [sd, show fixed o (N.value _) = _ from fixed_eval o (still_oracle N (.inr _))]
    refine fun u => ne' (((PMF.mem_support_pure_iff ..).1 (u ▸ (PMF.mem_support_pure_iff ..).2 rfl : _ ∈ (PMF.pure (tags j)).support)).symm.trans ?_)
    show Hop.eval o ((N.input _).elim _ _) = _
    rw [show N.input (.keyed (keys j) (.echo j i (a.phase k).2 (.inl (name, entry)))) = some _ from if_pos nm]
    funext c
    exact dif_pos (c.2.trans (by norm_num))
  suffices c : z.1.1 matches .complaint _ from ⟨c, (erases G V N o d p a i keys hedge l k y hp).2 q z mz c⟩
  obtain ⟨next, hw⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨batch, bt⟩ := Option.isSome_iff_exists.1 bt
  have fc : faceAt b = ⟨b.transcript.task, b.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by rw [faceAt, hl]
  have reads : a.reads i N.form l (.online k y) = pure (.online k x tags) := by
    simp only [Proc.reads, hb, hw, hl, q, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [if_neg (by rw [fc]; exact ne_empty_of_mem (mem_of_mem_erase mj)), show N.form.wire = N.wire from rfl, rd]
    exact congrArg pure (if_neg fun u => u.2.2 (by rw [fc] at u; have := (own u.1).2 u.2.1; rw [fc] at this ⊢; exact this))
  rw [replied, fixed_through _ _ (still_oracle N)] at mz
  rw [show fixed o (N.value _) = _ from fixed_eval o (still_oracle N (.inr _))] at ne
  generalize eo : (fun z => Hop.eval o (N.oracle z)) = o' at mz
  let F := formed N.form (faceAt b) e
  let list : Party G → Vals := if s.spread then F.2 false else F.1.list
  have lj (u) : list u = if s.spread ∨ s.lists then e u else 0 := by
    simp only [list, F, formed, fc]; cases s.spread <;> cases s.lists <;> rfl
  have rq : F.1.request.1 = [] := by simp only [F, formed]; split_ifs <;> rfl
  let ok (u : Party G) : Bool := decide (tags u = o' (.inr (.keyed (keys u) (.echo u i (a.phase k).2 (N.wire.said (faceAt b) u (list u))))))
  have bad : ((s.echo.erase i).filter (ok · = false)).Nonempty :=
    ⟨j, mem_filter.2 ⟨mj, decide_eq_false fun u => ne (by rw [u, lj, ← eo]; rfl)⟩⟩
  obtain ⟨c, ec⟩ := min_of_nonempty bad
  have hears : fixed o' (((Sessions.hear batch.transcript.task true b F.1 F.2 tags).via (needs i N.form a.rid (a.phase k).2 (faceAt b))).via (Want.real i keys hedge)) =
      .pure (some (.inl (.complaint c))) := by
    simp only [Sessions.hear, hw, hl, Hop.via_bind, fixed_bind, via_each']
    rw [fixed_eval o' (noDraw_each fun u => by exact fun _ => trivial), eval_each, PMF.pure_bind, pi, if_neg (fun u => u.2 (by rw [show (if s.spread then F.2 false else F.1.list) i = _ from lj i, if_pos (.inr u.1)]; exact (own u.1).1))]
    erw [ec]; rfl
  have takes : ∃ a', fixed o' ((a.take i N.form l d.armed (.online k x tags)).via (Want.real i keys hedge)) = .pure (some (.complaint c, a')) := by
    rw [Proc.take, if_neg (not_not.2 lv)]
    simp only [q, Option.isNone_none, if_true, Proc.online, hb, hw, hl, Proc.inner, Sessions.step, bt, faceOf, Sessions.replyAfter, Hop.via_bind, fixed_bind]
    rw [show fixed o' (Prog.via (Want.real i keys hedge) (want (.hash (.next (a.phase k).2 (formed N.form (faceAt b) (only a.t.holders x)).1)))) = .pure _ from rfl, PMF.pure_bind,
      if_neg (not_not.2 rq)]
    simp only [Hop.via_bind, fixed_bind]
    erw [hears]
    exact ⟨_, by rw [PMF.pure_bind]; erw [PMF.pure_bind, PMF.pure_bind]; rfl⟩
  obtain ⟨a', takes⟩ := takes
  simp only [Desk.step, Desk.give, hp, Option.elim_some, reads, Hop.via_bind, fixed_bind] at mz
  rw [show fixed o' (Prog.via (Want.real i keys hedge) (pure (Input.online k x tags) : Steps G (Input G V))) = .pure (.online k x tags) from rfl, PMF.pure_bind, takes, PMF.pure_bind] at mz
  erw [PMF.pure_bind] at mz
  cases (PMF.mem_support_pure_iff ..).1 mz; rfl
end MoulinHelped.Sealed.OnBytes
