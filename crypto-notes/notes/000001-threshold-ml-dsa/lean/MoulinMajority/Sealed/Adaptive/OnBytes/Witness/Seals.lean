import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Falls
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Atoms
/-! # Sums, hashes and seals at a fixed table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G} {i : Party G}

/-! ## The values at points -/
variable (N o) in
/-- The values at the points of the process. -/
def table (z : Oracle G) : Oracle.Ans G z := eval o (N.oracle z)
theorem asks_eq (s : Store G) (x) : asks N o i s x = eval (table N o) (x.real i s.2.1 s.2.2) := eval_via ..
theorem names {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) : N.Names [a, b] := ⟨by simp [ha, hb], by simp, by simp⟩
theorem mark_at {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) (k l v) :
    table N o (.inr (.keyed k (.mark l a b v))) = eval o (markIn k l a b v) := by
  show eval o ((N.input _).elim _ _) = _
  rw [show N.input (.keyed k (.mark l a b v)) = some _ from if_pos (names ha hb)]; rfl
theorem cover_at (hi : i ∈ G.members N.home) (l y v) :
    table N o (.inr (.cover l y v i)) = (o (.inr (.inl (xofIn l.stream [List.ofFn y, List.ofFn v, num i]))) : Stream) := by
  show eval o ((N.input _).elim _ _) = _
  rw [show N.input (.cover l y v i) = some _ from if_pos ⟨by simp [hi], by simp, by simp⟩]
  exact funext fun k => dif_pos k.2
theorem hash_at {a b : Party G} (ha : a ∈ G.members N.home) (hb : b ∈ G.members N.home) (v y) : table N o (.inr (.markHash v a b y)) =
    fun k : Fin 64 => nth (o (.inr (.inl (xofIn "sealed tag hash" [List.ofFn v, num a, num b, List.ofFn y]))) : Stream) k := by
  show eval o ((N.input _).elim _ _) = _
  rw [show N.input (.markHash v a b y) = some _ from if_pos (names ha hb)]; rfl
theorem mem_others {s : Finset (Party G)} {j} : j ∈ others s i ↔ j ≠ i ∧ j ∈ s := by rw [others, mem_sort, mem_erase]
theorem marks_of {s : Finset (Party G)} {k : Party G → Dig} {l v tags} (h : fixed o ((others s i).mapM fun j => markIn (k j) l j i v) = .pure tags) :
    tags = (others s i).map fun j => eval o (markIn (k j) l j i v) := (eval_of h).symm.trans (eval_mapM ..)
theorem eval_close (g : (z : Oracle G) → Oracle.Ans G z) (keys hedge l v s) (last : Bool) (m : Bytes) : eval g ((Want.close l v s last m).real i keys hedge) =
    let due := (others s i).map fun j => g (.inr (.keyed (keys j) (.mark l j i v)))
    ((others s i).map fun j => g (.inr (.keyed (keys j) (.mark l i j v))), if last then ((others s i).zip due).map fun x => g (.inr (.markHash v x.1 i x.2)) else [],
      under (g (.inr (.cover l (total due) v i))) (List.replicate 48 0 ++ m)) := by
  rw [Want.real, eval_bind, eval_bind, eval_mapM, eval_mapM]
  cases last
  · rfl
  · simp only [if_true]; rw [eval_bind, eval_mapM]; rfl
/-- The word that seals m, from the tags, the hashes and the stream. -/
theorem fixed_sealing {s : Finset (Party G)} (hi : i ∈ G.members N.home) (hs : s ⊆ G.members N.home) (st : Store G) (l v) (last : Bool) (m) :
    fixed o (sealing N i st l v s last m) = let due := (others s i).map fun j => eval o (markIn (st.2.1 j) l j i v)
    .pure (.octets (((others s i).map fun j => eval o (markIn (st.2.1 j) l i j v)).flatMap List.ofFn ++
      (if last then ((others s i).zip due).map fun x => (table N o (.inr (.markHash v x.1 i x.2)) : Dig) else []).flatMap List.ofFn ++
      under (o (.inr (.inl (xofIn l.stream [List.ofFn (total due), List.ofFn v, num i])))) (List.replicate 48 0 ++ m))) := by
  refine (fixed_eval o (noDraw_map _ (still_answer i st _).1)).trans ?_
  rw [eval_map, show eval o (answer N i st _) = _ from asks_eq st _, eval_close]
  rw [List.map_congr_left (l := others s i) fun j u => mark_at (o := o) (hs (mem_others.1 u).2) hi (st.2.1 j) l v,
    List.map_congr_left (l := others s i) fun j u => mark_at (o := o) hi (hs (mem_others.1 u).2) (st.2.1 j) l v]
  dsimp only
  rw [cover_at hi]; rfl

/-! ## False sums and false hashes -/
theorem reply_drops (D : Form G V) (g : (x : Want G) → x.Ans) (a : Proc G) (l r handed tags y list own) (deep : a.depth ≠ 1)
    (ne : g (.due a.th (taggers a.t a.depth) y) = false) : eval g (a.reply i D l r handed tags (some y) list own) = some (.nothing, { a with live := false }) := by
  rw [Proc.reply, eval_bind]
  split_ifs
  · rfl
  · rw [eval_bind, show eval g ((some y).elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y) : Steps G Bool) = false from ne]
    beta_reduce
    rw [if_pos (Or.inl Bool.false_ne_true)]; rfl
theorem needsSum : NeedsSum := by
  intro G V N o a i st armed y tags s lv wt rd dp hi hs e ne
  rw [fixed_eval o (((still_reads ..).bind fun _ => still_take ..).via (still_answer i st)).1, eval_via]
  refine congrArg PMF.pure ?_
  have due (z) (u : z ≠ total tags) : asks N o i st (.due a.th s z) = false := by
    rw [asks_eq, Want.real, eval_map, eval_mapM]
    refine decide_eq_false fun c => u (c.trans (congrArg total ?_))
    rw [marks_of e]
    exact List.map_congr_left fun j m => mark_at (hs (mem_others.1 m).2) hi ..
  change eval (asks N o i st) _ = _
  generalize asks N o i st = g at due
  have drop : eval g (a.take i N.form st.1 armed .drop) = some (.nothing, { a with live := false }) := by
    rw [Proc.take, if_neg (not_not.2 lv), if_pos (.inr wt)]; rfl
  have m48 : (if a.depth ≤ 1 then 0 else 48) = 48 := if_neg (by omega)
  have go (u : Stream) (c : Bytes × Bytes) (list own) : eval g (a.take i N.form st.1 armed
      (match N.form.wire.common a.t a.depth a.rid u c.1, N.form.wire.own a.t a.depth i (lastEntry i a.memory) c.2 with
        | some r, some x => .reply r x.1 x.2 (some (block 48 ((y.drop (y.length - 64 * #s - 48)).take 48) 0)) list own
        | _, _ => .drop)) = some (.nothing, { a with live := false }) := by
    split
    · rw [Proc.take, if_neg (not_not.2 lv), if_pos wt]
      refine reply_drops _ _ _ _ _ _ _ _ _ _ (by omega) (due _ fun c => ne (Eq.trans (funext fun k => ?_) c))
      simp only [block, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 48 * 0 + k.val < 48 by omega)]
    · exact drop
  simp only [Proc.reads, if_neg rd, m48, length_sort]
  split
  · exact drop
  rw [if_neg (by omega)]
  split
  · exact go _ _ _ _
  · exact go _ _ _ _
theorem needsHashes : NeedsHashes := by
  intro G V N o i s p task period seed parts S key K dec named bad
  have ord : eval o (ordered N s.1.1 (.inr (.open p task period seed))) = .inr (.copy p p) := by
    simp only [ordered, Sum.elim_inr, eval_map, Setting.order, dec, Option.bind_some, named, Option.map_some, eval_bind, eval_pure]
    refine congrArg _ (if_neg fun u => bad.elim (· u.1) fun v => v ?_)
    rw [u.2]; exact fixed_eval o fun _ _ _ => trivial
  rw [fixed_machine, stepOf_eq, ord, Desk.step, eval_pure]
  refine congrArg (fun d => PMF.pure (_, s.1, d)) ?_
  split_ifs
  exacts [congrArg (Desk.mk _) (update_eq_self ..), rfl]

/-! ## What a step seals -/
section
variable (g : (x : Need G) → x.Ans) {O Q : Type} {R : Q → Type} {b : Message G}
theorem send_head (t late) (a : Run G O O Q R β) (p) (e : (eval g (send t late a p)).1.1 = .sent b) : (eval g (send t late a p)).2.log.head?.map (·.2) = some b := by
  cases p with
  | send s k =>
    simp only [send] at e ⊢
    split_ifs at e ⊢ <;> rw [eval_bind] at e ⊢ <;> cases e <;> rfl
  | _ => cases e
theorem hear_left (t late) (a : Run G O O Q R β) (r handed tags) : eval g (hear t late a r handed tags) ≠ some (.inl (.sent b)) := by
  unfold hear; split
  · rw [eval_bind, eval_pure]
    generalize Finset.min (α := Party G) _ = y
    split_ifs <;> cases y <;> nofun
  · nofun
theorem last_sent (level l c) (m : Memory G) (r handed tags) (e : (eval g (Sessions.step (V := V) level i l c m 0 (.inr (.reply r handed tags)))).1.1 = .sent b) :
    lastSent (eval g (Sessions.step (V := V) level i l c m 0 (.inr (.reply r handed tags)))).2 = some b := by
  have go (t x p) (e : (eval g (proceed t x p)).1.1 = .sent b) : (eval g (proceed t x p)).2.log.head?.map (·.2) = some b := by
    rw [proceed, eval_bind] at e ⊢; exact send_head _ _ _ _ _ e
  obtain ⟨_ | a, ph⟩ := m
  · cases e
  simp only [Sessions.step] at e ⊢
  split_ifs at e ⊢
  · cases e
  rcases hp : ph 0 with _ | x <;> simp only [hp] at e ⊢
  · rw [replyBefore, eval_bind] at e ⊢
    have no := hear_left (b := b) g a.transcript.task false a r handed tags
    generalize eval g (hear _ _ _ _ _ _) = y at e no ⊢
    rcases y with _ | y | p
    · cases e
    · exact absurd (congrArg (fun y => some (Sum.inl y)) e) no
    cases p with
    | done κ =>
      dsimp only [commit] at e ⊢
      split at e
      · rename_i u
        simp only [u, eval_bind, eval_pure, lastSent, update_self] at e ⊢
        exact go _ _ _ e
      · cases e
    | _ => simp only [eval_map, lastSent, hp] at e ⊢; exact send_head _ _ _ _ _ e
  · rw [replyAfter, eval_bind] at e ⊢
    have no := hear_left (b := b) g a.transcript.task true x r handed tags
    generalize eval g (hear _ _ _ _ _ _) = y at e no ⊢
    rcases y with _ | y | p
    · cases e
    · exact absurd (congrArg (fun y => some (Sum.inl y)) e) no
    · simp only [Sum.elim_inr, eval_bind, eval_pure, lastSent, update_self] at e ⊢
      exact go _ _ _ e
end
section
variable {D : Form G V} (g : (x : Want G) → x.Ans) {a b : Proc G} {l : Shares G} {w : Word G}
theorem inner_last (c old new r handed tags) {z} (e : (eval g (a.inner i D l c old new 0 (.inr (.reply r handed tags)))).1.1 = .sent z) :
    lastSent (eval g (a.inner i D l c old new 0 (.inr (.reply r handed tags)))).2 = some z := by
  have u (y : Out G × Memory G) : let v := eval g (do
      let tags ← match y.1.1 with
        | .sent b => if i ∈ (faceOf y.2 0).echo then each G.n fun j => want (.tag j new (D.wire.said (faceOf y.2 0) i (b.entry j))) else pure 0
        | _ => pure 0
      pure ((y.1.1, tags), y.2) : Steps G (Out G × Memory G)); v.1.1 = y.1.1 ∧ v.2 = y.2 := by
    dsimp only
    split
    · split_ifs <;> rw [eval_bind] <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  rw [Proc.inner, eval_bind, eval_via] at e ⊢
  exact (congrArg lastSent (u _).2).trans (last_sent _ _ _ _ _ _ _ _ ((u _).1.symm.trans e))
theorem reply_sealed {r handed tags sum list own} (e : eval g (a.reply i D l r handed tags sum list own) = some (w, b)) : w = .nothing ∨ (∃ j, w = .complaint j) ∨
    ∃ z ∈ lastSent b.memory, ∃ seeds tags, w = .sealed (g (.close .view b.th (taggers b.t b.depth) (!b.live) (b.bytes i D z seeds tags))) := by
  have rest (c : Bool) (e : eval g (if ¬ c ∨ r.request.1 ≠ [] then a.drop .nothing else do
      let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
      let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
      let a := { a with th := th, past := r :: a.past, memory := y.2 }
      match y.1.1 with
      | .sent b => do
        let last := i ∉ a.t.signers ∧ commits a.memory
        let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
        pure (some (.sealed z, { a with live := ¬ last }))
      | .complaint j => a.drop (.complaint j)
      | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) = some (w, b)) : w = .nothing ∨ (∃ j, w = .complaint j) ∨
      ∃ z ∈ lastSent b.memory, ∃ seeds tags, w = .sealed (g (.close .view b.th (taggers b.t b.depth) (!b.live) (b.bytes i D z seeds tags))) := by
    split at e
    · cases e; exact .inl rfl
    rw [eval_bind, eval_bind, eval_bind] at e
    dsimp only at e
    split at e
    · rename_i z u
      cases e
      refine .inr (.inr ⟨z, inner_last g _ _ _ _ _ _ u, _, _, congrArg (fun x => Word.sealed (g (.close .view _ _ x _))) ?_⟩)
      rw [decide_not, Bool.not_not]
    · cases e; exact .inr (.inl ⟨_, rfl⟩)
    · split at e <;> cases e <;> exact .inl rfl
  rw [Proc.reply, eval_bind] at e
  split at e
  · cases e; exact .inl rfl
  dsimp only at e
  split at e <;> rw [eval_bind] at e <;> exact rest _ e
end
theorem feed_said {s s' : Store G × Desk G V} {p a y w mark} (ha : s.2.procs p = some a)
    (e : fixed o (machine N i s (.inr (.feed p y))) = .pure ((.octets w, mark), s')) : ∃ u b f n,
    eval (asks N o i s.1) (a.take i N.form s.1.1 s.2.armed (eval (asks N o i s.1) (a.reads i N.form s.1.1 y))) = some (u, b) ∧
      printed i N.form f u = .octets w ∧ s'.2.procs p = some { b with age := n } := by
  have e := (stepOf_eq i s _).symm.trans (eval_of e)
  rw [show eval o (ordered N s.1.1 (.inr (.feed p y))) = .inr (.feed p y) from rfl] at e
  simp only [Desk.step, Desk.give, ha, Option.elim_some, eval_bind] at e
  generalize eval _ (a.take ..) = z at e
  rcases z with _ | ⟨u, b⟩
  · cases e
  · obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
    exact ⟨u, b, _, _, rfl, (Prod.mk.inj e₁).1, update_self (β := fun _ => Option (Proc G)) ..⟩
theorem fixed_close (st : Store G) (l v s last m) : fixed o (sealing N i st l v s last m) = .pure (printed i N.form {} (.sealed (asks N o i st (.close l v s last m)))) :=
  (fixed_eval o (noDraw_map _ (still_answer i st _).1)).trans (congrArg _ (eval_map ..))
theorem reply_seals {s s' : Store G × Desk G V} {p a y w mark} (ha : s.2.procs p = some a) (deep : 1 ≤ a.depth)
    (e : fixed o (machine N i s (.inr (.feed p (.reply y)))) = .pure ((.octets w, mark), s')) : ∃ b ∈ s'.2.procs p, ∃ z ∈ lastSent b.memory, ∃ seeds tags,
      fixed o (sealing N i s.1 .view b.th (taggers b.t b.depth) (!b.live) (b.bytes i N.form z seeds tags)) = .pure (.octets w) := by
  obtain ⟨u, b, f, n, e, pr, st⟩ := feed_said ha e
  have kinds : ∀ x, x = eval (asks N o i s.1) (a.reads i N.form s.1.1 (.reply y)) → x = .pass ∨ x = .drop ∨ ∃ r h t m l c, x = .reply r h t m l c := by
    rintro _ rfl
    simp only [Proc.reads, if_neg (show ¬ a.depth = 0 by omega)]
    split_ifs <;> simp only [eval_bind, eval_pure]
    all_goals first | exact .inl trivial | exact .inr (.inl trivial) | (split; exacts [.inr (.inr ⟨_, _, _, _, _, _, rfl⟩), .inr (.inl rfl)])
  obtain c | c | ⟨r, h, t, m, l, c', c⟩ := kinds _ rfl <;> rw [c, Proc.take] at e
  · split at e <;> cases e
  · split_ifs at e <;> cases e; cases pr
  split_ifs at e
  · obtain rfl | ⟨j, rfl⟩ | ⟨z, mz, seeds, tags, rfl⟩ := reply_sealed _ e
    · cases pr
    · cases pr
    exact ⟨_, st, z, mz, seeds, tags, (fixed_close ..).trans (congrArg _ pr)⟩
  all_goals cases e
theorem stop_seals {s s' : Store G × Desk G V} {p a w mark} (ha : s.2.procs p = some a)
    (e : fixed o (machine N i s (.inr (.feed p .stop))) = .pure ((.octets w, mark), s')) :
    fixed o ((disclosed a i).via (answer N i s.1) >>= sealing N i s.1 .failed a.rid a.t.parties true) = .pure (.octets w) := by
  obtain ⟨u, b, f, n, e, pr, -⟩ := feed_said ha e
  rw [Proc.reads, eval_pure] at e
  have still : MoulinMajority.Sessions.Still (disclosed a i) := (still_want _).bind fun _ => .bind (still_mapM (fun _ => by exact still_want (.runKey ..)) _) fun _ => .ret _
  rw [fixed_bind, fixed_eval o (still.via (still_answer i s.1)).1, PMF.pure_bind, fixed_close, eval_via]
  split_ifs at e <;> rw [Proc.take] at e <;> split_ifs at e <;> try cases e
  · cases pr
  rw [Proc.stop, if_neg (by simp_all), eval_bind, eval_bind, eval_bind] at e
  cases e
  rw [disclosed, eval_bind, eval_bind]
  exact congrArg _ pr

/-! ## Opening, and staying shut -/
theorem block_at {n : ℕ} (l : List (Fin n → Fin 256)) (y : Bytes) {p} (h : p < l.length) : block n (l.flatMap List.ofFn ++ y) p = l[p] := by
  induction l generalizing p with
  | nil => cases h
  | cons x l ih =>
    funext k
    rw [List.flatMap_cons, List.append_assoc, block, List.getD_eq_getElem?_getD]
    cases p with
    | zero => rw [List.getElem?_append_left (by simp)]; simp
    | succ p =>
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; nlinarith), List.length_ofFn, show n * (p + 1) + k - n = n * p + k by rw [mul_add_one]; omega,
        ← List.getD_eq_getElem?_getD]
      exact congrFun (ih (Nat.lt_of_succ_lt_succ h)) k
theorem length_blocks {n : ℕ} (l : List (Fin n → Fin 256)) : (l.flatMap List.ofFn).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; ring
theorem under_under (s : Stream) (m : Bytes) : under s (under s m) = m := by
  refine List.ext_getElem (by simp [under]) fun k _ _ => Fin.ext ?_
  simp only [under, List.getElem_mapIdx, Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem pure_same {a b : α} (h : PMF.pure a = .pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem opensAtFall : OpensAtFall := by
  refine fun G V N o => ⟨fun i s s' p a w mark ha deep => ⟨fun y => reply_seals ha deep, stop_seals ha⟩, fun α A y m l v s last ms w hs said i hi => ?_⟩
  have keys := (on_path m).1
  have word (j) (u : j ∈ s \ fallen y.2) := Word.octets.inj (pure_same ((fixed_sealing (hs (mem_sdiff.1 u).1) hs ..).symm.trans (said j u)))
  have calm (j) : NoDraw ((if j ∈ fallen y.2 then some (y.2.state j).1 else none).elim (pure (block 48 (w j) ((others s j).idxOf i)))
      fun st => markIn (st.2.1 i) l j i v : Octets G Mark) := by
    split_ifs
    exacts [fun _ => trivial, trivial]
  have tags : ((others s i).map fun j => eval o ((if j ∈ fallen y.2 then some (y.2.state j).1 else none).elim (pure (block 48 (w j) ((others s j).idxOf i)))
      fun st => markIn (st.2.1 i) l j i v : Octets G Mark)) = (others s i).map fun j => eval o (markIn ((y.2.state i).1.2.1 j) l j i v) :=
    List.map_congr_left fun j u => by
      split_ifs with c
      · rw [Option.elim_some, keys j i]
      have mi : i ∈ others s j := mem_others.2 ⟨(mem_others.1 u).1.symm, (mem_sdiff.1 hi).1⟩
      rw [Option.elim_none, eval_pure, ← word j (mem_sdiff.2 ⟨(mem_others.1 u).2, c⟩), List.append_assoc,
        block_at _ _ (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem mi), List.getElem_map, List.getElem_idxOf, keys j i]
  refine (fixed_eval o (noDraw_bind (noDraw_mapM calm _) fun _ => by exact fun _ => trivial)).trans (congrArg PMF.pure ?_)
  rw [eval_bind, eval_mapM, tags, ← word i hi, List.drop_left' (by
    rw [List.length_append, length_blocks, length_blocks]; cases last i <;> simp; ring)]
  exact under_under ..
/-- Some stream turns the bytes p' into the bytes p under the stream a. -/
theorem under_onto (a : Stream) {p p' : Bytes} (e : p.length = p'.length) (le : p.length ≤ 2 ^ 25) : ∃ y, under a p = under y p' := by
  refine ⟨fun k => p'.getD k 0 ^^^ (p.getD k 0 ^^^ a k), List.ext_getElem (by simp only [under, List.length_mapIdx]; exact e) fun k h h' => Fin.ext ?_⟩
  simp only [under, List.length_mapIdx] at h h'
  have lt : k < 2 ^ 25 := lt_of_lt_of_le h le
  simp only [under, List.getElem_mapIdx, nth, dif_pos lt, List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h, Fin.xor_val_of_two_pow (w := 8),
    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem staysShut : StaysShut := by
  intro G V N o i st l v s last m m' tags hi hs len fits e
  let z : Octet G := .inr (.inl (xofIn l.stream [List.ofFn (total tags), List.ofFn v, num i]))
  obtain ⟨y, hy⟩ := under_onto (o z) (p := List.replicate 48 0 ++ m) (p' := List.replicate 48 0 ++ m') (by simp [len]) (by rwa [List.length_append, List.length_replicate])
  refine ⟨y, ?_⟩
  have off (k l a b) : eval (update o z y) (markIn (G := G) k l a b v) = eval o (markIn k l a b v) :=
    congrArg (fun (u : Stream) (k : Fin 48) => nth u k) (update_of_ne (fun c => by cases Sum.inl.inj (Sum.inr.inj c)) ..)
  have off' (x : Party G × Mark) (u : x ∈ (others s i).zip tags) : table N (update o z y) (.inr (.markHash v x.1 i x.2)) = table N o (.inr (.markHash v x.1 i x.2)) := by
    have := hs (mem_others.1 (List.of_mem_zip u).1).2
    rw [hash_at this hi, hash_at this hi]
    refine congrArg (fun (u : Stream) (k : Fin 64) => nth u k) (update_of_ne (fun c => ?_) ..)
    have := (Fun.g.inj (Sum.inl.inj (Sum.inr.inj c))).1
    revert this; cases l <;> decide +kernel
  show _ = fixed (update o z y) _
  rw [fixed_sealing hi hs, fixed_sealing hi hs, funext fun j => off (st.2.1 j) l j i, funext fun j => off (st.2.1 j) l i j, ← marks_of e]
  exact congrArg₂ (fun (a : List Dig) b => PMF.pure (Word.octets (_ ++ (if last then a else []).flatMap List.ofFn ++ b))) (List.map_congr_left off').symm
    (hy.trans (congrArg (under · _) (update_self z y o).symm))
theorem map_zip {γ : Type} (l : List α) (f : α → β) (g : α × β → γ) : (l.zip (l.map f)).map g = l.map fun a => g (a, f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (_ :: ·) ih
theorem needsEachTag : NeedsEachTag := by
  intro G V N o st l v s last m i j u m' fit apart hs hi hj len fits
  replace hj := mem_of_mem_erase hj
  let due (k : Party G) : Mark := if k = j then u else table N o (.inr (.keyed ((st i).2.1 k) (.mark l k i v)))
  let tags := (others s i).map due
  let f₁ := prfIn ((st i).2.1 j) l.tag [num j, num i, List.ofFn v]
  let f₂ := xofIn l.stream [List.ofFn (total tags), List.ofFn v, num i]
  let f₃ := xofIn "sealed tag hash" [List.ofFn v, num j, num i, List.ofFn u]
  have i₁ : N.input (.keyed ((st i).2.1 j) (.mark l j i v)) = some f₁ := if_pos (names (hs hj) (hs hi))
  have i₂ : N.input (.cover l (total tags) v i) = some f₂ := if_pos ⟨by simp [hs hi], by simp, by simp⟩
  have i₃ : N.input (.markHash v j i u) = some f₃ := if_pos (names (hs hj) (hs hi))
  obtain ⟨y₂, h₂⟩ := under_onto (table N o (.inr (.cover l (total ((others s i).map fun k => table N o (.inr (.keyed ((st i).2.1 k) (.mark l k i v))))) v i)))
    (p := List.replicate 48 0 ++ m i) (p' := List.replicate 48 0 ++ m') (by simp [len]) (by rwa [List.length_append, List.length_replicate, len])
  let old : Dig := table N o (.inr (.markHash v j i (table N o (.inr (.keyed ((st i).2.1 j) (.mark l j i v))))))
  let o' : Tables G := update (update (update o (.inr (.inl f₁)) fun k => nth u k) (.inr (.inl f₂)) y₂) (.inr (.inl f₃)) fun k => nth old k
  have one {x x' f} (e : N.input x = some f) (e' : N.input x' = some f) : x = x' := Atom.whole.inj (namesOne _ _ N fit apart (.whole x) (.whole x') f e e')
  have n₂₃ : (.inr (.inl f₂) : Octet G) ≠ .inr (.inl f₃) := fun c => by cases one i₂ ((Sum.inl.inj (Sum.inr.inj c)).symm ▸ i₃)
  have off (z) (h : z ∉ [f₁, f₂, f₃].map (.inr ∘ .inl)) : o' z = o z := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, comp] at h
    exact (update_of_ne h.2.2 ..).trans ((update_of_ne h.2.1 ..).trans (update_of_ne h.1 ..))
  have miss {x f} (e : N.input x = some f) (a : x ≠ .keyed ((st i).2.1 j) (.mark l j i v)) (b : x ≠ .cover l (total tags) v i) (c : x ≠ .markHash v j i u) :
      o' (.inr (.inl f)) = o (.inr (.inl f)) := off _ fun h => by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, comp, Sum.inr.injEq, Sum.inl.injEq] at h
    rcases h with rfl | rfl | rfl
    exacts [a (one e i₁), b (one e i₂), c (one e i₃)]
  have mark {a b} (ha : a ∈ s) (hb : b ∈ s) (c : ¬ (a = j ∧ b = i)) (k) : table N o' (.inr (.keyed k (.mark l a b v))) = table N o (.inr (.keyed k (.mark l a b v))) := by
    rw [mark_at (hs ha) (hs hb), mark_at (hs ha) (hs hb)]
    exact congrArg (fun (y : Stream) (k : Fin 48) => nth y k)
      (miss (x := .keyed k (.mark l a b v)) (if_pos (names (hs ha) (hs hb))) (fun e => by cases e; exact c ⟨rfl, rfl⟩) nofun nofun)
  have hash {a b} (ha : a ∈ s) (hb : b ∈ s) (c : ¬ (a = j ∧ b = i)) (y) : table N o' (.inr (.markHash v a b y)) = table N o (.inr (.markHash v a b y)) := by
    rw [hash_at (hs ha) (hs hb), hash_at (hs ha) (hs hb)]
    exact congrArg (fun (y : Stream) (k : Fin 64) => nth y k)
      (miss (x := .markHash v a b y) (if_pos (names (hs ha) (hs hb))) nofun nofun fun e => by cases e; exact c ⟨rfl, rfl⟩)
  have new : table N o' (.inr (.keyed ((st i).2.1 j) (.mark l j i v))) = u := by
    rw [mark_at (hs hj) (hs hi)]
    refine (congrArg (fun (y : Stream) (k : Fin 48) => nth y k) ((update_of_ne (fun c => by cases one i₁ (Sum.inl.inj (Sum.inr.inj c) ▸ i₃)) ..).trans
      ((update_of_ne (fun c => by cases one i₁ (Sum.inl.inj (Sum.inr.inj c) ▸ i₂)) ..).trans (update_self ..)))).trans ?_
    exact funext fun k => (dif_pos (k.2.trans (by norm_num))).trans (dif_pos k.2)
  have dues : ((others s i).map fun k => table N o' (.inr (.keyed ((st i).2.1 k) (.mark l k i v)))) = tags := List.map_congr_left fun k u => by
    by_cases c : k = j
    · subst c; exact new.trans (if_pos rfl).symm
    · exact (mark (mem_others.1 u).2 hi (fun e => c e.1) _).trans (if_neg c).symm
  refine ⟨o', tags, ?_, (fixed_eval o' (by exact fun _ => trivial)).trans (congrArg _ ((mark_at (hs hj) (hs hi) ..).symm.trans new)), off, fun k hk => ?_⟩
  · rw [fixed_eval o' (noDraw_mapM (fun _ => by exact fun _ => trivial) _), eval_mapM, ← dues]
    exact congrArg _ (List.map_congr_left fun k u => (mark_at (hs (mem_others.1 u).2) (hs hi) ..).symm)
  obtain ⟨kj, hk⟩ := mem_erase.1 hk
  rw [fixed_close, fixed_close, asks_eq, asks_eq, eval_close, eval_close]
  refine congrArg (fun y => PMF.pure (printed k N.form {} (.sealed y))) (Prod.ext (List.map_congr_left fun a u => mark hk (mem_others.1 u).2 (fun e => kj e.1) _) ?_)
  dsimp only
  by_cases c : k = i
  · subst c
    rw [map_zip, map_zip, dues, update_self, cover_at (o := o') (hs hi), show o' (.inr (.inl (xofIn l.stream [List.ofFn (total tags), List.ofFn v, num k]))) = y₂ from
      (update_of_ne n₂₃ ..).trans (update_self ..), h₂]
    refine congrArg (fun a : List Dig => (if last k then a else [], _)) (List.map_congr_left fun a u => ?_)
    by_cases c : a = j
    · subst c
      rw [new, hash_at (hs hj) (hs hi)]
      refine (congrArg (fun (y : Stream) (k : Fin 64) => nth y k) (update_self ..)).trans ?_
      exact funext fun k => (dif_pos (k.2.trans (by norm_num))).trans (dif_pos k.2)
    · rw [mark (mem_others.1 u).2 hi fun e => c e.1]; exact hash (mem_others.1 u).2 hi (fun e => c e.1) _
  · rw [List.map_congr_left (l := others s k) fun a u => mark (mem_others.1 u).2 hk (fun e => c e.2) ((st k).2.1 a), update_of_ne c, cover_at (hs hk), cover_at (hs hk),
      List.map_congr_left (l := (others s k).zip _) fun x u => hash (mem_others.1 (List.of_mem_zip u).1).2 hk (fun e => c e.2) x.2]
    exact congrArg (fun y : Stream => (_, under y _)) (miss (x := .cover l _ v k) (if_pos ⟨by simp [hs hk], by simp, by simp⟩) nofun (fun e => c (Point.cover.inj e).2.2.2) nofun)
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
