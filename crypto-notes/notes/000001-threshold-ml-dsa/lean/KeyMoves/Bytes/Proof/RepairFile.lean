import KeyMoves.Bytes.Proof.FileStep

/-! # Bytes and symbols: the answer of an honest line is the one in the log, and another line sends raw bytes -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {u : Store F} {b : Book F} {s s' : State (On T)}
  {tr : List (State (On T))} {k : ℕ → T.V} {p n j z : ℕ} {q q' : Request (On T)} {K : Com (On T)} {a a' : KeyMoves.Answer (On T)}
namespace Case
/-- With a valid tag from an honest line the cells are those that this line sent. -/
theorem sent_cells (h : X.Base C k u s s' tr) (w : X.Waits u.book s s' p n K j q z q') (host : X.G.host q'.K (z % 256) ≠ none) {g : Came T → Came T}
    (cells : a'.cells = a.cells.map g) (read : ∀ y ∈ a.cells, X.Name u.book y.1 (g y).1 ∧ (g y).2.1 = y.2.1 ∧ X.Stays u.book (·.wrapTo X.G (q.K = K) y.2.2) (g y).2.2)
    {t} (pr : X.Proved s' (.tag (X.tagKey q'.ct.secret) (.answer q' t a'))) : s'.Tagged X.G.D q'.ct.secret (.answer q' t a') ∧ (∀ c ∈ a'.cells, s'.Wrapped X.G.D c.2.2) ∧
      List.Forall₂ (X.Cell (X.Calm s' tr) u.book p (q.K = K) q q' a'.ct) a.cells a'.cells := by
  rw [tagKey, if_pos (by rw [w.secret, ← w.side]; exact Option.isSome_iff_ne_none.2 host)] at pr
  replace pr : s'.Tagged X.G.D q'.ct.secret (.answer q' t a') := pr.resolve_right (by
    rintro (⟨_, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, ⟨⟩, line, no⟩)
    by_cases c : q.K = K
    · simpa [no] using w.honest.2 c
    · simp [w.other c] at line)
  obtain ⟨r, j', -, key, form, sent⟩ := h.trace.answer_sent X.G.H_inj (h.trace.answer_logged X.G.H_inj w.asked (w.good host) pr)
  obtain rfl : q'.ct.target = r := by_contra fun c => Key.stray_ne _ _ _ (by rwa [Ct.open, if_neg c] at key)
  refine ⟨pr, fun c m => .inl (sent c m).1, ?_⟩
  rw [cells, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun y m => ⟨(read y m).1, (read y m).2.1, fun ct hct own _ => ?_⟩
  obtain ⟨logged, ct', hct', salt, e⟩ := sent (g y) (cells ▸ List.mem_map_of_mem m)
  cases hct.symm.trans hct'
  obtain ⟨x, c, line, rfl⟩ := form ct hct
  cases (w.own own).symm.trans line
  have st := (read y m).2.2
  simp only [Book.wrapTo, if_pos own] at st
  rw [e] at st logged ⊢
  simp only [saltKey, Ct.open, if_true]
  refine opened_sent st (by simp [junk]) ?_
  rcases h.trace.wrap_from X.G.H_inj logged with ⟨⟨_, _, _, _, c⟩, -⟩ | ⟨_, _, _, _, _, -, -, -, c⟩
  · simp [X.G.H_inj.eq_iff] at c
  · cases (Wrap.mk.inj c).2; trivial
/-- No honest place sends keys under a stream from a named holder. -/
theorem uncovered (h : X.Base C k u s s' tr) (named : F.n ≤ q'.ct.target) {d ct m x} : ¬ u.book.Has (.cover (X.saltKey p q' d ct) m x) := fun c => by
  obtain ⟨w, logged, e, -⟩ := h.sound _ c
  rcases h.trace.wrap_from X.G.H_inj logged with ⟨⟨_, _, _, _, c⟩, -⟩ | ⟨r, _, _, _, _, honest, -, -, rfl⟩
  · simp [c, X.G.H_inj.eq_iff] at e
  · simp only [Scene.D_H, KeyMoves.Key.prf.injEq, X.G.H_inj.eq_iff, KeyMoves.Word.saltPad.injEq] at e
    simp [e.2.2.1, named] at honest
end Case
open Case

set_option maxHeartbeats 800000 in
theorem step_file' (p n a) : X.StepOk C i (.file p n a) := fun k u s s' tr b₀ ev st => by
  rcases file_cases st.base p n with ⟨K, j, G, G', q, z, q', mem, asked, mem', w⟩ | no
  swap
  · refine ⟨none, fun _ => False, fun _ => True, fun _ y _ => y = b₀.act X.G s'.veil (.file p n a), ?_, Nat.zero_le _, fun _ _ v hv _ _ _ => ?_, nofun,
      fun u₁ _ w g => ?_, fun _ _ v hv _ _ _ _ => ?_, fun _ _ _ e => e ▸ ⟨rfl, rfl⟩, fun u₁ _ _ _ _ _ _ e _ _ => ⟨fun _ _ => False, .of ?_⟩⟩
    · rcases no with ⟨e, -⟩ | ⟨y, e, e', -⟩ <;> simp only [needs, *] <;> exact Ends.failure
    · simp only [Book.act, Tr.needs, hv, veil_member_val _ _ _ X.t, veil_asked]
      rcases no with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> simp only [e] <;> [skip; cases val X.t (s'.member X.G.D p)] <;> exact .pure fun _ _ => rfl
    · rcases no with ⟨e, -⟩ | ⟨y, e, e', -⟩ <;> simp only [pads', *] at g ⊢ <;> exact ⟨.refl w g, trivial⟩
    · simp only [Book.act, Tr.mend, hv, veil_member_val _ _ _ X.t, veil_asked]
      rcases no with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> simp only [e] <;> [skip; cases val X.t (s'.member X.G.D p)] <;> exact .pure fun _ _ => ⟨rfl, nofun⟩
    · subst e
      rcases no with ⟨e, e'⟩ | ⟨y, e, e', e''⟩ <;>
        simp only [Book.act, step, file, KeyMoves.step, KeyMoves.file, val_bind, val_some?, Option.bind_none, Option.bind_fun_none, ite_self, *] <;> exact Ends.failure
  have hon : (∃ y ∈ (s'.veil.place p).asked n, (X.G.host y.1.K y.1.asker).isSome = true) = (q.K = K) := by simp [w.asked, w.honest]
  simp only [Book.act, hon]
  obtain ⟨g, hg⟩ : ∃ g : Came T → Came T, g = fun y => (b₀.name X.G y.1, y.2.1, b₀.wrapTo X.G (q.K = K) y.2.2) := ⟨_, rfl⟩
  have ha : X.Stays u.book (·.answer X.G (q.K = K) a) (b₀.answer X.G (q.K = K) a) := Kept.answer st.kept
  have cells : (b₀.answer X.G (q.K = K) a).cells = a.cells.map g := hg ▸ rfl
  have cts : (b₀.answer X.G (q.K = K) a).ct = a.ct.map (b₀.ct X.G) := rfl
  generalize b₀.answer X.G (q.K = K) a = a' at ha cells cts
  have read (y) (m : y ∈ a.cells) : X.Name u.book y.1 (g y).1 ∧ (g y).2.1 = y.2.1 ∧ X.Stays u.book (·.wrapTo X.G (q.K = K) y.2.2) (g y).2.2 := by
    have sub : y.1 :: y.2.2.keys.map bits ⊆ (Act.file p n a).strings := fun x c => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, c⟩)
    exact hg ▸ ⟨(st.kept.mono fun x c => sub (by simp_all)).name, rfl, (st.kept.mono fun x c => sub (List.mem_cons_of_mem _ c)).wrapTo⟩
  have hc (c) (m : c ∈ a.ct) : X.Stays u.book (·.ct X.G c) (b₀.ct X.G c) :=
    (st.kept.mono (by simp [Act.strings, Answer.strings, Option.mem_def.1 m])).ct
  have wire (c) (m : c ∈ a.ct) : c = ⟨0, .own (bits c.secret)⟩ := by obtain ⟨x, y⟩ := st.wire.1 c m; rw [← x, ← y]
  let P (σ : Term T) : Prop := q.K = K ∧ X.G.host q'.K (z % 256) = none ∧ ∃ ct ∈ a'.ct, ∃ y ∈ a.cells, y.1 ∈ q.names ∧
    ∃ x ∈ y.2.2.keys.zipIdx, σ = .pad (X.saltKey p q' (g y).1 ct) x.2
  let R (b : Book F) (y c : Came T) (e : Book F) : Prop := c.1 = (g y).1 ∧ c.2.1 = y.2.1 ∧ (∀ x ∈ c.2.2.keys, Simple x ∧ (Made x → e.Has (.key x))) ∧
    ∀ ct ∈ a'.ct, q.K = K → y.1 ∈ q.names → X.Opened (X.Calm s' tr) b (X.saltKey p q' c.1 ct) y.2.2 c.2.2 ∧
      ∀ x ∈ y.2.2.keys.zipIdx, e.Has (.pad (X.saltKey p q' (g y).1 ct) x.2)
  refine ⟨some [.tag (X.tagKey q'.ct.secret) (.answer q' (a'.ct.map fun _ => p) a')], P, fun b => ∀ σ, P σ → b.Has σ,
    fun b y e => ∃ l, y = .file p n { a' with cells := l } ∧ if X.G.host q'.K (z % 256) = none then List.Forall₂ (R b · · e.book) a.cells l else l = a'.cells,
    ?_, by simp; omega, fun b e v hv le f seen => ?_, ?_, fun u₁ n₁ => ?_, fun b e v hv le f A seen => ?_, by rintro _ _ _ ⟨_, rfl, -⟩; exact ⟨rfl, rfl⟩, ?_⟩
  · simp only [needs, mem, asked]
    exact .given (a := (K, j, G)) (Q := fun _ => True) (.pure trivial) fun _ n₀ _ => .given (a := (q, z)) (Q := fun _ => True) (.pure trivial) fun _ n₁ _ =>
      .given (w.encaps st.base (n₀.trans n₁)) fun v n₂ _ => have le := ((n₀.trans n₁).trans n₂).le
        .pure (.cons ⟨(w.word st.base.fine ha).up le, (w.under st.base.fine _ _).up le, rfl⟩ .nil)
  · simp only [Tr.needs, hv, veil_member_val _ _ _ X.t, veil_asked, mem', w.asked]
    refine (Says.read f (w.has.up le) trivial nofun).bind fun _ e₁ _ r => (Says.macKey f (or_iff_not_imp_left.2 fun no c l l' => ?_)).bind fun _ _ _ e => .pure fun _ _ => e ▸ rfl
    have := got_near f.toFit l' (r.2.up l)
    rw [w.secret] at no this ⊢
    simp only [Book.base, secret, if_neg no, this, Option.map_some]
  · rintro _ ⟨-, no, _, -, _, -, -, _, -, rfl⟩
    exact ⟨.inr (.inr ⟨_, _, _, _, _, rfl, (w.named no).1⟩), nofun⟩
  · simp only [pads', mem, asked]
    rcases c : a.ct with _ | ct
    · exact fun wf good => ⟨.refl wf good, by rintro _ ⟨-, -, _, m, -⟩; simp [cts, c] at m⟩
    by_cases sel : q.K = K ∧ owner X.G.P F q.K (z % 256) = none
    swap
    · intro wf good
      simp only [Case.run_bind, run_need, Option.elim_some, _root_.guard, if_neg sel, run_failure, Option.elim_none] at good ⊢
      exact ⟨.refl wf good, fun _ m => (sel ⟨m.1, X.G.host_none.1 (w.side ▸ m.2.1)⟩).elim⟩
    have no : X.G.host q'.K (z % 256) = none := w.side ▸ X.G.host_none.2 sel.2
    have hct : X.Stays u.book (·.ct X.G ⟨0, .own (bits ct.secret)⟩) (b₀.ct X.G ct) := fun b l f => (congrArg _ (wire ct c).symm).trans (hc ct c b l f)
    rw [wire ct c]
    refine Tries.gives (.bind (a := (K, j, G)) (Q := fun _ => True) (.pure trivial) fun _ m₀ _ => .bind (a := (q, z)) (Q := fun _ => True) (.pure trivial) fun _ m₁ _ =>
      .bind (Q := fun _ => True) (.pure trivial) fun _ m₂ _ => (guard_pos sel).bind fun u₂ m₃ _ => ?_)
    have m := ((m₀.trans m₁).trans m₂).trans m₃
    refine (decaps_gives w.sits.lt (hct.up (n₁.le.trans m.le)) (ct_ok st.base hct)).bind fun u₃ m₄ _ => (Gives.forM
      (Q := fun (y : Came T) b => ∀ x ∈ y.2.2.keys.zipIdx, b.Has (.pad (X.saltKey p q' (g y).1 (b₀.ct X.G ct)) x.2)) (fun _ _ _ l a x m => (a x m).up l)
      fun u₄ m₅ y my => ?_).mono fun _ _ all => ?_
    · obtain ⟨my, names⟩ := List.mem_filter.1 my
      replace m := (m.trans m₄).trans m₅
      refine (file_stream w st.base.fine sel.1 (read y my).1 hct (n₁.le.trans m.le)).bind fun u₅ m₆ has =>
        (Gives.mapM (j := fun x : Key (On T) × ℕ => xor x.1 (.own (X.str (.pad (X.saltKey p q' (g y).1 (b₀.ct X.G ct)) x.2))))
          (Q := fun x b => b.Has (.pad (X.saltKey p q' (g y).1 (b₀.ct X.G ct)) x.2)) (fun _ => .has _) fun u₆ m₇ x mx => Gives.map ?_ fun c => xor x.1 (.own c)).bind fun _ _ all => .pure all
      replace m := (m.trans m₆).trans m₇
      by_cases old : u₆.book.Has (.pad (X.saltKey p q' (g y).1 (b₀.ct X.G ct)) x.2)
      · exact (pad_old (key_of (has.up m₇.le) m₇.wf.fit) old).mono fun _ n _ => old.up n.le
      refine pad_new (key_of (has.up m₇.le) m₇.wf.fit) (by rw [m.mode, n₁.mode, st.mode]) (fun x c => ?_)
        (.inr ⟨sel.1, no, _, by rw [cts, c]; rfl, y, my, by simpa using names, x, mx, rfl⟩)
      rcases m.new _ c with c | c | ⟨-, -, _, -, _, -, -, _, -, c⟩
      exacts [uncovered (st.base.next n₁) (w.named no).1 c, c.2.1 trivial, nomatch c]
    · rintro _ ⟨-, -, ct', m', y, my, names, x, mx, rfl⟩
      rw [cts, c] at m'; cases m'
      exact all y (List.mem_filter.2 ⟨my, by simpa using names⟩) x mx
  · simp only [Tr.mend, hv, veil_member_val _ _ _ X.t, veil_asked, mem', w.asked]
    split <;> rename_i no
    swap; · exact .pure fun _ _ => ⟨⟨_, rfl, rfl⟩, fun _ m => (no m.2.1).elim⟩
    rw [cells, show a.cells.zip (a.cells.map g) = a.cells.map fun y => (y, g y) by simpa using List.zip_map' (f := id) (g := g) (l := a.cells), List.mapM_map]
    refine (Says.mapRel (R := R b) (fun _ _ _ _ l r => ⟨r.1, r.2.1, fun x m => (r.2.2.1 x m).imp_right fun c d => (c d).up l, fun ct m o c =>
      (r.2.2.2 ct m o c).imp_right fun d x m => (d x m).up l⟩) fun e' _ y my => ?_).bind fun l e₁ _ r => .pure fun e₂ l₂ => ⟨⟨l, rfl, r.imp fun _ _ r =>
        ⟨r.1, r.2.1, fun x m => (r.2.2.1 x m).imp_right fun c d => (c d).up l₂, fun ct m o c => (r.2.2.2 ct m o c).imp_right fun d x m => (d x m).up l₂⟩⟩, ?_⟩
    · have raw (e : Book F) (c : ∀ ct ∈ a'.ct, q.K = K → y.1 ∉ q.names) : R b y ((g y).1, (g y).2.1, y.2.2) e := ⟨rfl, (read y my).2.1,
        fun x m => by rw [(st.wire.2 y my).2 x m]; exact ⟨.inr ⟨_, rfl⟩, False.elim⟩, fun ct m o d => (c ct m o d).elim⟩
      have names := (request_parts w.req st.base.fine).2.2.2 _ _ (read y my).1
      simp only [Function.comp]
      split <;> rename_i c
      swap; · exact .pure fun _ _ => raw _ (by simp [c])
      split <;> rename_i sel <;> rw [w.side, X.G.com_inj.eq_iff, ← names] at sel
      swap; · exact .pure fun _ _ => raw _ fun _ _ o d => sel ⟨o, d⟩
      have pads (x) (m : x ∈ y.2.2.keys.zipIdx) := A _ ⟨sel.1, no, _, c, y, my, sel.2, x, m, rfl⟩
      refine (Says.uncover f pads).map fun r e₁ _ ⟨st, keys, got⟩ => ⟨rfl, (read y my).2.1, fun x m => ?_, fun ct m _ _ => ?_⟩
      · obtain ⟨_, -, c, d⟩ := forall₂_right keys m; exact ⟨c _ le_rfl f ▸ f.key_simple, d⟩
      · cases c.symm.trans m; exact ⟨opened_raw st pads (keys.imp fun _ _ => And.left), got⟩
    · rintro _ ⟨o, -, ct, m, y, my, names, x, mx, rfl⟩ - -
      obtain ⟨c, -, r⟩ := forall₂_right r.flip my
      exact ((r.2.2.2 ct m o names).2 x mx).up l₂
  rintro u₁ _ e b le - - ⟨l, rfl, M⟩ pub pr
  refine ⟨fun _ _ => False, .of ?_⟩
  simp only [Option.getD_some, List.mem_singleton, forall_eq, Tr.Capped, not_false_eq_true, and_true] at pr ⊢
  refine file_ends rfl b mem asked (mem' _) (w.up le) wire (ha.up le) (fun y m => ⟨_, (st.kept.mono fun x c =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨y, m, (List.mem_singleton.1 c).symm⟩))).name.up le⟩) (fun c m => ⟨_, (hc c m).up le⟩) fun pass => ?_
  split at M <;> rename_i no
  · refine ⟨.inl (w.named no).2, fun c m => .inr fun x mx => ?_, ?_⟩
    · obtain ⟨_, -, r⟩ := forall₂_right M m
      rcases r.2.2.1 x mx with ⟨c | ⟨_, rfl⟩, d⟩
      exacts [pub.open _ (d c), rfl]
    · exact (List.forall₂_and_left _ _).2 ⟨read, M⟩ |>.imp fun y c ⟨a, r⟩ => ⟨r.1 ▸ a.1.up le, r.2.1, fun ct m o d => (r.2.2.2 ct m o d).1⟩
  · subst M
    exact sent_cells b (w.up le) no cells (fun y m => ⟨(read y m).1.up le, (read y m).2.1, (read y m).2.2.up le⟩) (pr pass)

end KeyMoves.Bytes
