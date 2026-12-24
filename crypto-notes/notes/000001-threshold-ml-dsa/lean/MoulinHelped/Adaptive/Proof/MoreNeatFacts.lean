import MoulinHelped.Adaptive.Proof.MoreNeatBase
/-! # What the shape of the state gives -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}
attribute [local instance] noBad

theorem prefix_at {α : Type} {m m' : List α} (h : m <+: m') {k : ℕ} {x : α} (e : m[k]? = some x) : m'[k]? = some x := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem Onward.refl (z : Stand G) : Onward z z :=
  ⟨List.prefix_rfl, List.suffix_rfl, List.prefix_rfl, fun a ha => ⟨a, ha, rfl, rfl, .refl _, List.suffix_rfl⟩, subset_rfl,
    fun a ha e => .inr ⟨a, ha, rfl, rfl, e⟩⟩
theorem Onward.trans (h : Onward z z₁) (h' : Onward z₁ z₂) : Onward z z₂ := by
  refine ⟨h.crowds.trans h'.crowds, h.marks.trans h'.marks, h.links.trans h'.links, fun a ha => ?_, h.fallen.trans h'.fallen, fun a ha e => ?_⟩
  · obtain ⟨b, hb, e1, e2, e3, e4⟩ := h.runs a ha
    obtain ⟨x, hx, f1, f2, f3, f4⟩ := h'.runs b hb
    exact ⟨x, hx, f1.trans e1, f2.trans e2, e3.trans f3, e4.trans f4⟩
  · rcases h.ready a ha e with q | ⟨b, hb, e1, e2, e3⟩
    · exact .inl (h'.fallen q)
    · rcases h'.ready b hb e3 with q | ⟨x, hx, f1, f2, f3⟩
      exacts [.inl (e1 ▸ q), .inr ⟨x, hx, f1.trans e1, f2.trans e2, f3⟩]
theorem Onward.marked (up : Onward z z₁) (m : z.s.Marked i d) : z₁.s.Marked i d := (up.marks.map _).subset m
theorem Six.on {no k : ℕ} (h : Six D z no k) (up : Onward z z₁) : Six D z₁ no k := by
  obtain ⟨C, hC, all⟩ := h
  refine ⟨C, prefix_at up.crowds hC, fun i hi => ?_⟩
  obtain ⟨b, hb, e, no, w, long, m⟩ := all i hi
  obtain ⟨x, hx, f1, f2, p, -⟩ := up.runs b hb
  exact ⟨x, hx, f1.trans e, f2.trans no, w.of_pre p, fun sh => long (short_back sh p w), Crowd.ts_pre p w.2 ▸ m⟩
theorem Shut.on (h : Shut D z d) (up : Onward z z₁) : Shut D z₁ d :=
  ⟨h.1.imp fun _ e => ⟨up.crowds.subset e.1, e.2⟩, fun i hi => up.marked (h.2 i hi)⟩
theorem Stepped.on (h : Stepped z.s C i d) (up : Onward z z₁) : Stepped z₁.s C i d := by
  obtain ⟨a, ha, e, no, sh, p, h3, lt⟩ := h
  obtain ⟨x, hx, f1, f2, q, lg⟩ := up.runs a ha
  exact ⟨x, hx, f1.trans e, f2.trans no, short_of_pre sh q, p.trans q, h3, lt.trans_le lg.length_le⟩
theorem Scope.back (h : Scope Sx Sp D z₁) (up : Onward z z₁) : Scope Sx Sp D z :=
  ⟨fun no k e => h.six no k (e.on up), fun no k ⟨C, hC, d, sh, e⟩ => h.brief no k ⟨C, prefix_at up.crowds hC, d, sh.on up, e⟩, h.sub, h.few⟩
/-- The scope reads no point and no draw. -/
theorem Scope.near {e} (h : Scope Sx Sp D z) (hw : crowds z'.w = crowds z.w) (hs : z.s = lifted e z'.s) : Scope Sx Sp D z' := by
  refine ⟨fun no k ⟨C, hC, all⟩ => h.six no k ⟨C, hw ▸ hC, fun i hi => ?_⟩, fun no k ⟨C, hC, d, sh, x⟩ => h.brief no k ⟨C, hw ▸ hC, d, ⟨hw ▸ sh.1, fun i hi => ?_⟩, x⟩,
    h.sub, h.few⟩
  · obtain ⟨b, hb, x⟩ := all i hi
    exact ⟨{ b with own := (b.own.1, b.own.2 + e b.own.1 b.party) }, by rw [hs]; exact List.mem_map_of_mem hb, x⟩
  · rw [hs]; exact sh.2 i hi
theorem signers_left (fit : G.Fit) (bears : G.Bears D) (h : Roster w) (hC : C ∈ crowds w) (batch : C.t matches .batch ..) :
    (C.t.signers \ D).Nonempty := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hC
  obtain ⟨-, ok, -⟩ := h.one k C hk
  generalize C.t = t at ok batch
  cases t <;> cases batch
  have := @Task.Ok.honest_keeper (Bad.of D) G (fit.ok bears) _ _ _ ok
  rwa [corrupt_of] at this
theorem Shut.batch (h : Shut D z d) (u : C.Under d) : C.t matches .batch .. := by
  obtain ⟨C', -, r⟩ := h.1
  rw [← u.t, r.under.t]; exact r.short.1.1
theorem Neat.stepped_of (h : Neat g z) (hC : C ∈ crowds z.w) (under : C.Under d) (m : z.s.Marked i d) : Stepped z.s C i d := by
  obtain ⟨C', hC', st⟩ := h.marks i d m
  obtain ⟨-, -, -, -, -, -, -, -, -, r⟩ := h.toShape.stepped hC' st
  exact h.alone C' hC' C hC d r.under under ▸ st
theorem Stepped.round (h : Neat g z) (hC : C ∈ crowds z.w) (st : Stepped z.s C i d) :
    Round C d ∧ i ∈ d.task.signers ∧ d ∈ z.links.map (·.1) ∧ (C.at d < 6 → z.s.Marked i d) ∧ (3 < C.at d → z.s.Marked i (pred d)) := by
  obtain ⟨a, -, e, -, S, sh, -, -, -, r⟩ := h.toShape.stepped hC st
  refine ⟨r, by rw [r.under.t, ← e]; exact (S.short sh).2.1, (h.links.2.1 d).2 ⟨C, hC, i, st⟩, h.marked C hC i d st, fun h3 => ?_⟩
  exact h.marked C hC i _ (h.toShape.stepped_pred hC st h3) (by have := r.most; rw [at_pred]; omega)
theorem chain_shut (fit : G.Fit) (bears : G.Bears D') (sub : D ⊆ D') (h : Neat g z) (scope : Scope Sx Sp D' z) : Chain Sx Sp z.w (Shut D z) := by
  have one {C d} (hC : C ∈ crowds z.w) (u : C.Under d) (sh : Shut D z d) : ∃ i, i ∈ d.task.signers \ D :=
    u.t ▸ signers_left fit (bears.mono sub) h.roster hC (sh.batch u)
  refine ⟨fun d sh => sh.1, fun d sh C hC u h3 => ⟨?_, fun i hi => ?_⟩, fun d d' sh sh' C hC u u' k m m' le => ?_, fun d sh C hC u k m => ?_⟩
  · obtain ⟨i, hi⟩ := one hC u sh
    exact ⟨C, hC, (Stepped.round h hC (h.toShape.stepped_pred hC (h.stepped_of hC u (sh.2 i hi)) h3)).1⟩
  · exact (Stepped.round h hC (h.stepped_of hC u (sh.2 i hi))).2.2.2.2 h3
  · obtain ⟨i, hi⟩ := one hC u sh
    exact h.toShape.line hC (h.stepped_of hC u (sh.2 i hi)) (h.stepped_of hC u' (sh'.2 i (by rw [u'.t, ← u.t]; exact hi))) m m' le
  · exact scope.brief _ _ ⟨C, h.toShape.crowd hC, d, ⟨sh.1, fun i hi => sh.2 i (sdiff_subset_sdiff subset_rfl sub hi)⟩, u, m⟩
theorem head_rep (u : C.Under d) (h1 : 1 ≤ C.at d) : d.past.headD {} = C.rep d (C.at d) := by
  have len := u.length
  rw [Crowd.rep, ← len]
  obtain ⟨t, _ | ⟨r, m⟩⟩ := d
  · simp only [List.length_nil] at len; omega
  · exact (Transcript.reply_cons ⟨t, m⟩ r).symm
theorem first_six {c : ℕ} {a : OnlineRun G} {r p q} (h : Neat g z) (sub : z.fallen ⊆ D) (ha : z.s.runs[c]? = some a) (first : First z.w a)
    (take : @Run.take (Bad.of z.fallen) G _ _ _ _ _ a z.s.tags (fun _ => False) r p = some (.inr q)) :
    ∀ k ∈ (a.transcript.past.headD {}).request.1, Six D z a.own.1 k := by
  obtain ⟨C, hC, w, h3, echo⟩ := first
  have mem := List.mem_of_getElem? ha
  have S := h.toShape.seated mem hC
  obtain ⟨k₀, f, m, hk, hl, cl, -⟩ := (@take_inr (Bad.of z.fallen) G _ _ _ _ _ _ _ _ _ _ _).1 take
  intro k hm
  rw [head_rep S.under.1 (by omega), h3] at hm
  refine ⟨C, hC, fun i hi => ?_⟩
  by_cases e : i = a.party
  · exact ⟨a, mem, e.symm, rfl, w, fun sh => by simp [(S.short sh).1] at hk, hm⟩
  obtain ⟨-, x, hx, e1, e2, -⟩ := (cl.2 i (by
    rw [echo _ hl, S.under.1.t]; exact mem_erase.2 ⟨e, (mem_sdiff.1 hi).1⟩)).2 (by rw [corrupt_of]; exact fun q => (mem_sdiff.1 hi).2 (sub q))
  obtain ⟨b, hb, C', hC', f1, had, u, long⟩ := h.tags x hx
  rw [e2] at had u long
  obtain rfl : C' = C := h.alone C (List.mem_of_getElem? hC) C' (List.mem_of_getElem? hC') _ S.under.1 u
  exact ⟨b, hb, f1.trans e1, (h.index _ _ hC').symm.trans (h.index _ _ hC), w.of_pre had.pre, fun sh => long (short_back sh had.pre w),
    Crowd.ts_pre had.pre w.2 ▸ hm⟩
/-- A run that waits before its batch is ready is the one run of its party in the session. -/
theorem Neat.lone {c c' : ℕ} {a b : OnlineRun G} (h : Neat g z) (ha : z.s.runs[c]? = some a) (wait : a.wait.isSome) (early : ¬ Signs z.w a)
    (hb : z.s.runs[c']? = some b) (e : b.party = a.party) (e' : b.own.1 = a.own.1) : c' = c := by
  by_contra ne
  obtain ⟨C, hC, -⟩ := h.runs a (List.mem_of_getElem? ha)
  have := (((h.apart c c' a b ha hb (Ne.symm ne) e.symm e'.symm).2 C hC).1 fun w => early ⟨C, hC, w⟩).2.1
  rw [this] at wait
  cases wait
theorem Six.mono {no k : ℕ} (h : Six D z no k) (sub : D ⊆ D') : Six D' z no k :=
  let ⟨C, hC, all⟩ := h; ⟨C, hC, fun i hi => all i (sdiff_subset_sdiff subset_rfl sub hi)⟩
theorem wave_first {a : OnlineRun G} {pool} (h : Neat g z) (ha : a ∈ z.s.runs) (hp : a.result = some (some pool)) (ts : List ℕ) (msg : Bytes) :
    ∃ C ∈ (crowds z.w)[a.own.1]?, C.Wave (a.wave ts msg).transcript ∧ C.at (a.wave ts msg).transcript = 3 := by
  obtain ⟨C, hC, S⟩ := h.runs a ha
  have e : C.at (a.wave ts msg).transcript = 3 := (S.under.1.at_cons _).trans (by rw [(S.kept pool hp).2.1])
  exact ⟨C, hC, ⟨by_contra fun q => (S.plain (.inl q)).1 pool hp, e.ge⟩, e⟩
theorem Neat.place_inj (h : Neat g z) (hC : C ∈ crowds z.w) (st : Stepped z.s C i d) (st' : Stepped z.s C i d') (e : place C d' = place C d) : d' = d := by
  have r := (Stepped.round h hC st).1
  have r' := (Stepped.round h hC st').1
  have low := (h.roster.one _ C (h.toShape.crowd hC)).2.2.2.2.2
  have hd {d : Transcript G} (r : Round C d) : (C.ts d).headD 0 ∈ C.ts d := by
    obtain ⟨x, m, q⟩ := List.exists_cons_of_ne_nil r.tries.1
    rw [q]; exact List.mem_cons_self
  have e1 := congrArg (·.1.val) e
  have e2 := congrArg (·.2.val) e
  have l := low _ (r.tries.2.2 _ (hd r)); have l' := low _ (r'.tries.2.2 _ (hd r'))
  have a := r.short.1.2; have a' := r'.short.1.2; have b := r.most; have b' := r'.most
  simp only [place, Fin.val_ofNat] at e1 e2
  have e3 : (C.ts d').headD 0 = (C.ts d).headD 0 := by omega
  have e4 : C.at d' = C.at d := by omega
  exact (h.toShape.line hC st' st (hd r') (e3 ▸ hd r) e4.le).eq (.refl _) (by rw [r.under.length, r'.under.length, e4])
theorem sender_none (m : ¬ z.s.Marked i d) : z.sender d i = none := by
  have : ¬ (i, d) ∈ z.s.fast.marks.map (·.1) := m
  simp only [Stand.sender, guard, if_neg this]; rfl
theorem pre_of_suffix (t : d'.task = d.task) (e : d.past <:+ d'.past) : d.Pre d' := by
  refine ⟨e.length_le, ?_⟩
  obtain ⟨m, q⟩ := e
  obtain ⟨t', p⟩ := d
  simp only [Transcript.upto, ← q, List.length_append, Nat.add_sub_cancel, List.drop_left] at t ⊢
  rw [t]
theorem Neat.sender (h : Neat g z) (hC : C ∈ crowds z.w) (under : C.Under d) (m : z.s.Marked i d) :
    ∃ a, z.sender d i = some (a, said g C i d) ∧ a.transcript = d ∧ a.own = (C.no, z.s.sharesOf C.no i) := by
  obtain ⟨a, ha, e, no, S, sh, p, lt, ts, r⟩ := h.toShape.stepped hC (h.stepped_of hC under m)
  have h3 := r.short.1.2; have h5 := r.most
  have found : z.s.runs.find? (fun a : OnlineRun G => a.party = i ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past) = some a := by
    have sfx : d.past <:+ a.transcript.past := by rw [p.2]; exact List.drop_suffix _ _
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun a : OnlineRun G =>
      a.party = i ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past) |>.2 ⟨a, ha, decide_eq_true ⟨e, p.t.symm, sfx⟩⟩)
    have fb := List.find?_some hb
    obtain ⟨f1, f2, f3⟩ := of_decide_eq_true fb
    have mem := List.mem_of_find?_eq_some hb
    have q := pre_of_suffix f2 f3
    obtain ⟨C', hC', S'⟩ := h.runs b mem
    obtain rfl : C' = C := h.alone C hC C' (List.mem_of_getElem? hC') _ (under.of_pre q) S'.under.1
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ r.tries.1
    rw [hb, h.toShape.same_run mem ha hC' (f1.trans e.symm) ((h.index _ _ hC').symm.trans no.symm) (r.short.1.of_pre q) sh.1
      (Crowd.ts_pre q h3 ▸ hk) (ts ▸ hk)]
  have count : #{k ∈ Icc 1 3 | (i, (⟨d.task, d.past.drop k⟩ : Transcript G)) ∈ z.s.fast.marks.map (·.1)} = C.at d - 3 := by
    have one (k : ℕ) (hk : k ∈ Icc 1 3) : (i, (⟨d.task, d.past.drop k⟩ : Transcript G)) ∈ z.s.fast.marks.map (·.1) ↔ k ≤ C.at d - 3 := by
      have q : (⟨d.task, d.past.drop k⟩ : Transcript G).Pre d := pre_of_suffix rfl (List.drop_suffix _ _)
      have at' : C.at ⟨d.task, d.past.drop k⟩ = C.at d - k := by simp only [Crowd.at, List.length_drop]; omega
      have := mem_Icc.1 hk
      refine ⟨fun m => ?_, fun le => h.marked C hC i _ ⟨a, ha, e, no, sh, q.trans p, by omega, by omega⟩ (by omega)⟩
      obtain ⟨C', hC', st⟩ := h.marks i _ m
      have r' := (Stepped.round h hC' st).1
      obtain rfl : C' = C := h.alone C hC C' hC' d under (r'.under.of_pre q)
      have := r'.short.1.2
      omega
    rw [filter_congr one]
    generalize C.at d = x at h3 h5
    interval_cases x <;> decide
  obtain ⟨y, hy⟩ : ∃ y, a.log.reverse[C.at d - 3]? = some y := ⟨_, List.getElem?_eq_getElem (by rwa [List.length_reverse])⟩
  have said' : y.1 = said g C i d := by
    rw [(S.short sh).2.2.2.2 _ y hy, e, show C.len + 3 + (C.at d - 3) = d.past.length by rw [under.length]; omega, ← p.2]
  have m' : (i, d) ∈ z.s.fast.marks.map (·.1) := m
  refine ⟨{ a with transcript := d, log := (a.log.reverse.take (C.at d - 3)).reverse }, ?_, rfl, Prod.ext no ?_⟩
  · simp only [Stand.sender, guard, if_pos m', found, count, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, said']
  · rw [← no, ← e]; exact (h.toShape.shares ha).symm
theorem closer_new {v : Vals} (e : s₁.fast.marks = ((i, d), v) :: s.fast.marks) (_hi : i ∈ d.task.signers \ D) :
    Closer D s₁ i d ↔ ∀ i' ∈ (d.task.signers \ D).erase i, s.Marked i' d := by
  simp only [Closer, State.Marked, e, List.map_cons, List.mem_cons, true_or, true_and, ne_eq, not_true, decide_false, Bool.false_eq_true,
    not_false_eq_true, List.dropWhile_cons_of_neg, mem_erase, Prod.mk.injEq, and_true]
  exact ⟨fun h i' q => (h i' q.2).resolve_left q.1, fun h i' q => (Classical.em (i' = i)).imp_right fun ne => h i' ⟨ne, q⟩⟩
theorem closer_on (once : (s₁.fast.marks.map (·.1)).Nodup) (e : s.fast.marks <:+ s₁.fast.marks) (m : s.Marked i d) : Closer D s₁ i d ↔ Closer D s i d := by
  obtain ⟨u, q⟩ := e
  unfold Closer State.Marked at *
  rw [← q, List.map_append] at once ⊢
  rw [List.dropWhile_append_of_pos]
  · exact and_congr_left' ⟨fun _ => m, fun _ => List.mem_append_right _ m⟩
  · intro x hx
    simpa using fun q : x = (i, d) => List.disjoint_of_nodup_append once (q ▸ hx) m
theorem drop_both {α : Type} {x y : α} : ∀ {K : List α}, K.Nodup → x ∈ K.dropWhile (· ≠ y) → y ∈ K.dropWhile (· ≠ x) → x = y
  | [], _, h, _ => nomatch h
  | v :: K, nd, h, h' => by
    by_contra ne
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    by_cases e : v = x
    · subst e
      rw [List.dropWhile_cons_of_pos (by simpa using ne)] at h
      exact out ((List.dropWhile_sublist _).subset h)
    by_cases e' : v = y
    · subst e'
      rw [List.dropWhile_cons_of_pos (by simpa using e)] at h'
      exact out ((List.dropWhile_sublist _).subset h')
    rw [List.dropWhile_cons_of_pos (by simpa using e')] at h
    rw [List.dropWhile_cons_of_pos (by simpa using e)] at h'
    exact ne (drop_both nd h h')
theorem drop_first {α : Type} (T : α → Prop) : ∀ K : List α, (∃ x, T x) → (∀ x, T x → x ∈ K) → ∃ x, T x ∧ ∀ y, T y → y ∈ K.dropWhile (· ≠ x)
  | [], ⟨x, hx⟩, all => nomatch all x hx
  | v :: K, ne, all => by
    by_cases e : T v
    · exact ⟨v, e, fun y hy => by rw [List.dropWhile_cons_of_neg (by simp)]; exact all y hy⟩
    obtain ⟨x, hx, h⟩ := drop_first T K ne fun x hx => (List.mem_cons.1 (all x hx)).resolve_left fun q => e (q ▸ hx)
    exact ⟨x, hx, fun y hy => by rw [List.dropWhile_cons_of_pos (by simpa using fun q : v = x => e (q ▸ hx))]; exact h y hy⟩
theorem closer_one (once : (s.fast.marks.map (·.1)).Nodup) (ne : (d.task.signers \ D).Nonempty) (all : ∀ i ∈ d.task.signers \ D, s.Marked i d) :
    ∃! i, i ∈ d.task.signers \ D ∧ Closer D s i d := by
  obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := drop_first (fun x => ∃ i ∈ d.task.signers \ D, (i, d) = x) (s.fast.marks.map (·.1))
    (let ⟨i, hi⟩ := ne; ⟨_, i, hi, rfl⟩) fun _ ⟨i, hi, e⟩ => e ▸ all i hi
  refine ⟨i, ⟨hi, all i hi, fun i' hi' => ?_⟩, fun i' ⟨hi', cl⟩ => ?_⟩
  · convert h _ ⟨i', hi', rfl⟩
  · refine congrArg Prod.fst (drop_both once (x := (i', d)) (y := (i, d)) ?_ ?_)
    · convert h _ ⟨i', hi', rfl⟩
    · convert cl.2 i hi
theorem scope_last (fit : G.Fit) (bears : G.Bears D) (h : Neat g z) (room : ¬ Over D z) :
    Scope (Six D z) (fun no k => Six D z no k ∨ Brief D z no k) D z := by
  refine ⟨fun _ _ => id, fun no k b => ⟨?_, .inr b⟩, fun _ _ => .inl, fun O hO => ?_⟩
  · rintro ⟨C', hC', all⟩
    obtain ⟨C, hC, d, sh, u, m⟩ := b
    cases hC.symm.trans hC'
    have mem := List.mem_of_getElem? hC
    obtain ⟨i, hi⟩ := signers_left fit bears h.roster mem (sh.batch u)
    obtain ⟨a, ha, e, na, -, sa, -, -, ts, -⟩ := h.toShape.stepped mem (h.stepped_of mem u (sh.2 i (u.t ▸ hi)))
    obtain ⟨b, hb, e', nb, w, long, m'⟩ := all i (sdiff_subset_sdiff (Task.keepers_old _) subset_rfl hi)
    have no' := h.index _ _ hC
    exact long (h.toShape.same_run ha hb (by rw [na, no']; exact hC) (e.trans e'.symm) (na.trans (no'.trans nb.symm)) sa.1 w (ts ▸ m) m' ▸ sa)
  obtain ⟨E, sub, bE, le⟩ : ∃ E, D ⊆ E ∧ G.Bears E ∧
      ((z.opened.filter fun y => @Task.IsSpender (Bad.of E) G y.2.1 y.1).map (·.2.2)).sum ≤ G.maxAttempts := by
    by_contra q
    exact room fun E s b => not_le.1 fun le => q ⟨E, s, b, le⟩
  let F (b : OnlineRun G) : List (ℕ × ℕ) := (crowds z.w)[b.own.1]?.elim [] fun C =>
    if C.Wave b.transcript ∧ @Task.IsSpender (Bad.of E) G b.transcript.task b.party then (C.ts b.transcript).map (b.own.1, ·) else []
  have len (m : List (OnlineRun G)) : (m.flatMap F).length =
      (((m.filterMap (opening (crowds z.w))).filter fun y => @Task.IsSpender (Bad.of E) G y.2.1 y.1).map (·.2.2)).sum := by
    induction m with
    | nil => rfl
    | cons b m ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.filterMap_cons]
      simp only [F, opening]
      cases (crowds z.w)[b.own.1]? with
      | none => simp
      | some C =>
        by_cases w : C.Wave b.transcript
        · by_cases q : @Task.IsSpender (Bad.of E) G b.transcript.task b.party <;> simp [w, q]
        · simp [w]
  have inj : Injective fun x : ℕ × Fin 4 => (x.1 / 8, 4 * (x.1 % 8) + x.2.val) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    have := x.2.2; have := y.2.2
    exact Prod.ext (by omega) (Fin.ext (by omega))
  rw [← card_image_of_injective O inj]
  refine (card_le_card fun x hx => ?_).trans ((List.toFinset_card_le _).trans ((len z.s.runs).trans_le (h.opened ▸ le)))
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  have key : ∃ C ∈ (crowds z.w)[y.1 / 8]?, C.t matches .batch .. ∧ ∀ i ∈ C.t.signers \ D, ∃ b ∈ z.s.runs, b.party = i ∧ b.own.1 = y.1 / 8 ∧ C.Wave b.transcript ∧
      4 * (y.1 % 8) + y.2.val ∈ C.ts b.transcript := by
    rcases hO y hy with ⟨C, hC, all⟩ | ⟨C, hC, d, sh, u, m⟩
    · refine ⟨C, hC, ?_, fun i hi => let ⟨b, hb, e1, e2, w, _, m⟩ := all i (sdiff_subset_sdiff (Task.keepers_old _) subset_rfl hi); ⟨b, hb, e1, e2, w, m⟩⟩
      obtain ⟨-, ok, e, -⟩ := h.roster.one _ _ hC
      obtain ⟨i, hi⟩ := @honest_holder (Bad.of D) G _ (fit.ok bears) ok
      rw [corrupt_of, e] at hi
      obtain ⟨b, -, -, -, w, -⟩ := all i hi
      exact w.1
    · refine ⟨C, hC, sh.batch u, fun i hi => ?_⟩
      have mem := List.mem_of_getElem? hC
      obtain ⟨a, ha, e, na, -, sa, -, -, ts, -⟩ := h.toShape.stepped mem
        (h.stepped_of mem u (sh.2 i (u.t ▸ hi)))
      exact ⟨a, ha, e, na.trans (h.index _ _ hC), sa.1, ts ▸ m⟩
  obtain ⟨C, hC, batch, all⟩ := key
  obtain ⟨i, least⟩ := Finset.min_of_nonempty (signers_left fit bE h.roster (List.mem_of_getElem? hC) batch)
  have hi := Finset.mem_of_min least
  have lead : @Task.IsSpender (Bad.of E) G C.t i := by unfold Task.IsSpender; rw [corrupt_of]; exact least
  obtain ⟨b, hb, e, nb, w, m⟩ := all i (sdiff_subset_sdiff subset_rfl sub hi)
  have hC' : (crowds z.w)[b.own.1]? = some C := nb ▸ hC
  refine List.mem_toFinset.2 (List.mem_flatMap.2 ⟨b, hb, ?_⟩)
  have lead' : @Task.IsSpender (Bad.of E) G b.transcript.task b.party := by rw [(h.toShape.seated hb hC').under.1.t, e]; exact lead
  simp only [F, hC', Option.elim, if_pos (And.intro w lead'), List.mem_map]
  exact ⟨_, m, by rw [nb]⟩
end MoulinHelped.Adaptive.More
