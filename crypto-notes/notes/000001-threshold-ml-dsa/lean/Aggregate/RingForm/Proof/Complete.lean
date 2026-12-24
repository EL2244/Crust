import Aggregate.Honest.Proof.Complete
import Aggregate.RingForm.Proof.Outer
import Aggregate.RingForm.Statement.Complete
open Aggregate.Iop.ClaimFold Aggregate.Iop.Entries Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Aggregate.Reader.Mod

/-! # Witnesses give accepted proofs in the ring form -/

noncomputable section
namespace Aggregate.RingForm.Outer
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Hashed Aggregate.Hashed.OnVr Aggregate.Honest
open Aggregate.Outer (keyCell bytesOf bytes_eq words_append le_foldr)
open Aggregate.Iop.Entries (classOf)

/-- The twelve systems. -/
def table : List (ℕ × ℕ × ℕ × ℕ) := [(17, 8, 8, 1), (19, 8, 8, 1), (21, 8, 8, 4), (23, 8, 8, 4), (113, 10, 10, 1),
  (115, 10, 10, 1), (117, 10, 10, 4), (119, 10, 10, 4), (25, 14, 12, 1), (27, 14, 12, 1), (121, 14, 12, 4), (123, 14, 12, 4)]
theorem table_listed : ∀ b : Cls, ∀ y ∈ table.lookup b.val, (b.val, y) ∈ table ∧ nv b ≤ 60 ∧ y.2.2 * (y.1 - y.2.1 + 2 ^ y.2.1 / 64 + 7) ≤ 300 ∧
    #{k | zOf (CompileOuter.pinOf b).MU (CompileOuter.pinOf b).M (cz ⟨y.1, y.2.1⟩) k = none} = cz ⟨y.1, y.2.1⟩ + 23 ∧ ∃ kd ∈ CompileOuter.kindOf b,
      Honest.Counts (CompileOuter.pinOf b, kd) ∧ longest (CompileOuter.pinOf b, kd) ≤ (Reader.maxWords.lookup b.val).getD 0 := by decide +kernel
theorem shaped (F : Fixed Nw) {b : Cls} (h : (X F).table.lookup b.val ≠ none) :
    ∃ y ∈ table.lookup b.val, (X F).shape b = ⟨y.1, y.2.1⟩ ∧ (X F).k b = y.2.2 := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  exact ⟨y, hy, by rw [Form.shape, hy]; rfl, by rw [Form.k, hy]; rfl⟩
theorem free_count (F : Fixed Nw) (b : Cls) (h : (X F).table.lookup b.val ≠ none) :
    #{k | zOf (CompileOuter.pinOf b).MU (CompileOuter.pinOf b).M (cz ((X F).shape b)) k = none} = cz ((X F).shape b) + 23 := by
  obtain ⟨y, hy, e, -⟩ := shaped F h
  rw [e]
  exact (table_listed b y hy).2.2.2.1
theorem kinds (F : Fixed Nw) (b : Cls) (h : (X F).table.lookup b.val ≠ none) : ∃ kd ∈ CompileOuter.kindOf b, (CompileOuter.pinOf b, kd) ∈ all ∧
    (Honest.Counts (CompileOuter.pinOf b, kd) ∧ longest (CompileOuter.pinOf b, kd) ≤ (Reader.maxWords.lookup b.val).getD 0) ∧ (X F).len b ≤ 600 ∧
    (b.val, ((X F).shape b).lc, ((X F).shape b).ln, (X F).k b) ∈ (X F).table := by
  obtain ⟨y, hy, e, e'⟩ := shaped F h
  obtain ⟨h1, h2, h3, -, kd, hk, h4⟩ := table_listed b y hy
  refine ⟨kd, hk, List.mem_append_right _ ?_, h4, ?_, by rw [e, e']; exact h1⟩
  · rw [← List.map_id Iop.pins, List.zip_map]
    exact List.mem_map.2 ⟨_, CompileOuter.pin_mem hk, rfl⟩
  · rw [Form.len, if_neg h, e, e']
    show 36 + 4 * nv b + y.2.2 * (y.1 - y.2.1 + 2 ^ y.2.1 / 64 + 7) ≤ 600
    omega
theorem acc_congr (b : Cls) (s : Entries.Shape) (hz : #{k | zOf (CompileOuter.pinOf b).MU (CompileOuter.pinOf b).M (cz s) k = none} = cz s + 23)
    (f g : ℕ → Word) (h : ∀ j < 4 * (cz s + 24), f j = g j) : accWords b s f = accWords b s g := by
  unfold accWords
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun k _ => ?_) (List.map_congr_left fun l hl => h _ ?_)
  · split
    · rfl
    · rename_i hk
      refine List.map_congr_left fun l hl => h _ ?_
      have : #{k' | k < k' ∧ zOf (CompileOuter.pinOf b).MU (CompileOuter.pinOf b).M (cz s) k' = none} < cz s + 23 := by
        rw [← hz]
        exact card_lt_card ⟨fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩,
          fun h => lt_irrefl k (mem_filter.1 (h (mem_filter.2 ⟨mem_univ _, hk⟩))).2.1⟩
      have := List.mem_range.1 hl
      omega
  · have := List.mem_range.1 hl
    omega

theorem names_congr {F : Fixed Nw} {s call} {es es' : ℕ → Entries.Entry} {c} (h : es c = es' c) :
    (X F).names s call es c = (X F).names s call es' c := congrArg (fun e => (e, Call.msgList call s e)) h

theorem parse_ends {F : Fixed Nw} {u : Val} {com : Words Nw} {call : Call} {bs : Bytes} {b : Cls} (hb : List.headD bs 0 = b) {kd} (hk : CompileOuter.kindOf b = some kd)
    {D : Log} (hu : D (.keys com) = some u) {es tail st} (e1 : es = fun c => entryOf ((bs.drop (1 + c * Reader.entryLen
      (listSize com))).take (Reader.entryLen (listSize com)))) (e2 : tail = bs.drop (1 + (X F).k b * Reader.entryLen (listSize com)))
    (e3 : stmtFor F (X F) com b ((X F).names (classOf (listSize com)) call es) (pt (wordsOf tail)) = st)
    (h : Reader.Opens com ∧ (X F).Serves b (listSize com) ∧ 1 + (X F).k b * Reader.entryLen (listSize com) ≤ bs.length ∧
      bs.length ≤ Reader.maxLen F (listSize com) ∧ 8 ∣ tail.length ∧ 32 * (cz (classOf (listSize com)) + 24) ≤ tail.length ∧
      (X F).steps (classOf (listSize com)) (listSize com) ((X F).k b) call es ∧
      AccTrue F b st ((X F).mt (classOf (listSize com)) ((X F).k b) ((X F).names (classOf (listSize com)) call es))) {t ch}
    (he : (Reader.outerCheck b (KeyLists.sysOf F b st) kd (CompileOuter.pinOf b).cols (List.ofFn (cv u)) st
      ((wordsOf tail).drop (4 * (cz (classOf (listSize com)) + 24)))).Ends D (some t)) (hc : t.link.past = some ch) :
    ∃ r, (Reader.parse F u ⟨com, call, bs⟩).Ends D (some r) := by
  refine ⟨⟨es, pt (wordsOf tail), ch, cut [], com, t.rows, t.nodes⟩, u, hu, ?_⟩
  subst hb e1 e2 e3
  dsimp only
  rw [if_pos ⟨rfl, h⟩, hk, Option.elim_some]
  exact Calls.ends_bind.2 ⟨some t, he, by show _ = _; rw [Option.bind_some, hc, Option.map_some]⟩

theorem _root_.Aggregate.RingForm.Proof.complete : Complete := by
  rintro F₀ sol ⟨com, shown, call, bytes⟩ w F ho hl ⟨e, hs, hserve, -, hh, hr, -, ha⟩
  obtain rfl : shown = com := e
  have : Nonempty (opened F).Pf := ⟨[]⟩
  let x : Claim := ⟨shown, shown, call, bytes⟩
  obtain ⟨kd, hk, hall, hm, h6, ht⟩ := kinds F x.cls hserve.1
  have small := all_small _ hall
  have sh : (X F).shape x.cls = classOf (listSize shown) := hserve.2.1
  let nm := (X F).names (classOf (listSize shown)) call x.entries
  let st := stmtFor F (X F) shown x.cls nm (x.acc F)
  have hst : st.length = (X F).len x.cls := length_stmt F hserve.1 _ _ _
  have hW : ((CompileOuter.pinOf x.cls).sys kd.gm (F.Ms x.cls) (st.map fun w => Fields.word w.val)).Witness w := by
    have e : ∀ l, KeyLists.sysOf F x.cls l = (CompileOuter.pinOf x.cls).sys kd.gm (F.Ms x.cls) (l.map fun w => Fields.word w.val) := fun l => by
      rw [KeyLists.sysOf, Option.mem_def.1 hk]; rfl
    rw [← e]
    exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1, fun i hi => (hh i hi).trans (getD_word _ _).symm⟩, hr.2.2.2⟩
  choose p h1 h2 h3 h4 using fun u : Val => serves (all_pin _ hall) (all_class hall) hm.1
    (all_fit _ hall).1 (code_all _ hall) ⟨small.1, small.2.1, small.2.2.1, small.2.2.2.1⟩ (id := List.ofFn (cv u))
    (hst ▸ fits F _ _ hk) (by rw [List.length_ofFn]; omega) hW x.cls
  change bytes.length = 1 + (X F).k x.cls * Reader.entryLen (listSize shown) + 32 * (cz ((X F).shape x.cls) + 24) at hl
  -- the parts of the longer string
  have cls' : ∀ t, (bytes ++ t).headD 0 = x.cls := fun t => by
    cases bytes
    · simp at hl
    · rfl
  have tail : ∀ π, wordsOf ((bytes ++ bytesOf π).drop (1 + (X F).k x.cls * Reader.entryLen (listSize shown))) =
      wordsOf (bytes.drop (1 + (X F).k x.cls * Reader.entryLen (listSize shown))) ++ π := fun π => by
    rw [List.drop_append_of_le_length (by omega), words_append (4 * (cz ((X F).shape x.cls) + 24)) _ _ (by rw [List.length_drop]; omega),
      bytes_eq, Built.Toy.words_enc]
  have hw : (wordsOf (bytes.drop (1 + (X F).k x.cls * Reader.entryLen (listSize shown)))).length = 4 * (cz ((X F).shape x.cls) + 24) := by
    rw [wordsOf, List.length_map, chunks8_length _ _ rfl, List.length_drop]; omega
  have ent : ∀ t, ∀ c < (X F).k x.cls, entryOf (((bytes ++ t).drop (1 + c * Reader.entryLen (listSize shown))).take
      (Reader.entryLen (listSize shown))) = x.entries c := fun t c hc => by
    have := Nat.mul_le_mul_right (Reader.entryLen (listSize shown)) (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rfl
  have same : ∀ π (es : ℕ → Entries.Entry), (∀ c < (X F).k x.cls, es c = x.entries c) →
      stmtFor F (X F) shown x.cls ((X F).names (classOf (listSize shown)) call es)
        (pt (wordsOf ((bytes ++ bytesOf π).drop (1 + (X F).k x.cls * Reader.entryLen (listSize shown))))) = st := fun π es he => by
    rw [tail]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
    · exact acc_congr _ _ (free_count F _ hserve.1) _ _ fun j hj => List.getD_append _ _ _ _ (hw ▸ hj)
    · exact List.flatMap_congr fun c hc => by
        rw [show (X F).names (classOf (listSize shown)) call es c = nm c from names_congr (he c (List.mem_range.1 hc))]
  refine completes_of_plan (opened F) x (.ask (none, .keys shown) fun u => .ask (none, .round x.cls 0 0
    (cut (List.ofFn (cv u) ++ 0 :: st.tail))) fun v => p u (cv v)) _ _
    ⟨id, fun u => ⟨by (rintro (h | h) <;> cases h), fun v => h1 _ _ _ fun c hc => by rcases hc with h | h | h <;> cases h⟩⟩ (fun u v => h3 _ _)
    ⟨by norm_num, fun u => ⟨by norm_num, fun v => h2 _ _⟩⟩
    (fun π => noDraw_keyed (core F) cv (fun _ _ _ => noDraw_map _ (noDraw_prog _)) _ _)
    fun D (π : List Word) ⟨u, hu, v, hv, hr⟩ => ⟨u, hu, v, ?_, ?_⟩
  · refine Eq.trans (congrArg (fun c => D (none, c)) ?_) hv
    rw [← same π _ (ent (bytesOf π)), ← cls' (bytesOf π)]
    rfl
  obtain ⟨hlen, t, hp, he⟩ := h4 _ _ _ _ hr
  obtain ⟨ch, hc⟩ := Option.ne_none_iff_exists'.1 hp
  suffices ∃ r, (Reader.parse F u ⟨shown, call, bytes ++ bytesOf π⟩).Ends (fun c => D (keyCell (cv v) c)) (some r) by
    obtain ⟨r, h⟩ := this
    rw [← eq_true (Option.some_ne_none r)]
    exact ends_keyed _ (· ≠ none) h
  have bl : (bytesOf π).length = 8 * π.length := by
    simp only [bytesOf, List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_comm]
  refine parse_ends (cls' _) hk hu rfl rfl (same π _ (ent _)) ⟨ho, hserve, by simp; omega, ?_, ?_, by rw [← sh]; simp; omega, ?_, ?_⟩ ?_ hc
  · refine le_trans ?_ (le_foldr (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ht, by simpa using sh⟩, rfl⟩))
    have := hm.2
    rw [List.length_append, bl, hl, ← sh]
    dsimp only
    omega
  · rw [List.length_drop, List.length_append, bl, hl]
    omega
  · rw [← sh]
    refine ⟨hs.1, hs.2.1, fun c hc => by beta_reduce; rw [ent _ c hc]; exact hs.2.2.1 c hc, ?_⟩
    have h5 := hs.2.2.2
    cases call with
    | one M => exact fun c hc => by beta_reduce; rw [ent _ c hc]; exact h5 c hc
    | each pairLists =>
      refine ⟨fun c hc => by beta_reduce; rw [ent _ c hc]; exact h5.1 c hc, fun r hr => (h5.2 r hr).trans ?_⟩
      ext j
      simp only [mem_biUnion, mem_filter, mem_range]
      exact exists_congr fun c => ⟨fun h => by rw [ent _ c h.1.1]; exact h, fun h => by rw [ent _ c h.1.1] at h; exact h⟩
  · refine Eq.trans ?_ ha
    refine congrArg₂ (· + ·) rfl (congrArg (entrySum _ _ · _) ?_)
    show mtEntries (classOf (listSize shown)).ln _ _ = mtEntries ((X F).shape x.cls).ln _ _
    rw [sh]
    exact List.flatMap_congr fun c hc => by
      beta_reduce
      rw [show (X F).names (classOf (listSize shown)) call _ c = nm c from names_congr (ent (bytesOf π) c (List.mem_range.1 hc))]
      rfl
  · rw [tail, ← sh, List.drop_left' hw, KeyLists.sysOf, Option.mem_def.1 hk]
    exact he

end Aggregate.RingForm.Outer
