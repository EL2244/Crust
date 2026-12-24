import Aggregate.Built.Proof.Inner
import Aggregate.Built.Witness.Toy
import Aggregate.Honest.Proof.Prover
import Aggregate.Honest.Statement.Complete
import Aggregate.More.Proof.Outer
open Aggregate.Iop.Entries Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Indices Aggregate.Outer.Proof Aggregate.Reader.Mod

/-! # Witnesses give accepted proofs -/

noncomputable section
namespace Aggregate
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Reader Aggregate.Hashed Aggregate.Hashed.OnVr Aggregate.Honest
open Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.KeyLists (getD_word)

theorem More.counts_all : ∀ x ∈ More.mine, Honest.Counts x := by decide +kernel

theorem More.longest_le : ∀ x ∈ More.mine, longest x ≤ More.most (.ofNat _ x.1.byte) := by decide +kernel
theorem More.fits_most {b : Cls} {kd} (hk : Mod.Compiled.kindOf More.pinned b = some kd) : longest (Mod.Compiled.pinOf More.pinned b, kd) ≤ More.most b := by
  have h := More.longest_le _ (More.pin_mem (cs := More.pinned) (fun _ h => h) hk)
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
  have e : Mod.Compiled.pinOf More.pinned b = x.1 := by rw [Mod.Compiled.pinOf, hx]; rfl
  have y : x.1.byte = b.val := by simpa using List.find?_some hx
  rwa [show (Fin.ofNat _ (Mod.Compiled.pinOf More.pinned b, x.2).1.byte : Cls) = b from Fin.ext (by
    show (Mod.Compiled.pinOf More.pinned b).byte % _ = _
    rw [e, y, Nat.mod_eq_of_lt b.2])] at h
theorem noDraw_within {St : Type} {S : ProofSystem St} {ok : St → S.Pf → Prop} {x π}
    (h : Common.NoDraw (S.verify x π)) : Common.NoDraw ((S.within ok).verify x π) := by
  simp only [ProofSystem.within]
  split
  exacts [h, trivial]
theorem ends_within {St : Type} {S : ProofSystem St} {ok : St → S.Pf → Prop} {x π D} (hk : ok x π)
    (h : Outer.Ends D (S.verify x π) True) : Outer.Ends D ((S.within ok).verify x π) True := by
  simpa only [ProofSystem.within, if_pos hk] using h

theorem More.Proof.complete : More.Complete := by
  rintro Ms len hlen x w hl h1 ⟨kd, hk, hW⟩
  have hm := More.pin_mem (cs := More.pinned) (fun _ h => h) hk
  have small := More.all_small _ hm
  have hs : x.stmt.length ≤ 2 ^ kd.sl := hl ▸ hlen _ _ hk
  have := Nat.pow_le_pow_right two_pos (More.costs_all _ hm).2
  choose p h1' h2 h3 h4 using serves (More.all_pin _ hm) (More.all_class hm) (More.counts_all _ hm) (More.all_fit _ hm).1
    (More.code_all _ hm) ⟨small.1, small.2.1, small.2.2.1, small.2.2.2.1⟩ (id := List.ofFn x.id) hs
    (by rw [List.length_ofFn]; dsimp only at this; omega) hW x.cls
  have : Nonempty (More.capped Ms len).Pf := ⟨[]⟩
  refine completes_of_plan _ x (.ask x.name fun u => p (cv u)) _ _
    ⟨id, fun u => h1' _ _ fun c hc => by rcases hc with hc | hc <;> cases hc⟩ (fun u => h3 _)
    ⟨by norm_num, fun u => cost_mono (h2 _) (by norm_num)⟩
    (fun π => noDraw_within fun u => noDraw_via (h := fun c => Common.call _) (fun _ v => (trivial : True))
      (noDraw_map _ (noDraw_prog _)))
    fun D π ⟨u, hu, hr⟩ => ends_within (S := More.system Ms len) ((h4 _ _ _ hr).1.trans (More.fits_most hk))
      ⟨u, hu, ?_⟩
  obtain ⟨-, t, ht, he⟩ := h4 _ _ _ hr
  obtain ⟨ch, hc⟩ := Option.ne_none_iff_exists'.1 ht
  rw [← eq_true (Option.some_ne_none ch)]
  refine ends_keyed _ (· ≠ none) ?_
  unfold More.check
  rw [if_pos ⟨hl, h1⟩, Option.mem_def.1 hk, Option.elim_some]
  refine Calls.ends_bind.2 ⟨_, More.NoList.ends (fun c hc => ?_) (More.core5_noList ..) he, hc⟩
  cases c <;> first | rfl | exact (hc rfl).elim

namespace Outer
theorem counts_own : ∀ x ∈ own, Honest.Counts x ∧ longest x ≤ (Mod.maxWords.lookup x.1.byte).getD 0 := by decide +kernel
theorem listed : ∀ b : Cls, Mod.Scheme.table.lookup b.val ≠ none → (Mod.Compiled.kindOf own b).isSome ∧ len b ≤ 600 ∧
    (b.val, (shape b).lc, (shape b).ln, innerCount b) ∈ Mod.Scheme.table := by decide +kernel
theorem kinds (b : Cls) (h : Mod.Scheme.table.lookup b.val ≠ none) : ∃ kd ∈ Mod.Compiled.kindOf own b, (Mod.Compiled.pinOf own b, kd) ∈ own ∧
    (Mod.Compiled.pinOf own b).byte = b.val ∧ len b ≤ 600 ∧ (b.val, (shape b).lc, (shape b).ln, innerCount b) ∈ Mod.Scheme.table := by
  obtain ⟨kd, hk⟩ := Option.isSome_iff_exists.1 (listed b h).1
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
  have e : Mod.Compiled.pinOf own b = x.1 := by rw [Mod.Compiled.pinOf, hx]; rfl
  exact ⟨_, hk, e ▸ List.mem_of_find?_eq_some hx, e ▸ by simpa using List.find?_some hx, (listed b h).2⟩
theorem bytes_eq (π : List Word) : bytesOf π = π.flatMap Built.Toy.enc := by
  unfold bytesOf Built.Toy.enc; rfl
theorem words_append : ∀ (n : ℕ) (a b : Bytes), a.length = 8 * n → wordsOf (a ++ b) = wordsOf a ++ wordsOf b
  | 0, a, b, h => by simp [List.length_eq_zero_iff.1 h, wordsOf, chunks8]
  | n + 1, c :: a, b, h => by
    have := words_append n ((c :: a).drop 8) b (by rw [List.length_drop]; omega)
    unfold wordsOf at this ⊢
    rw [List.cons_append, chunks8, chunks8, ← List.cons_append, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.map_cons, List.map_cons, this, List.cons_append]
theorem le_foldr {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction h with
  | head => exact le_max_left _ _
  | tail _ _ ih => exact ih.trans (le_max_right _ _)

theorem parse_ends {F : Mod.Scheme.Fixed Nw} {u : Val} {com : Words Nw} {call} {bs : Bytes} {b : Cls} (hb : List.headD bs 0 = b) {kd} (hk : Mod.Compiled.kindOf own b = some kd)
    {D : Log} (hu : D (.keys com) = some u) {es tail st} (e1 : es = fun c => entryOf ((bs.drop (1 + c * Mod.entryLen
      (listSize com))).take (Mod.entryLen (listSize com)))) (e2 : tail = bs.drop (1 + innerCount b * Mod.entryLen (listSize com)))
    (e3 : Mod.Scheme.statement F com b (names (Mod.Indices.classOf (listSize com)) call es) (pt (wordsOf tail)) = st)
    (h : Mod.Opens com ∧ Mod.Scheme.Serves b (listSize com) ∧ 1 + innerCount b * Mod.entryLen (listSize com) ≤ bs.length ∧
      bs.length ≤ Mod.maxLen (listSize com) ∧ 8 ∣ tail.length ∧ 32 * (Mod.Scheme.cz b + 24) ≤ tail.length ∧
      Steps (Mod.Indices.classOf (listSize com)) (listSize com) (innerCount b) call es ∧
      Mod.Scheme.AccTrue F b st (names (Mod.Indices.classOf (listSize com)) call es)) {t ch}
    (he : (Reader.outerCheck b (Mod.Scheme.sysOf F b st) kd (Mod.Compiled.pinOf own b).cols (List.ofFn (cv u)) st
      ((wordsOf tail).drop (4 * (Mod.Scheme.cz b + 24)))).Ends D (some t)) (hc : t.link.past = some ch) :
    ∃ r, (Mod.parse F u ⟨com, call, bs⟩).Ends D (some r) := by
  refine ⟨⟨es, pt (wordsOf tail), ch, cut [], com, t.rows, t.nodes⟩, u, hu, ?_⟩
  subst hb e1 e2 e3
  dsimp only
  rw [if_pos ⟨rfl, h⟩, hk, Option.elim_some]
  exact Calls.ends_bind.2 ⟨some t, he, by show _ = _; rw [Option.bind_some, hc, Option.map_some]⟩

theorem Proof.complete : Complete := by
  rintro F₀ sol ⟨com, shown, call, bytes⟩ w ⟨ho, hl⟩ ⟨e, hs, hserve, -, hh, hr, ha⟩
  obtain rfl : shown = com := e
  have : Nonempty (opened (closedForm F₀ sol)).Pf := ⟨[]⟩
  set F := closedForm F₀ sol
  let x : Claim := ⟨shown, shown, call, bytes⟩
  obtain ⟨kd, hk, hm, hb, h6, ht⟩ := kinds x.cls hserve.1
  have hall : (Mod.Compiled.pinOf own x.cls, kd) ∈ all := List.mem_append_left _ hm
  have small := all_small _ hall
  have sh : shape x.cls = Mod.Indices.classOf (listSize shown) := hserve.2.1
  let nm := names (shape x.cls) call x.entries
  let st := Mod.Scheme.statement F shown x.cls nm x.acc
  have hst : st.length = len x.cls := ((layout.2.2 _ F).1 _ hserve.1).1 _ _ _
  have hW : ((Mod.Compiled.pinOf own x.cls).sys kd.gm (F.Ms x.cls) (st.map fun w => Fields.word w.val)).Witness w := by
    have e : ∀ l, Mod.Scheme.sysOf F x.cls l = (Mod.Compiled.pinOf own x.cls).sys kd.gm (F.Ms x.cls) (l.map fun w => Fields.word w.val) := fun l => by
      rw [Mod.Scheme.sysOf, Option.mem_def.1 hk]; rfl
    rw [← e]
    exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1, fun i hi => (hh i hi).trans (getD_word _ _).symm⟩, hr.2.2.2⟩
  choose p h1 h2 h3 h4 using fun u : Val => serves (all_pin _ hall) (all_class hall) (counts_own _ hm).1
    (all_fit _ hall).1 (code_all _ hall) ⟨small.1, small.2.1, small.2.2.1, small.2.2.2.1⟩ (id := List.ofFn (cv u))
    (hst ▸ fits _ _ hk) (by rw [List.length_ofFn]; omega) hW x.cls
  change bytes.length = 1 + innerCount x.cls * Mod.entryLen (listSize shown) + 32 * (Mod.Scheme.cz x.cls + 24) at hl
  -- the parts of the longer string
  have cls' : ∀ t, (bytes ++ t).headD 0 = x.cls := fun t => by
    cases bytes
    · simp at hl
    · rfl
  have tail : ∀ π, wordsOf ((bytes ++ bytesOf π).drop (1 + innerCount x.cls * Mod.entryLen (listSize shown))) =
      wordsOf (bytes.drop (1 + innerCount x.cls * Mod.entryLen (listSize shown))) ++ π := fun π => by
    rw [List.drop_append_of_le_length (by omega), words_append (4 * (Mod.Scheme.cz x.cls + 24)) _ _ (by rw [List.length_drop]; omega),
      bytes_eq, Built.Toy.words_enc]
  have hw : (wordsOf (bytes.drop (1 + innerCount x.cls * Mod.entryLen (listSize shown)))).length = 4 * (Mod.Scheme.cz x.cls + 24) := by
    rw [wordsOf, List.length_map, chunks8_length _ _ rfl, List.length_drop]; omega
  have ent : ∀ t, ∀ c < innerCount x.cls, entryOf (((bytes ++ t).drop (1 + c * Mod.entryLen (listSize shown))).take
      (Mod.entryLen (listSize shown))) = x.entries c := fun t c hc => by
    have := Nat.mul_le_mul_right (Mod.entryLen (listSize shown)) (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rfl
  have same : ∀ π (es : ℕ → Entry), (∀ c < innerCount x.cls, es c = x.entries c) →
      Mod.Scheme.statement F shown x.cls (names (Mod.Indices.classOf (listSize shown)) call es)
        (pt (wordsOf ((bytes ++ bytesOf π).drop (1 + innerCount x.cls * Mod.entryLen (listSize shown))))) = st := fun π es he => by
    rw [tail, ← sh]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
    · exact Built.Toy.acc_congr' _ (free_count _ hserve.1) _ _ fun j hj => List.getD_append _ _ _ _ (hw ▸ hj)
    · exact List.flatMap_congr fun c hc => by simp only [nm, names, he c (List.mem_range.1 hc)]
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
  suffices ∃ r, (Mod.parse F u ⟨shown, call, bytes ++ bytesOf π⟩).Ends (fun c => D (keyCell (cv v) c)) (some r) by
    obtain ⟨r, h⟩ := this
    rw [← eq_true (Option.some_ne_none r)]
    exact ends_keyed _ (· ≠ none) h
  have bl : (bytesOf π).length = 8 * π.length := by
    simp only [bytesOf, List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_comm]
  refine parse_ends (cls' _) hk hu rfl rfl (same π _ (ent _)) ⟨ho, hserve, by simp; omega, ?_, ?_, by simp; omega, ?_, ?_⟩ ?_ hc
  · refine le_trans ?_ (le_foldr (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ht, by simpa using sh⟩, rfl⟩))
    have := (counts_own _ hm).2
    rw [hb] at this
    rw [List.length_append, bl, hl, show (Fin.ofNat _ x.cls.val : Cls) = x.cls from Fin.ext (Nat.mod_eq_of_lt x.cls.2)]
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
    congr 2
    rw [← sh]
    exact List.flatMap_congr fun c hc => by simp only [names, ent _ c (List.mem_range.1 hc)]; rfl
  · rw [tail, List.drop_left' hw, Mod.Scheme.sysOf, Option.mem_def.1 hk]
    exact he

theorem opens_build (F : Mod.Scheme.Fixed Nw) (l ms σ) (h : ¬ Mod.Scheme.Refuses l) : Mod.Opens (Mod.Scheme.build F l ms σ) := by
  have hs := Built.short h
  have n : listSize (Mod.Scheme.build F l ms σ) = l.length := ((layout.2.2 _ F).2 l ms σ (by unfold Nw; omega) h).1
  have h7 : ((chunks8 (List.ofFn σ)).map BitVec.toFin).length = 7 := by
    rw [List.length_map, chunks8_length 56 _ List.length_ofFn]
  have e : ((Mod.Scheme.build F l ms σ).at 0).val =
      (0x7d + 2 ^ 8 * (if ∀ x ∈ l, x.2 = 1 then 1 else 0) + 2 ^ 32 * l.length) % 2 ^ 64 := rfl
  have unit : unitOf (Mod.Scheme.build F l ms σ) ↔ ∀ x ∈ l, x.2 = 1 := by
    rw [unitOf, e]
    split_ifs with a
    · exact ⟨fun _ => a, fun _ => by omega⟩
    · exact ⟨fun b => by omega, fun b => (a b).elim⟩
  have w : ∀ j (hj : j < l.length), weightOf (Mod.Scheme.build F l ms σ) j = l[j].2 := fun j hj => by
    rw [Built.weight_build F h ms σ hj, List.getD_eq_getElem _ _ hj]
  have h₀ := h
  simp only [Mod.Scheme.Refuses, KeyLists.Refuses, not_or, not_exists, not_and] at h
  rw [Mod.Opens, n]
  refine ⟨by rw [e]; split_ifs <;> omega, by rw [e]; split_ifs <;> omega, List.length_pos_iff.2 h.1.1, hs, ?_,
    fun j hj => w j hj ▸ h.1.2.2.2.1.1 _ (List.getElem_mem _), fun hu => ?_, ?_⟩
  · rw [unit]
    simp only [Mod.Scheme.build]
    generalize (chunks8 (List.ofFn σ)).map BitVec.toFin = sg at h7
    rw [List.length_take, List.length_append, List.length_append, List.length_cons, List.length_ofFn, h7]
    by_cases a : ∀ x ∈ l, x.2 = 1
    · simp only [if_pos a, if_true]; rfl
    · simp only [if_neg a, zero_ne_one, if_false, List.length_map, Nw]; omega
  · obtain ⟨x, hx, h1⟩ : ∃ x ∈ l, x.2 ≠ 1 := by simpa using mt unit.2 hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, hj, w j hj ▸ h1⟩
  · rw [totalOf, n, sum_congr rfl fun j hj => Built.weight_build F h₀ ms σ (mem_range.1 hj)]
    refine lt_of_eq_of_lt ?_ (not_le.1 h.1.2.2.2.1.2)
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, sum_range]
    exact sum_congr rfl fun j _ => by rw [List.getD_eq_getElem _ _ j.2]

theorem extracts_apart {St : Type} {S : ProofSystem St} (u : S.Pf) (g) {ε} (h : S.Extracts ε) :
    (S.apart u g).Extracts ε := by
  unfold ProofSystem.apart
  intro n P hP
  refine le_trans ?_ (h n ((fun a => (g a.1 a.2, u)) <$> P) (Hashed.calls_map _ hP))
  simp only [ProofSystem.cheats, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [map_eq, bind_eq, pure_eq, serve_bind, serve_ret, wp_bind, wp_ret]
  exact wp_mono _ fun _ => wp_mono _ fun _ => ind_mono fun h => ⟨h.1, fun r => h.2 ⟨_, r⟩⟩

theorem controls : Controls := by
  refine ⟨?_, opens_build, fun F sol hs n P hP => ?_⟩
  · obtain ⟨sol, hs⟩ := closed.1
    let F : Mod.Scheme.Fixed Nw := { Mod.Wit.F0 with Ms := fun _ => CoreWit.stack (Mod.Compiled.pinOf own 16).ly }
    have hn : listSize Mod.Wit.com0 = 1 := by decide +kernel
    obtain ⟨t, ht, w, h⟩ := Built.Toy.rel_len (closedForm F sol) rfl (closed.2 F sol hs).1 _ hn
    exact ⟨F, sol, _, w, ⟨Mod.Wit.opens0, by
      show t.length + 3 = 1 + innerCount 16 * Mod.entryLen (listSize Mod.Wit.com0) + 32 * (Mod.Scheme.cz 16 + 24)
      rw [ht, hn]; decide +kernel⟩, h⟩
  · exact extracts_apart () _ (extracts_closed.2 F sol hs) n P hP
end Outer
end Aggregate
