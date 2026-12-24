import Aggregate.Circuit.Proof.Fidelity.OneMessageRead
import Aggregate.Descent.Main
import Aggregate.Trees.Proof.Decode
import Aggregate.Trees.Proof.Outer
import Aggregate.Trees.Proof.Wrap
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fields Aggregate.Iop.KeyLists

/-! # From the inner game of the tree to the game at depth 0 -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.KeyLists (Lst Addr Salt addr wd saltOf bitWords)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)

theorem narrow_comp {p : Params} {ι κ : Type} [DecidableEq ι] {d d' : DecidableEq κ} {M : κ → KeyMatrix p} {s : Finset ι}
    {g : ι → κ}
    (inj : Set.InjOn g s) {j : ι} (hj : j ∈ s) {T} (h : @IsNarrow p κ d M (@image _ _ d' g s) (g j) T) :
    IsNarrow p (fun i => M (g i)) s j T := by
  obtain rfl : d = d' := Subsingleton.elim _ _
  obtain ⟨-, E, h1, h2⟩ := h
  refine ⟨hj, fun i => E (g i), fun i hi => ?_, fun c a u hb => ?_⟩
  · rw [h1 _ (mem_image_of_mem g hi)]
    simp only [inj.eq_iff hi hj]
  · have := h2 c a u hb
    rwa [sum_image inj] at this

theorem tail : digest.wide (Streams.narrow source) ≤ 1 / 2 ^ 276 :=
  (Streams.carries source Addr).2.1.trans (ringTails Addr (by simp) (treeRing, 276) (by simp)).2

section Lists
variable {l : Lst} {F : Fixed} {T : Table} {σ : KeyLists.Salt}
theorem key_eq {j : ℕ} (hj : j < l.length) : key l j = (keys l)[j]'(by simpa [keys] using hj) := List.getD_eq_getElem _ _ _
theorem addr_inj (h : Taken T l) : Set.InjOn (fun j => addr (key l j)) (Set.Iio l.length) := fun i hi j hj e => by
  have len : ((keys l).map addr).length = l.length := by simp [keys]
  refine (List.Nodup.getElem_inj_iff h.2.1 (hi := len ▸ hi) (hj := len ▸ hj)).1 ?_
  simpa only [List.getElem_map, ← key_eq hi, ← key_eq hj] using e
theorem idx_key [BEq Bytes] [LawfulBEq Bytes] (h : Taken T l) {j : ℕ} (hj : j < l.length) : (keys l).idxOf (key l j) = j := by
  rw [key_eq hj]; exact (List.Nodup.of_map _ h.2.1).idxOf_getElem _ _
theorem idx_addr (h : Taken T l) {j : ℕ} (hj : j < l.length) : ((keys l).map addr).idxOf? (addr (key l j)) = some j := by
  have len : ((keys l).map addr).length = l.length := by simp [keys]
  refine List.idxOf?_eq_some_iff.2 ⟨len ▸ hj, by rw [List.getElem_map, ← key_eq hj], fun i hi e => ?_⟩
  rw [List.getElem_map, ← key_eq (hi.trans hj)] at e
  exact hi.ne (addr_inj h (hi.trans hj) hj e)
theorem seats_build (hl : l.length ≤ 16384) : listSize (build F T l σ) = l.length := by
  simp only [listSize, build, cut, CompileOuter.Words.«at», List.cons_append, Nw]
  rw [List.take_succ_cons, List.getD_cons_zero, KeyLists.wd, Fin.val_ofNat, Nat.mod_eq_of_lt] <;> split_ifs <;> omega
end Lists

theorem bit_words (s : Finset ℕ) {m i : ℕ} (hi : i < 64 * m) :
    ((bitWords s m).getD (i / 64) 0).val.testBit (i % 64) ↔ i ∈ s := by
  have e : ∑ z ∈ range 64, (if 64 * (i / 64) + z ∈ s then 2 ^ z else 0) = number 64 fun z => 64 * (i / 64) + z ∈ s :=
    sum_congr rfl fun z _ => by split_ifs with h <;> simp [h]
  rw [bitWords, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, e, KeyLists.wd, Fin.val_ofNat,
    Nat.mod_eq_of_lt (number_lt _ _), number_bit, Nat.div_add_mod]
  simp [Nat.mod_lt]

theorem numbers_map (l : List Word) : numbers (l.map fun w => Fields.word w.val) = fun i => (l.getD i 0).val := by
  funext i
  have : (l.map fun w => Fields.word w.val).getD i 0 = Fields.word (l.getD i 0).val := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? <;> simp [Fields.word]
  rw [numbers, this]
  exact word_injOn (Top.word_num _).2 (l.getD i 0).2 (Top.word_num _).1

section Statement
variable {F : Fixed} {x : Claim} (h : 184 ≤ x.words.length)
include h
theorem statement_eq : ∃ a : List Word, a.length = 216 ∧ ∃ m : List Word, m.length = 34 ∧ x.statement F =
    a ++ (bitWords x.signers (sizeOf (listSize x.shown)).words ++ (m ++ [KeyLists.wd (64 + 2 * x.depth)])) :=
  ⟨[1, 65535] ++ List.ofFn (F.key x.cls) ++ (List.range 7).map (fun i => x.shown.at (1 + i)) ++ saltOf x.shown ++
    List.replicate 9 0 ++ x.words.take 184, by simp [saltOf, h],
    (MessageClaim.selWords x.msg).map BitVec.toFin ++ List.ofFn (F.middleKey (sizeOf (listSize x.shown))),
    by simp [MessageClaim.selWords]; omega, by simp only [Claim.statement, List.append_assoc]⟩
theorem set_eq {i : ℕ} : i ∈ setAt (fun i => ((x.statement F).getD i 0).val) 216 (sizeOf (listSize x.shown)).words ↔
    i < 64 * (sizeOf (listSize x.shown)).words ∧ i ∈ x.signers := by
  obtain ⟨a, ha, m, -, e⟩ := statement_eq (F := F) h
  simp only [setAt, mem_filter, mem_range]
  refine and_congr_right fun hi => ?_
  rw [e, List.getD_append_right _ _ _ _ (by omega), ha, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp [bitWords]; omega), bit_words _ hi]
theorem bound_eq : ((x.statement F).getD (sizeOf (listSize x.shown)).bound 0).val = 64 + 2 * x.depth := by
  obtain ⟨a, ha, m, hm, e⟩ := statement_eq (F := F) h
  have : x.depth < 256 := (x.bytes.getD 1 0).2
  rw [e, ← List.append_assoc, ← List.append_assoc, List.getD_append_right _ _ _ _ (by
    simp [bitWords, ha, hm, Size.bound, Size.message]; omega),
    show _ - _ = 0 by simp [bitWords, ha, hm, Size.bound, Size.message]; omega,
    List.getD_cons_zero, KeyLists.wd, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
end Statement

theorem size_words {n : ℕ} (h : n ≤ 16384) : n ≤ 64 * (sizeOf n).words := by
  unfold sizeOf
  split_ifs <;> simp only [Size.words] <;> omega

theorem lay_of : ∀ b : Cls, ∀ o ∈ circuitOf b, let p := Mod.Compiled.pinOf More.pinned b
    (⟨p.ly.mu, p.ly.lu, p.ly.nn, p.ly.nb, p.ly.na, p.ly.mi, p.ly.sl, p.ly.cut, p.MU, p.M, p.lty⟩ : Tie.Lay) = o.2.2.2 := by
  decide +kernel

theorem move_eq {F J f b lose} {y : (scheme F J f b).Candidate} {N k j} (top : outerOf f y.sub y.wit = some N)
    (idx : (keys y.sub.list).idxOf y.pair.1 = j) (found : child f y.sub y.wit j = some k) :
    moveOf F J f b lose y = (y.sub, N, k) := by
  unfold moveOf
  rw [top, idx, found]
  rfl

theorem decoded_eq {F J f b} (K T) (o : Sub) (w) {j x π r}
    (idx : List.idxOf (α := (mldsa65 Fips204.real b).PK) (key o.list j) (keys o.list) = j)
    (found : child f o w j = some (.middle x π r)) (inj : Set.InjOn (fun i => addr (key o.list i)) (x.tuple r).set) :
    Form.decoded (F := scheme F J f b) K T o w (key o.list j, o.msg) = (scheme F J f b).unpack (key o.list j) o.msg
      (decode treeRing K (∑ i ∈ (x.tuple r).set, pairOf T o.list i) (valueOf (x.tuple r).digest)) := by
  have : (scheme F J f b).digest o w (key o.list j, o.msg) =
      ((x.tuple r).set.image fun i => addr (key o.list i), valueOf (x.tuple r).digest) := by
    simp only [scheme, form]
    rw [idx, found]
    rfl
  refine (congrArg (fun d => (scheme F J f b).unpack _ _ (digest.decode K T ∅ d)) this).trans ?_
  exact congrArg (fun G => signatureOf _ _ _ (spread (limit := 6048) (decode treeRing K G _))) (sum_image inj)

theorem pub_eq {F : Fixed} {x : Claim} (h : 184 ≤ x.words.length) : let c := sizeOf (listSize x.shown)
    publicAt c (fun i => ((x.statement F).getD i 0).val) c.lowerKey = (List.ofFn (F.middleKey c) ++
      ((List.range 7).map (fun i => x.shown.at (1 + i)) ++ saltOf x.shown) ++ (MessageClaim.selWords x.msg).map BitVec.toFin).map (·.val) := by
  intro c
  have cut : ∀ (u v w : List Word) a n, x.statement F = u ++ v ++ w → u.length = a → v.length = n →
      (List.range' a n).map (fun i => ((x.statement F).getD i 0).val) = v.map (·.val) := fun u v w a n e ha hn =>
    List.ext_getElem (by simp [hn]) fun i h1 h2 => by
      have hi : i < v.length := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range', Nat.one_mul, e, List.getD_append _ _ _ _ (by simp; omega),
        List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      congr 2; omega
  have lm : ((MessageClaim.selWords x.msg).map BitVec.toFin).length = 27 := by
    have := length_words x.msg; rwa [OneMessage.words, List.length_map, ← List.length_map BitVec.toFin] at this
  have la : (x.words.take 184).length = 184 := by simp [h]
  have lb (n) : (bitWords x.signers n).length = n := by simp [bitWords]
  have ls : (saltOf x.shown).length = 7 := by simp [saltOf]
  simp only [publicAt, List.map_append]
  rw [cut (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _ _ 7 rfl (by
      simp only [List.length_append, lm, la, lb, ls]; simp [Size.lowerKey, Size.message, c]) (by simp),
    cut ([1, 65535] ++ List.ofFn (F.key x.cls)) ((List.range 7).map (fun i => x.shown.at (1 + i)) ++ saltOf x.shown) _ 9 14
      (by simp only [Claim.statement, List.append_assoc]; rfl) (by simp) (by simp [ls]),
    cut (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ bitWords x.signers c.words) ((MessageClaim.selWords x.msg).map BitVec.toFin) _ _ 27
      (List.append_assoc _ _ _) (by simp only [List.length_append, la, lb, ls]; simp [Size.message]) lm, List.map_append]

theorem enters_of (hO : OuterFidelity) : Enters := by
  intro F J f b hf lose Z
  refine (wins_le_add Z fun h y ⟨T₀, _, hT⟩ ⟨⟨⟨hreg, htaken⟩, hrel, hp⟩, hplace, hbad⟩ => ?_).trans
    (add_le_add_left ((wins_wide Z (Streams.narrow source)).trans tail) _)
  by_cases hn : Streams.narrow source h.trapdoor T₀
  swap
  · exact .inl (by rwa [hT, Equiv.symm_apply_apply])
  right
  obtain ⟨hfit, hshown, fits, kd, hk, hw⟩ := fits_of hrel
  obtain ⟨⟨l, σ, shown, msg, bytes⟩, w, pair⟩ := y
  obtain rfl : shown = build (fixed F f) h.table l σ := hshown
  obtain ⟨j, hj, ej⟩ := List.mem_map.1 hp
  obtain rfl : (key l j, msg) = pair := ej
  set o : Sub := ⟨l, σ, build (fixed F f) h.table l σ, msg, bytes⟩
  set x : Claim := o.claim (fixed F f) h.table
  obtain ⟨-, -, ⟨c, hc, hsize⟩, -, sub, short, deep, long, acc⟩ := fits
  have len : listSize x.shown = l.length := seats_build htaken.1
  have hj : j ∈ x.signers := (mem_sort _).1 hj
  have jl : j < l.length := len ▸ mem_range.1 (sub hj)
  have hc : circuitOf x.cls = some c := hc
  obtain ⟨pass, ys, e, levels, cover⟩ := hO f hf c (List.mem_of_find?_eq_some hc)
    ((x.core (fixed F f) 0).sys (fixed F f).Ms kd) w (lay_of _ c hc) rfl rfl
    (by show (circuitOf x.cls).elim 0 _ = _; rw [hc]; rfl) (congrArg some Fidelity.pinned.one) hw
  have nums : numbers ((x.core (fixed F f) 0).sys (fixed F f).Ms kd).stmt =
    fun i => ((x.statement (fixed F f)).getD i 0).val := numbers_map _
  generalize hN : outerNode f.entries _ _ _ = N at pass e
  have top : outerOf f o w = some N := by
    show (circuitOf x.cls).map _ = _
    rw [hc, ← hN, Option.map_some]
    rfl
  have hsize : c.2.1 = sizeOf (listSize x.shown) := hsize
  rw [nums, hsize] at e levels cover
  clear hN
  subst e
  obtain ⟨y, hy, r, hr⟩ := cover j ((set_eq long).2 ⟨(len ▸ jl).trans_le (size_words (len ▸ htaken.1)), hj⟩)
  obtain ⟨k, found⟩ : ∃ k, child f o w j = some k := by
    unfold Tree.child
    rw [top, Option.bind_some]
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2
      ⟨.middle y.1 y.2 r, List.mem_flatMap.2 ⟨y, hy, by cases r <;> simp [Parts.both]⟩, decide_eq_true hr⟩)
  have idx : List.idxOf (α := (mldsa65 Fips204.real b).PK) (key l j) (keys l) = j :=
    @idx_key _ _ (@instBEqOfDecidableEq _ fun _ _ => propDecidable _) _ htaken _ jl
  have found' := found
  unfold Tree.child at found'
  rw [top, Option.bind_some] at found'
  have mem := List.mem_of_find?_eq_some found'
  obtain ⟨z, hz, hk⟩ := List.mem_flatMap.1 mem
  obtain ⟨t, rfl⟩ : ∃ t, k = .middle z.1 z.2 t := by simpa [Parts.both, eq_comm] using hk
  have hjt := List.find?_some found'
  have hjt : j ∈ (z.1.tuple t).set := of_decide_eq_true hjt
  have inside : ∀ i ∈ setAt (fun i => ((x.statement (fixed F f)).getD i 0).val) 216 (sizeOf (listSize x.shown)).words,
    i < l.length := fun i hi => len ▸ mem_range.1 (sub ((set_eq long).1 hi).2)
  have within : ∀ i ∈ (z.1.tuple t).set, i < l.length := fun i hi =>
    inside i ((pass.1 z hz).2.1 (by cases t <;> simp [Parts.Middle.signers, hi]))
  refine (congrArg (fun m => Win (shape f) J (out (run F J f b) h m))
    (move_eq (y := ⟨o, w, key l j, msg⟩) top idx found)).mpr ?_
  refine ⟨pass, ⟨⟨⟨hreg, hfit⟩, htaken, short, by rwa [hT, Equiv.symm_apply_apply]⟩, ?_, inside, rfl, rfl⟩, acc, mem, ?_, decide_eq_true fun dec => hbad ?_⟩
  · show (sizeOf (listSize x.shown), _) = (sizeOf l.length, _)
    rw [pub_eq (x := x) long, len]
    rfl
  · have := levels z hz
    have e := bound_eq (F := fixed F f) (x := x) long
    have deep : x.depth ≤ J := deep
    show z.1.level ≤ J
    beta_reduce at this
    omega
  · have star : ((keys l).map addr).idxOf? h.place = some j := hplace ▸ idx_addr htaken jl
    have inj : Set.InjOn (fun i => addr (key l i)) (z.1.tuple t).set := (addr_inj htaken).mono fun i hi => within i hi
    have dec : Decodable (trapdoor h.trapdoor (pairOf h.table l) (((keys l).map addr).idxOf? h.place) _) _ := dec
    rw [star] at dec
    have narrow := hn h.place ((z.1.tuple t).set.image fun i => addr (key l i)) (hplace ▸ mem_image_of_mem _ hjt)
      (card_image_le.trans (dec.1 ▸ dec.2.1)) fun β hβ => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hβ
        refine (Streams.Proof.read_shift source h.place _ T₀).symm.trans ?_
        rw [show (Streams.digest source Addr).shift h.place T₀ = h.table from hT.symm]
        exact (htaken.2.2 _ (by rw [key_eq (within i hi)]; exact List.getElem_mem _)).2.1
    have hplace : addr (key l j) = h.place := hplace
    rw [show (Streams.digest source Addr).shift h.place T₀ = h.table from hT.symm, ← hplace] at narrow
    have narrow : IsNarrow treeRing (pairOf h.table l) (z.1.tuple t).set j h.trapdoor :=
      narrow_comp (g := fun i => addr (key l i)) inj hjt narrow
    have valid := decoded narrow dec j rfl
    exact (congrArg (Valid _ _ _) (decoded_eq h.trapdoor h.table o w idx found inj)).mpr valid

theorem both_eq {ι : Type} {T : Parts ι} {x π r y} (h : Parts.Obj.middle x π r ∈ Parts.both (T := T) y) : x = y.1 ∧ π = y.2 := by
  simp only [Parts.both, List.mem_cons, Parts.Obj.middle.injEq, List.not_mem_nil] at h
  tauto

theorem kid_checked {tables} {n : (parts tables).Node} (h : Passes tables n) {x π r}
    (hk : Parts.Obj.middle x π r ∈ ((parts tables).shape Spot Digest.P (tests tables)).kids n) :
    Checked tables (x, π) ∧ x.pub.1 ∈ sizes := by
  cases n with
  | wrap _ _ _ => cases List.mem_singleton.1 hk
  | join p y z _ =>
    obtain ⟨⟨a, -⟩, s, cy, cz, -⟩ := h
    have : (x = y.1 ∧ π = y.2) ∨ x = z.1 ∧ π = z.2 := (List.mem_append.1 hk).imp both_eq both_eq
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨cy, (a y.1 (by simp)).2.1 ▸ s⟩, ⟨cz, (a z.1 (by simp)).2.1 ▸ s⟩]
  | outer pub _ _ ys =>
    obtain ⟨y, hy, e⟩ := List.mem_flatMap.1 hk
    obtain ⟨rfl, rfl⟩ := both_eq e
    exact ⟨h.2.2.1 y hy, (h.1 y hy).1 ▸ h.2.1⟩

theorem knowledge (hM : MiddleFidelity) {F J f b} (hf : f.Tested) {Cost : Type} [Preorder Cost] {cost h ext εK a j}
    (hW : Witnessed (Cost := Cost) F J f b cost ext εK a j) :
    Knowledge (players (run F J f b) cost h) (fun Z => asNode F J f b (ext Z)) εK a j := fun g Z hg => by
  refine (hW g Z hg).trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right ?_ _)) _)
  show _ ≤ pr (lawExt (run F J f b) (thenApply _ _)) _
  rw [lawExt, Descent.Proof.challenge_then, Common.Env.law_map, Descent.Proof.pr_map, Descent.Proof.pr_map]
  refine Descent.Proof.pr_mono _ fun ⟨k, ⟨o, n, kid⟩, W⟩ ⟨acc, sat⟩ => ⟨acc, fun lv => ?_⟩
  cases kid with
  | inner _ _ => cases lv
  | middle x π r =>
    obtain ⟨⟨e, -, -, -, ran⟩, s⟩ := kid_checked acc.1.1 acc.1.2.2.2.1
    obtain ⟨pass, kind⟩ := hM f hf _ s _ ran.2.2.2.1 _ W ran.1 (sat lv)
    rw [← show x = _ from e] at kind
    exact ⟨⟨x, π, r, rfl, kind⟩, pass⟩

theorem descends_of (hM : MiddleFidelity) (hO : OuterFidelity) : Descends := by
  intro F J f b hf Cost _ cost h lose Z ext grow εF εK a g C Z' ext' hl h0 hp hg
  have bd := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Descent.Proof.bound C ext' grow εF εK a J (Descent.Proof.tuples _ _) h0
    (fun j hj => ⟨(hp j hj).1, (hp j hj).2.1, knowledge hM hf (hp j hj).2.2⟩) g Z' hg).2 2
  rw [Real.sq_sqrt (Descent.Proof.pr_nonneg _ _)] at bd
  have top := enters_of hO F J f b hf lose Z
  rw [Descent.Proof.enters _ (fun _ => moveOf F J f b lose) lose Z J hl] at top
  exact ⟨Descent.Proof.size_descend C (fun j hj => (hp j hj).2.1) g Z' hg, top.trans (add_le_add_right bd _)⟩

end Aggregate.Tree
