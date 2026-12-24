import Aggregate.Circuit.Proof.Fidelity.BuiltPlay
import Aggregate.Unregistered.Proof.Fidelity.BuiltReg
import Aggregate.Unregistered.Proof.Fidelity.PinnedSystem
import Aggregate.Unregistered.Statement.Fidelity.BuiltDefs
open Aggregate.Iop.Fidelity.Any Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Shown.Any

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Placement
open Aggregate.Iop.WalkGame (locate shapeAt locate_cap locate_kid locate_tree)
open Aggregate.Iop.Fidelity.Shown (input label wide unit cut digest digests fill input_val input_self label_dom num_lt word_num)
open Aggregate.Iop.Fidelity.Shown.Any
open Aggregate.Iop.Fidelity.Pinned.Any
open Aggregate.Iop.Fidelity.PinsTie.Any (Row classes mem_classes)
open Aggregate.Iop.InnerGame.Any (IsC0 reading trees half)
open Aggregate.Iop.FoldGame.Any (Pair muWords)
open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] Shown.Any.System.whole

variable {X : Model K Q} {D : Compressed.DB (Cell Any.sorts) Any.sorts.Val} {β : Type}

theorem agrees_asked {A : List (Cell Any.sorts)} {c} (h : c ∈ A) : Any.Agrees X (asked X A) c := by
  refine ⟨value X c, if_pos h, ?_⟩
  cases c with
  | hash s l w => exact fun i => if_pos i.2
  | start st => exact ⟨ofFn_getDP (enter_length (iv_length _ _) _), fun _ => rfl⟩
  | step k m => exact ⟨ofFn_getDP (enter_length (by simp) _), fun _ => rfl⟩

theorem lists_chainAt (s : Salt) (tag : K) : ∀ (older : List (List (List K))) (r),
    (∀ a ∈ r :: older, a.length < 2 ^ 16 ∧ ∀ b ∈ a, b.length ≤ 16) →
    Any.Lists X s tag (chainAt X s tag r older) (r :: older)
  | [], r, h => .first _ r (message_val (h r List.mem_cons_self))
  | r' :: older, r, h => .next _ _ r
      (lists_chainAt s tag older r' fun a ha => h a (List.mem_cons_of_mem _ ha))
      (ofFn_getDP (cv_length (iv_length _ _) _)) (message_val (h r List.mem_cons_self))

theorem prefixes_chainAt (s : Salt) (tag : K) : ∀ (older : List (List (List K))) (r),
    (chainAt X s tag r older).prefixes.length = older.length + 1
  | [], _ => rfl
  | r' :: older, _ => by simp [chainAt, Chain.prefixes, prefixes_chainAt s tag older r']

theorem lists_chainOf (s : Salt) (tag : ℕ) {m : Mach K} (h : ShortLog m) :
    Any.Lists X s (Fields.word tag) (chainOf X s tag m) m.ended ∧
      (chainOf X s tag m).prefixes.length ≤ 1024 := by
  obtain ⟨-, h1, h2, h3⟩ := h
  unfold chainOf
  cases e : m.ended with
  | nil => exact (h1 e).elim
  | cons r older =>
    rw [e] at h2 h3
    exact ⟨lists_chainAt s _ older r h3, (prefixes_chainAt s _ older r).trans_le h2⟩

structure Short (p : Any.Play β) (l : Any.InnerRows Q β) : Prop where
  leaf : (p.y.whole p.ts).1.1[p.c]? = some l
  path : ShortPath l.hashed []
  log : ShortLog (p.y.ran (Shown.unit p.u) p.σ l.left).last
  count : (p.y.ran (Shown.unit p.u) p.σ l.left).opened.length ≤ 512
  rows : ∀ o ∈ (p.y.ran (Shown.unit p.u) p.σ l.left).opened, ShortPath o.row o.kids
  fold : ShortLog (view (Shown.unit p.u) p.σ (p.y.whole p.ts).1.2)

theorem cells_eq {p : Any.Play β} {l} (h : (p.y.whole p.ts).1.1[p.c]? = some l) : playCells p =
    listCells (p.list p.c) ++ p.fold.prefixes.map Chain.last ++
      (Shown.Any.cell (Shown.Any.saltOf p.ts) 0 0x1d (l.hashed.map (vk p.σ)) :: (p.inner.prefixes.map Chain.last ++
      (p.y.ran (Shown.unit p.u) p.σ l.left).opened.flatMap fun o =>
        let s := if o.tree = 0 then Shown.Any.saltOf p.ts else p.salt p.c
        Shown.Any.cell s 1 (p.y.kind.cls.doms o.tree).1 o.row ::
          o.kids.map (Shown.Any.cell s 1 (p.y.kind.cls.doms o.tree).2))) := by
  simp only [playCells, h, Option.elim_some]

variable {ts : List ℕ} {y : Any.System β} {a b : ℕ → ℕ → ℤ} {L : List Pair} {s f : Salt} {σ : ℕ → K} {c : ℕ}

theorem play_inner {l} (h : (y.whole ts).1.1[c]? = some l) : (play ts y a b L s f σ c).inner =
    chainOf limbs s y.kind.cls.tag (y.ran limbs σ l.left).last := by
  simp only [play, h, Option.elim_some]

theorem recorded_of {l} (h : Short (play ts y a b L s f σ c) l)
    (hA : ∀ x ∈ playCells (play ts y a b L s f σ c), Any.Agrees limbs D x) : Any.Recorded doms D (play ts y a b L s f σ c) := by
  rw [cells_eq h.leaf] at hA
  have a3 := fun c hc => hA c (List.mem_append_right _ hc)
  have a4 := fun c hc => a3 c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  refine ⟨l, h.leaf, ⟨by simpa using h.path.1, a3 _ List.mem_cons_self⟩, ⟨?_, fun ch hc =>
    a3 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hc))),
    fun o ho => ⟨⟨(h.rows o ho).1, a4 _ (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_self⟩)⟩,
      fun w hw => ⟨(h.rows o ho).2.2 w hw,
        a4 _ (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_of_mem _ (List.mem_map_of_mem hw)⟩)⟩⟩⟩,
    (lists_chainOf _ 65534 h.fold).1, fun ch hc =>
      hA _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)))⟩
  rw [play_inner (ts := ts) (y := y) (c := c) h.leaf]
  exact (lists_chainOf _ _ h.log).1

theorem playCells_length {l} (h : Short (play ts y a b L s f σ c) l) (hl : L.length ≤ 1008) :
    (playCells (play ts y a b L s f σ c)).length ≤ 2 ^ 15 := by
  rw [cells_eq h.leaf]
  have a' : (play ts y a b L s f σ c).inner.prefixes.length ≤ 1024 := by
    rw [play_inner (ts := ts) (y := y) (c := c) h.leaf]; exact (lists_chainOf _ _ h.log).2
  have b' : (play ts y a b L s f σ c).fold.prefixes.length ≤ 1024 := (lists_chainOf _ 65534 h.fold).2
  have e : (entriesOf limbs s L).length ≤ 1008 := (List.length_filterMap_le _ _).trans hl
  generalize hp : play ts y a b L s f σ c = p at *
  have e' : (p.list p.c).length ≤ 1008 := hp ▸ e
  have c' := length_flatMap_le (fun o : Opening K =>
    let s := if o.tree = 0 then Shown.Any.saltOf p.ts else p.salt p.c
    Shown.Any.cell s 1 (p.y.kind.cls.doms o.tree).1 o.row ::
      o.kids.map (Shown.Any.cell s 1 (p.y.kind.cls.doms o.tree).2)) 33 _ fun o ho => by
    have := (h.rows o ho).2.1
    simp only [List.length_cons, List.length_map]; omega
  have d := h.count
  simp only [listCells, List.length_append, List.length_cons, List.length_map] at c' ⊢
  omega

theorem root9_length {R α β : Type} [Add R] [Mul R] (O : Ops R) (ts) (D : Dims) (v f s) :
    (Any.outerRows (α := α) (β := β) O ts D v f s).1.1.length = D.k := by
  obtain ⟨t, e⟩ : ∃ t, (Any.outerRows (α := α) (β := β) O ts D v f s).1.1 =
    (seq (fun i => do flush O; Any.innerRows O ts D v i) (List.range D.k) t).1 := ⟨_, rfl⟩
  have h : ∀ {ι γ : Type} (g : ι → M R γ) (l : List ι) (t), (seq g l t).1.length = l.length := by
    intro ι γ g l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun t => congrArg (· + 1) (ih _)
  rw [e, h, List.length_range]

theorem whole_length (y : Any.System β) (ts) : (y.whole ts).1.1.length = y.pinned.k := by
  unfold Shown.Any.System.whole; exact root9_length ..

theorem short_of {name file} {b : ℕ} {y x pin L} (H : Has name file b y x pin L) {p : Any.Play Rest} (hs : small p.ts b = true)
    (hy : p.y = made (name b) y x pin L) {l} (hl : (p.y.whole p.ts).1.1[p.c]? = some l) :
    Short p l := by
  have hw : p.y.whole p.ts = All.Any.whole ops Q.limb p.ts y {} := hy ▸ H.whole _
  unfold small at hs
  rw [H.circuit] at hs
  dsimp only at hs
  rw [← hw] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨a, b'⟩, c⟩, d⟩ := hs.2 l (List.mem_of_getElem? hl)
  have e : (p.y.ran (Shown.unit p.u) p.σ l.left).opened =
      (l.left.rest.1.opened ++ l.left.rest.1.rest.opened).map (Opn.read p.σ) := by
    rw [hy, List.map_append]; rfl
  have f : (p.y.ran (Shown.unit p.u) p.σ l.left).last = view (Shown.unit p.u) p.σ l.left.rest.2.2 := by
    rw [hy]; rfl
  refine ⟨hl, shortPath_iff a, f ▸ shortLog_view b', by rw [e, List.length_map]; exact c,
    fun o ho => ?_, shortLog_view hs.1⟩
  rw [e] at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  exact (shortPath_iff (d o' ho')).map _

theorem played {name file P b'} {y : Any.System Rest} (hP : Passed ts file P) (ok : Any.Ok (systems name file) doms)
    (hb : b' ∈ bytes) (hy : y ∈ system name file b') (hys : y ∈ systems name file) (hs : small ts b' = true)
    (hts : ∀ x ∈ ts, x < 2 ^ 64) (hc : c < y.pinned.k) (h0 : L ≠ []) (h1 : ∀ e ∈ L, e.2.length = 64)
    (h2 : L.length ≤ 2 ^ y.pinned.ln - 16) :
    let p := play ts y a b L s f σ c
    (tableCells limbs ts a b y.pinned.ln ++ playCells p).length ≤ 2 ^ 24 ∧
    ((∀ x ∈ tableCells limbs ts a b y.pinned.ln ++ playCells p, Any.Agrees limbs D x) →
      Any.Ruled (systems name file) doms D p ∧ Any.Recorded doms D p) := by
  intro p
  obtain ⟨y', x, pin, T, H⟩ := has_of name hP hb
  have hm : y = made (name b') y' x pin T := Option.some.inj ((Option.mem_def.1 hy).symm.trans H.system)
  have hn : y.pinned.ln = x.c.n := by rw [H.cls.2.1, hm]; rfl
  have hk : y.kind = kind x := by rw [hm]; rfl
  obtain ⟨l, hl⟩ : ∃ l, (y.whole ts).1.1[c]? = some l := ⟨_, List.getElem?_eq_getElem (whole_length y ts ▸ hc)⟩
  have sh : Short p l := short_of H (p := p) hs hm hl
  obtain ⟨-, -, hln, hko, -⟩ := ok.systems y hys
  have h10 : 2 ^ y.pinned.ln ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (hln ▸ hko.n_le)
  have len := entries_length (X := limbs) (s := s) h1
  refine ⟨?_, fun hA => ⟨⟨⟨hys, hc, hts⟩, ⟨?_, len.trans_le h2, digests_of h0 h1 (by omega) fun z hz =>
    hA z (List.mem_append_right _ ?_)⟩, root_of fun z hz => hA z (List.mem_append_left _ hz), fun ha hu => ?_⟩,
    recorded_of sh fun z hz => hA z (List.mem_append_right _ hz)⟩⟩
  · have := tableCells_length limbs ts a b y.pinned.ln
    have : (playCells p).length ≤ _ := playCells_length sh (by omega)
    rw [List.length_append]; omega
  · exact len ▸ List.length_pos_iff.2 h0
  · rw [cells_eq (p := p) hl]
    exact List.mem_append_left _ (List.mem_append_left _ hz)
  · have hA' := fun z hz => hA z (List.mem_append_left _ hz)
    have e1 : p.word = (tree ts a b x.c.n).word limbs := hn ▸ rfl
    have e2 : p.com = (tree ts a b x.c.n).descriptor limbs := hn ▸ rfl
    rw [hn] at hA'
    rw [e1]
    exact reg_of ok hys H.cls.1 hk hA' ha (e2 ▸ hu)

end Aggregate.Iop.Fidelity.Built.Any
