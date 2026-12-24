import TCB.Public
import Proof.Top.SoundEnds
import Proof.Top.SoundCall
import NistP.Edge.Lists
/-! # From the contracts with a layout of prepared keys to the statements without -/
namespace PQ.Api
open NistP.Edge PQ.Top
open Spec.Keccak (little)

/-! ## Signatures -/

def Alike (a b : List Param) : Prop := b.length = a.length ∧ ∀ x ∈ a.zip b, if isFree x.1 then ∃ n, x.2 = .input n else x.2 = x.1

theorem alike_cons {a b l r} : Alike (a :: l) (b :: r) ↔ (if isFree a then ∃ n, b = .input n else b = a) ∧ Alike l r := by
  simp only [Alike, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.forall_mem_cons]; exact and_left_comm

theorem Alike.split {x R} (hx : isFree x = false) : ∀ {L b}, (∀ a ∈ L, isFree a = false) → Alike (L ++ x :: R) b →
    ∃ R', b = L ++ x :: R' ∧ Alike R R'
  | [], [], _, h | _ :: _, [], _, h => nomatch h.1
  | [], _ :: R', _, h => by have := alike_cons.1 h; simp only [hx] at this; exact ⟨R', by simp_all, this.2⟩
  | a :: L, _ :: b, f, h => by
    have := alike_cons.1 h
    obtain ⟨R', rfl, k⟩ := Alike.split hx (fun c hc => f c (.tail _ hc)) this.2
    simp only [f a (.head _)] at this
    exact ⟨R', by simp_all, k⟩

theorem Alike.join {R R'} (h : Alike R R') : ∀ {L}, (∀ a ∈ L, isFree a = false) → Alike (L ++ R) (L ++ R')
  | [], _ => h
  | a :: _, f => alike_cons.2 ⟨by simp [f a (.head _)], h.join fun c hc => f c (.tail _ hc)⟩

theorem like_refl {g : Sig} (h : g.params.all (!isFree ·) = true) : Like g g :=
  ⟨rfl, by have := Alike.join (R := []) (R' := []) ⟨rfl, nofun⟩ (L := g.params) (by simpa using h); rwa [List.append_nil] at this⟩

def inCount (l : List Param) : Nat := (Sig.inSizes { a64 := false, params := l }).length
def outCount (l : List Param) : Nat := (Sig.outSizes { a64 := false, params := l }).length

theorem Alike.counts : ∀ {a b}, Alike a b → inCount b = inCount a ∧ outCount b = outCount a
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h.1
  | a :: l, b :: r, h => by
    obtain ⟨h1, h2⟩ := alike_cons.1 h
    have := h2.counts
    simp only [inCount, outCount, Sig.inSizes, Sig.outSizes, List.flatMap_cons, List.length_append] at this ⊢
    split at h1
    · obtain ⟨n, rfl⟩ := h1
      rename_i fr
      unfold isFree at fr
      split at fr
      · simp only [Param.input, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at this ⊢; omega
      · cases fr
    · subst h1; omega

/-- Size, alignment and whether the buffer is written. -/
def outline : Param → Param
  | .buffer n a _ o j _ => .buffer n a [] [] (if (o ++ j).isEmpty then [] else [(0, n)]) false
  | x => x

theorem areas_outline (m x v) : (outline x).areas m v = x.areas m v := by
  cases x <;> cases v <;> simp only [outline, Param.areas]
  split <;> simp_all

theorem mapM_outline (m) : ∀ {a b : List Param} (args : List Val), a.map outline = b.map outline →
    (a.zip args).mapM (fun x => x.1.areas m x.2) = (b.zip args).mapM (fun x => x.1.areas m x.2)
  | [], [], _, _ | _ :: _, _ :: _, [], _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | x :: a, y :: b, v :: r, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mapM_cons, mapM_outline m r h.2]
    rw [← areas_outline m x, h.1, areas_outline]

theorem fits_outline {g g' : Sig} {m args} (e : g.params.map outline = g'.params.map outline) (h : g.Fits m args) : g'.Fits m args :=
  ⟨h.1.trans (by simpa using congrArg List.length e), mapM_outline m args e ▸ h.2⟩

theorem plain_outline {g g' : Sig} {m args} (e : g.params.map outline = g'.params.map outline) (h : g.Plain m args) : g'.Plain m args := by
  intro n a i o j pub p hp
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hp
  obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 ht
  have := congrArg (·[t]?) e
  simp only [List.getElem?_map, k1, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨x, hx, ex⟩ := this
  cases x <;> simp only [outline, reduceCtorEq, Param.buffer.injEq] at ex
  obtain ⟨rfl, rfl, -⟩ := ex
  exact h _ _ _ _ _ _ p (List.mem_of_getElem? (i := t) (List.getElem?_zip_eq_some.2 ⟨hx, k2⟩))

theorem in_count {m} : ∀ {L : List Param} {a : List Val}, L.length = a.length → (∀ x ∈ L.zip a, (x.1.areas m x.2).isSome) →
    ((L.zip a).flatMap (inOf m)).length = inCount L
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
  | x :: L, v :: a, h, k => by
    have := in_count (Nat.succ.inj h) fun y hy => k y (.tail _ hy)
    have k := k (x, v) (.head _)
    simp only [inCount, Sig.inSizes, List.zip_cons_cons, List.flatMap_cons, List.length_append] at this ⊢
    rw [this]
    cases x <;> cases v <;> simp_all [Param.areas, inOf]

theorem out_none {m} : ∀ {L : List Param} {a : List Val}, outCount L = 0 → Sig.outCells { a64 := false, params := L } m a .unset = []
  | [], _, _ | _ :: _, [], _ => rfl
  | x :: L, v :: a, h => by
    simp only [outCount, Sig.outSizes, List.flatMap_cons, List.length_append, Nat.add_eq_zero_iff] at h
    have := out_none (m := m) (L := L) (a := a) (by simp only [outCount, Sig.outSizes, List.length_append]; omega)
    simp only [Sig.outCells, List.zip_cons_cons, List.flatMap_cons, List.append_eq_nil_iff] at this ⊢
    refine ⟨⟨?_, this.1⟩, this.2⟩
    cases x <;> cases v <;> simp_all

theorem fits_some {g : Sig} {m args} (h : g.Fits m args) : ∀ x ∈ g.params.zip args, (x.1.areas m x.2).isSome := fun x hx => by
  obtain ⟨_, l, e, -⟩ := h
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hx
  obtain ⟨_, _, k⟩ := mapM_get e t x ht
  simp [k]

/-! ## The cells of a key -/

def Inside (n : Nat) (l : List Span) : Prop := ∀ s ∈ l, s.2 - s.1 = 0 ∨ s.2 ≤ n

/-- The spans `l` of the cells `c` hold the strings `parts`. -/
def Carries (c : List Cell) (l : List Span) (parts : List Bytes) : Prop := (l.map fun s => slice c s.1 (s.2 - s.1)) = parts.map cells

theorem spans_read {n l} (h : Inside n l) (m : Mem) (p : Ptr) :
    l.map (spanCells m p) = l.map fun s => slice (m.read p n) s.1 (s.2 - s.1) := List.map_congr_left fun s hs => by
  rcases h s hs with e | e
  · simp [spanCells, e, slice, Mem.read]
  · by_cases k : s.2 - s.1 = 0
    · simp [spanCells, k, slice, Mem.read]
    · rw [slice_read _ _ (by omega)]; rfl

theorem holds_iff {m : Mem} {args j p n c} (hp : args[j]? = some (.ptr p)) (hn : 4 ≤ n) :
    Holds m args j 0 c ↔ some (slice (m.read p n) 0 4) = encode 4 (.int c) := by
  rw [slice_read _ _ (by omega)]
  exact ⟨fun ⟨_, e, k⟩ => by cases hp.symm.trans e; exact k, fun k => ⟨p, hp, k⟩⟩

/-- A function that fills the spans cannot do so outside a block of the size of the key. -/
theorem inside_of {B : Below} {f μ n l k pub m x} (h : B.Serves f μ)
    (hg : μ.sig.params = [.buffer n 64 [] l [(0, n)] false, .input k 1 pub]) (ld : B.P.Loaded m) (hx : x.length = k)
    (pre : μ.pre [x]) (ok : ¬μ.fails [x]) : Inside n l := by
  obtain ⟨_, h⟩ := h
  let m1 : Mem := (m.push ⟨.replicate n .unset, true, 64, none, 0⟩).push ⟨(cells x).toArray, false, 1, none, 0⟩
  have a0 : m1[m.size]? = some ⟨.replicate n .unset, true, 64, none, 0⟩ := by simp [m1, Array.getElem?_push]
  have a1 : m1[m.size + 1]? = some ⟨(cells x).toArray, false, 1, none, 0⟩ := by
    rw [← Array.size_push (xs := m)]; exact Array.getElem?_push_size
  have lx : (cells x).length = k := by simp [cells, hx]
  obtain ⟨v, m', _, -, -, res, -, fm, -⟩ := h m1 [.ptr ⟨m.size, 0, n, 0⟩, .ptr ⟨m.size + 1, 0, k, 0⟩] [x]
    (fun g d e => by
      have := ld g d e
      have lt := (Array.getElem?_eq_some_iff.1 this).1
      simp only [m1, Array.getElem?_push, Array.size_push]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), this])
    ⟨by simp [hg], _, by simp [hg, Param.input, Param.areas]; rfl, by
      simp [widen, Mem.room, Mem.ok, a0, a1, Block.aligned, lx, Ptr.apart]⟩
    (by
      intro _ _ _ _ _ _ p hp t ht
      simp only [hg, Param.input, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq, Val.ptr.injEq,
        List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩
      · exact .inl (by simp [Mem.cell, a0, ht])
      · exact .inr ⟨_, by simp only [Mem.cell, a1, Option.bind_some, Nat.zero_add, List.getElem?_toArray, cells_get (hx ▸ ht)]; rfl⟩)
    (by
      simp only [Sig.inCells, hg, Param.input, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.map_cons,
        List.map_nil, List.nil_append, List.append_nil, spanCells, plus, Nat.sub_zero, List.cons.injEq, and_true]
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < k
      · rw [read_get hi]; simp only [Mem.cell, a1, Option.bind_some, Nat.zero_add, List.getElem?_toArray, cells_get (hx ▸ hi)]; rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)])
    pre
  obtain ⟨outs, -, e, -⟩ | ⟨-, bad, -⟩ := res
  case inr => exact absurd bad ok
  intro s hs
  refine Classical.byContradiction fun c => ?_
  have : spanCells m' ⟨m.size, 0, n, 0⟩ s ∈ outs.map cells := by
    rw [← e]; simp only [Sig.outCells, hg, List.zip_cons_cons, List.flatMap_cons, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨s, hs, rfl⟩)
  obtain ⟨b, -, eb⟩ := List.mem_map.1 this
  have lb : b.length = s.2 - s.1 := by simpa [cells, spanCells] using congrArg List.length eb
  have := congrArg (·[s.2 - s.1 - 1]?) eb
  simp only [spanCells] at this
  rw [cells_get (by omega), read_get (by omega)] at this
  have fm := fm m.size
  simp only [form, a0, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq, Array.size_replicate] at fm
  obtain ⟨y, hy, sz, -⟩ := fm
  simp only [Mem.cell, plus, hy, Option.bind_some, Option.some.injEq] at this
  rw [Array.getElem?_eq_none (by omega)] at this
  cases this

/-! ## The tag is known and selects the same target -/

def Selects (A : Arch) (cpu : Nat) : Prop := A.target (tag A cpu) = A.target cpu ∧ Known A (tag A cpu)

theorem selects {A : Arch} (low : ∀ c, A.target (c % 256) = A.target c) (zero : A.target 0 = "portable") (cpu) : Selects A cpu := by
  have e : tag A cpu % 256 = if A.target cpu = "portable" then 0 else cpu % 256 := by
    rw [tag, show 256 = 2 ^ 8 from rfl, Nat.or_mod_two_pow]; split <;> simp
  have t : A.target (tag A cpu) = A.target cpu := by
    rw [← low, e]; split
    · simp [*]
    · exact low _
  exact ⟨t, by simp [tag, Nat.testBit_or]; exact .inr (by decide), fun k => by rw [e, ite_eq_left (t ▸ k)]⟩

theorem x86_tag (text) : ∀ cpu, Selects (x86 text) cpu := selects (fun _ => by simp only [x86, Nat.mod_mod]) rfl
theorem a64_tag (text) : ∀ cpu, Selects (a64 text) cpu := selects (fun _ => by simp only [a64, Nat.mod_mod]) rfl

/-! ## The call that uses a key -/

/-- `μ` has the signature of `u.ν`, but for the spans `l` of a prepared key in place of the encoded key. -/
structure Matches (u : Use) (μ : Meaning) (n : Nat) (l : List Span) where
  L : List Param
  R : List Param
  x : Param
  ν : u.ν.sig.params = L ++ x :: R
  μ : μ.sig.params = L ++ .buffer n 64 l [] [] false :: R
  j : u.j = L.length
  i : u.i = inCount L
  fixed : ∀ a ∈ L, isFree a = false
  way : ∀ (g : Sig) R', g.params = L ++ .buffer n 64 l [] [] false :: R' → way g = .key L.length
  status : u.ν.sig.status = true
  room : 4 ≤ n

def Matches.ins {u μ n l} (M : Matches u μ n l) : Nat := inCount (M.L ++ M.R)
def Matches.outs {u μ n l} (M : Matches u μ n l) : Nat := outCount (M.L ++ M.R)

theorem count_skip {L R n l} : inCount (L ++ .buffer n 64 [] [] [] false :: R) = inCount L + inCount R ∧
    outCount (L ++ .buffer n 64 l [] [] false :: R) = outCount L + outCount R ∧
    inCount (L ++ R) = inCount L + inCount R ∧ outCount (L ++ R) = outCount L + outCount R := by
  simp [inCount, outCount, Sig.inSizes, Sig.outSizes]

theorem nulled_refl (g args) : Nulled g args args := ⟨rfl, fun _ => .inl rfl⟩

variable {A : Arch} {B : Below} {cpu : Nat} {api : String → String → Meaning → Prop} {u : Use} {μ : Meaning} {n : Nat} {l : List Span}

/-- The call as one for `μ`. -/
theorem Matches.open (M : Matches u μ n l) {key g m args ins p} (like : Like (u.at key n).sig g)
    (ad : Meaning.Admits { u.at key n with sig := g } B.P m args ins) (hp : args[u.j]? = some (.ptr p)) :
    ∃ g', Like μ.sig g' ∧ Api.way g' = .key u.j ∧ g'.Fits m args ∧ g'.Plain m args ∧ g.status = true ∧ ins.length = M.ins ∧
      g'.outSizes.length = M.outs + (if μ.sig.status then 1 else 0) ∧ g.outSizes.length = M.outs + 1 ∧
      g'.inCells m args = (ins.take u.i).map cells ++ l.map (spanCells m p) ++ (ins.drop u.i).map cells ∧
      (∀ m' v, g.outCells m' args v = g'.outCells m' args v ++ if μ.sig.status then [] else [(encode 8 v).getD []]) ∧
      (∀ b o, g'.Writes args b o → g.Writes args b o) ∧ ∀ m', g'.Spared args m m' → g.Spared args m m' := by
  obtain ⟨-, fits, plain, cs, -⟩ := ad
  dsimp only at fits plain cs
  have st : g.status = true := like.1.trans M.status
  have e : (u.at key n).sig.params = M.L ++ .buffer n 64 [] [] [] false :: M.R := by simp [Use.at, M.ν, M.j]
  obtain ⟨R', hg, al⟩ := Alike.split (by simp [isFree]) M.fixed (e ▸ like.2)
  have cnt := al.counts
  obtain ⟨aL, aR, rfl, la⟩ : ∃ aL aR, args = aL ++ .ptr p :: aR ∧ M.L.length = aL.length := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hp
    exact ⟨args.take u.j, args.drop (u.j + 1), by rw [← e, ← List.drop_eq_getElem_cons, List.take_append_drop], by simp [← M.j]; omega⟩
  have zip (y) : (M.L ++ y :: R').zip (aL ++ .ptr p :: aR) = M.L.zip aL ++ (y, .ptr p) :: R'.zip aR := by simp [List.zip_append la]
  have sh : g.params.map outline = (M.L ++ Param.buffer n 64 l [] [] false :: R').map outline := by simp [hg, outline]
  have lenL : ((M.L.zip aL).flatMap (inOf m)).length = u.i :=
    M.i ▸ in_count la fun x hx => fits_some fits x (by simp [hg, zip, hx])
  have len : ins.length = M.ins := by
    have := congrArg List.length (sizes_of fits cs)
    simp only [List.length_map] at this
    rw [this, Matches.ins, (count_skip (n := n) (l := l)).2.2.1, ← cnt.1, ← (count_skip (n := n) (l := l)).1, ← hg]; rfl
  have outs (l st) : (Sig.outSizes { g with params := M.L ++ .buffer n 64 l [] [] false :: R', status := st }).length =
      M.outs + if st then 1 else 0 := by
    rw [Matches.outs, (count_skip (n := n) (l := l)).2.2.2, ← cnt.2, ← (count_skip (n := n) (l := l)).2.1]
    cases st <;> simp [outCount, Sig.outSizes, Nat.add_assoc]
  have mem {x} (h : x ∈ (M.L ++ Param.buffer n 64 l [] [] false :: R').zip (aL ++ .ptr p :: aR)) :
      x.1 = .buffer n 64 l [] [] false ∨ x ∈ g.params.zip (aL ++ .ptr p :: aR) := by
    simp only [hg, zip, List.mem_append, List.mem_cons] at h ⊢
    rcases h with h | rfl | h <;> simp [*]
  refine ⟨{ g with params := M.L ++ .buffer n 64 l [] [] false :: R', status := μ.sig.status },
    ⟨rfl, M.μ ▸ Alike.join (alike_cons.2 ⟨by simp [isFree], al⟩) M.fixed⟩, M.j ▸ M.way _ _ rfl, fits_outline sh fits, plain_outline sh plain,
    st, len, outs _ _, by simpa [← hg, ← st] using outs [] true, ?_, fun m' v => ?_, ?_, ?_⟩
  · rw [inCells_eq, hg, zip] at cs
    simp only [inCells_eq, zip, List.flatMap_append, List.flatMap_cons, inOf, List.map_nil, List.nil_append] at cs ⊢
    rw [List.map_take, List.map_drop, ← cs, List.take_left' lenL, List.drop_left' lenL, List.append_assoc]
  · simp only [Sig.outCells, hg, zip, st, List.flatMap_append, List.flatMap_cons]
    cases μ.sig.status <;> simp
  · rintro b o ⟨_, _, _, _, _, _, q, s, h, hs, k⟩
    rcases mem h with e | h
    · cases e; cases hs
    · exact ⟨_, _, _, _, _, _, q, s, h, hs, k⟩
  · intro m' h k a i o q hq ho
    simp only [hg, zip, List.mem_append, List.mem_cons] at hq
    refine h k a i o q ?_ ho
    simp only [zip, List.mem_append, List.mem_cons]
    rcases hq with hq | hq | hq
    · exact .inl hq
    · cases hq; exact absurd rfl ho
    · exact .inr (.inr hq)

variable (hE : Exposes A api) (hO : Offers A B cpu api) (hc : cpu < 2 ^ 32) (ht : Selects A cpu)
include hE hc

/-- A cleared key is refused. -/
theorem stands_cleared (M : Matches u μ n l) (ha : api (A.target cpu) (u.f ++ "_" ++ A.target cpu) μ) {key}
    (sem : ∀ ins : List Bytes, ins.length = M.ins → u.ν.pre (ins.insertIdx u.i key) →
      u.ν.fails (ins.insertIdx u.i key) ∨ M.outs = 0 ∧ u.ν.post (ins.insertIdx u.i key) [word 0]) :
    StandsFor A B (.replicate n (.byte 0)) key u := by
  intro g m args ins p like
  simp only [List.length_replicate] at like ⊢
  intro ad hp rd
  obtain ⟨g', like', w, fits, -, st, len, -, lo, -⟩ := M.open like ad hp
  obtain ⟨_, refuses⟩ := (hE B cpu u.f μ g' hc ha like').2
  obtain ⟨run, -⟩ := refuses _ m args args 0 w fits (nulled_refl ..)
    ((holds_iff hp M.room).2 (by rw [rd, slice_replicate (by simpa using M.room)]; rfl)) (by decide) (nomatch ·.1)
  refine ⟨_, m, _, run, ?_, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩
  rcases sem ins len ad.2.2.2.2 with f | ⟨none, post⟩
  · exact .inr ⟨rfl, f, fun _ _ _ _ _ _ _ _ _ => .inl rfl⟩
  · refine .inl ⟨_, post, ?_, by simp [st]⟩
    have e := out_none (m := m) (a := args) (L := g.params) (by simp [Sig.outSizes, st, none] at lo; simpa [outCount, Sig.outSizes] using lo)
    simp only [Sig.outCells] at e
    simp only [Sig.outCells, st, ite_true, encode_word, List.map_cons, List.map_nil]
    simpa using e

include hO ht in
/-- A key with its tag is used as `μ` says. -/
theorem stands_tagged (M : Matches u μ n l) (ha : api (A.target cpu) (u.f ++ "_" ++ A.target cpu) μ) {key c parts} (lc : c.length = n)
    (has : some (slice c 0 4) = encode 4 (.int (tag A cpu))) (ins : Inside n l) (car : Carries c l parts)
    (sem : ∀ ins : List Bytes, ins.length = M.ins → u.ν.pre (ins.insertIdx u.i key) → let i := ins.take u.i ++ parts ++ ins.drop u.i
      μ.pre i ∧ (∀ o : List Bytes, o.length = M.outs + (if μ.sig.status then 1 else 0) → μ.post i o →
        u.ν.post (ins.insertIdx u.i key) (o ++ if μ.sig.status then [] else [word 1])) ∧
      (μ.fails i → u.ν.fails (ins.insertIdx u.i key))) :
    StandsFor A B c key u := by
  subst lc
  intro g m args x p like
  dsimp only
  intro ad hp rd
  obtain ⟨g', like', w, fits, plain, st, len, lo, -, cs, outs, wr, sp⟩ := M.open like ad hp
  obtain ⟨pre, post, fails⟩ := sem x len ad.2.2.2.2
  have hc' : tag A cpu < 2 ^ 32 := Nat.or_lt_two_pow (by split <;> omega) (by decide)
  obtain ⟨_, pub⟩ := (hE B _ u.f μ g' hc' (ht.1 ▸ ha) like').1 (ht.1 ▸ hO _ μ ha g' like')
  dsimp only at pub
  rw [w] at pub
  obtain ⟨r, m', t, run, -, res, -⟩ := pub m args _ args
    ⟨ad.1, fits, plain, by rw [cs, spans_read ins, rd, car]; simp, pre⟩
    ⟨(holds_iff hp M.room).2 (rd.symm ▸ has), ht.2⟩ (nulled_refl ..)
  refine ⟨.int r, m', t, by simpa [first] using run, ?_⟩
  rw [like'.1] at res
  cases s : μ.sig.status <;> simp only [s, ite_true, Bool.false_eq_true, ite_false] at res lo post outs
  · obtain ⟨rfl, res, a, b, d⟩ := res
    refine ⟨?_, a, b, fun b o => (d b o).imp_right (And.imp_left (wr b o))⟩
    obtain ⟨o, po, e, v⟩ | ⟨e, -⟩ := res
    case inr => cases e
    have := congrArg List.length (out_sizes fits e v)
    refine .inl ⟨_, post o (by simpa [lo] using this) po, ?_, by simp [st]⟩
    rw [outs, encode_word, List.map_append, ← e]
    simp [Sig.outCells, like'.1, s]
  · obtain ⟨res, a, b, d⟩ := res
    refine ⟨?_, a, b, fun b o => (d b o).imp_right (And.imp_left (wr b o))⟩
    obtain ⟨o, po, e, v⟩ | ⟨e, f, k⟩ := res
    · have := congrArg List.length (out_sizes fits e v)
      exact .inl ⟨_, post o (by simpa [lo] using this) po, by simpa [outs] using e, by simpa [st, like'.1, s] using v⟩
    · exact .inr ⟨e, fails f, sp _ k⟩

/-! ## The call that makes a key -/

include hO in
/-- The status is 0 and the key cleared, or the key has its tag. -/
theorem made {f j m args ins p} (ha : api (A.target cpu) (f ++ "_" ++ A.target cpu) μ) (fixed : μ.sig.params.all (!isFree ·) = true)
    (w : way μ.sig = .stores j n) (room : 4 ≤ n) (ad : μ.Admits B.P m args ins) (hp : args[j]? = some (.ptr p)) :
    ∃ r m' t, let v : Val := if μ.sig.status then .int r else .unset
      Runs A B f (.int cpu :: args) m v m' t ∧ (μ.sig.status = false → r = 1) ∧
      (if r = 0 then m'.read p n = .replicate n (.byte 0) else some (slice (m'.read p n) 0 4) = encode 4 (.int (tag A cpu))) ∧
      ((∃ outs, μ.post ins outs ∧ μ.sig.outCells m' args v = outs.map cells ∧ r < 2 ^ 64) ∨ r = 0 ∧ μ.fails ins) := by
  obtain ⟨_, pub⟩ := (hE B cpu f μ μ.sig hc ha (like_refl fixed)).1 (hO _ μ ha _ (like_refl fixed))
  dsimp only at pub
  rw [w] at pub
  obtain ⟨r, m', t, run, -, res, sl, -⟩ := pub m args ins args ad trivial (nulled_refl ..)
  refine ⟨r, m', t, by simpa [first] using run, fun s => by simp only [s] at res; exact res.1, ?_, ?_⟩
  · simp only [Seals] at sl
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at sl
    · obtain ⟨_, e, k⟩ := sl; cases hp.symm.trans e; exact k
    · exact (holds_iff hp room).1 sl
  · cases s : μ.sig.status <;> simp only [s, ite_true, Bool.false_eq_true, ite_false] at res ⊢
    · obtain ⟨rfl, (⟨o, a, b, -⟩ | ⟨e, -⟩), -⟩ := res
      · exact .inl ⟨o, a, b, by decide⟩
      · cases e
    · obtain ⟨⟨o, a, b, d⟩ | ⟨e, f, -⟩, -⟩ := res
      · simp only [s, ite_true] at d
        obtain ⟨_, lt, e⟩ := d
        cases e; exact .inl ⟨o, a, b, lt⟩
      · cases e; exact .inr ⟨rfl, f⟩

/-- The tag of a key prepared with `cpu`. -/
def Tagged (A : Arch) (cpu : Nat) (c : List Cell) : Prop := some (slice c 0 4) = encode 4 (.int (tag A cpu))

include hO in
theorem prepares {f k pub pre uses} (ha : api (A.target cpu) (f ++ "_" ++ A.target cpu) μ)
    (hg : μ.sig.params = [.buffer n 64 [] l [(0, n)] false, .input k 1 pub]) (st : μ.sig.status = true) (room : 4 ≤ n) (hk : 0 < k)
    (hpre : ∀ key, pre [key] → μ.pre [key]) (sure : ∀ key o, μ.post [key] o → ¬μ.fails [key])
    (cleared : ∀ key, μ.fails [key] ∨ (∃ o, μ.post [key] (o ++ [word 0])) → ∀ u ∈ uses, StandsFor A B (.replicate n (.byte 0)) key u)
    (tagged : ∀ key c parts r, 0 < r → r < 2 ^ 64 → μ.post [key] (parts ++ [word r]) → c.length = n → Tagged A cpu c → Inside n l →
      Carries c l parts → ∀ u ∈ uses, StandsFor A B c key u) :
    Prepares A B cpu f n k pre uses := by
  intro m p q key ⟨ld, fits, plain, cs, pr⟩
  have sh : (taking [.scratch n, .input k] pre).sig.params.map outline = μ.sig.params.map outline := by
    simp [taking, hg, outline, Param.scratch, Param.input]
  have fixed : μ.sig.params.all (!isFree ·) = true := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [hg, isFree, Param.input]
  have len : key.length = k := by simpa [taking, Sig.inSizes, Param.scratch, Param.input] using sizes_of fits cs
  obtain ⟨r, m', t, run, -, key', res⟩ := made hE hO hc (j := 0) ha fixed (by simp [way, hg, List.zipIdx_cons]) room
    ⟨ld, fits_outline sh fits, plain_outline sh plain, by rw [← cs]; simp [Sig.inCells, hg, taking, Param.scratch, Param.input], hpre _ pr⟩ rfl
  refine ⟨_, m', t, run, ?_⟩
  obtain ⟨o, po, e, lt⟩ | ⟨rfl, f⟩ := res
  case inr => exact key' ▸ cleared key (.inl f)
  simp only [Sig.outCells, hg, st, Param.input, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.map_nil,
    List.append_nil, ite_true, encode_word] at e
  obtain ⟨parts, last, rfl, e1, e2⟩ := List.map_eq_append_iff.1 e.symm
  obtain ⟨w, rfl, e3⟩ := List.map_eq_singleton_iff.1 e2
  cases cells_inj e3
  split at key'
  · subst r; exact key' ▸ cleared key (.inr ⟨_, po⟩)
  · have ins := inside_of (hO _ μ ha _ (like_refl fixed)) hg ld len (hpre _ pr) (sure _ _ po)
    exact tagged key _ parts r (by omega) lt po (by simp) key' ins ((spans_read ins ..).symm.trans e1.symm)

include hO in
theorem generates {f size k pub pre fails Pair uses} (ha : api (A.target cpu) (f ++ "_" ++ A.target cpu) μ)
    (hg : μ.sig.params = [.buffer size 1 [] [(0, size)] [] pub, .buffer n 64 [] l [(0, n)] false, .input k]) (room : 4 ≤ n) (hk : 0 < k)
    (hpre : ∀ ξ, pre [ξ] → μ.pre [ξ])
    (cleared : ∀ ξ, μ.sig.status = true → μ.fails [ξ] ∨ (∃ o, μ.post [ξ] (o ++ [word 0])) → fails [ξ])
    (tagged : ∀ m ξ pk parts r, B.P.Loaded m → ξ.length = k → 0 < r → r < 2 ^ 64 → parts.length = l.length →
      μ.post [ξ] (pk :: parts ++ if μ.sig.status then [word r] else []) → Inside n l ∧ ∃ sk, Pair ξ pk sk ∧
        ∀ c, c.length = n → Tagged A cpu c → Carries c l parts → ∀ u ∈ uses, StandsFor A B c sk u) :
    Generates A B cpu f size n k pre fails Pair uses := by
  intro m o p q ξ ⟨ld, fits, plain, cs, pr⟩
  have sh : (taking [.output size, .scratch n, .input k] pre).sig.params.map outline = μ.sig.params.map outline := by
    simp [taking, hg, outline, Param.scratch, Param.input, Param.output]
  have fixed : μ.sig.params.all (!isFree ·) = true := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [hg, isFree, Param.input]
  have len : ξ.length = k := by simpa [taking, Sig.inSizes, Param.scratch, Param.input, Param.output] using sizes_of fits cs
  obtain ⟨r, m', t, run, one, key', res⟩ := made hE hO hc (j := 1) ha fixed (by simp [way, hg, List.zipIdx_cons]) room
    ⟨ld, fits_outline sh fits, plain_outline sh plain,
      by rw [← cs]; simp [Sig.inCells, hg, taking, Param.scratch, Param.input, Param.output], hpre _ pr⟩ rfl
  refine ⟨_, m', t, run, ?_⟩
  have st (e : r = 0) : μ.sig.status = true := by cases s : μ.sig.status; have := one s; omega; rfl
  obtain ⟨outs, po, e, lt⟩ | ⟨rfl, f⟩ := res
  case inr => exact .inl ⟨by simp [st], cleared ξ (st rfl) (.inl f)⟩
  simp only [Sig.outCells, hg, Param.input, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.map_nil,
    List.append_nil, List.map_cons, List.cons_append, List.nil_append] at e
  obtain ⟨pk, outs, rfl, e0, e⟩ := List.map_eq_cons_iff.1 e.symm
  obtain ⟨parts, last, rfl, e1, e2⟩ := List.map_eq_append_iff.1 e
  obtain rfl : last = if μ.sig.status then [word r] else [] := by
    cases s : μ.sig.status <;> simp only [s, ite_true, Bool.false_eq_true, ite_false, encode_word] at e2 ⊢
    · simpa using e2
    · obtain ⟨w, rfl, e3⟩ := List.map_eq_singleton_iff.1 e2
      rw [cells_inj e3]
  split at key'
  · subst r
    simp only [st rfl, ite_true] at po ⊢
    exact .inl ⟨trivial, cleared ξ (st rfl) (.inr ⟨pk :: parts, po⟩)⟩
  · obtain ⟨ins, sk, pair, k⟩ := tagged m ξ pk parts r ld len (by omega) lt (by simpa using congrArg List.length e1) po
    exact .inr ⟨by split <;> simp [*], pk, sk, pair, e0.symm, k _ (by simp) key' ((spans_read ins ..).symm.trans e1.symm)⟩

omit hE hc in
theorem Carries.length {c parts} (h : Carries c l parts) : parts.length = l.length := by simpa using (congrArg List.length h).symm

end PQ.Api
