import Proof.Api.Runs
import Proof.Top.SoundEnds
/-! # From the contract of the function of a target to the public function -/
namespace PQ.Api
open NistP.Edge PQ.Top
open Spec.Keccak (little)

/-- A string of `n` bytes that is written or read. -/
def string (w : Bool) (n : Nat) : Param := .buffer n 1 (if w then [] else [(0, n)]) (if w then [(0, n)] else []) [] false

/-- What the row needs of the signature for a key without a known tag. -/
structure Shaped (r : Row) (g : Sig) : Prop where
  arity : g.params.length = r.arity
  way : way g = r.way
  key : ∀ j, r.way = .key j → ∃ n l, g.params[j]? = some (.buffer n 64 l [] [] false) ∧ 4 ≤ n

structure Good (r : Row) (μ : Meaning) : Prop extends Shaped r μ.sig where
  status : μ.sig.status = r.status
  flat : ∀ a ∈ μ.sig.params, ¬a matches .pointers ..
  small : r.status = true → ∀ i o, μ.pre i → μ.post i o → o.length = μ.sig.outSizes.length → little o.getLast! < 2 ^ 32
  sure : r.status = false → ∀ i, ¬μ.fails i
  state : ∀ j, r.way = .state j → ∃ i o, μ.sig.params[j]? = some (.buffer 220 8 i o [] false)
  stores : ∀ j n, r.way = .stores j n → 4 ≤ n ∧ (∃ l, μ.sig.params[j]? = some (.buffer n 64 [] l [(0, n)] false) ∧ ∀ s ∈ l, 4 ≤ s.1) ∧
    (r.status = true → ∀ i o o', μ.post i o → little o.getLast! = 0 → o'.getLast! = o.getLast! → μ.post i o')
  inside : ∀ j n, r.way = .stores j n → ∀ (i : Nat) k a x o y p, i ≠ j → μ.sig.params[i]? = some (.buffer k a x o y p) → ∀ s ∈ o, s.2 ≤ k
  strings : ∀ i ∈ r.strings, ∃ n w, μ.sig.params[i]? = some (string w n) ∧
    (∀ P m args ins, μ.Admits P m args ins → args[i + 1]? = some (.int n)) ∧
    ∃ k a x o y p, μ.sig.params[r.spare]? = some (.buffer k a x o y p) ∧ (w = true → o ++ y ≠ [])
  empty : ∀ i : Nat, μ.sig.params[i]? matches some (.buffer 0 ..) → i ∈ r.strings

theorem mem_zip {α β} {l : List α} {r : List β} {a b} : (a, b) ∈ l.zip r ↔ ∃ i : Nat, l[i]? = some a ∧ r[i]? = some b := by
  simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some]

theorem mapM_of {α β} {f : α → Option β} : ∀ {z : List α} {l : List β}, z.length = l.length →
    (∀ (i : Nat) a b, z[i]? = some a → l[i]? = some b → f a = some b) → z.mapM f = some l
  | [], [], _, _ => rfl
  | a :: z, b :: l, h, k => by
    simp [List.mapM_cons, k 0 a b rfl rfl, mapM_of (z := z) (l := l) (by simpa using h) fun i => k (i + 1)]

theorem short {m x A} {a : Param} (h : ¬a matches .pointers ..) (e : a.areas m x = some A) : A.length ≤ 1 := by
  cases a <;> cases x <;> simp_all [Param.areas] <;> (obtain ⟨-, rfl⟩ := e; simp)

theorem fits_of {g : Sig} {m args} (flat : ∀ a ∈ g.params, ¬a matches .pointers ..) (len : args.length = g.params.length) (A : Nat → List Area)
    (h : ∀ (i : Nat) a, g.params[i]? = some a → ∃ x, args[i]? = some x ∧ a.areas m x = some (A i) ∧
      ∀ b ∈ A i, m.ok b.at' b.size b.align = true ∧ (b.written = true → m.room b.at' b.size b.align = true))
    (k : ∀ i j, i < args.length → j < args.length → i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a.written = true →
      a.at'.apart a.size b.at' b.size = true) : g.Fits m args := by
  have get (i) (hi : i < args.length) := h i (g.params[i]'(len ▸ hi)) (by simp)
  refine ⟨len, (List.range args.length).map A, mapM_of (by simp [len]) fun i a b ha hb => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 ha
    obtain ⟨x, e1, e2, -⟩ := h i a.1 k1
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    cases k2.symm.trans e1; simpa using e2
  · simp only [List.mem_flatten, List.mem_map, List.mem_range] at ha
    obtain ⟨_, ⟨i, hi, rfl⟩, ha⟩ := ha
    obtain ⟨_, -, -, e⟩ := get i hi
    exact e a ha
  · refine List.pairwise_flatten.2 ⟨fun l hl => ?_, List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj c a ha b hb w => ?_)⟩
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      obtain ⟨_, -, e, -⟩ := get i hi
      have := short (flat _ (List.getElem_mem _)) e
      match A i, this with
      | [], _ => exact .nil
      | [_], _ => exact List.pairwise_singleton ..
    · rw [List.mem_range] at hi hj
      rcases Bool.or_eq_true_iff.1 w with w | w
      · exact k i j hi hj (by omega) a ha b hb w
      · exact apart_symm (k j i hj hi (by omega) b hb a ha w)

/-- The arguments differ only in pointers to empty strings. -/
def Same (g : Sig) (a b : List Val) : Prop :=
  a.length = b.length ∧ ∀ i : Nat, a[i]? = b[i]? ∨ ∃ w p q, g.params[i]? = some (string w 0) ∧ a[i]? = some (.ptr p) ∧ b[i]? = some (.ptr q)

namespace Same
variable {g : Sig} {a b : List Val} (h : Same g a b)
include h

theorem symm : Same g b a := ⟨h.1.symm, fun i => (h.2 i).imp .symm fun ⟨w, p, q, x, y, z⟩ => ⟨w, q, p, x, z, y⟩⟩

theorem flatMap {F : Param × Val → List (List Cell)} (k : ∀ w p q, F (string w 0, .ptr p) = F (string w 0, .ptr q)) :
    (g.params.zip a).flatMap F = (g.params.zip b).flatMap F :=
  flatMap_eq (by simp [h.1]) fun i x y hx hy => by
    obtain ⟨x1, x2⟩ := List.getElem?_zip_eq_some.1 hx
    obtain ⟨y1, y2⟩ := List.getElem?_zip_eq_some.1 hy
    obtain ⟨x, x'⟩ := x; obtain ⟨y, y'⟩ := y
    cases x1.symm.trans y1
    rcases h.2 i with e | ⟨w, p, q, e1, e2, e3⟩
    · cases x2.symm.trans (e.trans y2); rfl
    · cases x1.symm.trans e1; cases x2.symm.trans e2; cases y2.symm.trans e3; exact k ..

theorem inCells (m) : g.inCells m a = g.inCells m b := h.flatMap fun w _ _ => by cases w <;> rfl
theorem outCells (m v) : g.outCells m a v = g.outCells m b v := congrArg (· ++ _) (h.flatMap fun w _ _ => by cases w <;> rfl)

theorem mem {x p} (e : (x, Val.ptr p) ∈ g.params.zip a) : (x, Val.ptr p) ∈ g.params.zip b ∨ ∃ w, x = string w 0 := by
  obtain ⟨i, e1, e2⟩ := mem_zip.1 e
  rcases h.2 i with k | ⟨w, _, _, k, -⟩
  · exact .inl (mem_zip.2 ⟨i, e1, k ▸ e2⟩)
  · exact .inr ⟨w, Option.some.inj (e1.symm.trans k)⟩

theorem plain {m} (k : g.Plain m b) : g.Plain m a := fun n al i o j pub p e c hc => by
  rcases h.mem e with e | ⟨w, e⟩
  · exact k _ _ _ _ _ _ _ e c hc
  · cases e; omega

theorem spared {m m'} (k : g.Spared b m m') : g.Spared a m m' := fun n al i o p e ho c hc => by
  rcases h.mem e with e | ⟨w, e⟩
  · exact k _ _ _ _ _ e ho c hc
  · cases e; omega

theorem writes {c o} : g.Writes a c o → g.Writes b c o := fun ⟨n, al, i, l, j, pub, p, s, e, hs, k⟩ => by
  rcases h.mem e with e | ⟨w, e⟩
  · exact ⟨n, al, i, l, j, pub, p, s, e, hs, k⟩
  · cases e; cases w <;> simp at hs; subst hs; dsimp only at k; omega

end Same

theorem Same.gives {μ : Meaning} {a b m ins v m'} (h : Same μ.sig a b) (k : μ.Gives m a ins v m') : μ.Gives m b ins v m' :=
  ⟨k.1.imp (fun ⟨o, x, y, z⟩ => ⟨o, x, h.outCells m' v ▸ y, z⟩) fun ⟨x, y, z⟩ => ⟨x, y, h.symm.spared z⟩, k.2.1, k.2.2.1,
    fun c o => (k.2.2.2 c o).imp_right fun ⟨x, y⟩ => ⟨h.writes x, y⟩⟩

theorem ok_part {m : Mem} {p n a k} (h : m.ok p n a = true) (hk : k ≤ n) : m.ok p k 1 = true := by
  rw [Mem.ok_iff] at h ⊢
  exact ⟨h.1, h.2.1, by omega, h.2.2.2.1, Mem.aligned_one _ _ _ h.1⟩

theorem room_part {m : Mem} {p n a k} (h : m.room p n a = true) (hk : k ≤ n) : m.room p k 1 = true := by
  rw [Mem.room_iff] at h ⊢; exact ⟨ok_part h.1 hk, h.2⟩

theorem room_form {m m' : Mem} (h : ∀ b, form m' b = form m b) (p n a) : m'.room p n a = m.room p n a := by
  have := h p.blk
  unfold form at this
  unfold Mem.room Mem.ok
  cases e : m[p.blk]? <;> cases e' : m'[p.blk]? <;> simp_all [Block.aligned]

theorem Nulled.get {g : Sig} {args args'} {i : Nat} {n a x o y p} (h : Nulled g args args') (e : g.params[i]? = some (.buffer n a x o y p)) (hn : 0 < n) :
    args'[i]? = args[i]? := (h.2 i).resolve_right fun k => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [e] at k

theorem Nulled.set {g : Sig} {m args args'} (h : Nulled g args args') (fit : g.Fits m args) : .unset ∉ args' := fun k => by
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 k
  obtain ⟨len, A, hA, -⟩ := fits_get fit
  have hi : i < g.params.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := h.1; omega
  rcases h.2 i with c | c
  · obtain ⟨x, e1, e2, -⟩ := hA i g.params[i] (by simp)
    cases e1.symm.trans (c.symm.trans e)
    cases hp : g.params[i] <;> simp [hp, Param.areas] at e2
  · cases e.symm.trans c.1

theorem fits_buffer {g : Sig} {m args} {i : Nat} {n a x o y pub} (fit : g.Fits m args) (e : g.params[i]? = some (.buffer n a x o y pub)) :
    ∃ p, args[i]? = some (.ptr p) ∧ m.ok p n a = true ∧ (o ++ y ≠ [] → m.room p n a = true ∧
      ∀ (j : Nat) k a x o y pub q, j ≠ i → g.params[j]? = some (.buffer k a x o y pub) → args[j]? = some (.ptr q) → p.apart n q k = true) := by
  obtain ⟨len, A, hA, ap⟩ := fits_get fit
  obtain ⟨v, e1, e2, e3⟩ := hA i _ e
  obtain ⟨p, rfl, e4⟩ := areas_buffer e2
  have := e3 _ (e4 ▸ List.mem_singleton_self _)
  refine ⟨p, e1, this.1, fun w => ⟨this.2 (by simpa using w), fun j k _ _ _ _ _ q ne f1 f2 => ?_⟩⟩
  obtain ⟨u, g1, g2, -⟩ := hA j _ f1
  cases g1.symm.trans f2
  obtain ⟨_, c, g4⟩ := areas_buffer g2
  cases c
  exact ap i j (List.getElem?_eq_some_iff.1 e1).1 (List.getElem?_eq_some_iff.1 g1).1 ne.symm _ (e4 ▸ List.mem_singleton_self _) _
    (g4 ▸ List.mem_singleton_self _) (by simpa using w)

variable {text : Program} {arm : Bool} {r : Row} {μ : Meaning}

/-- Where the target's arguments differ from those of the call, an empty string is replaced by the spare argument. -/
theorem inner_get (h : Has text arm r) (G : Good r μ) {P m args ins args'} (ad : μ.Admits P m args ins) (nu : Nulled μ.sig args args') (i : Nat) :
    (r.inner args')[i]? = args[i]? ∨ i ∈ r.strings ∧ (∃ w, μ.sig.params[i]? = some (string w 0)) ∧ (r.inner args')[i]? = args[r.spare]? := by
  have len : args.length = r.arity := ad.2.1.1.trans G.arity
  have len' := nu.1
  have same {j} (hj : j ∉ r.strings) : args'[j]? = args[j]? := (nu.2 j).resolve_right fun k => hj (G.empty j k.2)
  by_cases hi : i < r.arity
  case neg => exact .inl (by rw [List.getElem?_eq_none (by simp [Row.inner]; omega), List.getElem?_eq_none (by omega)])
  simp only [Row.inner, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  split
  · rename_i c
    obtain ⟨n, w, e, k, -⟩ := G.strings i c.1
    obtain ⟨-, a, b, d⟩ := h.strings i c.1
    have := (same b).trans (k _ _ _ _ ad)
    obtain rfl : n = 0 := by simpa [this] using c.2
    exact .inr ⟨c.1, ⟨w, e⟩, by rw [← same d]; simp [show r.spare < args'.length by omega]⟩
  · rename_i c
    refine .inl (.trans (by simp [show i < args'.length by omega]) ((nu.2 i).resolve_right fun k => c ⟨G.empty i k.2, ?_⟩))
    obtain ⟨n, w, e, k', -⟩ := G.strings i (G.empty i k.2)
    have := (same (h.strings i (G.empty i k.2)).2.2.1).trans (k' _ _ _ _ ad)
    obtain rfl : n = 0 := by cases n <;> simp_all [string]
    simp [this]

theorem inner_admits (h : Has text arm r) (G : Good r μ) {P m args ins args'} (ad : μ.Admits P m args ins) (nu : Nulled μ.sig args args') :
    Same μ.sig (r.inner args') args ∧ μ.Admits P m (r.inner args') ins := by
  have len : (r.inner args').length = args.length := by simp [Row.inner, ad.2.1.1, G.arity]
  have get := inner_get h G ad nu
  have same : Same μ.sig (r.inner args') args := ⟨len, fun i => (get i).imp_right fun ⟨hi, ⟨w, e⟩, k⟩ => by
    obtain ⟨_, _, -, -, _, _, _, _, _, _, e', -⟩ := G.strings i hi
    obtain ⟨p, x, -⟩ := fits_buffer ad.2.1 e
    obtain ⟨q, y, -⟩ := fits_buffer ad.2.1 e'
    exact ⟨w, q, p, e, k.trans y, x⟩⟩
  refine ⟨same, ad.1, ?_, same.plain ad.2.2.1, (same.inCells m).trans ad.2.2.2.1, ad.2.2.2.2⟩
  obtain ⟨len0, A, hA, ap⟩ := fits_get ad.2.1
  -- each area of the new arguments is an old one, or an empty one at the start of the spare area
  have new (i : Nat) (a : Param) (e : μ.sig.params[i]? = some a) : ∃ x l, (r.inner args')[i]? = some x ∧ a.areas m x = some l ∧ (l = A i ∨
      ∃ s w, A r.spare = [s] ∧ r.spare < args.length ∧ l = [⟨s.at', 0, 1, w⟩] ∧ (w = true → s.written = true)) := by
    rcases get i with k | ⟨hi, ⟨w, e0⟩, k⟩
    · obtain ⟨x, e1, e2, -⟩ := hA i a e
      exact ⟨x, _, k.trans e1, e2, .inl rfl⟩
    · obtain ⟨_, w', e1, -, _, _, _, _, _, _, e', hw⟩ := G.strings i hi
      obtain ⟨x, e2, e3, -⟩ := hA _ _ e'
      obtain ⟨q, rfl, e4⟩ := areas_buffer e3
      cases e.symm.trans e0
      refine ⟨_, _, k.trans e2, rfl, .inr ⟨_, _, e4, (List.getElem?_eq_some_iff.1 e2).1, rfl, fun c => ?_⟩⟩
      have := Option.some.inj (e0.symm.trans e1)
      cases w <;> cases w' <;> simp_all [string]
  have good (i) (hi : i < args.length) : ∀ b ∈ A i, _ := let ⟨_, _, _, k⟩ := hA i (μ.sig.params[i]'(len0 ▸ hi)) (by simp); k
  classical
  let A' (i : Nat) : List Area := (μ.sig.params[i]?.bind fun a => (r.inner args')[i]?.bind (a.areas m)).getD []
  have new' (i) (hi : i < args.length) : A' i = A i ∨
      ∃ s w, A r.spare = [s] ∧ r.spare < args.length ∧ A' i = [⟨s.at', 0, 1, w⟩] ∧ (w = true → s.written = true) := by
    have e : μ.sig.params[i]? = some (μ.sig.params[i]'(len0 ▸ hi)) := by simp
    obtain ⟨x, l, e1, e2, k⟩ := new i _ e
    simpa only [A', e, e1, e2, Option.bind_some, Option.getD_some] using k
  refine fits_of G.flat (len.trans len0) A' (fun i a e => ?_) fun i j hi hj ne a ha b hb w => ?_
  · obtain ⟨x, l, e1, e2, -⟩ := new i a e
    have hi : i < args.length := len0 ▸ (List.getElem?_eq_some_iff.1 e).1
    refine ⟨x, e1, by simp only [A', e, e1, e2, Option.bind_some, Option.getD_some], fun b hb => ?_⟩
    rcases new' i hi with k | ⟨s, w, k1, k2, k3, k4⟩
    · exact good i hi b (k ▸ hb)
    · have := good _ k2 s (k1 ▸ List.mem_singleton_self _)
      cases List.mem_singleton.1 (k3 ▸ hb)
      exact ⟨ok_part this.1 (Nat.zero_le _), fun c => room_part (this.2 (k4 c)) (Nat.zero_le _)⟩
  · rw [len] at hi hj
    have zero {p q : Ptr} {n k} (h : p.apart n q k = true) : p.apart 0 q k = true := by
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h ⊢; omega
    have self {p : Ptr} {k} : p.apart 0 p k = true := by simp [Ptr.apart]
    rcases new' i hi with k | ⟨s, u, k1, k2, k3, k4⟩ <;> rcases new' j hj with k' | ⟨s', u', k1', k2', k3', -⟩
    · exact ap i j hi hj ne a (k ▸ ha) b (k' ▸ hb) w
    · cases List.mem_singleton.1 (k3' ▸ hb)
      by_cases c : i = r.spare
      · rw [k, c, k1'] at ha; cases List.mem_singleton.1 ha; exact apart_symm self
      · exact apart_symm (zero (apart_symm (ap i _ hi k2' c a (k ▸ ha) s' (k1' ▸ List.mem_singleton_self _) w)))
    · cases List.mem_singleton.1 (k3 ▸ ha)
      by_cases c : r.spare = j
      · rw [k', ← c, k1] at hb; cases List.mem_singleton.1 hb; exact self
      · exact zero (ap _ j k2 hj c s (k1 ▸ List.mem_singleton_self _) b (k' ▸ hb) (k4 w))
    · cases List.mem_singleton.1 (k3 ▸ ha); cases List.mem_singleton.1 (k3' ▸ hb); cases k1.symm.trans k1'; exact self

theorem cells_of : ∀ {c : List Cell}, (∀ x ∈ c, ∃ b, x = .byte b) → ∃ b, c = cells b
  | [], _ => ⟨[], rfl⟩
  | _ :: _, h => let ⟨b, e⟩ := h _ (List.mem_cons_self ..); let ⟨l, k⟩ := cells_of fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨b.toBitVec :: l, by rw [e, k]; rfl⟩

theorem all_cells : ∀ {L : List (List Cell)}, (∀ c ∈ L, ∃ b, c = cells b) → ∃ o : List Bytes, L = o.map cells
  | [], _ => ⟨[], rfl⟩
  | _ :: _, h => let ⟨b, e⟩ := h _ (List.mem_cons_self ..); let ⟨l, k⟩ := all_cells fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨b :: l, by rw [e, k]; rfl⟩

theorem last_out {g : Sig} {m args v} {o : List Bytes} (s : g.status = true) (e : g.outCells m args v = o.map cells) :
    cells o.getLast! = (encode 8 v).getD [] := by
  have := congrArg List.getLast? e
  simp only [Sig.outCells, s, ite_true, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.getLast?_map] at this
  cases k : o.getLast? <;> simp_all [List.getLast!_eq_getLast?_getD]

theorem out_count {g : Sig} {m m' args v} {o : List Bytes} (fit : g.Fits m args) (e : g.outCells m' args v = o.map cells) :
    o.length = g.outSizes.length := by
  obtain ⟨len, A, hA, -⟩ := fits_get fit
  have : o.map (fun _ => ()) = g.outSizes.map fun _ => () := by
    rw [show o.map (fun _ => ()) = (o.map cells).map fun _ => () by simp, ← e]
    simp only [Sig.outCells, Sig.outSizes, List.map_append, List.map_flatMap]
    congr 1
    · refine flatMap_eq (by simp [len]) fun i a b ha hb => ?_
      obtain ⟨b', x⟩ := a
      obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 ha
      obtain rfl : b = b' := Option.some.inj (hb.symm.trans k1)
      obtain ⟨y, k3, k4, -⟩ := hA i b hb
      cases k2.symm.trans k3
      cases b <;> cases x <;> simp_all [Param.areas, Function.comp_def]
    · split <;> rfl
  simpa using congrArg List.length this

theorem number_little : ∀ b : Bytes, number (cells b) = some (little b)
  | [] => rfl
  | x :: b => by simp only [cells, List.map_cons, number] at *; rw [← cells, number_little b]; rfl

theorem little_of {b : Bytes} {n} (e : cells b = (encode 8 (.int n)).getD []) (h : n < 2 ^ 64) : little b = n := by
  have := number_little b
  rw [e, encode_int, Option.getD_some, number_bytes, unle_le] at this
  rw [← Option.some.inj this]; exact Nat.mod_eq_of_lt h

/-- The contract still holds after the tag or zeros are written to the key. -/
theorem Good.sealed (G : Good r μ) {m args ins v m0 j n p res A cpu} (fit : μ.sig.Fits m args) (w : r.way = .stores j n) (e : args[j]? = some (.ptr p))
    (k : μ.Gives m args ins v m0) (hv : if r.status then v = .int res else v = .unset ∧ res = 1) :
    let m1 := m0.write p (if res = 0 then .replicate n (.byte 0) else bytes (le 4 (tag A cpu)))
    μ.Gives m args ins v m1 ∧ Seals A cpu m1 args res (.stores j n) := by
  intro m1
  obtain ⟨hn, ⟨l, key, free⟩, zero⟩ := G.stores j n w
  obtain ⟨_, e', -, hp⟩ := fits_buffer fit key
  cases e.symm.trans e'
  obtain ⟨room, ap⟩ := hp (by simp)
  have ext : p.off + n ≤ m0.extent p.blk := by
    have := (Mem.ok_iff ..).1 ((Mem.room_iff ..).1 ((room_form k.2.2.1 ..).trans room)).1; omega
  have cell (b o) : m1.cell b o = m0.cell b o ∨ (b = p.blk ∧ p.off ≤ o ∧ o < p.off + n) ∧ ∃ x, m1.cell b o = .byte x := by
    obtain ⟨x, e, len⟩ : ∃ x, m1 = m0.write p (bytes x) ∧ x.length ≤ n := by
      simp only [m1]; split
      · exact ⟨.replicate n 0, by rw [bytes_replicate], by simp⟩
      · exact ⟨_, rfl, by simpa [le] using hn⟩
    rw [e, Mem.cell_write]
    split
    · rename_i c
      simp only [bytes, List.length_map] at c
      exact .inr ⟨by omega, x[o - p.off]'c.2.2.1, by simp [List.getD_eq_getElem?_getD, bytes, c.2.2.1]⟩
    · exact .inl rfl
  refine ⟨⟨?_, by simp [m1, k.2.1], fun b => (Mem.shape_write ..).trans (k.2.2.1 b), fun b o => ?_⟩, ?_⟩
  · rcases k.1 with ⟨outs, post, eo, val⟩ | ⟨v0, fl, sp⟩
    · by_cases z : res = 0
      · have st : r.status = true := by cases c : r.status <;> simp_all
        obtain rfl : v = .int 0 := by simpa [st, z] using hv
        obtain ⟨o', eo'⟩ : ∃ o' : List Bytes, μ.sig.outCells m1 args (.int 0) = o'.map cells := all_cells fun c hc => by
          have old (c) (hc : c ∈ μ.sig.outCells m0 args (.int 0)) : ∀ x ∈ c, ∃ b, x = .byte b := by
            obtain ⟨b, -, rfl⟩ := List.mem_map.1 (eo ▸ hc)
            exact fun x hx => let ⟨y, _, e⟩ := List.mem_map.1 hx; ⟨_, e.symm⟩
          refine cells_of ?_
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨⟨a, x⟩, hx, hc⟩ := List.mem_flatMap.1 hc
            cases a <;> cases x <;> simp only [List.not_mem_nil, List.mem_map] at hc
            obtain ⟨s, hs, rfl⟩ := hc
            intro y hy
            obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
            rcases cell _ _ with c | c
            · exact c ▸ old _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hx, List.mem_map.2 ⟨s, hs, rfl⟩⟩)) _ (List.mem_map.2 ⟨t, ht, rfl⟩)
            · exact c.2
          · exact old c (List.mem_append_right _ hc)
        have a := last_out (G.status.trans st) eo
        exact .inl ⟨o', zero st _ _ _ post (little_of a (by omega)) (cells_inj ((last_out (G.status.trans st) eo').trans a.symm)), eo', val⟩
      · refine .inl ⟨outs, post, .trans (congrArg (· ++ _) (flatMap_eq rfl fun i x y hx hy => ?_)) eo, val⟩
        cases hx.symm.trans hy
        obtain ⟨a, x⟩ := x
        obtain ⟨x1, x2⟩ := List.getElem?_zip_eq_some.1 hx
        cases a <;> cases x <;> try rfl
        refine List.map_congr_left fun s hs => List.map_congr_left fun t ht => (Mem.cell_write ..).trans (ite_eq_right ?_)
        simp only [z, ite_false, plus, bytes, le, List.length_map, List.length_range, List.mem_range] at ht ⊢
        by_cases c : i = j
        · subst c; cases x1.symm.trans key; cases x2.symm.trans e; have := free s hs; omega
        · have := ap i _ _ _ _ _ _ _ c x1 x2
          have := G.inside j n w i _ _ _ _ _ _ c x1 s hs
          simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at *; omega
    · refine .inr ⟨v0, fl, fun n' a i o q hq ho t ht => ?_⟩
      obtain ⟨i', x1, x2⟩ := mem_zip.1 hq
      have := ap i' _ _ _ _ _ _ _ (fun c => by subst c; cases x1.symm.trans key) x1 x2
      rcases cell q.blk (q.off + t) with c | c
      · exact c ▸ sp _ _ _ _ _ hq ho t ht
      · simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this; omega
  · rcases cell b o with c | ⟨c, x⟩
    · exact c ▸ k.2.2.2 b o
    · exact .inr ⟨⟨_, _, _, _, _, _, p, (0, n), mem_zip.2 ⟨j, key, e⟩, by simp, c⟩, .inr x⟩
  · simp only [Seals, m1]
    split
    · exact ⟨p, e, by rw [Mem.read_write_in _ _ _ _ _ rfl (Nat.le_refl _) (by simp) (by simpa using ext)]; simp⟩
    · exact ⟨p, e, by
        rw [Mem.read_write_in _ p (plus p 0) _ _ rfl (Nat.le_refl _) (by simp [plus, bytes, le]) (by simp [bytes, le]; omega), encode_int]
        simp only [plus, Nat.add_zero, Nat.sub_self, List.drop_zero]
        rw [List.take_of_length_le (by simp [bytes, le])]⟩

theorem refuses_of (h : Has text arm r) {g} (G : Shaped r g) (B) : Refuses (arch arm text) B r.name g := by
  refine ⟨r.refusing arm, fun j m args args' c w fit nu tag hc no => ?_⟩
  have w := G.way.symm.trans w
  obtain ⟨n, l, key, hn⟩ := G.key j w
  have same := nu.get key (by omega)
  obtain ⟨p, e, ok, -⟩ := fits_buffer fit key
  refine h.refuses B w (nu.1.trans (fit.1.trans G.arity)) (nu.set fit) (by simpa only [Holds, same] using tag) hc no ?_
  rw [w]; intro q e'; cases e.symm.trans (same.symm.trans e'); exact ok_part ok hn

theorem public_of (h : Has text arm r) (G : Good r μ) {cpu} (hc : cpu < 2 ^ 32) {B : Below}
    (s : B.Serves (r.name ++ "_" ++ (arch arm text).target cpu) μ) : Public (arch arm text) B cpu r.name μ := by
  obtain ⟨shown, s⟩ := s
  obtain ⟨before, after, hb, ha, run⟩ := h.runs hc B.mode
  refine ⟨fun n a x res => (after n a res).map B.view ++ shown n (r.inner a) x ++
    (.call (r.name ++ "_" ++ (arch arm text).target cpu) (r.inner a) :: before n a).map B.view, fun m args ins args' ad finds nu => ?_⟩
  obtain ⟨same, ad'⟩ := inner_admits h G ad nu
  obtain ⟨v, m0, l0, ev, tr, k⟩ := s m _ ins ad'.1 ad'.2.1 ad'.2.2.1 ad'.2.2.2.1 ad'.2.2.2.2
  have k : μ.Gives m args ins v m0 := same.gives k
  obtain ⟨res, hv, small⟩ : ∃ res, (if r.status then v = .int res else v = .unset ∧ res = 1) ∧ res < 2 ^ 32 := by
    rcases k.1 with ⟨outs, post, eo, val⟩ | ⟨v0, fl, -⟩ <;> cases st : r.status
    · exact ⟨1, by simpa [G.status, st] using val, by omega⟩
    · obtain ⟨n, hn, rfl⟩ : ∃ n, n < 2 ^ 64 ∧ v = .int n := by simpa [G.status, st] using val
      exact ⟨n, rfl, little_of (last_out (G.status.trans st) eo) hn ▸ G.small st _ _ ad.2.2.2.2 post (out_count ad.2.1 eo)⟩
    · exact absurd fl (G.sure st _)
    · exact ⟨0, v0, by omega⟩
  rw [G.way] at finds ⊢
  have reads : Finds (arch arm text) cpu m args' r.way ∧ Readable m args' r.way := by
    cases w : r.way with
    | key j =>
      obtain ⟨n, l, key, hn⟩ := G.key j w
      have e := nu.get key (by omega)
      obtain ⟨p, e', ok, -⟩ := fits_buffer ad.2.1 key
      exact ⟨by simpa only [w, Finds, Holds, e] using finds, fun q c => by cases e'.symm.trans (e.symm.trans c); exact ok_part ok hn⟩
    | state j =>
      obtain ⟨n, l, key⟩ := G.state j w
      have e := nu.get key (by omega)
      obtain ⟨p, e', ok, -⟩ := fits_buffer ad.2.1 key
      exact ⟨by simpa only [w, Finds, Holds, e] using finds, fun q c => by cases e'.symm.trans (e.symm.trans c); exact ok⟩
    | _ => exact ⟨trivial, trivial⟩
  have key j n (w : r.way = .stores j n) : ∃ p, args[j]? = some (.ptr p) ∧ args'[j]? = some (.ptr p) ∧ m0.room p n 1 = true ∧ 4 ≤ n := by
    obtain ⟨hn, ⟨l, key, -⟩, -⟩ := G.stores j n w
    obtain ⟨p, e, -, hp⟩ := fits_buffer ad.2.1 key
    exact ⟨p, e, (nu.get key (by omega)).trans e, (room_form k.2.2.1 ..).trans (room_part (hp (by simp)).1 (Nat.le_refl _)), hn⟩
  have sealed : let m1 := r.sealed (tag (arch arm text) cpu) res args' m0
      μ.Gives m args ins v m1 ∧ Seals (arch arm text) cpu m1 args res r.way := by
    dsimp only
    cases w : r.way with
    | stores j n =>
      obtain ⟨p, e, e', -⟩ := key j n w
      simpa only [Row.sealed, w, List.getElem!_eq_getElem?_getD, e', Option.getD_some] using G.sealed ad.2.1 w e k hv
    | _ => exact ⟨by simpa only [Row.sealed, w] using k, trivial⟩
  have old : Old m.size args' r.way := by
    have := reads.2
    cases w : r.way <;> simp only [w, Old, Readable] at this ⊢
    case stores j n => obtain ⟨p, -, e, ok, -⟩ := key j n w; intro q c; cases e.symm.trans c; exact k.2.1 ▸ blk_lt (ok_of_room ok)
    all_goals exact fun p e => blk_lt (this p e)
  obtain ⟨-, e, he, name, kib⟩ := h.cleared
  rw [G.status]
  refine ⟨res, _, _, run B m args' v m0 l0 res rfl (nu.1.trans (ad.2.1.1.trans G.arity)) (nu.set ad.2.1) (fun i hi => ?_) reads.1 reads.2 ev k.2.1
    (by cases st : r.status <;> simp_all) fun j n w => let ⟨p, _, e⟩ := key j n w; ⟨p, e⟩, by simp [tr], ?_, sealed.2, _, v, m0, l0, _, _, e, he, name, ev, rfl, hb _ _ old, kib ▸ ha _ _ _ old⟩
  · obtain ⟨n, -, -, e, -⟩ := G.strings i hi
    exact ⟨n, ((nu.2 _).resolve_right fun c => (h.strings i hi).2.2.1 (G.empty _ c.2)).trans (e _ _ _ _ ad)⟩
  · cases st : r.status <;> simp_all

end PQ.Api
