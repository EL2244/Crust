import NistP.Small.Aeneas.Portable.Wp
/-! # What a symbolic state says of the memory -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp
open NistP.SmallBase NistP.SmallBase.Trace

theorem opt_eq {α} (x : Option α) : (opt x : Option α) = x := by cases x <;> rfl
theorem must_some {c : Bool} {u} : (must c : Option Unit) = some u ↔ c = true := by cases c <;> simp [must]

theorem put_length {α} {l z : List α} {d} (h : d + z.length ≤ l.length) : (put l d z).length = l.length := by simp [put]; omega
theorem put_get {α} {l z : List α} {d} (h : d + z.length ≤ l.length) (c) : (put l d z)[c]? = if d ≤ c ∧ c < d + z.length then z[c - d]? else l[c]? := by
  simp only [put, List.getElem?_append, List.length_append, List.length_take, List.getElem?_take, List.getElem?_drop, show min d l.length = d by omega]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem seg_get {α} (l : List α) (a n c) : (seg l a n)[c]? = if c < n then l[a + c]? else none := by simp [seg, List.getElem?_take]
theorem seg_congr {α} {l l' : List α} {a n} (h : ∀ c, a ≤ c → c < a + n → l'[c]? = l[c]?) : seg l' a n = seg l a n :=
  List.ext_getElem? fun c => by rw [seg_get, seg_get]; split; exacts [h _ (by omega) (by omega), rfl]
theorem seg_written {α} {l z : List α} {d} (h : d + z.length ≤ l.length) : seg (put l d z) d z.length = z :=
  List.ext_getElem? fun c => by rw [seg_get, put_get h]; split <;> simp_all
theorem put_off {α} {l z : List α} {d} (h : d + z.length ≤ l.length) {c} (o : c < d ∨ d + z.length ≤ c) : (put l d z)[c]? = l[c]? := by
  rw [put_get h, if_neg (by omega)]
theorem put_append {α} {l y z : List α} {d} (h : d + (y ++ z).length ≤ l.length) : put l d (y ++ z) = put (put l d y) (d + y.length) z := by
  rw [List.length_append] at h
  refine List.ext_getElem? fun c => ?_
  rw [put_get (by simpa using h), put_get (by rw [put_length (by omega)]; omega), put_get (by omega), List.getElem?_append, List.length_append]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem mem_length (m : machine.Memory) : m.val.length = 7704 := m.property
theorem digitOf_congr {l l' : List U64} {i} (h : l'[250 + i / 4]? = l[250 + i / 4]?) : digitOf l' i = digitOf l i := by simp [digitOf, h]

theorem To.append {s : St} {d y z Q} (h : To s d y fun s' => To s' (d + y.length) z Q) : To s d (y ++ z) Q := by
  have l := mem_length s.m
  obtain ⟨a, b⟩ := h.2 (.from (put s.m.val d y) (by rw [put_length (by rw [l]; exact h.1)]; exact l)) (by simp)
  refine ⟨by rw [List.length_append]; omega, fun m' e => b m' ?_⟩
  simp only [e, Std.Array.from_val]; exact put_append (by rw [List.length_append]; omega)
theorem To.mono {s : St} {d z} {P Q : St → Prop} (h : To s d z P) (k : ∀ s, P s → Q s) : To s d z Q := ⟨h.1, fun m e => k _ (h.2 m e)⟩

variable {C : Curve} (X : Format C.p) (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (E : Env) (m0 : List U64) (G : Prop)
local notation "ev" => DT.eval (ideal C R) ι ρ

def Bad (x : DT × DT) : Prop := ∀ a b, ev x.1 = [a] → ev x.2 = [b] → ¬ (0 < a ∧ a < b)
def Met (n : List (String × List DT)) : Prop := ∀ x ∈ n, (ideal C R).pre x.1 (x.2.map ev)

/-- Words on which get ends -/
def Loose (l : List Isa.W) : Prop := (∃ v, X.rep 7 l v) ∨ l.length = 6
def Holding (c : ℕ) (l : List Isa.W) (q : Poly) : Prop := if c ≤ 14 then ∃ v, X.rep c l v ∧ (G → v = q.eval ρ) else Loose X l ∧ (G → X.rep 0 l (q.eval ρ))

/-- Bounds, masks and refusals hold in any case, and values if G does. -/
structure Rel (σ : Sym) (s : St) : Prop where
  el : ∀ a c q, σ.cell E a = some (c, q) → Holding X ρ G c (wl (seg s.m.val a E.L)) q
  nm : ∀ a x, σ.num a = some x → (x.sure ∨ G → ev x.d = [num (seg s.m.val a 9)]) ∧ (x.small → num (seg s.m.val a 9) < C.p)
  dg : ∀ i d, i < 216 → σ.dg.get i = some d → G ∨ d = nought → ev d = [digitOf s.m.val i]
  len : s.out.length = E.out
  out : ∀ j d, σ.out.get j = some d → (G → ev d = [(s.out.val[j]!).val]) ∧ (∀ x ∈ σ.zeroed, Bad R ι ρ x → (s.out.val[j]!).val = 0) ∧ j < E.out
  mask : s.ok.val = 0 ∨ s.ok.val = ones
  ok : G → ev σ.ok = [s.ok.val]
  passed : ∀ x ∈ σ.passed, Bad R ι ρ x → s.ok.val = 0
  kept : ∀ r ∈ E.kept, ∀ c, r.1 ≤ c → c < r.2 → s.m.val[c]? = m0[c]?

variable {X R ι ρ E m0 G} {σ σ' : Sym} {s : St}

theorem Rel.need (h : Rel X R ι ρ E m0 G σ s) (f l) : Rel X R ι ρ E m0 G (σ.need f l) s := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

theorem isEl_iff {a} : isEl E a ↔ (504 ≤ a ∧ a + E.L ≤ 7704) ∧ (a - 504) % E.L = 0 := by simp [isEl]
theorem isNm_iff {a} : isNm a ↔ a < 250 ∧ a % 10 = 0 := by simp [isNm]
theorem elem_is {a x} (e : σ.cell E a = some x) : isEl E a ∧ σ.el.get a = some x := by unfold Sym.cell at e; split at e <;> simp_all
theorem firm {a x k} (e : σ.elem E a k = some x) : σ.cell E a = some x ∧ x.1 ≤ k := by simpa [Sym.elem] using e
theorem Rel.firm (h : Rel X R ι ρ E m0 G σ s) {a x k} (e : σ.elem E a k = some x) (hk : k ≤ 14 := by decide) : ∃ v, X.rep x.1 (wl (seg s.m.val a E.L)) v ∧ (G → v = x.2.eval ρ) :=
  (if_pos ((Port.firm e).2.trans hk)).mp (h.el a x.1 x.2 (Port.firm e).1)
theorem num_is {a x} (e : σ.num a = some x) : isNm a ∧ σ.nm.get (a / 10) = some x := by unfold Sym.num at e; split at e <;> simp_all

theorem apart {a d} (x : isEl E a) (y : isEl E d) (n : a ≠ d) : a + E.L ≤ d ∨ d + E.L ≤ a := by
  rw [isEl_iff] at x y
  obtain ⟨i, hi⟩ := Nat.dvd_of_mod_eq_zero x.2
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero y.2
  rcases Nat.lt_trichotomy i j with c | rfl | c
  · have := Nat.mul_le_mul_left E.L (show i + 1 ≤ j from c); rw [Nat.mul_succ] at this; omega
  · omega
  · have := Nat.mul_le_mul_left E.L (show j + 1 ≤ i from c); rw [Nat.mul_succ] at this; omega

theorem Rel.kept_put (h : Rel X R ι ρ E m0 G σ s) {d} {z : List U64} (b : d + z.length ≤ 7704) (f : free E d z.length) :
    ∀ r ∈ E.kept, ∀ c, r.1 ≤ c → c < r.2 → (put s.m.val d z)[c]? = m0[c]? := fun r hr c a1 a2 => by
  have := List.all_eq_true.1 f r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rw [put_off (by rw [mem_length]; exact b) (by omega), h.kept r hr c a1 a2]

theorem Rel.putAny (h : Rel X R ι ρ E m0 G σ s) {d c q} {z : List U64} (e : σ.putEl E d c q = some σ') (l : z.length = E.L) (r : Holding X ρ G c (wl z) q) :
    To s d z (Rel X R ι ρ E m0 G σ') := by
  unfold Sym.putEl at e
  split at e <;> cases e
  rename_i k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  have i := isEl_iff.1 k.1.1
  have b : d + z.length ≤ s.m.val.length := by rw [mem_length]; omega
  refine ⟨by omega, fun m' em => ⟨fun a c' q' ea => ?_, fun a x ea => ?_, fun j x hj ea => ?_, h.len, h.out, h.mask, h.ok, h.passed, em ▸ h.kept_put (by omega) (l ▸ k.1.2)⟩⟩
  · obtain ⟨ia, ga⟩ := elem_is ea
    simp only [Isa.Sym.Trie.get_set] at ga
    split at ga
    · cases ga; subst a; rw [em, ← l, seg_written b]; exact r
    · have := apart ia k.1.1 ‹_›
      rw [em, seg_congr fun c _ _ => put_off b (by omega)]
      exact h.el a c' q' (by simp [Sym.cell, ia, ga])
  · have := isNm_iff.1 (num_is ea).1
    rw [em, seg_congr fun c _ _ => put_off b (by omega)]; exact h.nm a x ea
  · rw [em, digitOf_congr (put_off b (by omega))]; exact h.dg j x hj ea

theorem Rel.dropEl (h : Rel X R ι ρ E m0 G σ s) {d} {z : List U64} (k : isEl E d) (f : free E d E.L) (l : z.length = E.L) : To s d z (Rel X R ι ρ E m0 G { σ with el := σ.el.erase d }) := by
  have i := isEl_iff.1 k
  have b : d + z.length ≤ s.m.val.length := by rw [mem_length]; omega
  refine ⟨by omega, fun m' em => ⟨fun a c' q' ea => ?_, fun a x ea => ?_, fun j x hj ea => ?_, h.len, h.out, h.mask, h.ok, h.passed, em ▸ h.kept_put (by omega) (l ▸ f)⟩⟩
  · obtain ⟨ia, ga⟩ := elem_is ea
    simp only [Isa.Sym.Trie.get_erase] at ga
    split at ga
    · cases ga
    · have := apart ia k ‹_›
      rw [em, seg_congr fun c _ _ => put_off b (by omega)]
      exact h.el a c' q' (by simp [Sym.cell, ia, ga])
  · have := isNm_iff.1 (num_is ea).1
    rw [em, seg_congr fun c _ _ => put_off b (by omega)]; exact h.nm a x ea
  · rw [em, digitOf_congr (put_off b (by omega))]; exact h.dg j x hj ea

theorem Rel.putEl (h : Rel X R ι ρ E m0 G σ s) {d c q v} {z : List U64} (e : σ.putEl E d c q = some σ') (l : z.length = E.L) (r : X.rep c (wl z) v) (g : G → v = q.eval ρ)
    (hc : c ≤ 14 := by omega) : To s d z (Rel X R ι ρ E m0 G σ') := h.putAny e l ((if_pos hc).mpr ⟨v, r, g⟩)

theorem Rel.putNm (h : Rel X R ι ρ E m0 G σ s) {d x} {z : Nine} (e : σ.putNm E d x = some σ') (g : x.sure ∨ G → ev x.d = [num z.val]) (k' : x.small → num z.val < C.p) :
    To s d z.val (Rel X R ι ρ E m0 G σ') := by
  unfold Sym.putNm at e
  split at e <;> cases e
  rename_i k
  simp only [Bool.and_eq_true] at k
  have i := isNm_iff.1 k.1
  have l : z.val.length = 9 := z.property
  have b : d + z.val.length ≤ s.m.val.length := by rw [mem_length]; omega
  refine ⟨by omega, fun m' em => ⟨fun a c' q' ea => ?_, fun a y ea => ?_, fun j x hj ea => ?_, h.len, h.out, h.mask, h.ok, h.passed, em ▸ h.kept_put (by omega) (by rw [l]; exact k.2)⟩⟩
  · have := isEl_iff.1 (elem_is ea).1
    rw [em, seg_congr fun c _ _ => put_off b (by omega)]; exact h.el a c' q' ea
  · obtain ⟨ia, ga⟩ := num_is ea
    have := isNm_iff.1 ia
    simp only [Isa.Sym.Trie.get_set] at ga
    split at ga
    · cases ga
      obtain rfl : a = d := by omega
      have := seg_written b
      rw [l] at this; rw [em, this]; exact ⟨g, k'⟩
    · rw [em, seg_congr fun c _ _ => put_off b (by omega)]
      exact h.nm a y (by simp [Sym.num, ia, ga])
  · rw [em, digitOf_congr (put_off b (by omega))]; exact h.dg j x hj ea

theorem Rel.atEl (h : Rel X R ι ρ E m0 G σ s) {L : Usize} (l : E.L = L.val) {a x Q n} (e : σ.elem E a n = some x)
    (k : ∀ y v, x.1 ≤ n → X.rep x.1 (wl y.val) v → (G → v = x.2.eval ρ) → Q y) (hn : n ≤ 14 := by decide) : At s L a Q :=
  ⟨l ▸ (isEl_iff.1 (elem_is (Port.firm e).1).1).1.2, fun y ey => let ⟨v, b, c⟩ := h.firm e hn; k y v (Port.firm e).2 (by rw [ey, ← l]; exact b) c⟩

theorem Rel.atNm (h : Rel X R ι ρ E m0 G σ s) {a x} {Q : Nine → Prop} (e : σ.num a = some x)
    (k : ∀ y : Nine, (x.sure ∨ G → ev x.d = [num y.val]) → (x.small → num y.val < C.p) → Q y) : At s 9#usize a Q :=
  ⟨by have := isNm_iff.1 (num_is e).1; show a + 9 ≤ 7704; omega, fun y ey => k y (by rw [ey]; exact (h.nm a x e).1) (by rw [ey]; exact (h.nm a x e).2)⟩

theorem sets_get (t a f k j) : (sets t a f k).get j = if a ≤ j ∧ j < a + k then some (f (j - a)) else t.get j := by
  induction k with
  | zero => simp [sets]
  | succ k ih => rw [sets, Isa.Sym.Trie.get_set, ih]; split_ifs <;> first | rfl | omega | simp_all

end NistP.Small.Aeneas.Port
