import NistP.Small.Aeneas.Portable.Step
import NistP.Small.Aeneas.Glue.Items
/-! # The state before a run, and what is read after it -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp
open NistP.SmallBase NistP.SmallBase.Trace
open Isa (W)
variable {C : Curve} {X : Format C.p} {R : C.S} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod C.p} {E : Env} {m0 : List U64} {G : Prop} {σ σ' : Sym} {s : St} {A : Atoms} {D : Dump}
local notation "ev" => DT.eval (ideal C R) ι ρ

theorem words_seg {l : List U64} {a n} (h : a + n ≤ l.length) : words (wl l) (List.range' a n) = wl (seg l a n) :=
  List.ext_getElem? fun c => by
    simp only [words, wl, List.getElem?_map, seg_get, List.getD_eq_getElem?_getD]
    split
    · simp [List.getElem?_range' ‹_›, List.getElem?_eq_getElem (show a + c < l.length by omega)]
    · simp [List.getElem?_eq_none (show (List.range' a n).length ≤ c by simp; omega)]

theorem num_nl : ∀ l : List U64, num l = (nl l).foldr (· + 2 ^ 64 * ·) 0 := fun l => by induction l <;> simp_all [num, wl, nl, number]

theorem Constant.num {m : machine.Memory} {k} (l : D.constants.length = 170) (x : Constant D m [119] k) {i} (h : i < 17) : num (seg m.val (10 * i) 9) = D.constant i := by
  rw [num_nl, Dump.constant, Small.slot]
  refine congrArg _ (List.ext_getElem? fun j => ?_)
  simp only [nl, seg, List.map_take, List.map_drop, List.getElem?_take, List.getElem?_drop]
  split
  · exact x.1 _ (by omega) (by simp; omega)
  · rfl

theorem _root_.NistP.Small.Aeneas.Constant.of' {m m' : machine.Memory} {free k} (x : Constant D m free k) (h : ∀ c < D.constants.length, m'.val[c]? = m.val[c]?) (l : D.constants.length = 170) :
    Constant D m' free k :=
  ⟨fun c hc n => by rw [← x.1 c hc n]; simp [nl, h c hc], by simpa only [List.getElem!_eq_getElem?_getD, h 119 (by omega)] using x.2⟩

theorem warmed {m m' : machine.Memory} (w : Warmed m m') : (∀ c, c ≠ 119 → m'.val[c]? = m.val[c]?) ∧ (m'.val[119]!).val ≤ (m.val[119]!).val := by
  rcases w with rfl | w
  · exact ⟨fun _ _ => rfl, le_rfl⟩
  have at' (c : ℕ) := congrArg (·[c]?) w
  refine ⟨fun c hc => ?_, ?_⟩
  · have := at' c
    simp only [nl, List.getElem?_set_ne hc.symm, List.getElem?_map] at this
    exact Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) this
  · have := at' 119
    have l := mem_length m; have l' := mem_length m'
    simp only [nl, List.getElem?_map, List.getElem?_set_self (show 119 < (m.val.map (·.val)).length by simp [l]), List.getElem?_eq_getElem (show 119 < m'.val.length by omega), Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos m'.val 119 (by omega), this]; exact Nat.and_le_left

theorem _root_.NistP.Small.Aeneas.Constant.warm {m m' : machine.Memory} (x : Constant D m [119]) (w : Warmed m m') : Constant D m' [119] :=
  ⟨fun c hc n => by rw [← x.1 c hc n]; simp [nl, (warmed w).1 c (by simpa using n)], by have := (warmed w).2; have := x.2; omega⟩

/-- No element, number or digit lies in the word PACE. -/
theorem Rel.warm (h : Rel X R ι ρ E m0 G σ s) {m'} (w : Warmed s.m m') : Rel X R ι ρ E m'.val G σ { s with m := m' } := by
  have k := (warmed w).1
  refine ⟨fun a c q e => ?_, fun a x e => ?_, fun i d hi e => ?_, h.len, h.out, h.mask, h.ok, h.passed, fun _ _ _ _ _ => rfl⟩
  · have := isEl_iff.1 (elem_is e).1
    rw [seg_congr fun c _ _ => k c (by omega)]; exact h.el a c q e
  · have := isNm_iff.1 (num_is e).1
    rw [seg_congr fun c _ _ => k c (by omega)]; exact h.nm a x e
  · rw [digitOf_congr (k _ (by omega))]; exact h.dg i d hi e

theorem fill_get {α} (f : ℕ → α) (n j) : ((List.range n).foldl (fun t i => t.set i (f i)) (.nil : Isa.Sym.Trie α)).get j = if j < n then some (f j) else none := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Isa.Sym.Trie.get_set, ih]; split_ifs <;> first | rfl | omega | simp_all

theorem start_rel {m : machine.Memory} {out : Slice U8} {o : U64} {w k} (l : D.constants.length = 170) (x : Constant D m [119] k) (ho : o.val = ones) (lo : out.length = E.out) :
    Rel X R ι ρ E m.val G (start D C.p w) ⟨m, out, o⟩ := by
  refine ⟨fun a c q e => by simpa [start] using (elem_is e).2, fun a y e => ?_, by simp [start], lo, by simp [start], .inr ho, fun _ => by rw [ho]; rfl, by simp [start], fun _ _ _ _ _ => rfl⟩
  obtain ⟨ia, g⟩ := num_is e
  simp only [start, fill_get] at g
  split at g <;> cases g
  obtain ⟨i, rfl⟩ := Nat.dvd_of_mod_eq_zero (isNm_iff.1 ia).2
  rw [Nat.mul_div_cancel_left _ (by decide)] at *
  rw [Constant.num l x ‹_›]
  exact ⟨fun _ => rfl, by simp⟩

/-- The memory holds the item. -/
def In (X : Format C.p) (ι : ℕ → List ℕ) (L : ℕ) (m : List U64) : Dump.Item → Prop
  | .number i => ι (10 + i) = [num (seg m (10 * (17 + i)) 9)]
  | .element i w h => X.rep w (wl (seg m (504 + i * L) L)) ((ι h).headD 0 : ℕ)
  | .fixed i n => X.rep 0 (wl (seg m (504 + i * L) L)) n
  | .digits _ | .point _ | .work _ => True

macro "opens" "[" d:ident "]" e:ident : tactic => `(tactic| simp only [$d:ident, opt_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, must_some, Option.pure_def, Option.some.injEq, Bool.and_eq_true,
  decide_eq_true_eq, beq_iff_eq, exists_const, Bool.or_eq_true] at $e:ident)

theorem Rel.setEl (h : Rel X R ι ρ E m0 G σ s) {a c q v} (hc : c ≤ 7) (r : X.rep c (wl (seg s.m.val a E.L)) v) (e : v = q.eval ρ) :
    Rel X R ι ρ E m0 G { σ with el := σ.el.set a (c, q) } s := by
  refine ⟨fun b c' q' eb => ?_, h.nm, h.dg, h.len, h.out, h.mask, h.ok, h.passed, h.kept⟩
  obtain ⟨ib, g⟩ := elem_is eb
  simp only [Isa.Sym.Trie.get_set] at g
  split at g
  · cases g; subst b; exact (if_pos (by omega)).mpr ⟨v, r, fun _ => e⟩
  · exact h.el b c' q' (by simp [Sym.cell, ib, g])

theorem enter_rel (H : Agrees (ideal C R) ι ρ A) {small x} (sm : ∀ h ∈ small, ∀ v, ι h = [v] → v < C.p) (e : enter E A.look A.back small σ x = some σ')
    (i : In X ι E.L s.m.val x) (h : Rel X R ι ρ E m0 G σ s) : Rel X R ι ρ E m0 G σ' s := by
  cases x <;> opens [enter] e
  case point | work => cases e
  case digits => exact e ▸ h
  case fixed =>
    obtain ⟨-, rfl⟩ := e
    exact h.setEl (by decide) i (by split <;> simp_all [Poly.eval, Mono.eval])
  case element =>
    obtain ⟨⟨-, c⟩, q, hq, rfl⟩ := e
    exact h.setEl c i (castOf_eval H basic.toBasic hq).symm
  case number j =>
    obtain ⟨-, rfl⟩ := e
    refine ⟨h.el, fun a y ea => ?_, h.dg, h.len, h.out, h.mask, h.ok, h.passed, h.kept⟩
    obtain ⟨ia, g⟩ := num_is ea
    simp only [Isa.Sym.Trie.get_set] at g
    split at g
    · cases g
      obtain rfl : a = 10 * (17 + j) := by have := isNm_iff.1 ia; omega
      exact ⟨fun _ => i, fun k => sm _ (by simpa using k) _ i⟩
    · exact h.nm a y (by simp [Sym.num, ia, g])

theorem enters_rel (H : Agrees (ideal C R) ι ρ A) {small} (sm : ∀ h ∈ small, ∀ v, ι h = [v] → v < C.p) : ∀ {l σ}, enters E A.look A.back small l σ = some σ' →
    (∀ x ∈ l, In X ι E.L s.m.val x) → Rel X R ι ρ E m0 G σ s → Rel X R ι ρ E m0 G σ' s
  | [], _, e, _, h => by cases e; exact h
  | _ :: _, _, e, i, h => let ⟨_, a, b⟩ := peel e
    enters_rel H sm b (fun x hx => i x (List.mem_cons_of_mem _ hx)) (enter_rel H sm a (i _ List.mem_cons_self) h)

theorem Rel.shows (h : Rel X R ι ρ E m0 G σ s) (g : G) (rs : X.Rises) (H : Agrees (ideal C R) ι ρ A) {a d} (e : σ.show E A.look a = some d) : ∃ u, a.Holds X (wl s.m.val) (u, ev d) := by
  unfold Sym.show at e
  split at e
  · opens [must_some] e
    obtain ⟨x, hx, ⟨c, l⟩, e⟩ := e
    obtain ⟨v, r, ev'⟩ := h.firm hx
    refine ⟨v, ?_, by rw [getOf_eval H e, ev' g]⟩
    rw [l, words_seg (by rw [mem_length]; exact (isEl_iff.1 (elem_is (Port.firm hx).1).1).1.2)]; exact rs _ _ _ _ c r
  · opens [must_some] e
    obtain ⟨x, hx, l, rfl⟩ := e
    refine ⟨0, show ev x.d = [number _] from ?_⟩
    have := isNm_iff.1 (num_is hx).1
    rw [l, number9, words_seg (by rw [mem_length]; omega)]; exact (h.nm _ x hx).1 (.inr g)
  · cases e

theorem Sh.shows {y want r} (h : Sh X y want r) : Shows X y want r := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons a _ ih => obtain ⟨u, a⟩ := a; obtain ⟨vs, b, rfl⟩ := ih; exact ⟨_ :: vs, .cons a b, rfl⟩

theorem each_sh {α} {f : α → Option DT} {k : α → Arg} {y} : ∀ {l r}, each f l = some r → (∀ a ∈ l, ∀ d, f a = some d → ∃ u, (k a).Holds X y (u, ev d)) → Sh X y (l.map k) (r.map ev) := fun e h => by
  have := each_some e
  clear e
  induction this with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h _ List.mem_cons_self _ a) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- What Dump.make wants of an item at the places l. -/
def wanted : Dump.Item × List ℕ → List Arg
  | (.number _, l) | (.point _, l) | (.work _, l) => [.data 0 l] | (.element _ w _, l) => [.elem w l] | (.fixed .., l) => [.elem 0 l]
  | (.digits n, l) => (List.range n).map fun j => .bits (l.getD (j / 4) 0) (16 * (j % 4)) 15

theorem Rel.leaves (h : Rel X R ι ρ E m0 G σ s) (g : G) (rs : X.Rises) (H : Agrees (ideal C R) ι ρ A) {x ds y l} (e : σ.leave E A.look D x = some ds)
    (w : words y l = words (wl s.m.val) (D.cells x)) : Sh X y (wanted (x, l)) (ds.map ev) := by
  cases x <;> opens [Sym.leave] e
  case point | work => cases e
  case digits n =>
    refine each_sh e.2 fun j hj d ed => ⟨0, ?_⟩
    have lt := List.mem_range.1 hj
    have := congrArg (·[j / 4]?) w
    have ll : l.length = (n + 3) / 4 := by simpa [words, Dump.cells] using congrArg List.length w
    have b : 250 + j / 4 < s.m.val.length := by rw [mem_length]; omega
    simp only [words, Dump.cells, List.getElem?_map, List.getElem?_eq_getElem (show j / 4 < l.length by omega), List.getElem?_range' (show j / 4 < (n + 3) / 4 by omega), Option.map_some,
      Option.some.injEq, digitsAt, one_mul] at this
    show ev d = _
    rw [h.dg j d (by omega) ed (.inl g), List.getD_eq_getElem l 0 (show j / 4 < l.length by omega), this]
    simp [digitOf, wl, List.getElem?_eq_getElem b]
  all_goals
    obtain ⟨d, e, rfl⟩ := e
    obtain ⟨u, k⟩ := h.shows g rs H e
    exact .cons ⟨u, by simp only [Arg.Holds, w] at k ⊢; exact k⟩ .nil

theorem Rel.leaves_all (h : Rel X R ι ρ E m0 G σ s) (g : G) (rs : X.Rises) (H : Agrees (ideal C R) ι ρ A) {y} : ∀ {l r pos}, each (σ.leave E A.look D) l = some r →
    (∀ x ∈ D.places pos l, words y x.2 = words (wl s.m.val) (D.cells x.1)) → Sh X y ((D.places pos l).flatMap wanted) (r.flatten.map ev)
  | [], _, _, e, _ => by cases e; exact .nil
  | x :: l, _, pos, e, w => by
    opens [each] e
    obtain ⟨d, e1, r, e2, rfl⟩ := e
    rw [List.flatten_cons, List.map_append]
    exact List.rel_append (h.leaves g rs H e1 (w _ List.mem_cons_self)) (h.leaves_all g rs H e2 fun x hx => w x (List.mem_cons_of_mem _ hx))

theorem fields_get {f : ℕ → List ℕ} : ∀ (n w : ℕ), Fields w ((List.range n).map fun j => (8, f j)) → ∀ j < n, f j = [w / 2 ^ (8 * j) % 2 ^ 8] := by
  intro n
  induction n generalizing f with
  | zero => nofun
  | succ n ih =>
    intro w h j hj
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Fields] at h
    cases j with
    | zero => simpa using h.1
    | succ j => rw [ih (f := fun j => f (j + 1)) _ h.2 j (by omega), Nat.div_div_eq_div_mul, ← pow_add, show 8 + 8 * j = 8 * (j + 1) by omega]

/-- A string of n bytes from word w on, among the first N bytes of b -/
theorem string_bytes {pre rest : List W} {b : List U8} {h n N w pos} (hp : pre.length = pos) (l : N ≤ b.length) (hn : 8 * w + n ≤ N)
    (g : ∀ x ∈ Dump.bytesGiven (pos + w) h n, x.Holds X ι (pre ++ packed b N ++ rest)) : ∀ j < n, ((ι h).map ([·])).getD j [] = [(b[8 * w + j]!).val] := fun j hj => by
  subst hp
  have e : packed b N = packed (b.take N) (b.take N).length := by simp [packed, l, List.take_take]
  have lc : (b.take N).length = N := by simp [l]
  have := g _ (List.mem_map_of_mem (List.mem_range.2 (show j / 8 < cellsOf n by unfold cellsOf; omega)))
  simp only [Given.Holds] at this
  rw [e, Nat.add_assoc, getD_mid _ _ _ (by rw [packed_length, lc]; unfold cellsOf; omega)] at this
  have := fields_get (f := fun i => ((ι h).map ([·])).getD (8 * (j / 8) + i) []) _ _ this (j % 8) (by omega)
  have p := packed_byte (b.take N) (j := 8 * w + j) (by omega)
  rw [show (8 * w + j) / 8 = w + j / 8 by omega, show (8 * w + j) % 8 = j % 8 by omega] at p
  rw [Nat.div_add_mod, p, List.getElem_take] at this
  rw [this, getElem!_pos b _ (by omega)]

end NistP.Small.Aeneas.Port
