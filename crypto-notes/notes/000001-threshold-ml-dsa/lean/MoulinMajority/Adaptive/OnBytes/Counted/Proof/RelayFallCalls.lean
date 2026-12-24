import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallNames
/-! # The calls of the source get their bytes -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {Q : Type} {R : Q → Type} {J : Port Q R} {h : Party G} {l : List Fact} {n' : ℕ}

/-- The calls of h in A have their bytes cs, and the calls o of h in B are still to come. -/
def Part (h : Party G) (a : List (Source G)) (o : List (Source G × ℕ)) (cs : List (Bytes × Bytes × ℕ)) (a' : List (Source G)) : Prop :=
  (∃ A B, a' = A ++ B ∧ (B.zipIdx A.length).filter (fun x => x.1.owner = some h ∧ x.1.coin = none) = o ∧ coinsOf A h = cs ∧
    (∀ x ∈ A, x.owner = some h → x.coin ≠ none) ∧ ∀ x ∈ B, x.owner = some h → x.coin = none) ∧ a'.length = a.length ∧
  (∀ g ≠ h, a'.zipIdx.filter (fun x => x.1.owner = some g ∧ x.1.coin = none) = a.zipIdx.filter fun x => x.1.owner = some g ∧ x.1.coin = none) ∧
  ∀ y ∈ a', ∃ x ∈ a, y.items = x.items ∧ y.owner = x.owner ∧ (y.coin = x.coin ∨ y.owner = some h)
section
variable {a a' : List (Source G)} {o : List (Source G × ℕ)} {cs : List (Bytes × Bytes × ℕ)}
theorem coins_append (A B : List (Source G)) : coinsOf (A ++ B) h = coinsOf A h ++ coinsOf B h := by simp [coinsOf]
theorem coins_none (n : ∀ t ∈ a, t.owner ≠ some h) : coinsOf a h = [] := by simpa [coinsOf] using n
theorem Part.step {x : Source G × ℕ} (g : Part h a (x :: o) cs a') (y : Bytes) :
    Part h a o (cs ++ [(y, x.1.hedge)]) (a'.set x.2 { x.1 with coin := some y }) := by
  obtain ⟨⟨A, B, rfl, e, rfl, u, u'⟩, l, k, k'⟩ := g
  obtain ⟨l₁, l₂, e₁, n, q, rfl⟩ := List.filter_eq_cons_iff.1 e
  obtain ⟨B₁, B', rfl, rfl, e₂⟩ := List.zipIdx_eq_append_iff.1 e₁
  obtain ⟨z, B₂, rfl, rfl, rfl⟩ := List.zipIdx_eq_cons_iff.1 e₂.symm
  have q : z.owner = some h := (of_decide_eq_true q).1
  have n (t) (m : t ∈ B₁) : t.owner ≠ some h := fun e => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact n (_, A.length + i) (List.mk_add_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)) (decide_eq_true ⟨e, u' _ (by simp) e⟩)
  have s : (A ++ (B₁ ++ z :: B₂)).set (A.length + B₁.length) { z with coin := some y } = (A ++ B₁ ++ [{ z with coin := some y }]) ++ B₂ := by simp
  rw [s]
  refine ⟨⟨_, B₂, rfl, by simp [Nat.add_assoc], ?_, fun t m e => ?_, fun t m => u' t (by simp [m])⟩, by simpa using l, fun g e => ?_, fun t m => ?_⟩
  · simp only [coins_append, coins_none n]; simp [coinsOf, q]
  · simp only [List.mem_append, List.mem_singleton] at m
    rcases m with (m | m) | rfl
    exacts [u t m e, absurd e (n t m), nofun]
  · rw [← k g e]; simp [List.zipIdx_append, List.filter_append, q, e.symm, Nat.add_assoc]
  · simp only [List.mem_append, List.mem_singleton] at m
    rcases m with ((m | m) | rfl) | m
    exacts [k' t (by simp [m]), k' t (by simp [m]), let ⟨x, m, e, e', _⟩ := k' z (by simp); ⟨x, m, e, e', .inr q⟩, k' t (by simp [m])]
theorem Part.stop (g : Part h a [] cs a') : coinsOf a' h = cs ∧ a'.zipIdx.filter (fun x => x.1.owner = some h ∧ x.1.coin = none) = [] := by
  obtain ⟨⟨A, B, rfl, e, rfl, u, u'⟩, -⟩ := g
  have n (t) (m : t ∈ B) : t.owner ≠ some h := fun q => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact List.filter_eq_nil_iff.1 e (_, A.length + i) (List.mk_add_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
      (decide_eq_true ⟨q, u' _ m q⟩)
  refine ⟨?_, List.filter_eq_nil_iff.2 fun x m q => ?_⟩
  · rw [coins_append, coins_none n, List.append_nil]
  · have q := of_decide_eq_true q
    exact (List.mem_append.1 (List.fst_mem_of_mem_zipIdx m)).elim (fun m => u _ m q.1 q.2) fun m => n _ m q.1
end
theorem open_made : Made 100 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (n : ℕ) x w u y, store β j p s w → hid n u → block x y →
    Ev E (pair w (pair u y)) { s with opened := s.opened ++ [(x, n)] } (store β j p) g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E β j p s n x w u y h h' h'' => ?_, ?_⟩
  · have S : Ev E (pair w (pair u y)) s _ .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have N : Ev E (pair w (pair u y)) n cnt (.comp .fst .snd) 3 := ⟨_, _, rfl, sized_le (by decide) h', le_rfl⟩
    have X : Ev E (pair w (pair u y)) x (sized 514) (.comp .snd .snd) 3 := ⟨_, _, rfl, h''.1, le_rfl⟩
    have T := (ev_slot 0 S).as (e' := fun y => s.opened.lookup y) (r' := table (maybe cnt)) fun _ => id
    have O := ev_read (h := S) 0 (g := fun y => s.opened.lookup y) (r := maybe cnt) X fun _ => id
    have W := ev_write (g' := fun y => (s.opened ++ [(x, n)]).lookup y) T X (Ev.want (e := some ((s.opened.lookup x).getD n)) (r := maybe cnt)) fun z => by
      rw [List.lookup_append]; split_ifs with q
      · subst q; cases s.opened.lookup z <;> simp
      · simp [List.lookup_cons, beq_false_of_ne q]
    have g : Good β j { s with opened := s.opened ++ [(x, n)] } :=
      { h.1 with blocks := ⟨List.forall_mem_append.2 ⟨h.1.blocks.1, List.forall_mem_singleton.2 h''.2⟩, h.1.blocks.2⟩ }
    exact (ev_done (p := p) (ev_put 0 (ev_begin _ S) (W.as fun _ => id)) g h.2.1).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem spot_made : Made 3300 fun g => ∀ (G : Setup) E β (x : Source G × ℕ) w, β < 2 ^ 257 → calling β x w →
    Ev E w ((3, x.2, label "source", encode x.1.rest) : Place) (sized (big β + 2 ^ 13)) g (14 * β + 2 ^ 22) := by
  apply Exists.intro; refine ⟨fun G E β x w l h => ?_, ?_⟩
  · have A : Ev E w x.1.hedge.1 (sized β) (placeCode 0) 1 := ⟨_, _, rfl, h.1, le_rfl⟩
    have B : Ev E w x.1.hedge.2 (sized (β + 1)) (placeCode 1) 3 := ⟨_, _, rfl, h.2.1, le_rfl⟩
    have N : Ev E w x.2 hid (placeCode 3) 7 := ⟨_, _, rfl, h.2.2.2, le_rfl⟩
    have L : Ev E w x.1.rest (strings (β + 100) 8) _ _ := (A.two ((inferInstance : Ev E w (le 8 x.1.hedge.2) _ _ _).two (ev_num 0 1))).as
      fun _ ⟨_, _, e, a, _, _, e', b, b'⟩ => ⟨⟨by rw [e, e', a.1, b.1, b'.1]; rfl, by
        have := a.2; have := b.2; have := b'.2; subst e e'; simp only [Val.size]; omega⟩, by simp [Source.rest]⟩
    have Y := MoulinMajority.Counted.Programs.Ev.encodeEight L (by omega)
    have W : Ev E w (label "source") (sized (8 * 17 + 2)) _ _ := ev_word _ (by decide +kernel)
    exact (((ev_num 3 3).two (N.two (W.two Y))).as fun _ ⟨_, _, e, a, _, _, e', b, _, _, e'', c, d⟩ => ⟨by rw [e, e', e'', a.1, b.1, c.1, d.1]; rfl, by
      have := a.2; have := b.2; have := c.2; have := d.2; subst e e' e''; simp only [Val.size, big]; omega⟩).le (by rw [show wd 8 = 5 by decide +kernel]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem bytes_le (g : Good β j s) (x : List (ℕ ⊕ Bytes)) : (x.map s.nameBytes).flatten.length ≤ (x.map width).sum := by
  induction x with
  | nil => rfl
  | cons e x ih =>
    have : (s.nameBytes e).length ≤ width e := by
      rcases e with c | b
      · simp only [HiddenStore.nameBytes, width, Sum.elim_inl]
        cases q : s.disclosed.lookup c
        exacts [Nat.zero_le _, (g.blocks.2 _ (UniformRelay.Early.mem_of_lookup q)).le]
      · rfl
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]; omega
theorem items_le {x : Source G} (g : span x ≤ 2 ^ 25 ∧ ∀ y ∈ x.items, 32 ≤ width y ∧ width y ≤ 64) : x.items.length ≤ 2 ^ 20 := by
  have := List.card_nsmul_le_sum (x.items.map width) 32 (List.forall_mem_map.2 fun y m => (g.2 y m).1)
  have := g.1; simp only [span, List.length_map, smul_eq_mul] at *; omega
theorem start_made : Made 2500 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (x : Source G × ℕ) w u, store β j p s w → calling β x u →
    x.1 ∈ s.sources → Ev E (pair w u) (x.1.items.flatMap s.nameBytes) headAt g (x.1.items.length * 2 ^ 18 + 2 ^ 9) := by
  apply Exists.intro; refine ⟨fun G E β j p s x w u h h' m => ?_, ?_⟩
  · have l := items_le (h.1.items _ m)
    have : Has _ s w := ⟨h⟩
    have I : Ev E (pair w u) x.1.items (many secret x.1.items.length) _ _ := ((ev_snd h').comp fun _ g => items_made.spec G E β x _ g l).as fun _ => id
    have M : Ev E (pair w u) (x.1.items.map s.nameBytes) (many (sized 520) x.1.items.length) _ _ :=
      have (z : Held secret) : Ev E (pair (pair w u) z.w) (s.nameBytes z.a) (sized 520) _ _ := ev_bytes inferInstance (ev_snd z.ok)
      inferInstance
    have := Nat.mul_le_mul_left x.1.items.length (Nat.size_le.2 (l.trans_lt (by decide : 2 ^ 20 < 2 ^ 21)))
    exact ((M.comp fun _ g => heads_made.spec E _ _ _ g l ((bytes_le h.1 _).trans (h.1.items _ m).1)).as fun _ g => by
      rwa [List.flatMap_def]).le (by simp only [Nat.mul_add]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The state within the fold, with the calls o still to come. The store holds the sources as they were. -/
def midway (β j p : ℕ) (l : List Fact) (n n' : ℕ) (s : HiddenStore G) (h : Party G) (o : List (Source G × ℕ)) : Rep (HiddenStore G) := fun s' w =>
  staged β j p l (n - o.length) n' { s' with sources := s.sources } w.fst ∧ Kin s s' ∧
  ∃ cs, Part h s.sources o cs s'.sources ∧ cs.length + o.length = (s.unopened h).length ∧ listOf (sized (2 * β + 600)) cs.reverse w.snd
theorem call_made : Made 6200 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s s' : HiddenStore G)
    h x o w u, β < 2 ^ 257 → midway β j p l n n' s h (x :: o) s' w → calling β x u → x.1 ∈ s.sources → o.length < n →
    Cost.Ex E δ J (pair w u) (callStep s' x) (midway β j p l n n' s h o) g (14 * β + 2 ^ 23 + x.1.items.length * 2 ^ 18) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s s' h x o w u lt ⟨a, k, cs, q, few, b⟩ g m e => ?_, ?_⟩
  · apply exLe
    · apply exMap (block_made.spec E δ Q R J _)
      intro y
      have S : Ev E (pair (pair w u) y.w) _ _ (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, a, le_rfl⟩
      have X : Ev E (pair (pair w u) y.w) x _ (.comp .snd .fst) 3 := ⟨_, _, rfl, g, le_rfl⟩
      have N := X.comp (e' := x.2) (r' := hid) (c' := placeCode 3) (m' := 7) fun _ t => ⟨_, _, rfl, t.2.2.2, le_rfl⟩
      have O := ((ev_store S).two (N.two (ev_snd y.ok))).comp fun _ ⟨_, _, e, t, _, _, e', t', t''⟩ =>
        e ▸ e' ▸ open_made.spec G E β j p _ x.2 y.a _ _ _ t t' t''
      have H := ((ev_store S).two X).comp fun _ ⟨_, _, e, t, t'⟩ => e ▸ start_made.spec G E β j p _ x _ _ t t' m
      have A := ev_head (s' := { s'.showSource x.2 x.1 y.a (x.1.items.flatMap s'.nameBytes) with sources := s.sources }) S
        (O.as fun _ t => t.fixed _) (X.comp fun _ t => spot_made.spec G E β x _ lt t) H (.inr (.inl rfl)) rfl
      have C := X.comp (e' := x.1.hedge) (r' := sized (2 * β + 2)) (c' := .pair (placeCode 0) (placeCode 1)) (m' := 5) fun _ t =>
        ⟨_, _, rfl, ⟨congrArg₂ pair t.1.1 t.2.1.1, (Nat.succ_le_succ (Nat.add_le_add t.1.2 t.2.1.2)).trans (by omega)⟩, le_rfl⟩
      have B : Ev E (pair (pair w u) y.w) _ _ (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, b, le_rfl⟩
      refine (A.two (((ev_snd y.ok).two C).two B)).as ?_
      rintro _ ⟨_, _, rfl, t₁, _, _, rfl, ⟨_, _, rfl, t₂, t₃⟩, t₄⟩
      simp only [List.length_cons] at few t₁
      refine ⟨t₁.mono (by omega), k, _, q.step y.a, by simp; omega, ?_⟩
      rw [List.reverse_append]
      exact many.cons ⟨by rw [t₂.1.1, t₃.1]; rfl, by have := t₂.1.2; have := t₃.2; simp only [Val.size]; omega⟩ t₄
    · omega
  · exact Sized.out.trans (by decide +kernel)
theorem midway.stop {s' : HiddenStore G} (g : Good β j { s' with sources := s.sources }) {cs} (q : Part h s.sources [] cs s'.sources) (d : h ∈ s'.down)
    (e : s'.pos = 2 ^ 25) : Good β j s' ∧ weight s' = weight { s' with sources := s.sources } := by
  obtain ⟨-, len, k, k'⟩ := q
  refine ⟨{ g with hedge := len ▸ g.hedge, items := fun y m => ?_, last := fun l => absurd l (by omega), coins := fun y m c => ?_ },
    Finset.sum_congr rfl fun x m => ?_⟩
  · obtain ⟨x, m, a, -⟩ := k' y m
    simpa only [span, a] using g.items x m
  · obtain ⟨x, m, -, a, b | b⟩ := k' y m
    exacts [a ▸ g.coins x m (b ▸ c), ⟨h, d, b⟩]
  · have : x ≠ h := fun q => (Finset.mem_filter.1 m).2 (q ▸ d)
    simp only [mass, HiddenStore.unopened, k x this]; rfl
theorem calls_made : Made 7000 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s : HiddenStore G)
    (h : Party G) w u y, β < 2 ^ 257 → staged β j p l n n' s w → seat h u → listOf (calling β) (s.unopened h) y → h ∈ s.down → s.pos = 2 ^ 25 →
    (∀ x ∈ s.sources, x.owner = some h → x.coin = none) → Cost.Ex E δ J (pair (pair w u) y) ((s.unopened h).foldlM callStep s)
      (fun s' w => staged β j p l (n + (s.unopened h).length) n' s' w.fst ∧ Kin s s' ∧ listOf (sized (2 * β + 600)) (coinsOf s'.sources h) w.snd) g
      ((s.unopened h).length * (2 * big β) + reads (s.unopened h) * 2 ^ 19 + 2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s h w u y lt a hu b d e f => ?_, ?_⟩
  · have few : (s.unopened h).length ≤ 2 ^ 290 := ((List.length_filter_le ..).trans (by simpa using (a.1.2.2 28).2)).trans a.1.1.cap
    have F := ex_rounds (E := E) (δ := δ) (J := J) (v := pair (pair w u) y) (f := callStep) (x := s) (fun x => x.1.items.length * 2 ^ 18)
      (midway β j p l (n + (s.unopened h).length) n' s h) (ev_snd b) (c' := .pair (.comp .fst .fst) (.num 0)) (m' := 5)
      ⟨_, _, rfl, ⟨by rw [Nat.add_sub_cancel]; exact a, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, [], ⟨⟨[], _, rfl, rfl, rfl, nofun, f⟩, rfl, fun _ _ => rfl,
        fun y m => ⟨y, m, rfl, rfl, .inl rfl⟩⟩, Nat.zero_add _, many_nil.2 rfl⟩, le_rfl⟩ (by omega) (m'' := 14 * β + 2 ^ 23 + 6) fun z o t x =>
      exLe ((call_made.spec G E δ Q R J β j p l _ n' s x.a h z.a o x.w z.w lt x.ok z.ok
        (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 (t.subset List.mem_cons_self)).1) (by have := t.length_le; simp at this; omega)).after
        (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl) (by omega)
    apply exLe
    · apply exAs ((s.unopened h).foldlM callStep s >>= pure) (bind_pure _).symm
      apply exBind F
      rintro ⟨s', t, a', k, cs, q, (le : cs.length = _), b'⟩
      apply exPure
      have S : Ev E (pair (pair (pair w u) y) t) _ _ (.comp .fst .snd) 3 := ⟨_, _, rfl, a', le_rfl⟩
      have H : Ev E (pair (pair (pair w u) y) t) h _ (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, hu, le_rfl⟩
      have B : Ev E (pair (pair (pair w u) y) t) _ _ (.comp .snd .snd) 3 := ⟨_, _, rfl, b', le_rfl⟩
      have g := midway.stop a'.1.1 q (k.2.2.2.2.2.1 ▸ d) (k.2.2.2.2.2.2.trans e)
      have W := ev_write (g' := fun x => (s'.unopened x).reverse) ((ev_slot 34 (ev_store S)).as (r' := table (listOf (calling β))) fun _ => id) H
        (evNil.as (e' := []) (r' := listOf (calling β)) fun _ => id) fun x => by
          split_ifs with o
          exacts [by rw [o, HiddenStore.unopened, q.stop.2]; rfl, by rw [HiddenStore.unopened, q.2.2.1 x o]; rfl]
      have A := ev_done (s' := s') (p := p) (ev_put 34 (ev_begin _ (ev_store S)) (W.as fun _ => id)) g.1 (g.2.trans_le a'.1.2.1) fun i n u => by
        unfold slot; split <;> first | exact id | exact absurd (by decide) n | exact fun t => ⟨t.1.trans (congrArg num q.2.1.symm), q.2.1.trans_le t.2⟩
      exact (((ev_same S A rfl).two (ev_back B (by omega))).as fun _ ⟨_, _, e, t, t'⟩ => e ▸ ⟨t, k, q.stop.1 ▸ t'⟩).le
        (n := (s.unopened h).length * 358 + 2 ^ 11) (by omega)
    · have : ((s.unopened h).map fun x => x.1.items.length * 2 ^ 18).sum = reads (s.unopened h) * 2 ^ 18 := List.sum_map_mul_right ..
      have : (s.unopened h).length * (14 * β + 2 ^ 23 + 6 + 353) + (s.unopened h).length * 358 ≤ (s.unopened h).length * (2 * big β) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by unfold big; omega)
      omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
