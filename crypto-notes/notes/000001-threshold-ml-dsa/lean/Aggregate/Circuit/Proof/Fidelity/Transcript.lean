import Aggregate.Circuit.Statement.Fidelity.TranscriptMeaning

open Finset Classical

namespace Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}

theorem spec_panic (b : Bool) : Spec X σ (panic (R := R) b) fun _ => b = false := fun _ g =>
  have h := Bool.or_eq_false_iff.1 g.ok
  ⟨⟨h.1, g.one, g.plain, g.grp, g.lin, g.pend, g.ran, g.ands⟩, h.2⟩

theorem spec_alloc : Spec X σ (alloc (R := R)) fun _ => True := fun _ g =>
  ⟨⟨g.ok, g.one, g.plain, g.grp, g.lin, g.pend, g.ran, g.ands⟩, trivial⟩

theorem isWord_of {a : Lc R} {k : K} (h : ev σ a = algebraMap K R k) : IsWord σ a := by
  rw [IsWord, vk_eq h, h]

theorem isWord_var (v : ℕ) : IsWord σ (var X.O v) := isWord_of (ev_var v)

def Ran (X : Model K R) (σ : ℕ → K) (id : ℕ) (m : List (Option (Lc R))) (cap : ℕ → Lc R) : Prop :=
  (∀ i < 16, IsWord σ ((absorbed X.O id m).getD i [])) ∧ (∀ l < 8, IsWord σ (cap l)) ∧
    ∀ c, 49 ≤ c → c < 64 → σ (unitCol id c) =
      Fidelity.call X ((absorbed X.O id m).map (vk σ)) (fun l => vk σ (cap l)) c

theorem spec_rows (id : ℕ) (m : List (Option (Lc R))) (cap : ℕ → Lc R) {α : Type} (a : α) :
    Spec X σ (do
      let _ ← seq (fun g => linRow X.O ((List.range 4).map fun p =>
        some (add X.O (var X.O (unitCol id (16 + (4 * g + p)))) (cap (4 * g + p))))) (List.range 2)
      let _ ← seq (fun g => linRow X.O ((List.range 4).map fun p => tie X.O id m (4 * g + p)))
        (List.range 4)
      pure a) fun b => b = a ∧ (UnitRel X σ id → Ran X σ id m cap) := by
  refine (spec_seq _ _ _ fun g _ => spec_linRow _).bind fun _ =>
    (spec_seq _ _ _ fun g _ => spec_linRow _).bind fun _ => .pure fun _ h2 h1 => ⟨rfl, fun hu => ?_⟩
  have h1 := forall_of h1
  have h2 := forall_of h2
  have rate : ∀ i < 16, algebraMap K R (σ (unitCol id i)) = ev σ ((absorbed X.O id m).getD i []) := by
    intro i hi
    have h : ∀ a, tie X.O id m i = some a → ev σ a = 0 := fun a ha =>
      h2 (i / 4) (by simp; omega) a (List.mem_map.2 ⟨i % 4, by simp; omega, by
        rw [show 4 * (i / 4) + i % 4 = i by omega, ha]⟩)
    unfold tie at h
    rcases hm : m[i]? with _ | _ | v
    · have := h _ (by rw [hm])
      rw [ev_var] at this
      simp [absorbed, hm, this]
    · simp [absorbed, hm]
    · have := h _ (by rw [hm])
      rw [ev_add, ev_var] at this
      simp only [absorbed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, hm,
        Option.map_some, Option.getD_some]
      linear_combination this - ev σ v * X.two
  have caps : ∀ l < 8, ev σ (cap l) = algebraMap K R (σ (unitCol id (16 + l))) := by
    intro l hl
    have := h1 (l / 4) (by simp; omega) _ (List.mem_map.2 ⟨l % 4, by simp; omega, rfl⟩)
    rw [show 4 * (l / 4) + l % 4 = l by omega, ev_add, ev_var] at this
    linear_combination this - algebraMap K R (σ (unitCol id (16 + l))) * X.two
  refine ⟨fun i hi => isWord_of (rate i hi).symm, fun l hl => isWord_of (caps l hl), fun c h49 h64 => ?_⟩
  rw [hu c h49 h64, Fidelity.call]
  congr 1
  funext i
  by_cases hi : i < 16
  · rw [if_pos (by omega), if_pos hi, getD_vk, vk_eq (rate i hi).symm]
  by_cases hj : i < 24
  · rw [if_pos hj, if_neg hi, if_pos hj, vk_eq (caps (i - 16) (by omega)),
      show 16 + (i - 16) = i by omega]
  · simp [hi, hj]

theorem spec_run (id : ℕ) (m : List (Option (Lc R))) (cap : List (Lc R)) :
    Spec X σ (run X.O id m cap) fun _ => Ran X σ id m fun l => cap.getD l [] := by
  have h0 : Spec X σ (modify fun s : Sh R => { s with ran := id :: s.ran }) fun _ => UnitRel X σ id :=
    fun _ g => ⟨⟨g.ok, g.one, g.plain, g.grp, g.lin, g.pend,
      fun n hn => g.ran n (List.mem_cons_of_mem _ hn), g.ands⟩, g.ran _ List.mem_cons_self⟩
  exact h0.bind fun _ => (spec_rows id m (fun l => cap.getD l []) ()).mono fun _ _ h hu => h.2 hu

theorem spec_unitA' (m : List (Option (Lc R))) (cap : ℕ → Lc R) :
    Spec X σ (unitA X.O m cap) fun id => Ran X σ id m cap :=
  spec_openUnit.bind fun id => (spec_rows id m cap id).mono fun _ _ h hu => h.1 ▸ h.2 hu

theorem cols_vk {id : ℕ} {m : List (Option (Lc R))} {cap : List (Lc R)} {a n : ℕ}
    (h : Ran X σ id m fun l => cap.getD l []) (ha : 49 ≤ a) (hn : a + n ≤ 64) :
    (cols X.O id a n).map (vk σ) = (List.range n).map fun l =>
      Fidelity.call X ((absorbed X.O id m).map (vk σ)) (fun i => (cap.map (vk σ)).getD i 0) (a + l) := by
  rw [cols, List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have := List.mem_range.1 hl
  simp only [Function.comp, vk_var, getD_vk]
  exact h.2.2 _ (by omega) (by omega)

theorem SpecT.lift {α} {p : M R α} {Φ} (h : Spec X σ p Φ) :
    SpecT X σ (Transcript.lift p) fun m a m' => Φ a ∧ m' = m :=
  fun _ => h.bind fun _ => .pure fun _ h => ⟨h, rfl⟩

theorem SpecT.bind {α β} {p : T R α} {f : α → T R β} {Φ} {Ψ : α → Mach K → β → Mach K → Prop}
    (hp : SpecT X σ p Φ) (hf : ∀ a, SpecT X σ (f a) (Ψ a)) :
    SpecT X σ (p >>= f) fun m b m' => ∃ a m₁, Φ m a m₁ ∧ Ψ a m₁ b m' :=
  fun t => (hp t).bind fun r => (hf r.1 r.2).mono fun _ _ h h' => ⟨_, _, h', h⟩

theorem SpecT.mono {α} {p : T R α} {Φ Ψ : Mach K → α → Mach K → Prop} (hp : SpecT X σ p Φ)
    (h : ∀ m a m', σ (stmt 0) = 1 → Φ m a m' → Ψ m a m') : SpecT X σ p Ψ :=
  fun t => (hp t).mono fun _ h1 h2 => h _ _ _ h1 h2

theorem SpecT.pure {α} (a : α) : SpecT X σ (Pure.pure a : T R α) fun m b m' => b = a ∧ m' = m :=
  fun _ => .pure fun _ => ⟨rfl, rfl⟩

theorem spec_seqT {ι α} (f : ι → T R α) (Φ : ι → Mach K → α → Mach K → Prop) (l : List ι)
    (h : ∀ i ∈ l, SpecT X σ (f i) (Φ i)) : SpecT X σ (seqT f l) (Thread Φ l) := by
  induction l with
  | nil => exact (SpecT.pure _).mono fun m _ _ _ ⟨a, b⟩ => by subst a b; exact .nil _
  | cons i l ih =>
    refine ((h i List.mem_cons_self).bind fun a =>
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)).bind fun r => SpecT.pure _).mono ?_
    rintro m _ _ _ ⟨a, m₁, h1, r, m₂, h2, rfl, rfl⟩
    exact .cons h1 h2

theorem spec_eachT {ι α} (f : ι → T R α) (Φ : ι → Mach K → α → Mach K → Prop) (l : List ι)
    (h : ∀ i ∈ l, SpecT X σ (f i) (Φ i)) : SpecT X σ (eachT X.O l f) (Thread Φ l) := by
  refine ((spec_seqT _ Φ l fun i hi => ((SpecT.lift spec_flush).bind fun _ => h i hi).mono ?_).bind
    fun r => (SpecT.lift spec_flush).bind fun _ => SpecT.pure r).mono ?_
  · rintro m a m' _ ⟨_, _, ⟨_, rfl⟩, h⟩; exact h
  · rintro m a m' _ ⟨r, m₁, h, _, _, ⟨_, rfl⟩, rfl, rfl⟩; exact h

theorem joins : Joins X σ :=
  ⟨fun _ _ h => SpecT.lift h, fun _ _ _ _ hp hf => hp.bind hf, spec_seqT, spec_eachT⟩

theorem spec_unit (t : Tr R) : Spec X σ (unit t) fun id =>
    absorbed X.O id t.slots = absorbed X.O t.id t.slots := by
  unfold unit
  split_ifs with h
  · exact spec_alloc.mono fun _ _ _ => by simp [List.isEmpty_iff.1 h, absorbed]
  · exact .pure fun _ => rfl

theorem spec_call' (t : Tr R) : Spec X σ (call X.O t) fun r =>
    view X σ r.2 = (view X σ t).call X ∧ r.2.called = true := by
  refine (spec_unit t).bind fun id => (spec_run id _ _).bind fun _ => .pure fun _ h hid => ⟨?_, rfl⟩
  have h1 := cols_vk h (a := 56) (n := 8) (by omega) (by omega)
  have h2 := cols_vk h (a := 49) (n := 7) (by omega) (by omega)
  rw [hid] at h1 h2
  have e : absorbed X.O t.id [] = [] := rfl
  simp only [view, Mach.call, capOut, bufOut, h1, h2, hid, if_true, e,
    List.map_nil, Mach.mk.injEq, true_and]
  by_cases hd : t.drawn = true <;> rcases t.log with _ | _ <;> simp [hd]

theorem spec_call : SpecT X σ (call X.O) fun m _ m' => m' = m.call X :=
  fun t => (spec_call' t).mono fun _ _ h => h.1

theorem pend_length (t : Tr R) : (view X σ t).pend.length = t.slots.length := by simp [view, absorbed]

theorem spec_callIf (b : ℕ → Bool) :
    SpecT X σ (callIf X.O b) fun m _ m' => m' = if b m.pend.length then m.call X else m := by
  intro t
  unfold callIf
  simp only [pend_length]
  split_ifs
  · exact spec_call t
  · exact .pure fun _ => rfl

theorem spec_put (x : Option (Lc R)) : SpecT X σ (put X.O x) fun m a m' =>
    (∃ v, a = x.getD (var X.O v)) ∧ m' = m.absorb X (vk σ a) := by
  refine ((spec_callIf _).bind (Ψ := fun _ m a m' => (∃ v, a = x.getD (var X.O v)) ∧
    m' = { m with pend := m.pend ++ [vk σ a] }) fun _ t => ?_).mono ?_
  · refine (spec_unit t).bind fun id => .pure fun _ hid => ⟨⟨_, rfl⟩, ?_⟩
    simp only [view, Mach.mk.injEq, true_and, and_true, ← hid]
    simp [absorbed, List.zipIdx_append]
  · rintro m a m' _ ⟨_, _, rfl, h, rfl⟩
    exact ⟨h, by simp [Mach.absorb]⟩

theorem spec_absorb (w : Lc R) :
    SpecT X σ (absorb X.O w) fun m _ m' => IsWord σ w ∧ m' = m.absorb X (vk σ w) := by
  refine ((SpecT.lift (spec_panic _)).bind fun _ => (spec_put _).bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨_, _, ⟨h, rfl⟩, a, _, ⟨⟨v, rfl⟩, rfl⟩, -, rfl⟩
  obtain ⟨k, hk⟩ := ev_kv (X := X) (σ := σ) _ (by simpa using h)
  exact ⟨isWord_of hk, rfl⟩

theorem spec_readK :
    SpecT X σ (readK X.O) fun m a m' => IsWord σ a ∧ m' = m.absorb X (vk σ a) :=
  (spec_put none).mono fun _ _ _ _ ⟨⟨v, h⟩, h'⟩ => ⟨h ▸ isWord_var v, h'⟩

theorem spec_boundary : SpecT X σ (boundary X.O) fun m _ m' => m' = m.boundary X :=
  (spec_callIf _).mono fun m _ _ _ h => by simpa [Mach.boundary, Nat.pos_iff_ne_zero] using h

omit [Field K] in
theorem Thread.length {ι α : Type} {Φ : ι → Mach K → α → Mach K → Prop} {l m r m'}
    (h : Thread Φ l m r m') : r.length = l.length := by
  induction h <;> simp [*]

theorem spec_readKs (n : ℕ) : SpecT X σ (readKs X.O n) (ReadKs X σ n) := by
  refine (spec_seqT _ _ _ fun _ _ => spec_readK).mono fun m r m' _ h => ⟨by simpa using h.length, ?_⟩
  generalize List.range n = l at h
  induction h with
  | nil => simp [Mach.absorbAll]
  | cons h _ ih => obtain ⟨h1, rfl⟩ := h; simpa [Mach.absorbAll, h1] using ih

theorem spec_readCalls (n : ℕ) : SpecT X σ (readCalls X.O n) (ReadKs X σ (16 * n)) := by
  refine ((spec_eachT _ _ _ fun _ _ => spec_readKs 16).bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨w, m', h, rfl, rfl⟩
  rw [← List.length_range (n := n)]
  generalize List.range n = l at h
  induction h with
  | nil => simp [ReadKs, Mach.absorbAll]
  | cons h _ ih =>
    obtain ⟨h1, h2, rfl⟩ := h
    refine ⟨by simp [h1, ih.1, -List.length_flatten]; omega, ?_, ?_⟩
    · simpa only [List.flatten_cons, List.mem_append, or_imp, forall_and] using ⟨h2, ih.2.1⟩
    · simp [ih.2.2, Mach.absorbAll]

theorem ev_joined (w : List (Lc R)) (h4 : w.length ≤ 4) (h : ∀ a ∈ w, IsWord σ a) :
    ev σ (joined X.O w) = elem X (w.map (vk σ)) := by
  rw [joined, ev_joinAt, ev_nil, zero_add, elem, List.length_map,
    ← sum_subset (range_mono h4) fun p _ hp => by
      have : w.length ≤ p := by simpa using hp
      simp [this]]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.1 hp
  have := h _ (List.getElem_mem hp)
  simp only [IsWord] at this
  simp [at', hp, this]

theorem spec_readE : SpecT X σ (readE X.O) (ReadE X σ) := by
  refine ((spec_callIf _).bind fun _ => (spec_readKs 4).bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨_, _, rfl, w, _, ⟨h1, h2, rfl⟩, rfl, rfl⟩
  exact ⟨_, by simpa using h1, ev_joined w h1.le h2, by simp [Mach.element]⟩

theorem spec_block (n : ℕ) : SpecT X σ (block X.O n) fun m r m' =>
    r.length = n ∧ (∀ a ∈ r, IsWord σ a) ∧ m' = (m.absorbAll X (r.map (vk σ))).call X := by
  refine ((spec_readKs n).bind fun _ => spec_call.bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨w, _, ⟨h1, h2, rfl⟩, _, _, rfl, rfl, rfl⟩
  exact ⟨h1, h2, rfl⟩

theorem Thread.fold {α : Type} {P : ℕ → α → Prop} {g : α → Mach K → Mach K} (d : α) {n : ℕ} {m r m'}
    (h : Thread (fun i m a m' => P i a ∧ m' = g a m) (List.range n) m r m') :
    r.length = n ∧ (∀ i < n, P i (r.getD i d)) ∧
      m' = (List.range n).foldl (fun m i => g (r.getD i d) m) m := by
  have key : ∀ {l m r m'}, Thread (fun i m a m' => P i a ∧ m' = g a m) l m r m' →
      List.Forall₂ P l r ∧ m' = r.foldl (fun m a => g a m) m := by
    intro l m r m' h
    induction h with
    | nil => simp
    | cons h _ ih => obtain ⟨h1, rfl⟩ := h; exact ⟨.cons h1 ih.1, ih.2⟩
  have hl : r.length = n := by simpa using h.length
  obtain ⟨h1, rfl⟩ := key h
  refine ⟨hl, fun i hi => ?_, ?_⟩
  · have := (List.forall₂_iff_get.1 h1).2 i (by simpa using hi) (by omega)
    simpa [hl, hi] using this
  · have e : r = (List.range n).map fun i => r.getD i d :=
      List.ext_getElem (by simp [hl]) fun i h1 _ => by simp [h1]
    conv_lhs => rw [e, List.foldl_map]

theorem foldl_congr' {α β : Type} {f g : β → α → β} {l : List α} (h : ∀ a ∈ l, ∀ b, f b a = g b a)
    (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h a List.mem_cons_self]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

theorem spec_readList (n : ℕ) : SpecT X σ (readList X.O n) fun m r m' => ∃ w : ℕ → ℕ → K,
    r.length = n ∧ (∀ i < n, ev σ (r.getD i []) = elem X ((List.range 4).map (w · i))) ∧
      m' = m.list X n w := by
  have inner : SpecT X σ (eachT X.O (List.range ((n + 15) / 16)) fun b => block X.O (min 16 (n - b * 16)))
      fun m l m' => (∀ b < (n + 15) / 16, (l.getD b []).length = min 16 (n - b * 16) ∧
        ∀ a ∈ l.getD b [], IsWord σ a) ∧ m' = (List.range ((n + 15) / 16)).foldl
          (fun m b => (m.absorbAll X ((l.getD b []).map (vk σ))).call X) m :=
    (spec_eachT _ (fun b m r m' => (r.length = min 16 (n - b * 16) ∧ ∀ a ∈ r, IsWord σ a) ∧
      m' = (m.absorbAll X (r.map (vk σ))).call X) _ fun b _ =>
        (spec_block _).mono fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩).mono
      fun _ _ _ _ h => (h.fold []).2
  refine (spec_boundary.bind fun _ => (spec_eachT _ _ _ fun _ _ => inner).bind fun _ =>
    SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨_, _, rfl, w, _, h, rfl, rfl⟩
  obtain ⟨hl, hp, rfl⟩ := h.fold []
  refine ⟨fun l i => vk σ (((w.getD l []).getD (i / 16) []).getD (i % 16) []), by simp,
    fun i hi => ?_, ?_⟩
  · have e : w = (List.range 4).map fun l => w.getD l [] :=
      List.ext_getElem (by simp [hl]) fun i h1 _ => by simp [h1]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      ev_joined _ (by simp [hl])]
    · conv_lhs => rw [e]
      simp only [List.map_map]; rfl
    · intro a ha
      rw [e, List.map_map] at ha
      obtain ⟨l, hl4, rfl⟩ := List.mem_map.1 ha
      have := hp l (List.mem_range.1 hl4) (i / 16) (by omega)
      refine this.2 _ ?_
      simp only [Function.comp]
      rw [List.getD_eq_getElem (n := i % 16) _ _ (by rw [this.1]; omega)]
      exact List.getElem_mem _
  · refine foldl_congr' (fun l hl4 m => foldl_congr' (fun b hb m => ?_) m) _
    have := (hp l (List.mem_range.1 hl4) b (List.mem_range.1 hb)).1
    congr 2
    refine List.ext_getElem (by simp only [List.length_map, List.length_range', this]; omega)
      fun i h1 _ => ?_
    have hi : i < 16 := by simp only [List.length_map, this] at h1; omega
    simp only [List.getElem_map, List.getElem_range', one_mul]
    rw [show (16 * b + i) / 16 = b by omega, show (16 * b + i) % 16 = i by omega,
      List.getD_eq_getElem (n := i) _ _ (by rw [List.length_map] at h1; exact h1)]

theorem flatten_blocks {α : Type} (w : List (List α)) (n : ℕ) (hl : w.length = (n + 1) / 2)
    (h : ∀ b < (n + 1) / 2, (w.getD b []).length = 7 * min 2 (n - b * 2)) :
    w.flatten.length = 7 * n ∧ ∀ b < (n + 1) / 2, (w.flatten.drop (14 * b)).take 14 = w.getD b [] := by
  induction w generalizing n with
  | nil => simp at hl ⊢; omega
  | cons x w ih =>
    simp only [List.length_cons] at hl
    have h0 : x.length = 7 * min 2 n := by simpa using h 0 (by omega)
    have := ih (n - 2) (by omega) fun b hb => by
      have := h (b + 1) (by omega)
      simp only [List.getD_cons_succ] at this
      rw [this]; congr 2; omega
    refine ⟨by rw [List.flatten_cons, List.length_append, this.1, h0]; omega, fun b hb => ?_⟩
    rcases b with _ | b
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · have : w.flatten = [] := List.length_eq_zero_iff.1 (by rw [this.1]; omega)
        simp only [List.flatten_cons, this, List.append_nil, mul_zero, List.drop_zero, List.getD_cons_zero]
        exact List.take_of_length_le (by omega)
      · simpa using List.take_left' (l₂ := w.flatten) (show x.length = 14 by omega)
    · rw [List.flatten_cons, show 14 * (b + 1) = x.length + 14 * b by omega, ← List.drop_drop,
        List.drop_left, List.getD_cons_succ]
      exact this.2 b (by omega)

theorem spec_readDigests (n : ℕ) : SpecT X σ (readDigests X.O n) fun m r m' =>
    r.length = 7 * n ∧ (∀ a ∈ r, IsWord σ a) ∧ m' = m.digests X n (r.map (vk σ)) := by
  refine (spec_boundary.bind fun _ => (spec_eachT _ (fun b m r m' =>
    (r.length = 7 * min 2 (n - b * 2) ∧ ∀ a ∈ r, IsWord σ a) ∧
      m' = (m.absorbAll X (r.map (vk σ))).call X) _ fun b _ =>
        (spec_block _).mono fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩).bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨_, _, rfl, w, _, h, rfl, rfl⟩
  obtain ⟨hl, hp, rfl⟩ := h.fold []
  have hf := flatten_blocks w n hl fun b hb => (hp b hb).1
  refine ⟨hf.1, fun a ha => ?_, foldl_congr' (fun b hb m => ?_) _⟩
  · obtain ⟨x, hx, ha⟩ := List.mem_flatten.1 ha
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
    exact (hp b (by omega)).2 a (by rwa [List.getD_eq_getElem _ _ hb])
  · rw [← List.map_drop, ← List.map_take, hf.2 b (List.mem_range.1 hb)]

theorem two_K (X : Model K R) (k : K) : k + k = 0 :=
  (algebraMap K R).injective (by rw [map_add, map_zero]; linear_combination algebraMap K R k * X.two)

theorem spec_counter (t : Tr R) (hc : t.called = true) : Spec X σ (counter X.O t) fun r =>
    let m := view X σ t
    t.j < 31 ∧ r.2.called = true ∧
      view X σ r.2 = { m with j := m.j + 1, buf := counted X m.msg m.icap (m.j + 1), sq := 0 } := by
  refine (spec_panic _).bind fun _ => spec_alloc.bind fun id => (spec_run id _ _).bind fun _ =>
    .pure fun h1 h _ hj => ⟨by simpa using hj, hc, ?_⟩
  have h2 := cols_vk h (a := 49) (n := 7) (by omega) (by omega)
  have e1 : absorbed X.O id (t.msg.map some) = t.msg :=
    List.ext_getElem (by simp [absorbed]) fun i _ _ => by simp [absorbed]
  have e2 : (t.icap.set 5 (add X.O (t.icap.getD 5 []) (const X.O (t.j + 1)))).map (vk σ) =
      (t.icap.map (vk σ)).set 5 ((t.icap.map (vk σ)).getD 5 0 + X.wd (t.j + 1)) := by
    rw [List.map_set]
    rcases Nat.lt_or_ge 5 t.icap.length with h5 | h5
    · congr 1
      have hw := h.2.1 5 (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h5, Option.getD_some] at hw
      rw [← List.getD_eq_getElem?_getD] at hw
      have hv := hw
      rw [IsWord, ev_add, ev_const h1] at hv
      have : ev σ (t.icap.getD 5 []) = algebraMap K R (vk σ (add X.O (t.icap.getD 5 [])
          (const X.O (t.j + 1))) + X.wd (t.j + 1)) := by
        rw [map_add]; linear_combination hv - algebraMap K R (X.wd (t.j + 1)) * X.two
      rw [getD_vk, vk_eq this, add_assoc, two_K X, add_zero]
    · rw [List.set_eq_of_length_le (by simpa using h5), List.set_eq_of_length_le (by simpa using h5)]
  rw [e1, e2] at h2
  simp only [view, counted, bufOut, h2, hc, if_true]

theorem spec_refill (n : ℕ) : SpecT X σ (refill X.O n) fun m _ u => 1 ≤ n ∧ n ≤ 7 →
    u.called = true ∧ u.sq + n ≤ 7 ∧ m.squeeze X n =
      some ((u.buf.drop u.sq).take n, { u with sq := u.sq + n, drawn := true }) := by
  intro t
  unfold refill
  have hp := pend_length (X := X) (σ := σ) t
  split_ifs with h1 h2
  · refine (spec_call' t).mono fun r _ h hn => ⟨h.2, ?_, ?_⟩
    · have : (view X σ r.2).sq = 0 := congrArg Mach.sq h.1
      omega
    · have : 0 < (view X σ t).pend.length ∨ (view X σ t).called = false := by
        rw [hp]; simpa [view, List.length_pos_iff] using h1
      simp only [Mach.squeeze, hn, this, h.1]; simp
  all_goals
    have h1' : ¬ (0 < (view X σ t).pend.length ∨ (view X σ t).called = false) := by
      rw [hp]; simpa [view, List.length_pos_iff] using h1
    have hc : t.called = true := by simpa [view] using (not_or.1 h1').2
  · refine (spec_counter t hc).mono fun r _ h hn => ⟨h.2.1, ?_, ?_⟩
    · have : (view X σ r.2).sq = 0 := congrArg Mach.sq h.2.2
      omega
    · have : 7 < (view X σ t).sq + n ∧ (view X σ t).j < 31 := ⟨h2, h.1⟩
      simp only [Mach.squeeze, hn, h1', this, h.2.2]; simp
  · have : ¬ 7 < (view X σ t).sq + n := h2
    refine .pure fun _ hn => ⟨hc, by dsimp only; omega, ?_⟩
    simp only [Mach.squeeze, hn, h1', this]; simp

theorem spec_squeeze (n : ℕ) : SpecT X σ (squeeze X.O n) fun m r m' =>
    r.length = n ∧ (∀ a ∈ r, IsWord σ a) ∧ m.squeeze X n = some (r.map (vk σ), m') := by
  refine ((SpecT.lift (spec_panic _)).bind fun _ => (spec_refill n).bind
    (Ψ := fun _ u r m' => u.called = true → u.sq + n ≤ 7 → r.length = n ∧ (∀ a ∈ r, IsWord σ a) ∧
      (((u.buf.drop u.sq).take n, { u with sq := u.sq + n, drawn := true }) : List K × Mach K) =
        (r.map (vk σ), m')) fun _ u => .pure fun _ hu hn => ?_).mono ?_
  · have hu : u.called = true := hu
    have hn : u.sq + n ≤ 7 := hn
    refine ⟨by simp [cols]; omega, fun a ha => ?_, by simp [view, hu]⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take ha))
    exact isWord_var _
  · rintro m r m' _ ⟨_, _, ⟨hn, rfl⟩, _, u, h1, h2⟩
    obtain ⟨a, b, c⟩ := h1 (by simp at hn; omega)
    exact ⟨(h2 a b).1, (h2 a b).2.1, by rw [c, (h2 a b).2.2]⟩

theorem spec_chal : SpecT X σ (chal X.O) (ChalE X σ) := by
  refine ((spec_squeeze 4).bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨w, _, ⟨h1, h2, h3⟩, rfl, rfl⟩
  exact ⟨_, h3, ev_joined w h1.le h2⟩

theorem spec_chalK : SpecT X σ (chalK X.O) fun m a m' =>
    IsWord σ a ∧ m.squeeze X 1 = some ([vk σ a], m') := by
  refine ((spec_squeeze 1).bind fun _ => SpecT.pure _).mono ?_
  rintro m _ _ _ ⟨w, _, ⟨h1, h2, h3⟩, rfl, rfl⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
  exact ⟨h2 a (by simp), h3⟩

theorem spec_and (a b : Lc R) : Spec X σ (and X.O a b) fun c =>
    ev σ c = algebraMap K R (X.band (vk σ a) (vk σ b)) :=
  spec_andSlot.bind fun n => (spec_eqK _ _).bind fun _ => (spec_eqK _ _).bind fun _ =>
    .pure fun _ h2 h1 h => by
      rw [ev_var] at h1 h2
      rw [ev_var, h, vk_eq h1.symm, vk_eq h2.symm]

theorem spec_grind (g : ℕ) : SpecT X σ (grind X.O g) fun m _ m' =>
    if g = 0 then m' = m else m.Grinds X g m' := by
  unfold grind
  split_ifs
  · exact (SpecT.pure _).mono fun _ _ _ _ h => h.2
  refine (spec_readK.bind fun _ => spec_chalK.bind fun w => (SpecT.lift (spec_panic _)).bind fun _ =>
    (SpecT.lift (spec_and _ _)).bind fun _ => SpecT.lift (spec_zeroK _)).mono ?_
  rintro m _ _ h1 ⟨a, _, ⟨-, rfl⟩, w, _, ⟨-, hw⟩, _, _, ⟨hg, rfl⟩, c, _, ⟨hc, rfl⟩, h0, rfl⟩
  refine ⟨by simpa using hg, _, _, hw, (algebraMap K R).injective ?_⟩
  rw [← vk_eq (ev_const (X := X) h1 _), ← hc, h0, map_zero]

theorem view_new (salt : ℕ → Lc R) (tag : Lc R) (h : σ (stmt 0) = 1) (hw : IsWord σ tag) :
    view X σ (new X.O salt tag) = .init X (fun l => vk σ (salt l)) (vk σ tag) := by
  have e : vk σ (add X.O tag (const X.O modeFs)) = vk σ tag + X.wd (0x2c * 2 ^ 16) :=
    vk_eq (by rw [ev_add, ev_const h, map_add, ← hw]; rfl)
  simp [view, new, Mach.init, ivFs, absorbed, e, Function.comp_def, vk_nil]

theorem steps : Steps X σ where
  start := view_new
  startConst salt tag := (spec_panic _).bind fun _ => .pure fun h1 h =>
    ⟨by simpa using h, by rw [view_new _ _ h1 (isWord_of (ev_const h1 _)), vk_eq (ev_const h1 _)]⟩
  absorb := spec_absorb
  readK := spec_readK
  boundary := spec_boundary
  readKs := spec_readKs
  readCalls := spec_readCalls
  readE := spec_readE
  readEs _ := spec_seqT _ _ _ fun _ _ => spec_readE
  readList := spec_readList
  readDigests := spec_readDigests
  squeeze := spec_squeeze
  chal := spec_chal
  chals _ := spec_seqT _ _ _ fun _ _ => spec_chal
  chalK := spec_chalK
  grind := spec_grind

theorem words_of {l : List (Lc R)} (hl : l.length ≤ 16) (h : ∀ i < 16, IsWord σ (l.getD i [])) :
    ∀ a ∈ l, IsWord σ a := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa [hi] using h i (by omega)

theorem spec_callsWith {β : Type} (f : ℕ → List (Lc R) → β → M R β)
    (Φ : ℕ → List (Lc R) → β → β → Prop) (hf : ∀ k ws b, Spec X σ (f k ws b) (Φ k ws b))
    (loop : Bool) (n k : ℕ) (m : List (Option (Lc R))) (cap : ℕ → Lc R) (b : β)
    (hn : 16 * n ≤ m.length) (hm : m.length ≤ 16 * n + 16) :
    Spec X σ (callsWith X.O f loop n k m cap b) fun r =>
      (∀ l < 8, IsWord σ (cap l)) ∧ List.Forall₂ (fun x a => ∀ v, x = some v → a = v) m r.1 ∧
      (∀ a ∈ r.1, IsWord σ a) ∧ (∀ c, 49 ≤ c → c < 64 →
        σ (unitCol r.2.1 c) = chain X n (r.1.map (vk σ)) (fun l => vk σ (cap l)) c) ∧
      After Φ n k r.1 b r.2.2 := by
  induction n generalizing k m cap b with
  | zero =>
    unfold callsWith
    exact (spec_flushIf _).bind fun _ => (spec_unitA' m cap).bind fun id => (hf _ _ _).bind fun _ =>
      (spec_flushIf _).bind fun _ => .pure fun _ _ h' h _ =>
        ⟨h.2.1, absorbed_fix id m, words_of (by simpa [absorbed] using hm) h.1, h.2.2, h'⟩
  | succ n ih =>
    unfold callsWith
    refine spec_flush.bind fun _ => (spec_unitA' _ cap).bind fun id => (hf _ _ _).bind fun b₁ =>
      (ih _ (m.drop 16) _ _ (by simp; omega) (by simp; omega)).bind fun r =>
        .pure fun _ hr h' hu _ => ⟨hu.2.1, ?_, ?_, ?_, ?_⟩
    all_goals have hl : (absorbed X.O id (m.take 16)).length = 16 := by simp [absorbed]; omega
    · have := List.rel_append (absorbed_fix (X := X) id (m.take 16)) hr.2.1
      simpa only [List.take_append_drop] using this
    · intro a ha
      exact (List.mem_append.1 ha).elim (words_of hl.le hu.1 a) (hr.2.2.1 a)
    · intro c h1 h2
      have hl' : ((absorbed X.O id (m.take 16)).map (vk σ)).length = 16 := by simpa using hl
      rw [hr.2.2.2.1 c h1 h2, chain, List.map_append, List.drop_left' hl', List.take_left' hl']
      refine congrFun (chain_congr _ _ _ _ fun l hl => ?_) c
      rw [vk_var, hu.2.2 _ (by omega) (by omega)]
    · exact ⟨b₁, by rwa [List.take_left' hl], by rw [List.drop_left' hl]; exact hr.2.2.2.2⟩

theorem hashes : Hashes X σ := by
  intro β salt dom tag m f Φ b hf
  refine (spec_panic _).bind fun _ => (spec_callsWith f Φ hf _ _ _ m _ b (by omega) (by omega)).bind
    fun r => .pure fun h1 h hd => ?_
  have hv : IsWord σ (add X.O tag (const X.O (dom * 2 ^ 16 + m.length * 2 ^ 40))) := by
    simpa using h.1 6 (by omega)
  have ht : ev σ tag = algebraMap K R (vk σ (add X.O tag (const X.O (dom * 2 ^ 16 + m.length * 2 ^ 40))) +
      X.wd (dom * 2 ^ 16 + m.length * 2 ^ 40)) := by
    rw [IsWord, ev_add, ev_const h1] at hv
    rw [map_add]; linear_combination hv - algebraMap K R (X.wd _) * X.two
  refine ⟨by simp at hd; omega, isWord_of ht, h.2.1, h.2.2.1, fun a ha => ?_, ?_, h.2.2.2.2⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
    exact isWord_var _
  · rw [cols, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    have hr : dom ≠ 0x29 := by simp at hd; omega
    rw [Function.comp, vk_var, h.2.2.2.1 _ (by omega) (by omega), hashT]
    simp only [if_neg hr]
    rw [List.length_map, ← h.2.1.length_eq]
    congr 2
    funext l
    split_ifs
    · rfl
    · rw [vk_eq ht, add_assoc, two_K X, add_zero]
    · rfl

theorem rows_force : RowsStmt := fun _ _ _ _ _ _ _ => ⟨steps, joins, hashes⟩

end Aggregate.Iop.Fidelity.Transcript
