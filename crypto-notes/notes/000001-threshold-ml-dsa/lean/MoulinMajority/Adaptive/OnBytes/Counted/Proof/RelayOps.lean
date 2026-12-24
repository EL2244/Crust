import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayGet
/-! # Steps on the store that several calls share -/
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

/-- The value y is put in front of the list at o, if there is one. -/
theorem ev_pushAt {X Y : Type} [Data X] [Inj X] {r : Rep Y} {g g' : X → List Y} {o : Option X} {y : Y} (h : Ev E v g (table (listOf r)) c m)
    (h' : Ev E v o (maybe (sized b)) c' m') (h'' : Ev E v y r c'' m'') (e : ∀ z, g' z = if o = some z then y :: g z else g z) :
    Ev E v g' (table (listOf r)) (onSome c' c (pushCode (.comp c .fst) .snd (.comp c'' .fst))) (m + m' + m'' + 4 * b + 46) := by
  obtain rfl : g' = _ := funext e
  exact (Ev.caseOption (fun o : Option X => fun z => if o = some z then y :: g z else g z) h' (h.as fun _ u => by simpa using u)
    fun x => ev_push h.inRound (ev_snd x.ok) h''.inRound fun z => by simp [eq_comm]).le (by omega)
theorem weight_at {s' : HiddenStore G} (o : Option (Party G)) (h : weight s ≤ p) (e : s'.down = s.down)
    (g : ∀ x, mass s' x ≤ mass s x + if o = some x then 1 else 0) : weight s' ≤ p + 1 :=
  (weight_le o.toList 1 e fun x => by simpa using g x).trans (Nat.add_le_add h (by cases o <;> simp))

/-! ## The source -/
theorem unopened_last {l : List (Source G)} {x : Source G} (e : s.sources = l ++ [x]) (q : x.coin = none) (h : Party G) : (s.unopened h).reverse =
    (if x.owner = some h then [(x, l.length)] else []) ++ (l.zipIdx.filter fun y => y.1.owner = some h ∧ y.1.coin = none).reverse := by
  unfold HiddenStore.unopened; rw [e, List.zipIdx_append, List.filter_append]; split_ifs with a <;> simp [a, q]
theorem calls_eq (h : Party G) : ((s.unopened h).map fun x => 1 + x.1.items.length).sum = ((s.unopened h).reverse.map fun x => 1 + x.1.items.length).sum := by
  rw [List.map_reverse, List.sum_reverse]
theorem source_made : Made 300 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) o w u, store β j p s w → s.sources.length < j → 2 ^ 20 ≤ β →
    maybe seat o u → Ev E (pair w u) (HiddenStore.source { s with owner := o }) (store β j (p + 1)) g (2 * β + 2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E β j p s o w u h r l h' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩
    have S : Ev E (pair w u) s (store β j p) _ _ := inferInstance
    have g := h.1
    have U (z) := unopened_last (s := HiddenStore.source { s with owner := o }) (l := s.sources) (x := ⟨o, s.hedge, none, []⟩) rfl rfl z
    have l' : s.hedge.2 + 1 < 2 ^ β := by
      have := g.hedge; have := g.cap
      have : 2 ^ 290 ≤ 2 ^ (β - 1) := Nat.pow_le_pow_right two_pos (by omega)
      rw [show β = β - 1 + 1 by omega, pow_succ]; omega
    have H : Ev E (pair w u) (s.hedge.1, s.hedge.2 + 1) (Cost.both (sized β) (sized (β + 1))) _ _ :=
      ev_both inferInstance (Ev.tight inferInstance (Nat.succ_le_succ (Nat.size_le.2 l')))
    have X : Ev E (pair w u) ((⟨o, s.hedge, none, []⟩ : Source G), s.sources.length) (calling β) _ _ :=
      evAs (s.hedge.1, s.hedge.2, (0 : ℕ), s.sources.length, (0 : ℕ)) fun _ q => ⟨q.1, q.2.1, many_nil.2 q.2.2.1.1, q.2.2.2.1⟩
    refine (ev_done (ev_put 34 (ev_put 28 (ev_put 27 (ev_put 26 (ev_put 25 (ev_begin (HiddenStore.source { s with owner := o }) S) (H.as fun _ => id)) ((ev_snd h').as fun _ => id))
      ((ev_num 0 1).as fun _ q => ⟨q.1, Nat.zero_le _⟩))
      ((ev_next inferInstance r).as fun _ q => by simpa [slot, HiddenStore.source] using q))
      ((ev_pushAt (g := fun z => (s.unopened z).reverse) ((ev_slot 34 S).as fun _ => id) (ev_snd h') X fun z => by
        rw [U]; split_ifs <;> rfl).as fun _ => id)) { g with hedge := ?_, items := ?_, last := ?_, coins := ?_ } ?_).le (by
          norm_num [wd_eq, size_lit]; omega)
    · have := g.hedge; simp only [HiddenStore.source, List.length_append, List.length_singleton]; omega
    · exact List.forall_mem_append.2 ⟨g.items, List.forall_mem_singleton.2 ⟨Nat.zero_le _, nofun⟩⟩
    · exact fun _ => ⟨_, List.getLast?_concat .., rfl, rfl, le_rfl⟩
    · exact List.forall_mem_append.2 ⟨g.coins, List.forall_mem_singleton.2 fun q => absurd rfl q⟩
    · refine weight_at o h.2.1 rfl fun z => ?_
      unfold mass; rw [calls_eq, U, calls_eq (s := s)]
      change _ + _ ≤ _ + (List.map _ (List.reverse (List.filter _ _))).sum + _
      split_ifs <;> simp [encsOf, edgesOf, madeOf, Ends, HiddenStore.source] <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_source {o : Option (Party G)} (h : Ev E v s (store β j p) c m) (h' : Ev E v o (maybe seat) c' m') (r : s.sources.length < j) (l : 2 ^ 20 ≤ β) :
    Ev E v (HiddenStore.source { s with owner := o }) (store β j (p + 1)) (.comp source_made.code (.pair c c')) (m + m' + 1 + (2 * β + 2 ^ 13) + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ source_made.spec G E β j p s o _ _ g r l g'
abbrev itemCode : Code := .pair (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd (.comp .fst .snd)))
  (.pair (.pair .fst (.comp .fst (.comp .snd (.comp .snd (.comp .fst .snd))))) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd))))))) (.comp .snd .snd)
theorem ev_item {x : ℕ ⊕ Bytes} {a : Source G} {l : List (Source G × ℕ)} (h : Ev E v x secret c m) (h' : Ev E v ((a, n) :: l) (listOf (calling β)) c' m') :
    Ev E v (({ a with items := a.items ++ [x] }, n) :: l) (listOf (calling β)) (.comp itemCode (.pair c c')) (m + m' + 52) := by
  refine (Ev.comp (m' := 50) (h.two h') fun _ g => ?_).le (by omega)
  obtain ⟨y, _, rfl, g, g'⟩ := g
  obtain ⟨t₁, t₂, rfl, b₁, b₂⟩ := g'.split
  refine ⟨pair (pair t₁.fst (pair t₁.snd.fst (pair (pair y t₁.snd.snd.fst) t₁.snd.snd.snd))) t₂, _, rfl,
    many.cons ⟨b₁.1, b₁.2.1, ?_, b₁.2.2.2⟩ (b₂.le le_rfl), by decide⟩
  change listOf secret (a.items ++ [x]).reverse (pair y (place 2 t₁))
  simpa [listOf] using many.cons g b₁.2.2.1
theorem item_made : Made 200 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) n x w u y, store β j p s w → s.pos + n ≤ 2 ^ 25 → upto 64 n u →
    secret x y → width x = n → 32 ≤ n → Ev E (pair (pair w u) y)
      { s with pos := s.pos + n, sources := s.sources.modify (s.sources.length - 1) fun z => { z with items := z.items ++ [x] } }
      (store β j (p + 1)) g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E β j p s n x w u y h l h' h'' e e' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩; have : Has _ n u := ⟨h'⟩
    have S : Ev E (pair (pair w u) y) s (store β j p) _ _ := inferInstance
    have g := h.1
    obtain ⟨a, q, q₁, q₂, q₃⟩ := g.last (by omega)
    obtain ⟨L, q⟩ : ∃ L, s.sources = L ++ [a] := ⟨_, (List.dropLast_append_getLast? a q).symm⟩
    have M : s.sources.modify (s.sources.length - 1) (fun z => { z with items := z.items ++ [x] }) = L ++ [{ a with items := a.items ++ [x] }] := by
      rw [q, List.modify_eq_take_cons_drop (by simp)]; simp
    have A := g.items a (by simp [q])
    have W : span { a with items := a.items ++ [x] } = span a + n := by simp [span, e]
    rw [M]
    have U (z) := unopened_last (s := { s with pos := s.pos + n, sources := L ++ [{ a with items := a.items ++ [x] }] }) rfl q₂ z
    have U' (z) := unopened_last q q₂ z
    have T := (ev_slot 34 S).as (e' := fun z => (s.unopened z).reverse) (r' := table (listOf (calling β))) fun _ => id
    have K (z : Held fun z t => seat z t ∧ s.owner = some z) := ev_write (E := E) (v := pair (pair (pair w u) y) z.w) (x := z.a)
      (g' := fun i => if some z.a = some i then ({ a with items := a.items ++ [x] }, L.length) :: (s.unopened i).reverse.tail else (s.unopened i).reverse)
      T.inRound (ev_snd z.ok.1) (ev_item (Ev.soFar h'') ((T.inRound.op (z := (s.unopened z.a).reverse) (r'' := listOf (calling β)) (k := 514) .get
        (ev_snd z.ok.1) fun _ _ t t' => ⟨t'.1 ▸ t z.a, Nat.mul_le_mul_left 2 t'.2⟩).as (e' := (a, L.length) :: (s.unopened z.a).reverse.tail)
          fun _ t => by rw [U', if_pos (q₁.trans z.ok.2)] at t ⊢; exact t)) fun i => by by_cases r : i = z.a <;> simp [r, eq_comm]
    refine (ev_done (ev_put 34 (ev_put 27 (ev_begin { s with pos := s.pos + n, sources := L ++ [{ a with items := a.items ++ [x] }] } S)
      (((Ev.wantCode (e := s.pos + n)).upto l).as fun _ => id))
      ((Ev.caseOption (fun o : Option (Party G) => fun z => if o = some z then ({ a with items := a.items ++ [x] }, L.length) :: (s.unopened z).reverse.tail
        else (s.unopened z).reverse) (o := s.owner) ((inferInstance : Ev E _ s.owner (maybe seat) _ _).as
          fun _ z => by cases o : s.owner <;> rw [o] at z; exacts [z, ⟨z.1, z.2, rfl⟩]) (T.as fun _ z => by simpa using z) K).as fun _ z i => ?_))
      { g with hedge := ?_, items := ?_, last := ?_, coins := ?_ } ?_ ?_).le ?_
    · have := z i
      simp only [U' i, ← q₁] at this; simp only [U i]
      split_ifs at this ⊢ <;> exact this
    · simpa [q] using g.hedge
    · refine List.forall_mem_append.2 ⟨fun z r => g.items z (by simp [q, r]), List.forall_mem_singleton.2 ⟨by omega, ?_⟩⟩
      exact List.forall_mem_append.2 ⟨A.2, List.forall_mem_singleton.2 ⟨by omega, e ▸ h'.2⟩⟩
    · exact fun _ => ⟨_, List.getLast?_concat .., q₁, q₂, W ▸ Nat.add_le_add_right q₃ n⟩
    · exact List.forall_mem_append.2 ⟨fun z r => g.coins z (by simp [q, r]), List.forall_mem_singleton.2 fun r => absurd q₂ r⟩
    · refine weight_at a.owner h.2.1 rfl fun z => ?_
      unfold mass; rw [calls_eq, U, calls_eq (s := s), U']
      split_ifs <;> simp [encsOf, edgesOf, madeOf, Ends] <;> omega
    · intro _ r _; unfold slot; split <;> first | exact id | exact absurd (by decide) r | simp [q]
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem note_made : Made 700 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) n x w u y, store β j p s w → s.sources.length < j → 2 ^ 20 ≤ β →
    upto 64 n u → secret x y → width x = n → 32 ≤ n → Ev E (pair w (pair u y)) (s.note n x) (store β j (p + 2)) g (2 * β + 2 ^ 14) := by
  apply Exists.intro; refine ⟨fun G E β j p s n x w u y h r l h' h'' e e' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩
    have S : Ev E (pair w (pair u y)) s (store β j p) _ _ := inferInstance
    have N : Ev E (pair w (pair u y)) n (upto 64) (.comp .fst .snd) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have X : Ev E (pair w (pair u y)) x secret (.comp .snd .snd) 3 := ⟨_, _, rfl, h'', le_rfl⟩
    have A := evIte (r := fun t a => store β j (p + 1) t a ∧ t.pos + n ≤ 2 ^ 25) (d := inferInstance)
      (inferInstance : Ev E (pair w (pair u y)) (2 ^ 25 < s.pos + n) _ _ _)
      (fun _ => (ev_source S inferInstance r l).as (e' := s.source) fun _ q => ⟨q, (Nat.zero_add n).le.trans (h'.2.trans (by decide))⟩)
      fun q => S.as fun _ a => ⟨a.mono le_rfl (Nat.le_succ p) a.1.cap, not_lt.1 q⟩
    exact (((A.two N).two X).comp fun _ ⟨_, _, q, ⟨_, _, q', a, a'⟩, a''⟩ =>
      q ▸ q' ▸ item_made.spec G E β j (p + 1) _ n x _ _ _ a.1 a.2 a' a'' e e').le (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_note {x : ℕ ⊕ Bytes} (n : ℕ) (h : Ev E v s (store β j p) c m) (h' : Ev E v x secret c' m') (r : s.sources.length < j) (l : 2 ^ 20 ≤ β)
    (e : width x = n) (e' : 32 ≤ n ∧ n ≤ 64 := by decide) : Ev E v (s.note n x) (store β j (p + 2))
      (.comp note_made.code (.pair c (.pair (.num n) c'))) (m + m' + 2 * β + 2 ^ 14 + 12) :=
  have N : Ev E v n (upto 64) (.num n) 8 := ⟨_, _, rfl, ⟨rfl, e'.2⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
  ((h.two (N.two h')).comp fun _ ⟨_, _, q, g, _, _, q', g', g''⟩ => q ▸ q' ▸ note_made.spec G E β j p s n x _ _ _ g r l g' g'' e e'.1).le (by omega)

/-! ## Names -/
theorem getElem?_add {Y : Type} (l : List Y) (y : Y) (i : ℕ) : (l ++ [y])[i]? = @ite _ (i = l.length) (propDecidable _) (some y) l[i]? := by
  split_ifs with q
  · simp [q]
  · rcases Nat.lt_or_gt_of_ne q with a | a
    exacts [List.getElem?_append_left a, by rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none a.le]]
theorem name_made : Made 300 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) e o w u y, store β j p s w → s.names.length < j → secret e u →
    maybe seat o y → Ev E (pair w (pair u y)) { s with names := s.names ++ [e], namesOf := s.namesOf ++ [o] } (store β j (p + 1)) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E β j p s e o w u y h r h' h'' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩
    have A : Ev E (pair w (pair u y)) e secret (.comp .fst .snd) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have B : Ev E (pair w (pair u y)) o (maybe seat) (.comp .snd .snd) 3 := ⟨_, _, rfl, h'', le_rfl⟩
    have S : Ev E (pair w (pair u y)) s (store β j p) _ _ := inferInstance
    have g := h.1
    have U (z) := ownedBy_add g.lens.2.2 e o z
    refine (ev_done (ev_put 33 (ev_put 15 (ev_put 14 (ev_begin { s with names := s.names ++ [e], namesOf := s.namesOf ++ [o] } S)
      ((ev_next inferInstance r).as fun _ q => by simpa [slot] using q))
      ((ev_write (g := fun n : ℕ => s.names[n]?) (x := s.names.length) (y := some e) ((ev_slot 15 S).as fun _ => id) inferInstance inferInstance
        (getElem?_add s.names e)).as fun _ => id))
      ((ev_pushAt (g := fun z => (ownedBy s.names s.namesOf z).reverse) (o := o) (y := e) ((ev_slot 33 S).as fun _ => id) B A
        fun z => by rw [U]; split_ifs <;> simp).as fun _ => id)) { g with lens := ⟨g.lens.1, g.lens.2.1, by simp [g.lens.2.2]⟩ } ?_).le
          (by decide +kernel)
    refine weight_at o h.2.1 rfl fun z => ?_
    unfold mass; rw [U]
    split_ifs <;> simp [encsOf, edgesOf, madeOf, Ends, HiddenStore.unopened] <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_name {e : ℕ ⊕ Bytes} {o : Option (Party G)} (h : Ev E v s (store β j p) c m) (h' : Ev E v e secret c' m') (h'' : Ev E v o (maybe seat) c'' m'')
    (r : s.names.length < j) : Ev E v { s with names := s.names ++ [e], namesOf := s.namesOf ++ [o] } (store β j (p + 1))
      (.comp name_made.code (.pair c (.pair c' c''))) (m + m' + m'' + 2 ^ 13 + 3) :=
  ((h.two (h'.two h'')).comp fun _ ⟨_, _, q, g, _, _, q', g', g''⟩ => q ▸ q' ▸ name_made.spec G E β j p s e o _ _ _ g r g' g'').le (by omega)
theorem lookup_add {X Y : Type} [BEq X] [LawfulBEq X] (l : List (X × Y)) (a : X) (y : Y) (z : X) :
    (l ++ [(a, y)]).lookup z = if z = a then some ((l.lookup a).getD y) else l.lookup z := by
  rw [List.lookup_append]; split_ifs with q
  · subst q; cases l.lookup z <;> simp
  · simp [List.lookup_cons, beq_false_of_ne q]
theorem found_add {X Y : Type} [DecidableEq Y] (l : List (X × Y)) (a : X) (y z : Y) : ((l ++ [(a, y)]).find? (·.2 = z)).map (·.1) =
    @ite _ (z = y) (propDecidable _) (some (((l.find? (·.2 = y)).map (·.1)).getD a)) ((l.find? (·.2 = z)).map (·.1)) := by
  rw [List.find?_append]; split_ifs with q
  · subst q; cases l.find? (·.2 = z) <;> simp
  · simp [Ne.symm q]
theorem show_made : Made 300 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (n : ℕ) x w u y, store β j p s w → hid n u → block x y →
    Ev E (pair w (pair u y)) { s with disclosed := s.disclosed ++ [(n, x)] } (store β j p) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E β j p s n x w u y h h' h'' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩
    have A : Ev E (pair w (pair u y)) n hid (.comp .fst .snd) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have S : Ev E (pair w (pair u y)) s (store β j p) _ _ := inferInstance
    have B : Ev E (pair w (pair u y)) x block (.comp .snd .snd) 3 := ⟨_, _, rfl, h'', le_rfl⟩
    have X := B.as (e' := x) (r' := sized 514) fun _ q => q.1
    have F := ev_read (h := S) 1 (g := fun z => (s.disclosed.find? (·.2 = z)).map (·.1)) (r := maybe cnt) X fun _ => id
    refine (ev_done (ev_put 20 (ev_put 1 (ev_begin { s with disclosed := s.disclosed ++ [(n, x)] } S)
      ((ev_write (r := maybe cnt) ((ev_slot 1 S).as fun _ => id) X Ev.want (found_add s.disclosed n x)).as fun _ => id))
      ((ev_write (r := maybe block) ((ev_slot 20 S).as fun _ => id) A Ev.want (lookup_add s.disclosed n x)).as fun _ => id))
      { h.1 with blocks := ⟨h.1.blocks.1, List.forall_mem_append.2 ⟨h.1.blocks.2, List.forall_mem_singleton.2 h''.2⟩⟩ } h.2.1).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_show {x : Bytes} (h : Ev E v s (store β j p) c m) (h' : Ev E v n hid c' m') (h'' : Ev E v x block c'' m'') :
    Ev E v { s with disclosed := s.disclosed ++ [(n, x)] } (store β j p) (.comp show_made.code (.pair c (.pair c' c''))) (m + m' + m'' + 2 ^ 13 + 3) :=
  ((h.two (h'.two h'')).comp fun _ ⟨_, _, q, g, _, _, q', g', g''⟩ => q ▸ q' ▸ show_made.spec G E β j p s n x _ _ _ g g' g'').le (by omega)
/-- 64 fresh bytes. -/
theorem block_made : Made 100 fun g => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v, Cost.Ex E δ J v (fresh 64) block g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · apply exLe
    · apply exMap inferInstance
      exact fun z => evAs z.a fun _ e => ⟨sized_le (by decide) e, List.length_ofFn⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
