import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayEnds
/-! # New KEM secrets, encapsulations, pair keys and edges -/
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

theorem get_add {Y : Type} (l : List Y) (y : Y) (i : ℕ) : (l ++ [y])[i]? = if i = l.length then some y else l[i]? := by
  rcases lt_trichotomy i l.length with e | e | e
  · rw [List.getElem?_append_left e, if_neg e.ne]
  · simp [e]
  · rw [if_neg e.ne', List.getElem?_eq_none e.le, List.getElem?_eq_none (by simp; omega)]
theorem get_new {Y : Type} (l : List Y) (y : Y) (i : ℕ) : (l ++ [y])[i]? = @ite _ (i = l.length) (propDecidable _) (some y) l[i]? := by
  rw [get_add]; congr
theorem ev_some {Y : Type} {r : Rep Y} {y : Y} (h : Ev E v y r c m) : Ev E v (some y) (maybe r) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
theorem ev_longer {Y : Type} {l : List Y} {y : Y} (h : Ev E v l.length hid c m) (e : l.length < j) :
    Ev E v (l ++ [y]).length (upto j) (ap .add c (.num 1)) (m + 298) := List.length_append ▸ (ev_next h e).le (by omega)
theorem mem_add {Y : Type} {l : List Y} {y : Y} {P : Y → Prop} (h : ∀ x ∈ l, P x) (g : P y) : ∀ x ∈ l ++ [y], P x := fun x e =>
  (List.mem_append.1 e).elim (h x) fun e => List.mem_singleton.1 e ▸ g

theorem inl_add {l : List (ℕ ⊕ Bytes)} {e : ℕ ⊕ Bytes} (h : ∀ c, .inl c ∈ l → c < n) (g : ∀ c, e = .inl c → c < n) :
    ∀ c, .inl c ∈ l ++ [e] → c < n := fun c q => (List.mem_append.1 q).elim (h c) fun q => g c (List.mem_singleton.1 q).symm

/-! ## A KEM secret -/
theorem kem_made : Made 100 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) e w u, store β j p s w → s.kems.length < j → secret e u →
    (∀ c, e = .inl c → c < s.cts.length) → Ev E (pair w u) { s with kems := s.kems ++ [e] } (store β j p) g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun G E β j p s e w u h r h' l => ?_, ?_⟩
  · have S : Ev E (pair w u) s _ .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    exact (ev_done (s' := { s with kems := s.kems ++ [e] }) (ev_put 10 (ev_put 9 (ev_begin _ S) ((ev_longer inferInstance r).as fun _ => id))
      ((ev_write (x := s.kems.length) ((ev_slot 10 S).as fun _ => id) inferInstance (ev_some (ev_snd h')) (get_new s.kems e)).as fun _ => id))
      { h.1 with kems := inl_add h.1.kems l } h.2.1).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_kem {e : ℕ ⊕ Bytes} (h : Ev E v s (store β j p) c m) (h' : Ev E v e secret c' m') (r : s.kems.length < j) (l : ∀ c, e = .inl c → c < s.cts.length) :
    Ev E v { s with kems := s.kems ++ [e] } (store β j p) (.comp kem_made.code (.pair c c')) (m + m' + 1 + 2 ^ 11 + 1) :=
  (h.two h').comp fun _ ⟨_, _, q, a, a'⟩ => q ▸ kem_made.spec G E β j p s e _ _ a r a' l

/-! ## A pair key -/
def paired (s : HiddenStore G) (o : Party G) (e : ℕ ⊕ Bytes) : HiddenStore G := { s with pairsOf := s.pairsOf ++ [some o], pairs := s.pairs ++ [e] }
theorem paired_made : Made 300 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) o e w u y, store β j p s w → s.pairs.length < j → seat o u →
    secret e y → (∀ c, e = .inl c → c < s.cts.length) → Ev E (pair (pair w u) y) (paired s o e) (store β j (p + 1)) g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E β j p s o e w u y h r h' h'' l => ?_, ?_⟩
  · have S : Ev E (pair (pair w u) y) s _ (.comp .fst .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have O : Ev E (pair (pair w u) y) o _ (.comp .snd .fst) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have q (x) := ownedBy_add h.1.lens.2.1 e (some o) x
    have W : weight (paired s o e) ≤ weight s + 1 := weight_le [o] 1 rfl fun x => by
      change (encsOf s x).length + (edgesOf s x).length + (madeOf s x).length + (ownedBy (s.pairs ++ [e]) (s.pairsOf ++ [some o]) x).length +
        (ownedBy s.names s.namesOf x).length + ((s.unopened x).map fun x => 1 + x.1.items.length).sum ≤ _
      simp only [q, mass, Option.some.injEq, List.mem_singleton, eq_comm (a := x), List.length_append]
      split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega
    refine (ev_done (ev_put 32 (ev_put 13 (ev_put 12 (ev_put 11 (ev_begin (paired s o e) S) ((ev_longer inferInstance r).as fun _ => id))
      ((ev_write (x := s.pairs.length) ((ev_slot 12 S).as fun _ => id) inferInstance (ev_some (ev_snd h'')) (get_new s.pairs e)).as fun _ => id))
      ((ev_write (g := fun n => s.pairsOf.getD n none) (g' := fun n => (s.pairsOf ++ [some o]).getD n none) (x := s.pairs.length)
        ((ev_slot 13 S).as fun _ => id) inferInstance (ev_some O) fun n => ?_).as fun _ => id))
      ((ev_push (g := fun x => (ownedBy s.pairs s.pairsOf x).reverse) (g' := fun x => (ownedBy (s.pairs ++ [e]) (s.pairsOf ++ [some o]) x).reverse)
        ((ev_slot 32 S).as fun _ => id) O (ev_snd h'') fun x => ?_).as fun _ => id))
      { h.1 with lens := ⟨h.1.lens.1, by simp [paired, h.1.lens.2.1], h.1.lens.2.2⟩, pairs := inl_add h.1.pairs l }
      (W.trans (Nat.succ_le_succ h.2.1))).le (by decide +kernel)
    · simp only [List.getD_eq_getElem?_getD, get_add, h.1.lens.2.1]; split_ifs <;> rfl
    · simp only [q, Option.some.injEq, eq_comm (a := x)]; split_ifs <;> simp
  · exact Sized.out.trans (by decide +kernel)
theorem ev_paired {o : Party G} {e : ℕ ⊕ Bytes} (h : Ev E v s (store β j p) c m) (h' : Ev E v o seat c' m') (h'' : Ev E v e secret c'' m'')
    (r : s.pairs.length < j) (l : ∀ c, e = .inl c → c < s.cts.length) : Ev E v (paired s o e) (store β j (p + 1))
      (.comp paired_made.code (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + 2 ^ 12 + 1) :=
  ((h.two h').two h'').comp fun _ ⟨_, _, q, ⟨_, _, q', a, a'⟩, a''⟩ => q ▸ q' ▸ paired_made.spec G E β j p s o e _ _ _ a r a' a'' l

/-! ## An edge -/
def joined (s : HiddenStore G) (x : ℕ × Bytes) (y : (ℕ ⊕ Bytes) × Bytes) (z : Bytes) : HiddenStore G :=
  { s with edges := s.edges ++ [(x, y)], halves := s.halves ++ [(x.1, z)] }
theorem joined_made : Made 700 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) x y z w u u' u'', store β j p s w → s.edges.length < j →
    entry β x u → sized (big β + 2 ^ 13) y u' → block z u'' → x.1 < s.cts.length →
    Ev E (pair (pair (pair w u) u') u'') (joined s x y z) (store β j (p + 2)) g (4 * big β + 2 ^ 16) := by
  apply Exists.intro; refine ⟨fun G E β j p s x y z w u u' u'' h r h₁ h₂ h₃ l => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩; have : Has _ x u := ⟨h₁⟩; have : Has _ y u' := ⟨h₂⟩
    have S : Ev E (pair (pair (pair w u) u') u'') s _ _ _ := inferInstance
    have X : Ev E (pair (pair (pair w u) u') u'') x _ _ _ := inferInstance
    have A : Ev E (pair (pair (pair w u) u') u'') x.1 hid _ _ := inferInstance
    have Z : Ev E (pair (pair (pair w u) u') u'') (some ((s.halves.lookup x.1).getD z)) (maybe block) _ _ :=
      ev_some (Ev.caseOption (fun o : Option Bytes => o.getD z) inferInstance (ev_snd h₃) fun q => ev_snd q.ok)
    have q (o) : edgesOf (joined s x y z) o = edgesOf s o ++ if Ends s o x.1 then [x] else [] := by
      change List.filter (fun e => decide (Ends s o e.1)) ((s.edges ++ [(x, y)]).map (·.1)) = _
      rw [List.map_append, List.filter_append]; split_ifs with e <;> simp [edgesOf, e]
    have W : weight (joined s x y z) ≤ weight s + 2 * 1 + 0 := weight_ends x.1 1 0 none rfl fun o => by
      change (encsOf s o).length + (edgesOf (joined s x y z) o).length + (madeOf s o).length + (ownedBy s.pairs s.pairsOf o).length +
        (ownedBy s.names s.namesOf o).length + ((s.unopened o).map fun x => 1 + x.1.items.length).sum ≤ _
      simp only [q, mass, List.length_append]
      split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega
    refine (ev_done (ev_put 30 (ev_put 17 (ev_put 16 (ev_begin (joined s x y z) S)
      ((Ev.insert (s' := s.edges ++ [(x, y)]) (inferInstance : Ev E _ s.edges _ _ _) (Ev.wantCode (e := ((x.1, x.2), y))) (by simp [or_comm])).as fun _ => id))
      ((ev_write (g := fun c => s.halves.lookup c) (g' := fun c => (s.halves ++ [(x.1, z)]).lookup c) ((ev_slot 17 S).as fun _ => id) A Z
        fun c => ?_).as fun _ => id))
      ((ev_ends (g := fun o => (edgesOf s o).reverse) (g' := fun o => (edgesOf (joined s x y z) o).reverse) S ((ev_slot 30 S).as fun _ => id) A X
        fun o => ?_).as fun _ => id))
      { h.1 with few := ⟨by simpa [joined] using r, h.1.few.2⟩, edges := mem_add h.1.edges l } (by have := h.2.1; omega)).le (by omega)
    · rw [List.lookup_append]; split_ifs with e
      · subst e; cases s.halves.lookup x.1 <;> simp
      · simp [List.lookup, show (c == x.1) = false by simpa using e]
    · rw [q]; split_ifs <;> simp
  · exact Sized.out.trans (by decide +kernel)
theorem ev_joined {x y z} (h : Ev E v s (store β j p) c m) (h' : Ev E v x (entry β) c' m') (h'' : Ev E v y (sized (big β + 2 ^ 13)) c'' m'')
    (h₃ : Ev E v z block c₃ m₃) (r : s.edges.length < j) (l : x.1 < s.cts.length) : Ev E v (joined s x y z) (store β j (p + 2))
      (.comp joined_made.code (.pair (.pair (.pair c c') c'') c₃)) (m + m' + 1 + m'' + 1 + m₃ + 1 + (4 * big β + 2 ^ 16) + 1) :=
  (((h.two h').two h'').two h₃).comp fun _ ⟨_, _, q, ⟨_, _, q', ⟨_, _, q'', a, a'⟩, a''⟩, a₃⟩ =>
    q ▸ q' ▸ q'' ▸ joined_made.spec G E β j p s x y z _ _ _ _ a r a' a'' a₃ l

/-! ## An encapsulation -/
def sealed (s : HiddenStore G) (x y : Party G × Bytes) : HiddenStore G := { s with cts := s.cts ++ [y], caps := s.caps ++ [x] }
section
variable {x y : Party G × Bytes} (g : Good β j s) {o : Party G}
include g
theorem ends_old (e : n < s.cts.length) : Ends (sealed s x y) o n ↔ Ends s o n := by
  simp only [Ends, sealed, get_add, g.lens.1, if_neg e.ne]
theorem encs_sealed : encsOf (sealed s x y) o = encsOf s o ++ if x.1 = o ∨ y.1 = o then [s.cts.length] else [] := by
  have : Ends (sealed s x y) o s.cts.length ↔ x.1 = o ∨ y.1 = o := by simp [Ends, sealed, get_add, g.lens.1]
  rw [encsOf, show (sealed s x y).cts.length = s.cts.length + 1 by simp [sealed], List.range_succ, List.filter_append, List.filter_singleton,
    List.filter_congr (q := (Ends s o ·)) fun n e => decide_eq_decide.2 (ends_old g (List.mem_range.1 e))]
  simp only [this, encsOf]; split_ifs with e <;> simp [e]
theorem edges_sealed : edgesOf (sealed s x y) o = edgesOf s o := List.filter_congr fun _ e =>
  let ⟨z, a, e⟩ := List.mem_map.1 e; decide_eq_decide.2 (ends_old g (e ▸ g.edges z a))
theorem made_sealed : madeOf (sealed s x y) o = madeOf s o := List.filter_congr fun z e => decide_eq_decide.2 (ends_old g (g.made z e))
end
theorem idx_add {Y : Type} [BEq Y] [LawfulBEq Y] (l : List Y) (y z : Y) :
    (l ++ [y]).idxOf? z = if z = y then some ((l.idxOf? y).getD l.length) else l.idxOf? z := by
  simp only [List.idxOf?, List.findIdx?_append]; split_ifs with e
  · subst e; cases l.findIdx? (· == z) <;> simp
  · simp [List.findIdx?_cons, Ne.symm e]
theorem ev_used {x : Party G × Party G} [h : Ev E v s (store β j p) c m] (h' : Ev E v x (sized b) c' m') :
    Ev E v ((s.caps.zip s.cts).countP fun c => c.1.1 = x.1 ∧ c.2.1 = x.2) cnt (ap .get (getCode 8 c) c') (m + m' + 2 * b + 25) :=
  ev_read 8 (g := fun p : Party G × Party G => (s.caps.zip s.cts).countP fun c => c.1.1 = p.1 ∧ c.2.1 = p.2) h' fun _ => id
theorem sealed_made : Made 700 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) x y w u, store β j p s w → s.cts.length < j → capsule (x, y) u →
    Ev E (pair w u) (sealed s x y) (store β j (p + 2)) g (2 ^ 17) := by
  apply Exists.intro; refine ⟨fun G E β j p s x y w u h r h' => ?_, ?_⟩
  · have S : Ev E (pair w u) s _ .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have A : Ev E (pair w u) x.1 seat (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, h'.1.1, le_rfl⟩
    have B : Ev E (pair w u) y.1 seat (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, h'.2.1, le_rfl⟩
    have C : Ev E (pair w u) y.2 (sized (2 ^ 14)) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, h'.2.2, le_rfl⟩
    have N : Ev E (pair w u) s.cts.length hid _ _ := inferInstance
    have K := Ev.wantCode (E := E) (v := pair w u) (e := (x.1, y.1))
    have z : (s.caps ++ [x]).zip (s.cts ++ [y]) = s.caps.zip s.cts ++ [(x, y)] := List.zip_append h.1.lens.1
    have z' : (s.caps.zip s.cts).length = s.cts.length := by simp [h.1.lens.1]
    have few : ((s.caps.zip s.cts).countP fun c => c.1.1 = x.1 ∧ c.2.1 = y.1) < j := (List.countP_le_length.trans z'.le).trans_lt r
    have U := (ev_next ((ev_used K).as fun _ q => hid_of ⟨q.1, few.le⟩ h.1.cap) few).as (r' := cnt) fun _ q => sized_le (by decide) (hid_of q h.1.cap)
    have W : weight (sealed s x y) ≤ weight s + 2 * 1 := weight_le [x.1, y.1] 1 rfl fun o => by
      change (encsOf (sealed s x y) o).length + (edgesOf (sealed s x y) o).length + (madeOf (sealed s x y) o).length + (ownedBy s.pairs s.pairsOf o).length +
        (ownedBy s.names s.namesOf o).length + ((s.unopened o).map fun x => 1 + x.1.items.length).sum ≤ _
      simp only [encs_sealed h.1, edges_sealed h.1, made_sealed h.1, mass, List.length_append, List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := o)]
      split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega
    have up {c} (e : c < s.cts.length) : c < (s.cts ++ [y]).length := by simp; omega
    refine (ev_done (ev_put 29 (ev_put 8 (ev_put 7 (ev_put 6 (ev_put 5 (ev_begin (sealed s x y) S) ((ev_longer N r).as fun _ => id))
      ((ev_write (x := (y.1, y.2)) ((ev_slot 6 S).as fun _ => id) Ev.wantCode (ev_some (Ev.caseOption (fun o : Option ℕ => o.getD s.cts.length)
        (inferInstance : Ev E _ (s.cts.idxOf? (y.1, y.2)) _ _ _) N fun q => ev_snd q.ok)) (idx_add s.cts y)).as fun _ => id))
      ((ev_write (g' := fun c : ℕ => ((s.caps ++ [x]).zip (s.cts ++ [y]))[c]?) ((ev_slot 7 S).as fun _ => id) N (ev_some (ev_snd h'))
        fun c => by rw [z, get_new, z']).as fun _ => id))
      ((ev_write (g := fun p : Party G × Party G => (s.caps.zip s.cts).countP fun c => c.1.1 = p.1 ∧ c.2.1 = p.2)
        (g' := fun p => ((s.caps ++ [x]).zip (s.cts ++ [y])).countP fun c => c.1.1 = p.1 ∧ c.2.1 = p.2) ((ev_slot 8 S).as fun _ => id) K U
        fun p => ?_).as fun _ => id))
      ((((((ev_slot 29 S).two N).two (A.two B)).comp fun _ ⟨_, _, e, ⟨_, _, e', a, a'⟩, _, _, e'', b, b'⟩ => e ▸ e' ▸ e'' ▸
        twice_made.spec G E ℕ hid (fun o => (encsOf s o).reverse) x.1 y.1 s.cts.length _ _ _ _ a b b' a')).as fun _ q o => ?_))
      { h.1 with
        lens := ⟨by simp [sealed, h.1.lens.1], h.1.lens.2⟩, kems := fun c q => up (h.1.kems c q), pairs := fun c q => up (h.1.pairs c q)
        edges := fun c q => up (h.1.edges c q), made := fun c q => up (h.1.made c q), shown := ⟨h.1.shown.1, fun c q => up (h.1.shown.2 c q)⟩ }
      (by have := h.2.1; omega) fun i n t => ?_).le (by decide +kernel)
    · rw [z, List.countP_append, List.countP_singleton]; split_ifs with e e' e'
      · rw [e']
      · exact absurd (Prod.ext (of_decide_eq_true e).1.symm (of_decide_eq_true e).2.symm) e'
      · subst e'; simp at e
      · rfl
    · have := q o
      dsimp only at this ⊢
      rw [encs_sealed h.1]; split_ifs at this ⊢ <;> simpa using this
    · unfold slot; split
      case h_3 =>
        refine fun q k => (congrArg (maybe (Cost.both cnt cnt) · (t.get (code k).path)) ?_).mp (q k)
        refine List.find?_congr fun c e => decide_eq_decide.2 ?_
        have := h.1.shown.2 _ (List.fst_mem_of_mem_zipIdx e)
        simp only [sealed, HiddenStore.secret, get_add, h.1.lens.1, if_neg this.ne]
      case h_31 => simp only [edges_sealed h.1]; exact id
      case h_32 => simp only [made_sealed h.1]; exact id
      all_goals first | exact id | exact absurd (by decide) n
  · exact Sized.out.trans (by decide +kernel)
theorem ev_sealed {x y} (h : Ev E v s (store β j p) c m) (h' : Ev E v (x, y) capsule c' m') (r : s.cts.length < j) :
    Ev E v (sealed s x y) (store β j (p + 2)) (.comp sealed_made.code (.pair c c')) (m + m' + 1 + 2 ^ 17 + 1) :=
  (h.two h').comp fun _ ⟨_, _, q, a, a'⟩ => q ▸ sealed_made.spec G E β j p s x y _ _ a r a'
end MoulinMajority.Adaptive.OnBytes.Code.Relay
