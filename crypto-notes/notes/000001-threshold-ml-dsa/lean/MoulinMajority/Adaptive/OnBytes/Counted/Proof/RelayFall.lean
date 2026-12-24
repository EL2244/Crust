import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallCalls
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallStated
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallSunk
/-! # The fall of a host -/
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
variable (k : Kit G)

theorem mass_le (e : h ∉ s.down) : mass s h ≤ weight s :=
  Finset.single_le_sum (f := mass s) (fun _ _ => Nat.zero_le _) (by simpa using e)
theorem mass_eq : mass s h = (encsOf s h).length + (edgesOf s h).length + (madeOf s h).length + (ownedBy s.pairs s.pairsOf h).length +
    (ownedBy s.names s.namesOf h).length + ((s.unopened h).length + reads (s.unopened h)) := by
  simp [mass, reads, List.sum_map_add]
theorem lists_le (g : store β j p s w) : (edgesOf s h).length ≤ j ∧ (madeOf s h).length ≤ j ∧ (s.unopened h).length ≤ j ∧
    (ownedBy s.names s.namesOf h).length ≤ j :=
  ⟨(List.length_filter_le ..).trans (by simpa using g.1.few.1), (List.length_filter_le ..).trans g.1.few.2,
    (List.length_filter_le ..).trans (by simpa using (g.2.2 28).2), (List.length_filterMap_le ..).trans
      ((List.length_zip.trans_le (min_le_left ..)).trans (g.2.2 14).2)⟩
theorem unopened_le (g : Good β j s) (x) (q : x ∈ s.unopened h) : x.1.items.length ≤ 2 ^ 20 :=
  items_le (g.items x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 q).1)))
theorem mass_lt (g : store β j p s w) : mass s h < 2 ^ 320 := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := lists_le (h := h) g
  have l₅ : (encsOf s h).length ≤ j := (List.length_filter_le ..).trans (by simpa using (g.2.2 5).2)
  have l₆ : (ownedBy s.pairs s.pairsOf h).length ≤ j :=
    (List.length_filterMap_le ..).trans ((List.length_zip.trans_le (min_le_left ..)).trans (g.2.2 11).2)
  have := List.sum_le_card_nsmul ((s.unopened h).map (·.1.items.length)) _ (List.forall_mem_map.2 (unopened_le g.1))
  have := g.1.cap
  rw [mass_eq, reads]; simp only [List.length_map, smul_eq_mul] at *; omega
theorem lists_made : Made 1000 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (h : Party G) w u, store β j p s w → seat h u →
    Ev E (pair w u) (keysOf s h, runsOf s h, s.unopened h, ownedBy s.names s.namesOf h)
      (Cost.both (listOf (entry β)) (Cost.both (listOf (Cost.both (entry β) hid)) (Cost.both (listOf (calling β)) (listOf secret)))) g
      (mass s h * 2 ^ 12 + 2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E β j p s h w u g g' => ?_, ?_⟩
  · have : Has _ s w := ⟨g⟩; have : Has _ h u := ⟨g'⟩
    obtain ⟨l₁, l₂, l₃, l₄⟩ := lists_le (h := h) g
    have := g.1.cap
    have back (i : ℕ) {X : Type} {r : Rep X} (f : Party G → List X) (e : ∀ u, slot β j i s u → table (listOf r) (fun h => (f h).reverse) u)
        (l : (f h).length ≤ j) (l' : i < 2 ^ 6) := ev_back (E := E) (v := pair w u) (x := f h)
      (ev_read (h := inferInstance) i (g := fun h => (f h).reverse) (ev_snd g') e l') (by omega)
    have A : Ev E (pair w u) (edgesOf s h) (many _ (edgesOf s h).length) _ _ := (back 30 (edgesOf s) (fun _ => id) l₁ (by decide)).as fun _ => id
    have B : Ev E (pair w u) (madeOf s h) (many _ (madeOf s h).length) _ _ := (back 31 (madeOf s) (fun _ => id) l₂ (by decide)).as fun _ => id
    have a := Nat.mul_le_mul_left (edgesOf s h).length (Nat.size_le.2 (show (edgesOf s h).length < 2 ^ 330 by omega))
    have b := Nat.mul_le_mul_left (madeOf s h).length (Nat.size_le.2 (show (madeOf s h).length < 2 ^ 330 by omega))
    refine (ev_both ((inferInstance : Ev E (pair w u) ((edgesOf s h).filter (·.1 ∉ s.shownKems)) _ _ _).as (e' := keysOf s h) (r' := listOf _) fun _ q => many.le q le_rfl)
      (ev_both ((inferInstance : Ev E (pair w u) ((madeOf s h).filter (·.1.1 ∉ s.shownKems)) _ _ _).as (e' := runsOf s h) (r' := listOf _)
        fun _ q => many.le q le_rfl)
      (ev_both (back 34 s.unopened (fun _ => id) l₃ (by decide)) (back 33 (ownedBy s.names s.namesOf) (fun _ => id) l₄ (by decide))))).le ?_
    rw [mass_eq]; simp only [show max 1 2 = 2 from rfl, show max 4 1 = 4 from rfl, Nat.mul_add, Nat.add_mul]; omega
  · exact Sized.out.trans (by decide +kernel)
section
variable {X Y Z : Type} {x : X} {y : Y} {z : Z} {r : Rep X} {r' : Rep Y} {r'' : Rep Z} {q : Prog Q R α} {o : Rep α}
  (g : Ev E v x r c m) (g' : Ev E v y r' c' m')
include g g'
theorem ev_two (H : ∀ u u', r x u → r' y u' → Ev E (pair u u') z r'' c₃ n) : Ev E v z r'' (.comp c₃ (.pair c c')) (m + m' + 1 + n + 1) :=
  (g.two g').comp fun _ ⟨_, _, e, a, b⟩ => e ▸ H _ _ a b
theorem ex_two (H : ∀ u u', r x u → r' y u' → Cost.Ex E δ J (pair u u') q o c₃ n) :
    Cost.Ex E δ J v q o (.comp c₃ (.pair c c')) (m + m' + 1 + n + 1) := Ex.from (g.two g') fun _ ⟨_, _, e, a, b⟩ => e ▸ H _ _ a b
theorem ex_three (g'' : Ev E v z r'' c'' m'') (H : ∀ u u' u'', r x u → r' y u' → r'' z u'' → Cost.Ex E δ J (pair (pair u u') u'') q o c₃ n) :
    Cost.Ex E δ J v q o (.comp c₃ (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + n + 1) :=
  ex_two (g.two g') g'' fun _ _ ⟨_, _, e, a, b⟩ d => e ▸ H _ _ _ a b d
end
theorem fall_made : Made 40000 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) b j p h set pads
    (s : HiddenStore G) v w, secCall β (.fall h set pads) v → store β j p s w → h ∉ s.down → leakBits β j ≤ b →
    Cost.Ex E δ J (pair v w) (s.fall h set pads) (stating β (secReply b (.fall h set pads)) j (p - mass s h) s.fixed (mass s h) (set.length + pads.length)) g
      ((set.length + pads.length + 1) * 2 ^ 36 + mass s h * (16 * big β)) := by
  apply Exists.intro; refine ⟨fun E β π L δ Q R J b j p h set pads s v w ⟨a₁, a₂, e, g₁, g₂, g₃⟩ g o lb => ?_, ?_⟩
  · subst e
    obtain ⟨l₁, l₂, l₃, l₄⟩ := lists_le (h := h) g
    have cap := g.1.cap
    have k₁ : (keysOf s h).length ≤ (edgesOf s h).length := List.length_filter_le ..
    have k₂ : (runsOf s h).length ≤ (madeOf s h).length := List.length_filter_le ..
    have k₃ : (keysOf s h).length < 2 ^ 330 := by omega
    have k₄ : (runsOf s h).length < 2 ^ 330 := by omega
    have k₅ : (runsOf s h).length + (s.unopened h).length + (ownedBy s.names s.namesOf h).length < 2 ^ 300 := by omega
    have few := unopened_le (h := h) g.1
    rw [fall_eq g.1.lens.1]
    apply exLe
    · apply exKeep (x := h) (r := seat) (c := .comp (placeCode 1) .fst) (m := 5) ⟨code h, 5, rfl, Code.Safe.seat_sized (E := E) h, le_rfl⟩
      intro u hu
      apply exKeep (ev_two (Ev.soFar g) (ev_snd hu) (lists_made.spec G E β j p s h))
      intro y hy
      have : Has _ s w := ⟨g⟩; have : Has _ h u := ⟨hu⟩
      have part (i : ℕ) {X : Type} {r : Rep X} {x : X} (q : r x (place i y)) (z) : Var (pair z y) x r (.comp (placeCode i) .snd) (2 * i + 3) :=
        ⟨fun E => evAfter (n := 2 * i + 1) (k := 1) ⟨_, _, Adaptive.Code.run_place i y, q, le_rfl⟩ rfl⟩
      have := part 0 (x := keysOf s h) hy.1; have := part 1 (x := runsOf s h) hy.2.1; have := part 2 (x := s.unopened h) hy.2.2.1
      have : ∀ z, Var (pair z y) (ownedBy s.names s.namesOf h) (listOf secret) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 :=
        fun _ => ⟨fun _ => ⟨_, _, rfl, hy.2.2.2, le_rfl⟩⟩
      have S := ev_same (E := E) (v := pair (pair (pair (tuple [num 28, code h, a₁, a₂]) w) u) y)
        (s' := { sunk s h with fixed := s.fixed ++ s.stated set pads })
        (evAfter (k := 31) (c' := .pair (.comp .snd (.comp .fst .fst)) (.pair (.comp (placeCode 2) (.comp .fst (.comp .fst .fst)))
          (.comp (placeCode 3) (.comp .fst (.comp .fst .fst))))) (stated_made.spec G E β j p s set pads w a₁ a₂ g g₁ g₂ g₃) rfl)
        ((ev_two inferInstance inferInstance fun _ _ q q' => sunk_made.spec G E β j p s h _ _ q q' o).as fun _ q => q.fixed _) rfl
      apply exBind (ex_two S inferInstance fun _ _ q q' => keys_made.spec G E δ Q R J β j _ _ _ _ _ (keysOf s h) _ _ q q' k₃)
      rintro ⟨s₁, w₁, q₁, n₁, e₁⟩
      apply exBind (ex_three ((ev_snd q₁).two (inferInstance : Ev E _ (runsOf s h) _ _ _)) inferInstance inferInstance
        fun _ _ _ ⟨_, _, e, q, q'⟩ q'' q₃ => e ▸ names_made.spec G E δ Q R J β j _ _ _ _ s₁ (runsOf s h) (s.unopened h) (ownedBy s.names s.namesOf h)
          _ _ _ _ q q' q'' q₃ few k₅)
      rintro ⟨s₂, w₂, q₂, n₂, e₂⟩
      have n₂ := n₁.trans n₂
      have e₂ : (runHeads s₂ (runsOf s h)).sources = s.sources := e₂.trans e₁
      have e : (runHeads s₂ (runsOf s h)).unopened h = s.unopened h := by unfold HiddenStore.unopened; rw [e₂]
      have H := ev_two (ev_snd (E := E) (v := pair (pair (pair (pair (tuple [num 28, code h, a₁, a₂]) w) u) y) w₁) q₂) inferInstance
        fun _ _ q q' => runHeads_made.spec G E β j _ _ _ _ s₂ (runsOf s h) _ _ q q' k₄
      have C := calls_made.spec G E δ Q R J β j (p - mass s h) s.fixed (0 + (keysOf s h).length + (runsOf s h).length) (set.length + pads.length)
        (runHeads s₂ (runsOf s h)) h
      rw [e] at C
      apply exBind (ex_three H inferInstance inferInstance fun _ _ _ q q' q'' => C _ _ _ L.large.2.2 q q' q''
        (n₂.2.2.2.2.2.1.symm ▸ by simp [sunk]) n₂.2.2.2.2.2.2 fun x m d =>
          not_not.1 fun z => let ⟨_, a, b⟩ := g.1.coins x (e₂ ▸ m) z; o (Option.some.inj (d.symm.trans b) ▸ a))
      rintro ⟨s₃, w₃, ⟨q₃, Λ, f₁, f₂, f₃, f₄⟩, n₃, c₃⟩
      have n₃ := Kin.trans n₂ n₃
      apply exPure
      have T {x : Val} {r : Rep Unit} {c m} (e : run E c w₃ = pure (x, m)) (q : r () x) :
        Ev E (pair (pair (pair (pair (pair (pair (tuple [num 28, code h, a₁, a₂]) w) u) y) w₁) w₂) w₃) () r (.comp c .snd) (m + 2) :=
          evAfter (k := 1) ⟨_, _, e, q, le_rfl⟩ rfl
      have S₃ := T (r := fun _ => store β j _ s₃) (c := .comp .fst .fst) rfl q₃
      have K := ev_two (S₃.two (inferInstance : Ev E _ h _ _ _)) (T (r := fun _ => listOf _ _) (c := .snd) rfl c₃)
        fun _ _ ⟨_, _, e, q, q'⟩ q'' => e ▸ leak_made.spec G E β j _ b s₃ h _ _ _ q q' q'' lb
      have f₃ : Λ.countP Group.isHead ≤ mass s h := by rw [mass_eq]; omega
      have Λ₁ : Λ.length ≤ mass s h + (set.length + pads.length) := by
        have := List.length_eq_countP_add_countP Group.isHead (l := Λ); simp only [Bool.not_eq_true, Bool.decide_eq_false] at this; omega
      have := mass_lt (h := h) g
      have B := ev_back (x := Λ.reverse) ((T (r := fun _ => listOf _ Λ) (c := .comp .snd .fst) rfl f₂).as fun _ q => by simpa using q) (by simp; omega)
      rw [n₃.2.1, n₃.2.2.1, n₃.2.2.2.1, n₃.2.2.2.2.1] at K
      exact ((K.two (S₃.two (B.two (ev_num 0 1)))).as fun _ ⟨_, _, e, q, _, _, e', q', _, _, e'', q'', _⟩ => by
        subst e e' e''
        exact ⟨by rw [n₃.2.2.2.1, n₃.2.2.2.2.1]; exact q, q', Λ.reverse, f₁, q'', by simpa using f₃, by simpa using f₄⟩).le
          (n := ((ownedBy s.pairs s.pairsOf h).length + (ownedBy s.names s.namesOf h).length) * 2 ^ 13 +
            (mass s h + (set.length + pads.length)) * 358 + 2 ^ 14) (by
              clear * - Λ₁; dsimp only [sunk]; simp only [List.length_reverse]; omega)
    · have a : mass s h * 2 ^ 28 ≤ mass s h * big β := Nat.mul_le_mul_left _ (by unfold big; omega)
      have e := mass_eq (s := s) (h := h)
      have a' : (s.unopened h).length * big β ≤ mass s h * big β := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_left_comm _ 2 (big β), Nat.mul_left_comm _ 16 (big β)]
      clear * - k₁ k₂ a a' e
      generalize mass s h * big β = x at *; generalize (s.unopened h).length * big β = y at *
      norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
