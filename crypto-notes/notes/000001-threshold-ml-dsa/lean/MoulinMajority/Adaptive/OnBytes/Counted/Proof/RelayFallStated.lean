import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallBase
/-! # What the caller states at a fall, and the heads of pair keys and run keys -/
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

/-- A point under the label x. -/
theorem ev_labelled (o : Fin 4) (x : String) [Named x] {y : Bytes} (g : Ev E v n hid c m) (g' : Ev E v y (sized b) c' m') :
    Ev E v ((o, n, label x, y) : Place) (sized (b + 500)) (.pair (.num o) (.pair c (.pair (.comp label_made.code (named_made x).code) c'))) (m + m' + 1400) := by
  have z : o.val.size ≤ 2 := Nat.size_le.2 o.isLt
  refine (((ev_num o 3 (by omega)).two (g.two ((inferInstance : Ev E v (label x) _ _ _).two g'))).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, a⟩, _, _, rfl, ⟨rfl, a₁⟩, _, _, rfl, ⟨rfl, a₂⟩, rfl, a₃⟩
  exact ⟨rfl, by simp only [Val.size] at *; omega⟩
theorem ev_short {y : Bytes} (g : Ev E v y (sized 520) c m) : Ev E v y headAt (.comp grow_made.code (.pair (.num 0) c)) (m + 2 ^ 16 + 3) :=
  (((ev_num 0 1).two g).comp fun _ ⟨_, u, e, a, a'⟩ => by
    have := (sized_pack.1 a').2
    rw [e, a.1]; exact grow_made.spec E [] y _ u headAt_nil a' (by simp only [List.nil_append] at *; omega)).le (by omega)

/-! ## Statements -/
theorem ev_gather {r : Rep α} {x : List α} {L : List Group} {F : α → List Group} (g : Ev E v x (many r x.length) c m) (g' : Ev E v L (listOf (group β)) c' m')
    (few : x.length < 2 ^ 320) (e : ∀ z : Held r, Ev E (pair v z.w) (F z.a) (many (group β) 1) c'' m'') :
    Ev E v ((x.flatMap F).reverse ++ L) (listOf (group β)) (walk c c' (walk (atCell c'') (.comp .snd .fst) (.pair .snd (.comp .snd .fst))))
      (m + m' + x.length * (m'' + 400) + 16) := by
  have := Nat.mul_le_mul_left x.length (show 5 + m'' + 1 + 3 + 1 * (5 + Nat.size 1 + 23) + 16 + x.length.size + 23 ≤ m'' + 400 by
    have := Nat.size_le.2 few; simp only [Nat.size_one]; omega)
  exact (g.walk (fun d => listOf (group β) ((d.flatMap F).reverse ++ L)) g' (fun _ => id) (fun d y _ _ u t a a' =>
    ((e ⟨y, u, a⟩).atCell.revAppend (Ev.soFar a')).as fun _ q => by simpa [listOf] using q.le le_rfl) fun _ => id).le (by omega)
def setGroups (s : HiddenStore G) (x : ℕ × Disclosure) : List Group := (s.names.getD x.1 (.inr [])).elim (grouped · x.2) fun _ => []
def padGroups (s : HiddenStore G) (x : Pad) : List Group := (s.pairs.getD x.1 (.inr [])).elim
  (fun c => [.draws (1, c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)])) x.2.2.1 x.2.2.2]) fun _ => []
theorem stated_eq (set pads) : s.stated set pads = (set.flatMap (setGroups s) ++ pads.flatMap (padGroups s)).flatMap Group.points := by
  simp only [HiddenStore.stated, List.flatMap_append, List.flatMap_assoc, setGroups, padGroups]
  congr 2 <;> funext x
  · cases s.names.getD x.1 (.inr []); exacts [points_eq .., rfl]
  · cases s.pairs.getD x.1 (.inr []) <;> rfl
theorem groups_le {F : α → List Group} (e : ∀ x, (F x).length ≤ 1 ∧ ∀ g ∈ F x, g.isHead = false) (x : List α) :
    (x.flatMap F).length ≤ x.length ∧ ∀ g ∈ x.flatMap F, g.isHead = false := by
  refine ⟨?_, fun g q => let ⟨y, _, q⟩ := List.mem_flatMap.1 q; (e y).2 g q⟩
  induction x with
  | nil => rfl
  | cons y x ih => have := (e y).1; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem setGroups_made : Made 5200 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) x w u, store β j p s w → Cost.both cnt fix x u →
    Ev E (pair w u) (setGroups s x) (many (group β) 1) g (2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E β j p s x w u g g' => ?_, ?_⟩
  · have : Has _ s w := ⟨g⟩; have : Has _ x u := ⟨g'⟩
    exact (Ev.caseSum (Sum.elim (grouped · x.2) fun _ => []) (inferInstance : Ev E _ (s.names.getD x.1 (.inr [])) _ _ _)
      (fun z => ((ev_snd z.ok).two (inferInstance : Ev E _ x.2 _ _ _)).comp fun _ ⟨_, _, e, a, a'⟩ => e ▸ grouped_made.spec E β _ _ _ _ a a')
      fun _ => evNil).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem padGroups_made : Made 2500 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) x w u, store β j p s w → pad x u →
    Ev E (pair w u) (padGroups s x) (many (group β) 1) g (2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E β j p s ⟨i, y, o, d⟩ w u g ⟨a₀, a₁, a₃, e, g₀, g₁, g₃⟩ => ?_, ?_⟩
  · subst e
    dsimp only at g₀ g₁ g₃ ⊢
    have : Has _ s w := ⟨g⟩
    have at' {X : Type} {x : X} {r : Rep X} (i : ℕ) (q : r x (place i (tuple [a₀, a₁, code o, a₃]))) :
        Ev E (pair w (tuple [a₀, a₁, code o, a₃])) x r (.comp (placeCode i) .snd) (2 * i + 3) :=
      evAfter (n := 2 * i + 1) (k := 1) ⟨_, _, Adaptive.Code.run_place i _, q, le_rfl⟩ rfl
    have I := at' 0 g₀; have Y := at' 1 g₁; have O := at' (r := sized 2) (x := o) 2 ⟨rfl, Small.out o⟩; have D := at' 3 g₃
    clear at'; generalize tuple [a₀, a₁, code o, a₃] = t at *
    exact (Ev.caseSum (Sum.elim (fun c => [Group.draws (1, c, label "pad", encode (y ++ [le 8 (modulus o)])) o d]) fun _ => [])
      (inferInstance : Ev E (pair w t) (s.pairs.getD i (.inr [])) _ _ _) (fun z => have O := O.inRound (s := z.w)
        ev_one (ev_draws ((ev_labelled 1 "pad" (ev_snd z.ok) (ev_tail 8 Y.inRound inferInstance)).as fun _ q =>
          ⟨sized_le (by decide) q, .inr ⟨rfl, rfl⟩⟩) O D.inRound)) fun _ => evNil).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem stated_made : Made 9000 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) set pads w a b, store β j p s w →
    many (fits (2 ^ 31) (Cost.both cnt fix)) set.length set a → many (fits (2 ^ 31) pad) pads.length pads b → set.length + pads.length < 2 ^ 320 →
    Ev E (pair w (pair a b)) { s with fixed := s.fixed ++ s.stated set pads } (staged β j p s.fixed 0 (set.length + pads.length)) g
      ((set.length + pads.length) * 2 ^ 35 + 2 ^ 8) := by
  apply Exists.intro; refine ⟨fun G E β j p s set pads w a b g g₁ g₂ few => ?_, ?_⟩
  · have A := ev_gather (E := E) (v := pair w (pair a b)) (c := .comp .fst .snd) (m := 3) ⟨_, _, rfl, g₁, le_rfl⟩ (L := []) (c' := .num 0) (m' := 1)
      ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩ (by omega) fun z =>
      evAfter (k := 5) (c' := .pair (.comp .fst .fst) .snd) (setGroups_made.spec G E β j p s _ w _ g z.ok.1) rfl
    have B := ev_gather (c := .comp .snd .snd) (m := 3) ⟨_, _, rfl, g₂, le_rfl⟩ A (by omega) fun z =>
      evAfter (k := 5) (c' := .pair (.comp .fst .fst) .snd) (padGroups_made.spec G E β j p s _ w _ g z.ok.1) rfl
    obtain ⟨l₁, h₁⟩ := groups_le (F := setGroups s) (fun x => by
      unfold setGroups; cases s.names.getD x.1 (.inr []); exacts [grouped_le .., by simp]) set
    obtain ⟨l₂, h₂⟩ := groups_le (F := padGroups s) (fun x => by unfold padGroups; cases s.pairs.getD x.1 (.inr []) <;> simp) pads
    refine (((show Ev E _ s _ .fst 1 from ⟨_, _, rfl, g, le_rfl⟩).two B).as ?_).le (by omega)
    rintro _ ⟨_, _, rfl, q, q'⟩
    refine ⟨q.fixed _, _, by simp [stated_eq], q', (List.countP_eq_zero.2 fun y e => ?_).le, List.countP_le_length.trans (by
      simp only [List.append_nil, List.length_append, List.length_reverse]; omega)⟩
    simp only [List.append_nil, List.mem_append, List.mem_reverse] at e
    simp [e.elim (h₂ y) (h₁ y)]
  · exact Sized.out.trans (by decide +kernel)

/-! ## Pair keys -/
theorem shown_made : Made 200 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (n : ℕ) x w u y, store β j p s w → hid n u → block x y →
    s.shownPairs.lookup n = none → Ev E (pair w (pair u y)) { s with shownPairs := s.shownPairs ++ [(n, x)] } (store β j p) g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E β j p s n x w u y g g₁ g₂ e => ?_, ?_⟩
  · have : Has _ s w := ⟨g⟩; have : Has _ n u := ⟨g₁⟩; have : Has _ x y := ⟨g₂⟩
    have S : Ev E (pair w (pair u y)) s (store β j p) .fst 1 := ⟨_, _, rfl, g, le_rfl⟩
    have N : Ev E (pair w (pair u y)) n hid (.comp .fst .snd) 3 := ⟨_, _, rfl, g₁, le_rfl⟩
    have X : Ev E (pair w (pair u y)) x block (.comp .snd .snd) 3 := ⟨_, _, rfl, g₂, le_rfl⟩
    have X' : Ev E _ x (sized 514) _ _ := X.as fun _ q => q.1
    have F := ev_read (h := S) 3 (g := fun y => (s.shownPairs.find? (·.2 = y)).map (·.1)) X' fun _ => id
    have D := Ev.caseOption (r' := maybe cnt) (fun o : Option ℕ => some (o.getD n)) F (N.tag 1 fun _ q => ⟨rfl, sized_le (by decide) q⟩)
      fun z => evSome z.ok
    refine Ev.le (m := 2 ^ 12) (Ev.le (ev_done (ev_put 24 (ev_put 3 (ev_begin _ S) ((ev_write ((ev_slot 3 S).as fun _ => id) X' D fun z => ?_).as fun _ => id))
      ((ev_write ((ev_slot 24 S).as fun _ => id) N (X.tag 1 (y := some x) fun _ q => ⟨rfl, q⟩) fun z => ?_).as fun _ => id)) { g.1 with } g.2.1)
      (by simp only [Nat.size_one]; omega)) le_rfl
    · simp only [List.find?_append]
      split_ifs with q
      · subst q; cases s.shownPairs.find? _ <;> simp
      · simp [Ne.symm q]
    · simp only [List.lookup_append]
      split_ifs with q
      · subst q; simp [e]
      · simp [List.lookup, beq_false_of_ne q]
  · exact Sized.out.trans (by decide +kernel)
theorem keyStep_made : Made 4000 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s : HiddenStore G)
    (x : ℕ × Bytes) w u, staged β j p l n n' s w → entry β x u → Cost.Ex E δ J (pair w u) (keyStep s x)
      (fun s' w => staged β j p l (n + 1) n' s' w ∧ Kin s s' ∧ s'.sources = s.sources) g (2 ^ 22 + 2 ^ 17) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s x w u g g' => ?_, ?_⟩
  · have : Has _ x u := ⟨g'⟩
    have T : Ev E (pair w u) s _ .fst 1 := ⟨_, _, rfl, g, le_rfl⟩
    have S := ev_store T
    have kin : Kin s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply exLe
    · apply exIte inferInstance
      · exact fun _ => exPure (T.as fun _ q => ⟨q.mono (Nat.le_succ n), kin, rfl⟩)
      · intro e
        apply exMap (block_made.spec E δ Q R J _)
        intro z
        have S := S.inRound (s := z.w)
        have A := (S.two ((inferInstance : Ev E _ x.1 _ _ _).two (ev_snd z.ok))).comp fun _ ⟨_, _, e₁, a, _, _, e₂, a₁, a₂⟩ =>
          e₁ ▸ e₂ ▸ shown_made.spec G E β j p s _ _ _ _ _ a a₁ a₂ (not_not.1 fun q => e ((mem_keys ..).1 q))
        have H := Ev.caseOption (r' := headAt) (fun o : Option Bytes => xorBytes z.a (o.getD [])) (inferInstance : Ev E (pair (pair w u) z.w) (s.halves.lookup x.1) _ _ _)
          ((ev_num 0 1).as fun _ q => by rw [q.1, Option.getD_none, xorBytes, List.zipWith_nil_right]; exact headAt_nil) fun y =>
          ev_short ((((ev_snd z.ok).inRound.two (ev_snd y.ok)).comp fun _ ⟨_, _, e, a, a'⟩ => e ▸ xor_made.spec E _ _ _ _ a a').as
            fun _ q => sized_le (by decide) q.1)
        exact (ev_head (s' := s.showPair (x, .inr [], []) z.a) T.inRound (A.as fun _ q => q.fixed _)
          ((ev_labelled 0 "pair" inferInstance inferInstance).as fun _ => sized_le (by omega)) H (.inl rfl) rfl).as fun _ q => ⟨q, kin, rfl⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem keys_made : Made 4100 fun g => ∀ (G : Setup) (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) β j p l n n' (s : HiddenStore G)
    (x : List (ℕ × Bytes)) w u, staged β j p l n n' s w → listOf (entry β) x u → x.length < 2 ^ 330 → Cost.Ex E δ J (pair w u) (x.foldlM keyStep s)
      (fun s' w => staged β j p l (n + x.length) n' s' w ∧ Kin s s' ∧ s'.sources = s.sources) g (x.length * 2 ^ 23 + 2 ^ 8) := by
  apply Exists.intro; refine ⟨fun G E _ δ Q R J β j p l n n' s x w u g g' few => ?_, ?_⟩
  · refine exLe (ex_rounds (fun _ => 0) (fun o s' w => staged β j p l (n + (x.length - o.length)) n' s' w ∧ Kin s s' ∧ s'.sources = s.sources)
      (ev_snd g') (c' := .fst) (m' := 1) ⟨_, _, rfl, ⟨g.mono (by omega), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, le_rfl⟩ few (m'' := 2 ^ 22 + 2 ^ 18)
      fun z o e y => (((keyStep_made.spec G E δ Q R J β j p l _ n' _ _ _ _ y.ok.1 z.ok).after (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl).mono
        (fun _ _ q => ⟨q.1.mono ?_, y.ok.2.1.trans q.2.1, q.2.2.trans y.ok.2.2⟩) (by omega))) (by (conv_lhs => simp); omega)
    have := e.length_le; simp only [List.length_cons] at *; omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## Run keys -/
theorem runHeads_made : Made 2600 fun g => ∀ (G : Setup) E β j p l n n' (s : HiddenStore G) (x : List ((ℕ × Bytes) × ℕ)) w u,
    staged β j p l n n' s w → listOf (Cost.both (entry β) hid) x u → x.length < 2 ^ 330 →
    Ev E (pair w u) (runHeads s x) (staged β j p l (n + x.length) n') g (x.length * 2 ^ 17 + 2 ^ 8) := by
  apply Exists.intro; refine ⟨fun G E β j p l n n' s x w u g g' few => ?_, ?_⟩
  · have := Nat.mul_le_mul_left x.length (show 2 ^ 16 + 2 ^ 12 + x.length.size + 23 ≤ 2 ^ 17 by have := Nat.size_le.2 few; omega)
    apply Ev.le
    · apply (ev_snd (r := many _ x.length) g').walk (fun d => staged β j p l (n + d.length) n' (runHeads s d)) (x := s) (c' := .fst) (m' := 1)
        (m'' := 2 ^ 16 + 2 ^ 12) ⟨_, _, rfl, g, le_rfl⟩ (fun _ q => by simpa [runHeads] using q) _ fun _ => id
      rotate_left
      intro d y _ _ a t q q'
      have : Has _ y a := ⟨q⟩
      have T := Ev.soFar (E := E) (v := pair w u) (u := a) q'
      have S := ev_store T
      exact ((ev_head (s' := runHeads s (d ++ [y])) T (S.as fun _ o => o.fixed _) ((ev_labelled (n := y.1.1) (y := y.1.2) 1 "run" inferInstance inferInstance).as
        fun _ => sized_le (by omega)) (ev_short (ev_bytes (e := .inl y.2) S (ev_hid inferInstance))) (.inr (.inr ⟨rfl, rfl⟩))
        (by simp [runHeads, HiddenStore.nameBytes])).as fun _ o => by simpa [Nat.add_assoc] using o).le (by decide +kernel)
    · omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
