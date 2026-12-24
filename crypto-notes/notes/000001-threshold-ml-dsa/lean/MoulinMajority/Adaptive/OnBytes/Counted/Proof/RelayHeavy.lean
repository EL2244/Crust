import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayGroup
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayOps
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRead
import MoulinMajority.Counted.Proof.Programs.BackThin
import MoulinMajority.Counted.Proof.Programs.FillDraw
import MoulinMajority.Counted.Proof.Programs.RelayHost
/-! # The calls on whole streams -/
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
open MoulinMajority.Counted.Programs (ev_drawn ev_refused)
open MoulinMajority.Counted.Programs.Relay (spread)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {z : Seen G} {r : Rep α} {y : α}

/-- The reply, the store and the new groups. -/
theorem ev_stated {L : List Group} {l : List Fact} {a : ℕ} (h : Ev E v y r c m) (h' : Ev E v s (store β j p) c' m')
    (h'' : Ev E v L (many (group β) a) c'' m'') (e : l = L.flatMap Group.points) (g : ∀ x ∈ L, x.isHead = false) (u : a ≤ n := by decide) :
    Ev E v (y, { s with fixed := s.fixed ++ l }) (stating β r j p s.fixed 0 n) (.pair c (.pair c' (.pair c'' (.num 0)))) (m + m' + m'' + 4) :=
  ((h.two (h'.two (h''.two (ev_num 0 1)))).as fun _ ⟨_, _, e₁, g₁, _, _, e₂, g₂, _, _, e₃, g₃, _⟩ => by
    subst e₁ e₂ e₃
    exact ⟨g₁, g₂.fixed _, L, e ▸ rfl, g₃.le le_rfl, (List.countP_eq_zero.2 fun x q => by simp [g x q]).le,
      List.countP_le_length.trans (g₃.1.trans u)⟩).le (by omega)
theorem ev_unchanged (h : Ev E v y r c m) (h' : Ev E v s (store β j p) c' m') :
    Ev E v (y, s) (stating β r j p s.fixed 0 n) (.pair c (.pair c' (.pair (.num 0) (.num 0)))) (m + m' + 1 + 4) :=
  (ev_stated (L := []) (a := 0) h h' evNil rfl nofun (Nat.zero_le n)).as fun _ g => by simpa using g

/-! ## Draws -/
theorem via_draws (h : Stored.Filled z.s z.m) (x : Place) (i : Bool) : (z.s.draws x i).via (read z.m) = (told z.s.fixed x).join.elim
    (if z.s.Shown x then (fun u => (fun n => u.draw (modulus i) n, z.s)) <$> Stored.own z.s z.m x
      else (fun d => (d, { z.s with fixed := z.s.fixed ++ [(x, .draws (modulus i) d, 0)] })) <$> sample (MoulinMajority.HiddenStore.flat i))
    fun d => pure (d, z.s) := by
  unfold HiddenStore.draws told
  rcases z.s.fixed.lookup x with _ | ⟨_ | _ | _ | _, _⟩ <;> first | rfl | simp only [HiddenStore.drawn, via_ite, via_map, via_own h, via_sample] <;> rfl
theorem ex_drawn {J : Port _ UniformCell.Ans} {i : Bool} {q : OnCells Stream} (g : Cost.Ex E δ J v q stream c m) (h : Ev E v s (store β j p) c' m')
    (h' : Ev E v i (sized b) c'' m'') : Cost.Ex E δ J v ((fun u => (fun n => u.draw (modulus i) n, s)) <$> q) (stating β drawn j p s.fixed 0 n)
      (.comp (.pair (.comp MoulinMajority.Counted.Programs.drawn_made.code (.pair .snd (.comp c'' .fst))) (.pair (.comp c' .fst) (.pair (.num 0) (.num 0))))
        (.pair .id c)) (m + m' + m'' + 2 ^ 34) :=
  exLe (exMap g fun y => ev_unchanged (ev_drawn (ev_snd y.ok) h'.inRound) h.inRound) (by omega)
theorem drawAt_made : Made 6000 fun g => ∀ (G : Setup) (E : Library) [Dice E] δ f β j p (z : Seen G) x (i : Bool) u w a t, sees z u → store β j p z.s w →
    drawish x a → sized 2 (z.s.Shown x) t → Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair (pair (pair u w) a) (code i)) t)
      ((z.s.draws x i).via (read z.m)) (stating β drawn j p z.s.fixed 0 1) g (2 ^ 36 + f) := by
  apply Exists.intro; refine ⟨fun G E _ δ f β j p z x i u w a t h h' h₁ h₂ => ?_, ?_⟩
  · have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ x a := ⟨h₁.1⟩; have : Has (sized 2) i (code i) := ⟨rfl, Small.out i⟩
    rw [via_draws h.filled]
    apply exLe
    · apply exOpt (Ev.caseOption Option.join (ev_told inferInstance inferInstance) evNone fun y => ev_snd y.ok)
      · apply exIte (ev_snd h₂)
        · exact fun _ => ex_drawn (ex_own inferInstance inferInstance (by decide)) inferInstance inferInstance
        · intro _
          apply exMap (ex_flat inferInstance)
          exact fun d => ev_stated (ev_snd d.ok.1) inferInstance
            (ev_one (ev_draws (evAs x fun _ g => ⟨g, h₁.2⟩) inferInstance (ev_snd d.ok))) rfl (by simp)
      · exact fun d => exPure (ev_unchanged (ev_snd d.ok) inferInstance)
    · simp only [lay, if_true]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_draws [Dice E] {x : Place} {i : Bool} {c₄ m₄} (h : Ev E v z sees c m) (h' : Ev E v z.s (store β j p) c' m') (h'' : Ev E v x drawish c'' m'')
    (h₃ : Ev E v i (sized b) c₃ m₃) (h₄ : Ev E v (z.s.Shown x) (sized 2) c₄ m₄) : Cost.Ex E δ (near true (2 ^ 15) f) v ((z.s.draws x i).via (read z.m))
      (stating β drawn j p z.s.fixed 0 1) (.comp drawAt_made.code (.pair (.pair (.pair (.pair c c') c'') c₃) c₄))
      (m + m' + 1 + m'' + 1 + m₃ + 1 + m₄ + 1 + (2 ^ 36 + f) + 1) :=
  Ex.from ((((h.two h').two h'').two h₃).two h₄) fun _ ⟨_, _, e₄, ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g, g₁⟩, g₂⟩, g₃⟩, g₄⟩ =>
    e₄ ▸ e₃ ▸ e₂ ▸ e₁ ▸ g₃.1 ▸ drawAt_made.spec G E δ f β j p z x i _ _ _ _ g g₁ g₂ g₄
variable (k : Kit G)
theorem pad_made : Made 20000 (Heavy k (· matches .onlinePad ..) 1 (2 ^ 38) 1) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w o hv h h' => ?_, ?_⟩
  · cases x <;> cases o
    rename_i n y i
    obtain ⟨a, a', rfl, h₁, h₂⟩ := hv
    have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ n a := ⟨h₁⟩; have : Has _ y a' := ⟨h₂⟩
    have : Has (sized 2) i (code i) := ⟨rfl, Small.out i⟩
    simp only [direct, HiddenStore.answer, HiddenStore.drawn, via_sum, via_map, via_prf h.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair (pair u w) a) a') (code i)) (c' := spread 3) (k := 25) (e := rfl)
      apply exKeep (ev_tail (y := y) (x := modulus i) 8 inferInstance inferInstance)
      generalize encode _ = y
      intro t ht
      have : Has _ y t := ⟨ht⟩
      apply exKeep (inferInstance : Ev E _ (z.s.pairs.getD n (.inr [])) _ _ _)
      generalize z.s.pairs.getD n (.inr []) = e
      intro t' ht'
      have : Has _ e t' := ⟨ht'⟩
      apply exSum (r' := stating β drawn j p z.s.fixed 0 1) inferInstance
      · exact fun d => ex_draws inferInstance inferInstance
          ((evCode (e := (((1 : Fin 4), d.a, label "pad", y) : Place))).as fun _ g => ⟨g, .inr ⟨rfl, rfl⟩⟩) inferInstance
          ((inferInstance : Ev E _ (d.a ∈ z.s.shownPairs.map (·.1)) _ _ _).test (by simp [HiddenStore.Shown]))
      · exact fun _ => ex_drawn (ex_prf inferInstance inferInstance inferInstance inferInstance (by decide)) inferInstance inferInstance
    · simp only [lay, if_true]
      generalize q₀ : (2 ^ 38 : ℕ) = y₀; generalize q₁ : (2 ^ 36 : ℕ) = y₁; generalize q₂ : (2 ^ 34 : ℕ) = y₂; generalize q₃ : (2 ^ 33 : ℕ) = y₃
      generalize q₄ : (2 ^ 20 : ℕ) = y₄; generalize q₅ : (2 ^ 19 : ℕ) = y₅
      norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem draws_made : Made 25000 (Heavy k (· matches .draws ..) 1 (2 ^ 38) 1) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w o hv h h' => ?_, ?_⟩
  · cases x <;> cases o
    rename_i n x
    obtain ⟨a, rfl, h₁⟩ := hv
    have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ n a := ⟨h₁⟩; have : Has _ x (code x) := ⟨id_sized x⟩
    simp only [direct, HiddenStore.answer, HiddenStore.drawn, via_option, via_pure, via_sum, via_map, via_g h.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair u w) a) (code x)) (c' := spread 2) (k := 15) (e := rfl)
      apply exOpt (r' := stating β drawn j p z.s.fixed 0 1) (ev_input inferInstance)
      · exact exPure (ev_unchanged (c := .num 0) (m := 1) ⟨_, _, rfl, ⟨fun _ => (get_zero _).symm ▸ ⟨rfl, by decide⟩, by decide⟩, le_rfl⟩ inferInstance)
      intro y
      have : Has (Cost.both named (many (sized 98) 4)) y.a y.w := ⟨y.ok.1⟩
      apply exKeep (inferInstance : Ev E _ (z.s.names.getD n (.inr [])) _ _ _)
      generalize z.s.names.getD n (.inr []) = e
      intro t' ht'
      have : Has _ e t' := ⟨ht'⟩
      apply exSum inferInstance
      · exact fun d => ex_draws inferInstance inferInstance
          ((ev_point (ev_snd d.ok) (Ev.soFar y.ok).inRound).as fun _ g => ⟨sized_le (by decide) g.1, g.2⟩) Ev.wantCode
          ((inferInstance : Ev E _ (d.a ∈ z.s.disclosed.map (·.1)) _ _ _).test (by simp [HiddenStore.Shown]))
      · exact fun _ => ex_drawn (ex_g inferInstance inferInstance Ev.wantCode Ev.wantCode (by decide +kernel) (by decide +kernel)) inferInstance Ev.wantCode
    · simp only [lay, if_true]
      generalize q₀ : (2 ^ 38 : ℕ) = y₀; generalize q₁ : (2 ^ 36 : ℕ) = y₁; generalize q₂ : (2 ^ 34 : ℕ) = y₂; generalize q₃ : (2 ^ 33 : ℕ) = y₃
      generalize q₄ : (2 ^ 20 : ℕ) = y₄; generalize q₅ : (2 ^ 19 : ℕ) = y₅
      norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## Dithers and wide masks -/
theorem unstated_made : Made 300 fun g => ∀ (G : Setup) E β j p (z : Seen G) (e : ℕ ⊕ Bytes) (x y : Bytes) u w a a' a'', sees z u → store β j p z.s w →
    secret e a → sized 200 x a' → sized 24800 y a'' → Ev E (pair (pair (pair (pair u w) a) a') a'')
      (∃ c, e = .inl c ∧ c ∉ z.s.disclosed.map (·.1) ∧ z.s.fixed.lookup (2, c, x, y) = none) (sized 2) g (2 ^ 16) := by
  apply Exists.intro; refine ⟨fun G E β j p z e x y u w a a' a'' h h' h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ e a := ⟨h₁⟩; have : Has _ x a' := ⟨h₂⟩; have : Has _ y a'' := ⟨h₃⟩
    apply Ev.le
    · apply Ev.caseSum (fun e => ∃ c, e = .inl c ∧ c ∉ z.s.disclosed.map (·.1) ∧ z.s.fixed.lookup (2, c, x, y) = none) inferInstance
      · intro d
        have := ev_told (E := E) (v := pair (pair (pair (pair (pair u w) a) a') a'') d.w) (z := z) (x := (2, d.a, x, y)) inferInstance Ev.wantCode
        exact (inferInstance : Ev E _ (¬ d.a ∈ z.s.disclosed.map (·.1) ∧ told z.s.fixed (2, d.a, x, y) = none) _ _ _).test (by simp [told])
      · exact fun _ => ev_false (by simp)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ev_unstated {e : ℕ ⊕ Bytes} {x y : Bytes} {c₄ m₄} (h : Ev E v z sees c m) (h' : Ev E v z.s (store β j p) c' m') (h'' : Ev E v e secret c'' m'')
    (h₃ : Ev E v x (sized 200) c₃ m₃) (h₄ : Ev E v y (sized 24800) c₄ m₄) :
    Ev E v (∃ c, e = .inl c ∧ c ∉ z.s.disclosed.map (·.1) ∧ z.s.fixed.lookup (2, c, x, y) = none) (sized 2)
      (.comp unstated_made.code (.pair (.pair (.pair (.pair c c') c'') c₃) c₄)) (m + m' + 1 + m'' + 1 + m₃ + 1 + m₄ + 1 + 2 ^ 16 + 1) :=
  ((((h.two h').two h'').two h₃).two h₄).comp fun _ ⟨_, _, e₄, ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g, g₁⟩, g₂⟩, g₃⟩, g₄⟩ =>
    e₄ ▸ e₃ ▸ e₂ ▸ e₁ ▸ unstated_made.spec G E β j p z e x y _ _ _ _ _ g g₁ g₂ g₃ g₄
theorem ev_number {e : ℕ ⊕ Bytes} (h : Ev E v e secret c m) : Ev E v (e.getLeft?.getD 0) hid (onTag c .snd (.num 0)) (m + 14) :=
  Ev.caseSum (fun e => e.getLeft?.getD 0) h (fun d => ev_snd d.ok) fun _ => (ev_num 0 1).as fun _ => sized_le (by decide)
theorem dither_made : Made 200000 (Heavy k (· matches .dither ..) 1 (2 ^ 40) 8) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w o hv h h' => ?_, ?_⟩
  · cases x <;> cases o
    rename_i n y r
    obtain ⟨a, a', a'', rfl, h₁, h₂, h₃⟩ := hv
    have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ n a := ⟨h₁⟩; have : Has _ y a' := ⟨h₂⟩; have : Has _ r a'' := ⟨h₃⟩
    simp only [direct, HiddenStore.answer, via_ite, via_map, via_sample, via_each, via_g h.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair (pair u w) a) a') a'') (c' := spread 3) (k := 25) (e := rfl)
      apply exKeep (inferInstance : Ev E _ (z.s.names.getD n (.inr [])) _ _ _)
      generalize z.s.names.getD n (.inr []) = e
      intro t' ht'
      have : Has _ e t' := ⟨ht'⟩
      apply exIte (r := stating β (pairs 70) j p z.s.fixed 0 1)
        (ev_unstated inferInstance inferInstance inferInstance inferInstance (ev_tail 2 inferInstance evCode))
      · intro _
        apply exMap (MoulinMajority.Counted.Programs.Back.Ex.mapLaw (r := pairs 70) ((streams_made 8 le_rfl).spec E δ _ _ _ _)
          fun s t g => have : Has _ s t := ⟨g⟩; inferInstance)
        exact fun d => ev_stated (ev_snd d.ok) inferInstance
          (ev_one (ev_dither (ev_number inferInstance) (ev_encode inferInstance) inferInstance (ev_snd d.ok))) (points_eq ..) (by simp)
      · intro _
        apply exMap (r := table stream) (Ex.each (s := fun _ => stream) (h := fun i =>
          ex_g inferInstance inferInstance inferInstance (ev_tail 2 inferInstance evCode) (by decide) (by decide +kernel)))
        exact fun d => ev_unchanged inferInstance inferInstance
    · norm_num [lay, wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_wideAt (h : Ev E v n (sized 45) c m) : Ev E v (encode [text "wide", le 2 n]) (sized 24800)
    (.comp MoulinMajority.Counted.Programs.Relay.tail_made.code (.pair (.pair (quote (code [text "wide"])) (.num 2)) c)) (64 + m + 2 ^ 33) :=
  ev_tail (y := [text "wide"]) 2 ⟨_, _, run_quote .., ⟨rfl, by decide +kernel⟩, by decide +kernel⟩ h
theorem wide_made : Made 200000 (Heavy k (· matches .wide _) 1 (2 ^ 40) 8) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w o hv h h' => ?_, ?_⟩
  · cases x <;> cases o
    rename_i n
    have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ n v.snd := ⟨hv.2⟩
    simp only [direct, HiddenStore.answer, via_ite, via_map, via_sample, via_each, via_g h.filled]
    apply exLe
    · apply Ex.after (u := pair (pair u w) v.snd) (c' := .pair .snd (.comp .snd .fst)) (k := 5) (e := rfl)
      apply exKeep (inferInstance : Ev E _ (z.s.names.getD n (.inr [])) _ _ _)
      generalize z.s.names.getD n (.inr []) = e
      intro t' ht'
      have : Has _ e t' := ⟨ht'⟩
      apply exIte (r := stating β vals j p z.s.fixed 0 1) (ev_unstated inferInstance inferInstance inferInstance inferInstance (ev_wideAt evCode))
      · intro _
        apply exMap (MoulinMajority.Counted.Programs.Back.Ex.mapLaw (r := vals) (f := wideOf) ((streams_made 4 (Nat.le_of_ble_eq_true rfl)).spec E δ _ _ _ _)
          fun s t g => have : Has _ s t := ⟨g⟩; inferInstance)
        exact fun d => ev_stated (ev_snd d.ok) inferInstance (ev_one (ev_wide (ev_number inferInstance) (ev_snd d.ok))) (points_eq ..) (by simp)
      · intro _
        apply exMap (r := table stream) (Ex.each (s := fun _ => stream) (h := fun i =>
          ex_g inferInstance inferInstance inferInstance (ev_wideAt evCode) (by decide) (by decide +kernel)))
        exact fun d => ev_unchanged inferInstance inferInstance
    · norm_num [lay, wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## Disclosures and refused words -/
theorem told_made : Made 5200 fun g => ∀ E β (c : ℕ) (l : List Disclosure) u w, hid c u → many fix 152 l w →
    Ev E (pair u w) (l.flatMap (grouped c)) (many (group β) 152) g (2 ^ 41) := by
  apply Exists.intro; refine ⟨fun E β c l u w h h' => ?_, ?_⟩
  · have A := (ev_snd (E := E) (v := u) h').revKeep (f := fun d => (grouped c d).head?) (s := group β) fun d =>
      have := evAfter (v := pair (pair u w) d.w) (k := 5) (c' := .pair (.comp .fst .fst) .snd) (grouped_made.spec E β c d.a _ _ h d.ok) rfl
      inferInstance
    have e : l.flatMap (grouped c) = (l.filterMap fun d => (grouped c d).head?).reverse.reverse := by
      rw [List.reverse_reverse, List.filterMap_eq_flatMap_toList]
      exact List.flatMap_congr fun d _ => by have := (grouped_le c d).1; rcases o : grouped c d with _ | ⟨_, _ | _⟩ <;> simp_all
    rw [e]; exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem disclose_made : Made 8000 (Heavy k (· matches .disclose ..) 152 (2 ^ 42) 0) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w o hv h h' => ?_, ?_⟩
  · cases x <;> cases o
    rename_i n l
    obtain ⟨a, a', rfl, h₁, h₂, -⟩ := hv
    have : Has _ z.s w := ⟨h'⟩; have : Has _ n a := ⟨h₁⟩; have : Has _ l a' := ⟨h₂.1⟩
    have D : direct k (.disclose n l) z = (z.s.names.getD n (.inr [])).elim (fun c => (fun x => (x, { { z.s with disclosed := z.s.disclosed ++ [(c, x)] } with
        fixed := z.s.fixed ++ l.flatMap (·.points c) })) <$> (z.s.disclosed.lookup c).elim (fresh 64) pure) fun b => pure (b, z.s) := by
      simp only [direct, HiddenStore.answer]
      cases z.s.names.getD n (.inr []) <;> simp only [Sum.elim_inl, Sum.elim_inr, via_map, via_option, via_pure, via_fresh]
    rw [D]
    apply exLe
    · apply Ex.after (u := pair (pair (pair u w) a) a') (c' := spread 2) (k := 15) (e := rfl)
      apply exSum (r' := stating β (sized 520) j p z.s.fixed 0 152) inferInstance
      · intro c
        apply exMap (r := block) (exOpt inferInstance (block_made.spec E δ _ _ _ _) fun x => exPure (ev_snd x.ok))
        exact fun x => ev_stated ((ev_snd x.ok).as fun _ g => sized_le (by decide) g.1) (ev_show inferInstance inferInstance (ev_snd x.ok))
          (((inferInstance : Ev E _ c.a _ _ _).two (inferInstance : Ev E _ l _ _ _)).comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ told_made.spec E β c.a l _ _ g g')
          (by simp only [points_eq, List.flatMap_assoc]) fun g o => by obtain ⟨d, -, o⟩ := List.mem_flatMap.1 o; exact (grouped_le _ d).2 g o
      · exact fun x => exPure (ev_unchanged (ev_snd x.ok) inferInstance)
    · rw [zero_mul]; decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem refused_made : Made 40000 (Heavy k (· matches .refused ..) 0 (2 ^ 38) 1) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w o hv h h' => ?_, ?_⟩
  · cases x <;> cases o
    rename_i n x
    obtain ⟨a, a', rfl, h₁, h₂⟩ := hv
    have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ n a := ⟨h₁⟩
    apply exLe
    · apply Ex.after (u := pair (pair (pair u w) a) a') (c' := spread 2) (k := 15) (e := rfl)
      apply Ex.caseSum (r := sized (2 ^ 12)) (s := sized (2 ^ 12)) (r' := stating β (sized (2 ^ 26)) j p z.s.fixed 0 0)
        (fun x => (direct k (.refused n x) z : OnCells (Bytes × HiddenStore G))) ((ev_snd h₂).as (Sub.out _))
      · intro x
        have : Has (sized 52) x.a x.w := ⟨x.ok.1, x.ok.1 ▸ (id_sized x.a).2⟩
        simp only [direct, HiddenStore.answer, via_option, via_pure, via_map, via_sum, via_prf h.filled, via_g h.filled]
        apply exOpt inferInstance
        · exact exPure (ev_unchanged (c := .num 1) (m := 2) ⟨_, _, rfl, sized_pack.2 ⟨rfl, by decide⟩, le_rfl⟩ inferInstance)
        intro y
        apply exKeep (inferInstance : Ev E _ (z.s.names.getD n (.inr [])) _ _ _)
        generalize z.s.names.getD n (.inr []) = e
        intro t ht
        have : Has _ e t := ⟨ht⟩
        apply exMap (r := stream)
        · apply exSum inferInstance
          · exact fun _ => ex_prf inferInstance inferInstance Ev.wantCode Ev.wantCode (by decide +kernel)
          · exact fun _ => ex_g inferInstance inferInstance Ev.wantCode Ev.wantCode (by decide +kernel) (by decide +kernel)
        · exact fun s => ev_unchanged (ev_refused (ev_snd s.ok) Ev.wantCode) inferInstance
      · rintro ⟨⟨y, i⟩, t, q⟩
        obtain ⟨rfl, q⟩ := q
        have Y : Ev E (pair (pair (pair (pair u w) a) a') (code (y, i))) y (sized (2 ^ 12)) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, (le_pair q).1⟩, le_rfl⟩
        have B : Ev E (pair (pair (pair (pair u w) a) a') (code (y, i))) i (sized 2) (.comp .snd .snd) 3 := ⟨_, _, rfl, ⟨rfl, Small.out i⟩, le_rfl⟩
        simp only [direct, HiddenStore.answer, via_map, via_prf h.filled]
        apply exMap (r := stream) (ex_prf inferInstance inferInstance inferInstance (ev_tail 8 Y inferInstance) (by decide))
        exact fun s => ev_unchanged (ev_refused (ev_snd s.ok) B.inRound) inferInstance
    · simp only [lay, if_true]
      generalize q₀ : (2 ^ 38 : ℕ) = y₀; generalize q₁ : (20300000100 : ℕ) = y₁; generalize q₂ : (2 ^ 34 : ℕ) = y₂; generalize q₃ : (2 ^ 33 : ℕ) = y₃
      generalize q₄ : (2 ^ 20 : ℕ) = y₄; generalize q₅ : (2 ^ 19 : ℕ) = y₅
      norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
