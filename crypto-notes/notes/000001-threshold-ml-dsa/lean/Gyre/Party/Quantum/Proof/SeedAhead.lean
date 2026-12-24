import Gyre.Party.Quantum.Proof.SeedDraw
import Gyre.Party.Proof.SeedMark
/-! # Ahead: seeds drawn at the start, and session seeds read from a table of cells -/
noncomputable section
namespace Gyre.Party.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed) (a : ℕ)

/-- Draws that a move reads at places that are spent afterwards may be drawn at the start. -/
theorem host_late {ι K α : Type} [Fintype (ι → K)] [Nonempty K] (rd : St p → (x : Label × Input) → x.1.Out) (eff₀ : Eff p) (eff : (ι → K) → Eff p)
    (U : St p → Set ι) (keep : ∀ x u w, U u ⊆ U (step κ g H E Ends wide ids links a x u w).2)
    (off : ∀ k k' x u w, ¬ a ≤ u.m → (∀ i ∉ U u, k i = k' i) → eff k x u w = eff k' x u w)
    (reads : ∀ k k' x u w, ¬ a ≤ u.m → (∀ i ∈ U (step κ g H E Ends wide ids links a x u (eff k x u w)).2, k i = k' i) → eff k' x u w = eff k x u w)
    (mix : ∀ x u (Φ : Fresh p → ℝ≥0∞), ¬ a ≤ u.m → mean (unif (Fresh p)) (fun w => Φ (eff₀ x u w)) =
      mean (unif (ι → K)) fun k => mean (unif (Fresh p)) fun w => Φ (eff k x u w)) (𝒜 : Run α) (F : α × St p → ℝ≥0∞) (u : St p) :
    mean (lawWith (host κ g H E Ends wide ids links a rd eff₀) 𝒜 u) F =
      mean (unif (ι → K)) fun k => mean (lawWith (host κ g H E Ends wide ids links a rd (eff k)) 𝒜 u) F := by
  have same {x u} {w w' : Fresh p} (h : ¬ a ≤ u.m → w = w') : step κ g H E Ends wide ids links a x u w = step κ g H E Ends wide ids links a x u w' :=
    if c : a ≤ u.m then step_cap κ g H E Ends wide ids links a x u _ _ c else congrArg _ (h c)
  have offM (k k' x u) (e : ∀ i ∉ U u, k i = k' i) : ((unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff k x u w)) =
      (unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff k' x u w) :=
    congrArg (PMF.map · (unif (Fresh p))) (funext fun w => same fun c => off k k' x u w c e)
  have readsM (k k' x u) (r : Except Abort Bytes × St p) (e : ∀ i ∈ U r.2, k i = k' i) :
      ((unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff k x u w)) r =
        ((unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff k' x u w)) r :=
    Seeds.map_agree _ (fun w hw => (same fun c => reads k k' x u w c (by rw [hw]; exact e)).trans hw)
      fun w hw => (same fun c => reads k' k x u w c (by rw [hw]; exact fun i hi => (e i hi).symm)).trans hw
  have mixM (x u) : ((unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff₀ x u w)) =
      (unif (ι → K)).bind fun k => (unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff k x u w) := by
    refine ext_mean fun Φ => ?_
    rw [mean_bind, mean_map]
    simp only [mean_map]
    by_cases c : a ≤ u.m
    · exact (mean_const _ _).symm.trans (congrArg _ (funext fun k => congrArg _ (funext fun w =>
        congrArg Φ (step_cap κ g H E Ends wide ids links a x u _ _ c))))
    · exact mix x u (fun w => Φ (step κ g H E Ends wide ids links a x u w)) c
  refine Gyre.Links.drawn_late (fun k => host κ g H E Ends wide ids links a rd (eff k)) U _ (fun k x u => ?_) (fun k k' x u e => ?_)
    (fun k k' x u r e => ?_) (fun x u => ?_) F 𝒜 u
  · exact host_supp κ g H E Ends wide ids links a x u (P := fun v => U u ⊆ U v) subset_rfl fun w => keep x u _
  · cases x
    case hash y => exact (rfl : PMF.pure (rd u y, u) = PMF.pure (rd u y, u))
    all_goals exact offM k k' _ u e
  · cases x
    case hash => rfl
    all_goals exact readsM k k' _ u r e
  · cases x
    case hash y => exact (PMF.bind_const (unif (ι → K)) (PMF.pure (rd u y, u))).symm
    all_goals exact mixM _ u
/-- Slots of a uniform draw may be taken from a second one. -/
theorem mean_slots (S : Set (Slot p.N)) (Φ : Fresh p → ℝ≥0∞) :
    mean (unif (Fresh p)) Φ = mean (unif (Draw p)) fun d => mean (unif (Fresh p)) fun w => Φ (w.1, S.piecewise d w.2) := by
  simp only [mean_unif_prod]
  rw [mean_comm]
  conv_rhs => enter [2, d]; rw [mean_comm]
  rw [Gyre.Links.mean_piecewise S]
theorem step_m (x : Move) (u : St p) (w : Fresh p) : u.m ≤ (step κ g H E Ends wide ids links a x u w).2.m ∧
    (¬ a ≤ u.m → (step κ g H E Ends wide ids links a x u w).2.m = u.m + 1) := by
  unfold step; split
  · exact ⟨le_rfl, fun h => absurd ‹_› h⟩
  · exact ⟨Nat.le_succ _, fun _ => rfl⟩
theorem early_at {a : ℕ} (k : Early p a) (x : Move) (u : St p) (w : Fresh p) (h : u.m < a) :
    early k x u w = (w.1, @Set.piecewise _ _ {j | (∃ b, j = .batch b) ∨ ∃ b, j = .hedgeSeed b} (k ⟨u.m, h⟩).2 w.2 fun _ => propDecidable _) :=
  Prod.ext rfl (funext fun j => by cases j <;> simp [early, timed, h, Set.piecewise])
/-- A move that deals reads its session seed at a place that ends in its cell. -/
theorem dealt_of {x : Move} {u : St p} {c} (hc : c ∈ dealing κ g x u.st) (w : Fresh p) (h : ¬ a ≤ u.m) :
    c.length = 68 ∧ ((∀ n, (u.gh.getD n ([], [])).1.length ≤ 64) → c ∈ Dealt (step κ g H E Ends wide ids links a x u w).2.τ) := by
  cases x <;> simp only [dealing, Option.mem_def, reduceCtorEq] at hc
  rename_i n b
  split at hc
  · cases hc
  rename_i hb
  obtain ⟨y, hy, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hc
  have len : (B.sid ++ word y.party).length = 68 := by rw [List.length_append, (opens_some (digest_len κ g) hB).2, word_len]
  refine ⟨len, fun gh => ⟨(.session, inp ((u.gh.getD n ([], [])).1 ++ (B.sid ++ word y.party)), false),
    step_places κ g H E Ends wide ids links a _ u w h (j := .session) ?_, rfl, ?_⟩⟩
  · simp only [at', place, if_neg hb, hy, Option.bind_some, hB, Option.map_some, Option.mem_def]
  · have := gh n
    rw [inp_val (by rw [List.length_append, len]; omega), List.length_append, len, Nat.add_sub_cancel, List.drop_left]
def Short (u : St p) : Prop := ∀ n, (u.gh.getD n ([], [])).1.length ≤ 64
theorem short_step {u : St p} (h : Short u) (x : Move) (w : Fresh p) : Short (step κ g H E Ends wide ids links a x u w).2 := by
  unfold step; split
  · exact h
  intro n
  dsimp only [ghost]
  split
  swap; · exact h n
  have := h n
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append] at this ⊢
  split
  · exact this
  · rcases n - u.gh.length with _ | k <;> simp
theorem host_congr {α : Type} (rd : St p → (x : Label × Input) → x.1.Out) {eff eff' : Eff p} (e : ∀ x u w, Short u → eff x u w = eff' x u w)
    (𝒜 : Run α) {u : St p} (h : Short u) :
    lawWith (host κ g H E Ends wide ids links a rd eff) 𝒜 u = lawWith (host κ g H E Ends wide ids links a rd eff') 𝒜 u := by
  refine lawWith_congr (Inv := Short) (fun x u hu => ?_) (fun x u hu => host_supp κ g H E Ends wide ids links a x u hu fun w =>
    short_step κ g H E Ends wide ids links a hu x _) 𝒜 h
  have M (x) : ((unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff x u w)) =
      (unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (eff' x u w) :=
    congrArg (PMF.map · (unif (Fresh p))) (funext fun w => congrArg _ (e x u w hu))
  cases x
  case hash y => exact (rfl : PMF.pure (rd u y, u) = PMF.pure (rd u y, u))
  all_goals exact M _
theorem celled_congr {A A' : Input → Seed32} (x : Move) (u : St p) (w : Fresh p) (h : ∀ c ∈ dealing κ g x u.st, c ∉ Dealt u.τ → A (inp c) = A' (inp c)) :
    celled κ g A x u w = celled κ g A' x u w := Prod.ext rfl (funext fun j => by
  cases j
  case session =>
    simp only [celled]
    rcases e : (dealing κ g x u.st).filter (· ∉ Dealt u.τ) with _ | c
    · rfl
    · obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.1 e
      exact h c h₁ (by simpa using h₂)
  all_goals rfl)
theorem late_at {a : ℕ} (k : Early p a) (x : Move) (u : St p) (w : Fresh p) (h : u.m < a) :
    late k x u w = ((k ⟨u.m, h⟩).1, @Set.piecewise _ _ {j | ∃ b, j = .hedge b} (k ⟨u.m, h⟩).2 w.2 fun _ => propDecidable _) :=
  Prod.ext (by simp [late, timed, h]) (funext fun j => by cases j <;> simp [late, timed, h, Set.piecewise])
theorem mean_late (S : Set (Slot p.N)) (Φ : Fresh p → ℝ≥0∞) :
    mean (unif (Fresh p)) Φ = mean (unif (Fresh p)) fun f => mean (unif (Fresh p)) fun w => Φ (f.1, S.piecewise f.2 w.2) := by
  simp only [mean_unif_prod, mean_const]
  exact mean_congr _ fun v _ => Gyre.Links.mean_piecewise S _
theorem ahead_late (L : ℕ) (s : Tbl) {α : Type} (𝒜 : Run α) (F : α × St p → ℝ≥0∞) (u : St p) (A : Input → Seed32) :
    mean (lawWith (D κ g H E Ends wide ids links a L (celled κ g A) s) 𝒜 u) F =
      mean (unif (Early p a)) fun k => mean (lawWith (D κ g H E Ends wide ids links a L (hedged κ g k A) s) 𝒜 u) F := by
  refine host_late κ g H E Ends wide ids links a _ _ (fun (k : Early p a) x u w => above κ g wide ids links L s x u (hedged κ g k A x u w))
    (fun u => {i : Fin a | i.val < u.m}) (fun x u w i hi => lt_of_lt_of_le hi (step_m κ g H E Ends wide ids links a x u w).1)
    (fun k k' x u w c e => ?_) (fun k k' x u w c e => ?_) (fun x u Φ c => ?_) 𝒜 F _
  · rw [hedged, hedged, late_at k x u w (not_le.1 c), late_at k' x u w (not_le.1 c), e ⟨u.m, not_le.1 c⟩ (Nat.lt_irrefl _)]
  · have := e ⟨u.m, not_le.1 c⟩ (by show u.m < _; rw [(step_m κ g H E Ends wide ids links a x u _).2 c]; exact Nat.lt_succ_self _)
    rw [hedged, hedged, late_at k x u w (not_le.1 c), late_at k' x u w (not_le.1 c), this]
  · simp only [hedged, fun k w => late_at (a := a) k x u w (not_le.1 c)]
    refine Eq.trans ?_ (by convert (mean_unif_eval (P := Fin a) (V := Fresh p) ⟨u.m, not_le.1 c⟩ fun f => mean (unif (Fresh p)) fun w =>
      Φ (above κ g wide ids links L s x u (celled κ g A x u (f.1, @Set.piecewise _ _ {j | ∃ b, j = .hedge b} f.2 w.2 fun _ => propDecidable _)))).symm)
    exact mean_late _ fun w => Φ (above κ g wide ids links L s x u (celled κ g A x u w))
theorem ahead : Ahead := by
  intro p κ g H E Ends wide ids links a _ _ L s α 𝒜 F kem run
  refine ⟨?_, ?_, ahead_late κ g H E Ends wide ids links a L s 𝒜 F _⟩
  · refine host_late κ g H E Ends wide ids links a _ _ (fun (k : Early p a) x u w => above κ g wide ids links L s x u (early k x u w))
      (fun u => {i : Fin a | i.val < u.m}) (fun x u w i hi => lt_of_lt_of_le hi (step_m κ g H E Ends wide ids links a x u w).1)
      (fun k k' x u w c e => ?_) (fun k k' x u w c e => ?_) (fun x u Φ c => ?_) 𝒜 F _
    · rw [early_at k x u w (not_le.1 c), early_at k' x u w (not_le.1 c), e ⟨u.m, not_le.1 c⟩ (Nat.lt_irrefl _)]
    · rw [early_at k x u w (not_le.1 c), early_at k' x u w (not_le.1 c), e ⟨u.m, not_le.1 c⟩ (by
        show u.m < _; rw [(step_m κ g H E Ends wide ids links a x u _).2 c]; exact Nat.lt_succ_self _)]
    · simp only [fun k w => early_at (a := a) k x u w (not_le.1 c)]
      refine Eq.trans ?_ (by convert (mean_unif_eval (P := Fin a) (V := Fresh p) ⟨u.m, not_le.1 c⟩ fun f => mean (unif (Fresh p)) fun w =>
        Φ (above κ g wide ids links L s x u (w.1, @Set.piecewise _ _ {j | (∃ b, j = .batch b) ∨ ∃ b, j = .hedgeSeed b} f.2 w.2 fun _ => propDecidable _))).symm)
      rw [mean_unif_prod (α := Seed) (β := Draw p) fun f => mean (unif (Fresh p)) fun w => Φ (above κ g wide ids links L s x u
        (w.1, @Set.piecewise _ _ {j | (∃ b, j = .batch b) ∨ ∃ b, j = .hedgeSeed b} f.2 w.2 fun _ => propDecidable _))]
      simp only [mean_const]
      exact mean_slots _ fun w => Φ (above κ g wide ids links L s x u w)
  · let cel (A : Input → Seed32) : Eff p := fun x u w => if Short u then celled κ g A x u w else w
    refine (host_late κ g H E Ends wide ids links a _ _ (fun (A : Input → Seed32) x u w => above κ g wide ids links L s x u (cel A x u w))
      (fun u => {i | ∃ c ∈ Dealt u.τ, c.length = 68 ∧ i = inp c})
      (fun x u w i ⟨c, ⟨y, hy, e⟩, h⟩ => ⟨c, ⟨y, step_τ κ g H E Ends wide ids links a x u w hy, e⟩, h⟩)
      (fun A A' x u w c e => ?_) (fun A A' x u w c e => ?_) (fun x u Φ c => ?_) 𝒜 F _).trans
      (congrArg _ (funext fun A => congrArg (mean · F) (host_congr κ g H E Ends wide ids links a _ (fun x u w h => by simp only [cel, if_pos h]) 𝒜
        fun n => by simp [start])))
    · refine congrArg _ ?_
      simp only [cel]; split
      · refine celled_congr κ g x u w fun d hd hn => e _ fun ⟨d', h₁, h₂, h₃⟩ => hn ?_
        rwa [inp_inj (by rw [(dealt_of κ g H E Ends wide ids links a hd w c).1]; norm_num) (by rw [h₂]; norm_num) h₃]
      · rfl
    · refine congrArg _ ?_
      simp only [cel]; split
      · exact celled_congr κ g x u w fun d hd _ => (e _ ⟨d, (dealt_of κ g H E Ends wide ids links a hd _ c).2 ‹_›,
          (dealt_of κ g H E Ends wide ids links a hd w c).1, rfl⟩).symm
      · rfl
    · by_cases h : Short u
      swap; · simp only [cel, if_neg h, mean_const]; rfl
      simp only [cel, if_pos h]
      rcases e : (dealing κ g x u.st).filter (· ∉ Dealt u.τ) with _ | d
      · have this (A w) : celled κ g A x u w = w := Prod.ext rfl (funext fun j => by cases j <;> simp only [celled, e, Option.elim])
        simp only [this, mean_const]; rfl
      · have this (A w) : celled κ g A x u w = (w.1, @Set.piecewise _ _ {Slot.session} (fun _ => A (inp d)) w.2 fun _ => propDecidable _) :=
          Prod.ext rfl (funext fun j => by cases j <;> simp only [celled, e] <;> simp [Set.piecewise])
        simp only [this]
        refine (mean_slots {.session} fun w => Φ (above κ g wide ids links L s x u w)).trans ?_
        let G (v : Seed32) := mean (unif (Fresh p)) fun w => Φ (above κ g wide ids links L s x u
          (w.1, @Set.piecewise _ _ {Slot.session} (fun _ => v) w.2 fun _ => propDecidable _))
        refine Eq.trans (congrArg _ (funext fun b => ?_)) ((mean_unif_eval (P := Slot p.N) .session G).trans
          (by convert (mean_unif_eval (P := Input) (inp d) G).symm))
        refine congrArg _ (funext fun w => congrArg (fun z => Φ (above κ g wide ids links L s x u (w.1, z))) (funext fun j => ?_))
        by_cases c : j = .session <;> simp [Set.piecewise, c]
end Gyre.Party.Seeds.Lifted
