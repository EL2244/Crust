import Graupel.Adaptive.Keygen.Proof.Made.GuessesDesk
import Graupel.Adaptive.Keygen.Proof.Wire.KeyTop
/-! # Keys from the KEM: a run on a uniform secret -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Guess
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat Base)
open Keyed (Keeps keeps_all)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {T N n : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}
  {Z τ : Type} {V : Z → Type}
variable (T J F n Z V) in
abbrev Low := Prog (RoundsKeyed.Call T J (2 * n) F ⊕ Z) (Two (RoundsKeyed.Call.Ans T J _ F) V)
variable (dk : Seat N → κ.DK) (dec : Seat N → κ.CT → Low T n J F Z V K₀) (s : Slot N n)
  (g : (x : RoundsKeyed.Call T J (2 * n) F ⊕ Z) → τ → PMF (Two (RoundsKeyed.Call.Ans T J _ F) V x × τ)) (q : ℕ)
def marked (cap : Slot N n → κ.CT × K₀) (x : Call T J F n κ) (u : Desk n κ N × ℕ × Prop) : Low T n J F Z V (x.Ans × Desk n κ N × ℕ × Prop) :=
  (fun y => (y.1, y.2, mark cap u.1.fallen s u.2 x)) <$> serving T J F cap dk dec x u.1
/-- The chance to accept after the run. -/
def ending (K₀ : Type) [Fintype K₀] (m : ℕ × Prop) : ℝ≥0∞ := if m.2 then 1 else ((q - m.1 : ℕ) : ℝ≥0∞) / Fintype.card K₀
def value {α : Type} (cap : Slot N n → κ.CT × K₀) (p : Prog (Call T J F n κ) (Call.Ans T J F n κ) α) (u : (Desk n κ N × ℕ × Prop) × τ) : ℝ≥0∞ :=
  mean (lawWith (Common.under g (marked dk dec s cap)) p u) fun r => ending q K₀ r.2.1.2
omit [Inhabited K₀] in
theorem ending_false (a : ℕ) : ending q K₀ (a, False) = ((q - a : ℕ) : ℝ≥0∞) / Fintype.card K₀ := by simp [ending]
variable {dk dec s g q} {α : Type} {cap : Slot N n → κ.CT × K₀}
theorem value_ask (x f u) : value (α := α) dk dec s g q cap (.ask x f) u =
    mean (lawWith g (marked dk dec s cap x u.1) u.2) fun r => value dk dec s g q cap (f r.1.1) (r.1.2, r.2) := by
  rw [value, mean_lawWith_ask, Common.under, mean_map]; rfl
theorem moved_keeps {P : Desk n κ N → Prop} {k} (h : P k) (x) : Keeps (fun _ => True) (fun r => P r.2)
    (serving T J F cap dk dec (.move x) k) := by
  have go (y) : Keeps (fun _ => True) (fun r => P r.2) ((·, k) <$> call (Sum.inl (RoundsKeyed.Call.move y)) : Low T n J F Z V _) :=
    (keeps_all _).map fun _ _ => h
  cases x <;> try exact go _
  simp only [serving, named]
  cases k.holds _ _
  exacts [h, go _]
theorem serving_grows (x) (k : Desk n κ N) : Keeps (fun _ => True) (fun r => k.fallen ⊆ r.2.fallen) (serving T J F cap dk dec x k) := by
  cases x with
  | move x => exact moved_keeps (P := fun y => k.fallen ⊆ y.fallen) Subset.rfl x
  | fall j => exact (keeps_all _).map fun r _ => by cases r; exacts [Subset.rfl, subset_insert ..]
  | hand j i y =>
    refine .ite (fun _ => Subset.rfl) fun _ => Keeps.map (fold_keeps (P := fun u => k.fallen ⊆ u.2.fallen) (fun u p m => ?_) _ Subset.rfl) fun _ m => m
    exact .ite (fun _ => m) fun _ => (name_keeps ..).map fun _ e => e.1 ▸ m
  | half a l => exact read_keeps (P := fun y => k.fallen ⊆ y.fallen) _ fun _ => Subset.rfl
  | _ => exact (keeps_all _).map fun _ _ => Subset.rfl
/-- The mark stays once it cannot move on any larger set of fallen parties. -/
theorem value_stays (p : Prog (Call T J F n κ) (Call.Ans T J F n κ) α) {u}
    (h : ∀ C, u.1.1.fallen ⊆ C → ∀ x : Call T J F n κ, mark cap C s u.1.2 x = u.1.2) : value dk dec s g q cap p u = ending q K₀ u.1.2 := by
  refine (mean_congr _ fun r hr => ?_).trans (mean_const ..)
  refine congrArg _ (lawWith_inv (Inv := fun v => u.1.1.fallen ⊆ v.1.1.fallen ∧ v.1.2 = u.1.2) (fun x v e r hr => ?_) p ⟨Subset.rfl, rfl⟩ r hr).2
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ((serving_grows x v.1.1).map (P'' := fun r => u.1.1.fallen ⊆ r.2.1.fallen ∧ r.2.2 = u.1.2) fun _ m =>
    ⟨e.1.trans m, by rw [e.2]; exact h _ e.1 x⟩).mem y hy
theorem value_le (top : q ≤ Fintype.card K₀) (p : Prog (Call T J F n κ) (Call.Ans T J F n κ) α) (u) : value dk dec s g q cap p u ≤ 1 :=
  mean_le_one _ fun r => by
    unfold ending; split_ifs
    exacts [le_rfl, ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast (Nat.sub_le ..).trans top)]
variable {base : Slot N n → κ.CT × K₀} {y₀ : κ.CT}
theorem names_iff (alone : Alone base s y₀) (u) (l : Label κ N) :
    (∀ y : Slot N n, y.2.2 = l.2.1 ∧ (capAt base s y₀ u y).1 = l.2.2.1 ↔ y = s) ↔ Named s y₀ l := by
  refine ⟨fun h => ?_, fun h y => ⟨fun e => alone y (e.1.trans h.1) ((cap_fst u y).symm.trans (e.2.trans h.2)), ?_⟩⟩
  · have := (h s).2 rfl
    rw [cap_self] at this; exact ⟨this.1.symm, this.2.symm⟩
  · rintro rfl; rw [cap_self]; exact ⟨h.1.symm, h.2.symm⟩
variable {o : Call T J F n κ → Bool} (ho : ∀ a l, o (.half a l) = true)
include ho
theorem core (alone : Alone base s y₀) (top : q ≤ Fintype.card K₀) (p : Prog (Call T J F n κ) (Call.Ans T J F n κ) α) :
    ∀ m a B k t, Law.Calls o p m → a + m ≤ q → Open s y₀ k →
      mean (unif K₀) (fun u => value dk dec s g q (capAt base s y₀ u) p ((turned s y₀ u B k, a, False), t)) ≤
        ((q - a : ℕ) : ℝ≥0∞) / Fintype.card K₀ := by
  induction p with
  | ret x => exact fun m a B k t _ _ _ => mean_le _ fun _ _ => by rw [value, mean_lawWith_ret]; exact (ending_false q a).le
  | draw l f ih =>
    intro m a B k t u few op
    simp only [value, mean_lawWith_draw]
    exact (mean_comm ..).trans_le (mean_le _ fun b hb => ih b m a B k t (u b hb) few op)
  | ask x f ih =>
    intro m a B k t u few op
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le u.1
    have after (X : Low T n J F Z V (x.Ans × Desk n κ N × (Label κ N → Option Key))) (hX : Keeps (fun _ => True) (fun r => Open s y₀ r.2.1) X)
        (a') (few' : a' + m ≤ q) : mean (unif K₀) (fun u => mean (lawWith g X t) fun r => value dk dec s g q (capAt base s y₀ u) (f r.1.1)
          ((turned s y₀ u r.1.2.2 r.1.2.1, a', False), r.2)) ≤ ((q - a' : ℕ) : ℝ≥0∞) / Fintype.card K₀ :=
      (mean_comm ..).trans_le (mean_le _ fun r hr => ih _ m a' _ _ _ (by simpa using u.2 _) few' (hX.mem r hr))
    have plain (still : ∀ u, mark (capAt base s y₀ u) k.fallen s (a, False) x = (a, False))
        (hX : Keeps (fun _ => True) (fun r => Open s y₀ r.2) (serving T J F (capAt base s y₀ default) dk dec x k))
        (e : ∀ u, serving T J F (capAt base s y₀ u) dk dec x (turned s y₀ u B k) =
          (fun r => (r.1, turned s y₀ u B r.2)) <$> serving T J F (capAt base s y₀ default) dk dec x k) :
        mean (unif K₀) (fun u => value dk dec s g q (capAt base s y₀ u) (.ask x f) ((turned s y₀ u B k, a, False), t)) ≤
          ((q - a : ℕ) : ℝ≥0∞) / Fintype.card K₀ := by
      refine le_of_eq_of_le (mean_congr _ fun u _ => ?_) (after ((fun r => (r.1, r.2, B)) <$> _) (hX.map fun _ => id) a (by omega))
      rw [value_ask, marked, e, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map]
      exact mean_congr _ fun r _ => congrArg (fun z => value dk dec s g q _ _ ((_, z), _)) (still u)
    cases x with
    | move x =>
      refine plain (fun _ => rfl) (moved_keeps op x) fun u => ?_
      cases x <;> simp only [serving, named, turned, Functor.map_map]
      cases k.holds _ _
      · rfl
      · simp only [Option.elim, Functor.map_map]
    | pair | own | tag => exact plain (fun _ => rfl) ((keeps_all _).map fun _ _ => op) fun u => by simp only [serving, Functor.map_map]
    | hand j i y =>
      have one (u : (Seat N → RoundsKeyed.Naming (2 * n)) × Desk n κ N) (p) (m : Open s y₀ u.2) : Keeps (fun _ => True) (fun r => Open s y₀ r.2)
          (if p = j then pure u else (fun r => (update u.1 p r.1, r.2)) <$> Desk.name (capAt base s y₀ default) dec j i p (y p) u.2) :=
        .ite (fun _ => m) fun _ => (name_open alone dec j i p _ m).map fun _ => id
      refine plain (fun _ => rfl) (.ite (fun _ => op) fun _ => (fold_keeps one _ op).map fun _ => id) fun u => ?_
      show (if j.party ∈ k.fallen ∨ (k.holds j i).isSome then _ else _) = _ <$> (if j.party ∈ k.fallen ∨ (k.holds j i).isSome then _ else _)
      split_ifs
      · rfl
      refine (congrArg _ (fold_map (g := fun r => (r.1, turned s y₀ u B r.2)) one (fun v p m => ?_) _ (u := (default, k)) op)).trans ?_
      · split_ifs
        · rfl
        · rw [name_turned alone dec j i p _ m, Functor.map_map, Functor.map_map]
      · rw [Functor.map_map, Functor.map_map]; rfl
    | fall j =>
      by_cases c : j.party = s.1.party ∨ j.party = s.2.2.party
      swap
      · obtain ⟨c, c'⟩ := not_or.1 c
        have ne : j ≠ s.1 := fun e => c (e ▸ rfl)
        refine plain (fun _ => rfl) ((keeps_all _).map ?_) fun u => ?_
        · rintro (_ | r) _; exacts [op, fall_open op c c' _]
        simp only [serving, Functor.map_map]
        refine congrArg (· <$> _) (funext ?_)
        rintro (_ | r)
        · rfl
        have : ∀ i p, capAt base s y₀ u (j, i, p) = capAt base s y₀ default (j, i, p) := fun i p => cap_ne (fun e => ne (congrArg Prod.fst e)) u
        simp only [Option.elim, this, fall_turned op ne fun e => c' (e ▸ rfl)]
      simp only [value_ask, marked, serving, mean_lawWith_map]
      refine (mean_comm ..).trans_le (mean_le _ ?_)
      rintro ⟨_ | r, t'⟩ -
      · exact ih _ m a B k t' (by simpa using u.2 _) (by omega) op
      refine mean_le _ fun u _ => ((value_stays _ fun C sub x => ?_).trans (ending_false q a)).le
      have : j.party ∈ C := sub (mem_insert_self ..)
      cases x <;> first | rfl | exact if_neg fun h => c.elim (fun e => h.2.1 (e ▸ this)) fun e => h.2.2 (e ▸ this)
    | half b l =>
      by_cases h : Named s y₀ l
      swap
      · exact plain (fun u => if_neg fun e => h ((names_iff alone u l).1 e.1)) (read_keeps _ fun _ => op) fun u => read_plain h
      let X : Low T n J F Z V (Key × Desk n κ N × (Label κ N → Option Key)) :=
        if b = default then (fun r => (r.1, k, r.2)) <$> Suite.lookup B l else (fun r => (r.1, r.2, B)) <$> k.read (b, l)
      have hX : Keeps (fun _ => True) (fun r => Open s y₀ r.2.1) X :=
        .ite (fun _ => (keeps_all _).map fun _ _ => op) fun _ => (read_keeps _ fun _ => op).map fun _ => id
      have e (u) (ne : b ≠ u) : ((turned s y₀ u B k).read (b, l) : Low T n J F Z V _) = (fun r => (r.1, turned s y₀ u r.2.2 r.2.1)) <$> X := by
        by_cases d : b = default
        · simp only [X, if_pos d, Functor.map_map]
          rw [d] at ne ⊢
          unfold Desk.read Suite.lookup
          rw [show (turned s y₀ u B k).table (default, l) = B l from (if_pos h).trans ((if_neg ne).trans (if_pos rfl))]
          cases B l
          swap; · rfl
          simp only [Functor.map_map, turned]
          refine congrArg (· <$> _) (funext fun y => ?_)
          congr 2
          convert (shifted_side h ne k.table y).symm
        · simp only [X, if_neg d, Functor.map_map]
          exact read_like ((if_pos h).trans ((if_neg ne).trans (if_neg d))) (shifted_other h ne d _)
      have few' : a + 1 + m ≤ q := by simpa [add_assoc, ho] using few
      refine (mean_mono _ fun u _ => ?_).trans ((mean_add ..).trans_le ((add_le_add (Keyed.one_value b) (after X hX (a + 1) few')).trans ?_))
      · by_cases ne : u = b
        · rw [ind_pos ne]; exact (value_le top ..).trans le_self_add
        refine le_add_left (le_of_eq ?_)
        rw [value_ask, marked, serving, e u (Ne.symm ne), mean_lawWith_map, mean_lawWith_map]
        refine mean_congr _ fun r _ => congrArg (fun z => value dk dec s g q _ _ ((_, z), _)) ?_
        refine (if_pos ⟨(names_iff alone u l).2 h, op.1, op.2.1⟩).trans ?_
        rw [cap_self]; simp [Ne.symm ne]
      · rw [← ENNReal.add_div, show q - a = 1 + (q - (a + 1)) by omega, Nat.cast_add, Nat.cast_one]
/-- From the first state, with any capsules. -/
theorem whole (top : q ≤ Fintype.card K₀) {p : Prog (Call T J F n κ) (Call.Ans T J F n κ) α}
    (u : Law.Calls o p q) (t) :
    mean (unif K₀) (fun u => value dk dec s g q (capAt base s y₀ u) p ((.start n κ, 0, False), t)) ≤ (q : ℝ≥0∞) / Fintype.card K₀ := by
  by_cases alone : Alone base s y₀
  · have e (u : K₀) : turned s y₀ u (fun _ => none) (.start n κ) = Desk.start n κ := by
      simp only [turned, Desk.start, List.map_nil]; congr 1; funext z; unfold shifted; split_ifs <;> rfl
    have := core (dk := dk) (dec := dec) (g := g) ho alone top p q 0 (fun _ => none) (.start n κ) t u (by omega)
      ⟨notMem_empty _, notMem_empty _, fun _ m => nomatch m⟩
    simpa only [e, Nat.sub_zero] using this
  · refine mean_le _ fun u _ => ((value_stays _ fun C _ x => ?_).trans (ending_false q 0)).le
    cases x <;> first | rfl | refine if_neg fun h => alone fun y a b => (h.1 y).1 ?_
    have := (h.1 s).2 rfl
    rw [cap_self] at this
    exact ⟨a.trans this.1, (cap_fst u y).trans (b.trans this.2)⟩
end Graupel.Adaptive.Keygen.Made.Guess
