import Moulin.Proof.LockHybrid
import Common.Tools.Law
import Moulin.Proof.CoverAlgebra
/-! # Conditional release with locks: the seeds

The hybrid game and the ideal game differ only in what they show of an honest seed that has not shown through a lock: the
hybrid game answers `hide` at it, and the ideal game holds no such seed. The proof follows each attempt with two records
kept for the proof alone: whether its seed has shown, and the seeds at which `hide` was called before that.

1. The hybrid game with the records, and a game that answers `hide` with nothing at a seed that has not shown, agree until
   a recorded call meets the seed (`mean_good_eq`).
2. That second game reads an attempt's seed only when the seed shows. So the seed may be drawn there instead, which gives
   the ideal game with the records (`completion`). The chance that a recorded call met a seed is then at most the
   mean of a potential, which grows by `P^-6` at each call of `hide` and at no other step (`pot_le`). -/
noncomputable section
namespace Moulin.Locks
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSimpArgs false

/-! ## Two general lemmas -/

/-- A mean over a uniform function may draw one of its values first. -/
theorem mean_unif_update {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S] (a : ι)
    (G : S → (ι → S) → ℝ≥0∞) :
    mean (unif (ι → S)) (fun κ => G (κ a) κ) = mean (unif S) fun c => mean (unif (ι → S)) fun κ => G c (update κ a c) := by
  let e : S × (ι → S) ≃ S × (ι → S) :=
    { toFun := fun x => (x.2 a, update x.2 a x.1), invFun := fun x => (x.2 a, update x.2 a x.1),
      left_inv := fun x => by
        refine Prod.ext ?_ (funext fun b => ?_)
        · simp
        · by_cases h : b = a
          · subst h; simp
          · simp [update_of_ne h]
      right_inv := fun x => by
        refine Prod.ext ?_ (funext fun b => ?_)
        · simp
        · by_cases h : b = a
          · subst h; simp
          · simp [update_of_ne h] }
  have h1 : mean (unif (ι → S)) (fun κ => G (κ a) κ) = mean (unif (S × (ι → S))) fun x => G (x.2 a) x.2 := by
    rw [mean_unif_prod]; exact (mean_const _ _).symm
  rw [h1, ← mean_unif_equiv e, mean_unif_prod]
  simp [e]

/-- **Identical until bad.** Two hosts whose answers agree on every result that is not bad, from a state that is not bad,
and under which a bad state stays bad, give the same mean to any test of the results that are not bad. -/
theorem mean_good_eq {Q σ α : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop}
    (agree : ∀ x s, ¬ Bad s → ∀ G : R x × σ → ℝ≥0∞,
      mean (h x s) (fun r => ind (¬ Bad r.2) * G r) = mean (h' x s) (fun r => ind (¬ Bad r.2) * G r))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (stays' : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2)
    (p : Prog Q R α) (s : σ) (F : α × σ → ℝ≥0∞) :
    mean (lawWith h p s) (fun r => ind (¬ Bad r.2) * F r) = mean (lawWith h' p s) (fun r => ind (¬ Bad r.2) * F r) := by
  have zero (g : (x : Q) → σ → PMF (R x × σ)) (st : ∀ x s, Bad s → ∀ r ∈ (g x s).support, Bad r.2) (q : Prog Q R α)
      (s : σ) (hs : Bad s) : mean (lawWith g q s) (fun r => ind (¬ Bad r.2) * F r) = 0 :=
    (mean_congr _ fun r hr => by rw [ind_neg (not_not.2 (lawWith_inv st q hs r hr)), zero_mul]).trans (mean_const _ 0)
  have cut (g : (x : Q) → σ → PMF (R x × σ)) (st : ∀ x s, Bad s → ∀ r ∈ (g x s).support, Bad r.2) (q : Prog Q R α)
      (s : σ) : mean (lawWith g q s) (fun r => ind (¬ Bad r.2) * F r) =
        ind (¬ Bad s) * mean (lawWith g q s) (fun r => ind (¬ Bad r.2) * F r) := by
    by_cases hs : Bad s
    · rw [zero g st q s hs, mul_zero]
    · rw [ind_pos hs, one_mul]
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    by_cases hs : Bad s
    · rw [zero h stays _ s hs, zero h' stays' _ s hs]
    · simp only [lawWith, mean_bind]
      rw [show (fun r : R x × σ => mean (lawWith h (k r.1) r.2) fun r => ind (¬ Bad r.2) * F r) =
          fun r => ind (¬ Bad r.2) * mean (lawWith h' (k r.1) r.2) (fun r => ind (¬ Bad r.2) * F r) from
        funext fun r => (cut h stays _ r.2).trans (by rw [ih r.1 r.2]),
        show (fun r : R x × σ => mean (lawWith h' (k r.1) r.2) fun r => ind (¬ Bad r.2) * F r) =
          fun r => ind (¬ Bad r.2) * mean (lawWith h' (k r.1) r.2) (fun r => ind (¬ Bad r.2) * F r) from
        funext fun r => cut h' stays' _ r.2]
      exact agree x s hs _

/-! ## The records -/
variable (ρ : Row) {m : ℕ} (p : Fin m)

/-- An attempt of the hybrid game with two records kept for the proof alone: whether its seed has shown through a lock,
and the seeds at which `hide` was called before that. -/
structure GState (m : ℕ) where
  (seed : Option Seed) (ph : Mix m) (shown : Bool) (X : List (F × F))

/-- Whether a call opens a lock: `third` on a clean reply to an attempt that passed. -/
def opens : Call m → Mix m → Bool
  | .third v' δ₂ _, .hyb v cel _ u => (if v' = v ∧ δ₂ = u then outcome ρ v cel else none).isSome
  | _, _ => false
/-- The records of calls of `hide` after a call. -/
def note (x : Call m) (t : GState m) : List (F × F) :=
  match x with
  | .hide k => if t.shown then t.X else k :: t.X
  | _ => t.X
/-- The hybrid game with the records. -/
def gH (x : Call m) (t : GState m) : PMF (x.Reply × GState m) :=
  (mix ρ p x (t.seed, t.ph)).map fun r => (r.1, ⟨r.2.1, r.2.2, t.shown || opens ρ x t.ph, note x t⟩)
/-- The same game, but `hide` gets nothing at a seed that has not shown. -/
def gI (x : Call m) (t : GState m) : PMF (x.Reply × GState m) :=
  match x with
  | .hide k => if t.shown then gH ρ p (.hide k) t else
      (Seed.get t.seed).map fun s => (none, ⟨some s, t.ph, false, k :: t.X⟩)
  | x => gH ρ p x t
/-- A recorded call met the attempt's seed. -/
def Met (t : GState m) : Prop := ∃ s, t.seed = some s ∧ s.ks ∈ t.X
/-- Some attempt's recorded call met its seed. -/
def Bad {n : ℕ} (σ : Fin n → GState m) : Prop := ∃ a, Met (σ a)

theorem read_ks (s : Seed) : ∀ r ∈ s.read.support, r.2.ks = s.ks := by
  rcases s with ⟨ks, _ | g⟩ <;> simp [Seed.read]
theorem get_some (s : Seed) : Seed.get (some s) = .pure s := rfl
theorem mixAt_ks (x : Call m) (s : Seed) (t : Mix m) :
    ∀ r ∈ (mixAt ρ p x s t).support, ∃ s', r.2.1 = some s' ∧ s'.ks = s.ks := by
  intro r hr
  have rd (a : Vec 5 Fq) (b : Seed) (h : ¬ s.read (a, b) = 0) : b.ks = s.ks := read_ks s (a, b) ((PMF.mem_support_iff _ _).2 h)
  cases x <;> cases t <;> simp [mixAt] at hr ⊢
  all_goals first
    | (subst hr; exact ⟨s, rfl, rfl⟩)
    | (obtain ⟨_, rfl⟩ := hr; exact ⟨s, rfl, rfl⟩)
    | (obtain ⟨_, _, _, rfl⟩ := hr; exact ⟨s, rfl, rfl⟩)
    | (obtain ⟨a, b, hab, rfl⟩ := hr; exact ⟨b, rfl, rd a b hab⟩)
    | (obtain ⟨a, b, hab, _, -, rfl⟩ := hr; exact ⟨b, rfl, rd a b hab⟩)
    | (split_ifs at hr
       · simp at hr; obtain ⟨a, b, rfl, hab⟩ := hr; exact ⟨b, rfl, rd a b hab⟩
       · simp at hr; subst hr; exact ⟨s, rfl, rfl⟩)


theorem note_sub (x : Call m) (t : GState m) : ∀ k ∈ t.X, k ∈ note x t := by
  intro k hk; cases x <;> simp only [note] <;> try split_ifs
  all_goals simp [hk]
theorem met_gH (x : Call m) (t : GState m) (h : Met t) : ∀ r ∈ (gH ρ p x t).support, Met r.2 := by
  obtain ⟨s, hs, hk⟩ := h
  intro r hr
  simp only [gH, mix, hs, get_some, PMF.pure_bind, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  obtain ⟨s', e, e'⟩ := mixAt_ks ρ p x s t.ph r0 h0
  exact ⟨s', e, e' ▸ note_sub x t _ hk⟩
theorem met_gI (x : Call m) (t : GState m) (h : Met t) : ∀ r ∈ (gI ρ p x t).support, Met r.2 := by
  cases x with
  | hide k =>
    by_cases hsh : t.shown
    · simpa [gI, hsh] using met_gH ρ p (.hide k) t h
    · obtain ⟨s, hs, hk⟩ := h
      intro r hr
      simp [gI, hsh, hs, get_some] at hr
      subst hr; exact ⟨s, rfl, List.mem_cons_of_mem _ hk⟩
  | second v cel C => exact met_gH ρ p (.second v cel C) t h
  | third v' δ₂ z => exact met_gH ρ p (.third v' δ₂ z) t h

/-- A bad state stays bad, for any host on attempts under which a met seed stays met. -/
theorem bad_stays {n : ℕ} {t₀ : GState m} (g : (x : Call m) → GState m → PMF (x.Reply × GState m))
    (hg : ∀ x t, Met t → ∀ r ∈ (g x t).support, Met r.2) (x : Fin n × Call m) (σ : Fin n → GState m) (hσ : Bad σ) :
    ∀ r ∈ ((attempts n t₀ g).answer x σ).support, Bad r.2 := by
  obtain ⟨b, hb⟩ := hσ
  intro r hr
  simp only [attempts, PMF.support_map] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  by_cases e : b = x.1
  · subst e; exact ⟨x.1, by simpa using hg x.2 _ hb r0 h0⟩
  · exact ⟨b, by simpa [update_of_ne e] using hb⟩

/-- One attempt: the two games agree on every result in which no recorded call met the seed. -/
theorem agree_one (x : Call m) (t : GState m) (G : x.Reply × GState m → ℝ≥0∞) :
    mean (gH ρ p x t) (fun r => ind (¬ Met r.2) * G r) = mean (gI ρ p x t) (fun r => ind (¬ Met r.2) * G r) := by
  cases x with
  | hide k =>
    by_cases hsh : t.shown
    · simp [gI, hsh]
    · simp only [gI, hsh, gH, mix, mean_map, mean_bind, Bool.false_eq_true, if_false]
      refine congrArg _ (funext fun s => ?_)
      simp only [mixAt]
      by_cases hk : k = s.ks
      · rw [if_pos hk, mean_map]
        have m0 : ¬ ¬ Met (⟨some s, t.ph, false, k :: t.X⟩ : GState m) := not_not.2 ⟨s, rfl, by simp [hk]⟩
        rw [ind_neg m0, zero_mul]
        refine (mean_congr _ fun y hy => ?_).trans (mean_const _ 0)
        have : ¬ ¬ Met (⟨some y.2, t.ph, false || opens ρ (.hide k) t.ph, note (.hide k) t⟩ : GState m) :=
          not_not.2 ⟨y.2, rfl, by simp [note, hsh, read_ks s y hy, hk]⟩
        rw [ind_neg this, zero_mul]
      · rw [if_neg hk, mean_pure]
        simp [opens, note, hsh]
  | second v cel C => rfl
  | third v' δ₂ z => rfl

/-- The whole game: the two agree on every result in which no attempt's recorded call met its seed. -/
theorem agree {n : ℕ} (t₀ : GState m) (x : Fin n × Call m) (σ : Fin n → GState m) (hσ : ¬ Bad σ)
    (G : x.2.Reply × (Fin n → GState m) → ℝ≥0∞) :
    mean ((attempts n t₀ (gH ρ p)).answer x σ) (fun r => ind (¬ Bad r.2) * G r) =
      mean ((attempts n t₀ (gI ρ p)).answer x σ) (fun r => ind (¬ Bad r.2) * G r) := by
  have e (t : GState m) : ind (¬ Bad (update σ x.1 t)) = ind (¬ Met t) := by
    refine ind_congr ⟨fun h hm => h ⟨x.1, by simpa using hm⟩, fun h ⟨b, hb⟩ => ?_⟩
    by_cases eb : b = x.1
    · subst eb; exact h (by simpa using hb)
    · exact hσ ⟨b, by simpa [update_of_ne eb] using hb⟩
  simp only [attempts, mean_map, e]
  exact agree_one ρ p x.2 (σ x.1) _

/-! ## The records can be dropped -/
/-- The state of the hybrid game. -/
def forget (t : GState m) : Option Seed × Mix m := (t.seed, t.ph)
theorem gH_forget (x : Call m) (t : GState m) : (gH ρ p x t).map (fun r => (r.1, forget r.2)) = mix ρ p x (forget t) := by
  simp only [gH, forget, PMF.map_comp]
  exact PMF.map_id _
/-- The hybrid game is the hybrid game with the records. -/
theorem pr_hybrid {n : ℕ} (A : Prog (Fin n × Call m) (fun x => x.2.Reply) Prop) :
    (attempts n (none, .startH) (mix ρ p)).Pr A =
      (mean (lawWith (attempts n ⟨none, .startH, false, []⟩ (gH ρ p)).answer A fun _ => ⟨none, .startH, false, []⟩)
        fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]
  simp only [attempts, mean_pure]
  let hG := fun (x : Fin n × Call m) (s : Fin n → GState m) => (gH ρ p x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)
  let hM := fun (x : Fin n × Call m) (s : Fin n → Option Seed × Mix m) =>
    (mix ρ p x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)
  have e (x : Fin n × Call m) (s : Fin n → GState m) :
      (hG x s).map (fun r => (r.1, forget ∘ r.2)) = hM x (forget ∘ s) := by
    simp only [hG, hM, PMF.map_comp]
    rw [show (forget ∘ s) x.1 = forget (s x.1) from rfl, ← gH_forget ρ p x.2 (s x.1), PMF.map_comp]
    congr 1; funext r
    refine Prod.ext rfl (funext fun b => ?_)
    by_cases hb : b = x.1
    · subst hb; simp [forget]
    · simp [forget, update_of_ne hb]
  have := lawWith_abs (fun s => forget ∘ s) e A (fun _ => ⟨none, .startH, false, []⟩)
  rw [show (fun _ : Fin n => ((none, .startH) : Option Seed × Mix m)) = forget ∘ fun _ => ⟨none, .startH, false, []⟩ from rfl]
  exact congrArg ENNReal.toReal ((congrArg (mean · fun r => ind r.1) this).symm.trans (mean_map _ _ _))

/-! ## The seed drawn when it shows -/
/-- An attempt of the ideal game with records: whether a call has reached it, the seeds at which `hide` was called before
its seed showed, and the stream that an attempt that ended with no seed shown would have had. -/
structure LState (m : ℕ) where
  (ph : Phase (Fp × Fin 120 × Shares m × F) ⊕ Option Seed) (touched : Bool) (X : List (F × F)) (gU : Option (Vec 5 Fq))
/-- Whether the attempt has shown a seed. -/
def LState.shown (t : LState m) : Bool := match t.ph with | .inr (some _) => true | _ => false
/-- The response of a reply to `third`. -/
def respOf : (x : Call m) → x.Reply → Option (Vec 5 Fq)
  | .third .., y => y.map (·.2)
  | .second .., _ => none
  | .hide _, _ => none
/-- The share of the response that `third` names. -/
def zOf : Call m → Vec 5 Fq | .third _ _ z => z | _ => 0
/-- The records of `hide` in the ideal game. -/
def noteL (x : Call m) (t : LState m) : List (F × F) :=
  match x with
  | .hide k => if t.shown then t.X else k :: t.X
  | _ => t.X
/-- The stream kept for an attempt that ends with no seed shown. -/
def keepU (x : Call m) (t : LState m) (r : x.Reply × (Phase (Fp × Fin 120 × Shares m × F) ⊕ Option Seed)) :
    Option (Vec 5 Fq) :=
  match t.ph, r.2 with
  | .inl (.sent _), .inr none => (respOf x r.1).map (· - zOf x)
  | _, _ => t.gU
/-- The ideal game with the records. -/
def gL (x : Call m) (t : LState m) : PMF (x.Reply × LState m) :=
  (ideal ρ p x t.ph).map fun r => (r.1, ⟨r.2, true, noteL x t, keepU x t r⟩)
/-- The attempt of the second game that stands for `t`, with the seed `c` where a seed was drawn and has not shown. -/
def fillOne (t : LState m) (c : F × F) : GState m :=
  match t.ph with
  | .inl .start => ⟨if t.touched then some ⟨c, none⟩ else none, .startH, false, t.X⟩
  | .inl (.sent (v, cel, C, u)) => ⟨some ⟨c, none⟩, .hyb v cel C u, false, t.X⟩
  | .inl .done => ⟨some ⟨c, t.gU⟩, .done, false, t.X⟩
  | .inr (some s) => ⟨some s, .done, true, t.X⟩
  | .inr none => ⟨some ⟨c, t.gU⟩, .done, false, t.X⟩
/-- A seed that has shown carries its stream. -/
def LInv (t : LState m) : Prop := ∀ s, t.ph = .inr (some s) → s.g ≠ none

theorem one_start (x : Call m) (tc : Bool) (X : List (F × F)) (gU : Option (Vec 5 Fq)) (G : x.Reply × GState m → ℝ≥0∞) :
    mean (unif (F × F)) (fun c => mean (gI ρ p x (fillOne ⟨.inl .start, tc, X, gU⟩ c)) G) =
      mean (gL ρ p x ⟨.inl .start, tc, X, gU⟩) (fun r => mean (unif (F × F)) fun c => G (r.1, fillOne r.2 c)) := by
  cases x <;> cases tc <;> simp [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, opens, note, noteL, keepU, LState.shown]
  all_goals exact mean_comm _ _ _

theorem one_sent (x : Call m) (v : Fp) (cel : Fin 120) (C : Shares m) (u : F) (tc : Bool) (X : List (F × F))
    (gU : Option (Vec 5 Fq)) (G : x.Reply × GState m → ℝ≥0∞) :
    mean (unif (F × F)) (fun c => mean (gI ρ p x (fillOne ⟨.inl (.sent (v, cel, C, u)), tc, X, gU⟩ c)) G) =
      mean (gL ρ p x ⟨.inl (.sent (v, cel, C, u)), tc, X, gU⟩) (fun r => mean (unif (F × F)) fun c => G (r.1, fillOne r.2 c)) := by
  cases x with
  | second => simp [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, opens, note, noteL, keepU, LState.shown]
  | hide k => simp [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, opens, note, noteL, keepU, LState.shown]
  | third v' δ₂ z =>
    simp only [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, opens, note, noteL, keepU, LState.shown, mean_map,
      mean_bind, mean_pure, PMF.pure_bind, get_some]
    have ho : (if v' = v ∧ δ₂ = u then Option.map (fun x => (x, z)) (outcome ρ v cel) else none) =
        (if v' = v ∧ δ₂ = u then outcome ρ v cel else none).map (fun x => (x, z)) := by split_ifs <;> rfl
    rw [ho]
    generalize (if v' = v ∧ δ₂ = u then outcome ρ v cel else none) = o
    rcases o with _ | l
    · simp [hybLocks, simThird, Seed.read, respOf, zOf]
      conv_rhs => arg 2; ext L; rw [← mean_unif_equiv (Equiv.addLeft z)]
      simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      conv_lhs => rw [mean_comm]
      conv_lhs => arg 2; ext g; rw [mean_comm]
      conv_lhs => rw [mean_comm]
    · simp [hybLocks, simThird, Seed.read, respOf, zOf]
      refine congrArg _ (funext fun c => ?_)
      conv_rhs => rw [← mean_unif_equiv (Equiv.addLeft z)]
      simp only [Equiv.coe_addLeft, add_sub_cancel_left]
/-- One call on one attempt: a seed that has not shown may be drawn before the call or after it. -/
theorem one_attempt (x : Call m) (t : LState m) (ht : LInv t) (G : x.Reply × GState m → ℝ≥0∞) :
    mean (unif (F × F)) (fun c => mean (gI ρ p x (fillOne t c)) G) =
      mean (gL ρ p x t) (fun r => mean (unif (F × F)) fun c => G (r.1, fillOne r.2 c)) := by
  rcases t with ⟨ph, tc, X, gU⟩
  rcases ph with ((_ | ⟨v, cel, C, u⟩ | _) | (_ | s))
  · exact one_start ρ p x tc X gU G
  · exact one_sent ρ p x v cel C u tc X gU G
  · cases x <;> simp [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, opens, note, noteL, keepU, LState.shown]
  · cases x <;> simp [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, opens, note, noteL, keepU, LState.shown]
  · rcases s with ⟨ks, _ | g₀⟩
    · exact absurd rfl (ht _ rfl)
    · cases x <;> simp [fillOne, gI, gH, gL, mix, mixAt, ideal, Seed.get, Seed.read, opens, note, noteL, keepU,
        LState.shown]
      split_ifs <;> simp

/-- The host of `n` attempts side by side. -/
def pars {σ : Type} {n : ℕ} (g : (x : Call m) → σ → PMF (x.Reply × σ)) (x : Fin n × Call m) (s : Fin n → σ) :
    PMF (x.2.Reply × (Fin n → σ)) := (g x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)
theorem answer_eq {σ : Type} {n : ℕ} (t₀ : σ) (g : (x : Call m) → σ → PMF (x.Reply × σ)) :
    (attempts n t₀ g).answer = pars g := rfl
/-- Every attempt of the second game that stands for the records `rL`, with the seeds `κ`. -/
def fill {n : ℕ} (rL : Fin n → LState m) (κ : Fin n → F × F) : Fin n → GState m := fun b => fillOne (rL b) (κ b)
theorem fill_upd_seed {n : ℕ} (rL : Fin n → LState m) (κ : Fin n → F × F) (a : Fin n) (c : F × F) (y : GState m) :
    update (fill rL (update κ a c)) a y = update (fill rL κ) a y := by
  funext b; by_cases hb : b = a
  · subst hb; simp
  · simp [update_of_ne hb, fill]
theorem fill_upd {n : ℕ} (rL : Fin n → LState m) (κ : Fin n → F × F) (a : Fin n) (t : LState m) :
    fill (update rL a t) κ = update (fill rL κ) a (fillOne t (κ a)) := by
  funext b; by_cases hb : b = a
  · subst hb; simp [fill]
  · simp [update_of_ne hb, fill]

theorem pmf_bind_eq {α β : Type} (q : PMF α) (f : α → PMF β) : q >>= f = q.bind f := rfl
theorem pmf_pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem simThird_g (C : Shares m) (v' : Fp) (δ₂ : F) (o : Option (Fin 2 × Vec 5 Fq)) :
    ∀ y ∈ (simThird ρ p C v' δ₂ o).support, ∀ s, y.2 = some s → s.g ≠ none := by
  intro y hy s hs
  rcases o with _ | ⟨l, z⟩
  · simp [simThird, pmf_bind_eq, pmf_pure_eq, PMF.monad_map_eq_map] at hy
    obtain ⟨_, _, rfl⟩ := hy
    simp at hs
  · simp [simThird, pmf_bind_eq, pmf_pure_eq, PMF.monad_map_eq_map] at hy
    obtain ⟨_, _, _, _, rfl⟩ := hy
    simp only [Option.some.injEq] at hs; subst hs; simp
theorem gL_inv (x : Call m) (t : LState m) (ht : LInv t) : ∀ r ∈ (gL ρ p x t).support, LInv r.2 := by
  intro r hr s hs
  rcases t with ⟨ph, tc, X, gU⟩
  simp only [gL, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  simp only at hs
  rcases ph with ((_ | ⟨v, cel, C, u⟩ | _) | (_ | s'))
  all_goals cases x
  all_goals simp [ideal] at h0
  all_goals simp_all
  all_goals first
    | (obtain ⟨_, rfl⟩ := h0; simp at hs)
    | exact ht _ rfl
    | (obtain ⟨a, b, b1, hne, rfl⟩ := h0
       exact simThird_g ρ p _ _ _ _ ((a, b), b1) ((PMF.mem_support_iff _ _).2 hne) s (by simpa using hs))

/-- One call among all attempts: the seeds that have not shown may be drawn before the call or after it. -/
theorem step_fill {n : ℕ} (x : Fin n × Call m) (rL : Fin n → LState m)
    (hI : ∀ b, LInv (rL b)) (G : x.2.Reply × (Fin n → GState m) → ℝ≥0∞) :
    mean (unif (Fin n → F × F)) (fun κ => mean (pars (gI ρ p) x (fill rL κ)) G) =
      mean (pars (gL ρ p) x rL) (fun r => mean (unif (Fin n → F × F)) fun κ => G (r.1, fill r.2 κ)) := by
  obtain ⟨a, y⟩ := x
  simp only [pars, mean_map]
  have h1 := mean_unif_update a fun c κ => mean (gI ρ p y (fillOne (rL a) c)) fun r => G (r.1, update (fill rL κ) a r.2)
  simp only [fill_upd_seed] at h1
  rw [show (fun κ => mean (gI ρ p y (fill rL κ a)) fun r => G (r.1, update (fill rL κ) a r.2)) =
      fun κ => mean (gI ρ p y (fillOne (rL a) (κ a))) fun r => G (r.1, update (fill rL κ) a r.2) from rfl, h1,
    mean_comm]
  simp only [one_attempt ρ p y (rL a) (hI a)]
  rw [mean_comm]
  refine congrArg _ (funext fun r => ?_)
  simp only [fill_upd]
  have h2 := mean_unif_update a fun c κ => G (r.1, update (fill rL κ) a (fillOne r.2 c))
  simp only [fill_upd_seed] at h2
  rw [h2, mean_comm]

theorem answer_inv {n : ℕ} (x : Fin n × Call m) (rL : Fin n → LState m) (hI : ∀ b, LInv (rL b)) :
    ∀ r ∈ (pars (gL ρ p) x rL).support, ∀ b, LInv (r.2 b) := by
  intro r hr b
  simp only [pars, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  by_cases hb : b = x.1
  · subst hb; simpa using gL_inv ρ p x.2 _ (hI _) r0 h0
  · simpa [update_of_ne hb] using hI b

/-- **Completion.** The second game, with the seeds of the attempts that have not shown drawn at the start, gives every test
of its end the mean that the ideal game with the records gives, once those seeds are drawn at the end. -/
theorem completion {n : ℕ} {α : Type} (A : Prog (Fin n × Call m) (fun x => x.2.Reply) α)
    (rL : Fin n → LState m) (hI : ∀ b, LInv (rL b)) (T : α × (Fin n → GState m) → ℝ≥0∞) :
    mean (unif (Fin n → F × F)) (fun κ => mean (lawWith (pars (gI ρ p)) A (fill rL κ)) T) =
      mean (lawWith (pars (gL ρ p)) A rL)
        (fun r => mean (unif (Fin n → F × F)) fun κ => T (r.1, fill r.2 κ)) := by
  induction A generalizing rL with
  | ret a => simp [lawWith]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun b => ih b rL hI)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [step_fill ρ p x rL hI fun r => mean (lawWith (pars (gI ρ p)) (k r.1) r.2) T]
    exact mean_congr _ fun r hr => ih r.1 r.2 (answer_inv ρ p x rL hI r hr)

/-! ## The chance that a recorded call met a seed -/
/-- The chance of one value of a seed. -/
def ε : ℝ≥0∞ := (Fintype.card (F × F) : ℝ≥0∞)⁻¹
/-- The potential of one attempt: whether a recorded call met a seed that has shown, and otherwise `ε` for each recorded
call. -/
def ψ (t : LState m) : ℝ≥0∞ := match t.ph with | .inr (some s) => ind (s.ks ∈ t.X) | _ => t.X.length * ε

theorem mean_mem_le (X : List (F × F)) : mean (unif (F × F)) (fun c => ind (c ∈ X)) ≤ X.length * ε := by
  have := mean_ind_mem_le (unif (F × F)) (ε := ε) (fun a => le_of_eq (by rw [ε]; exact PMF.uniformOfFintype_apply a)) {c | c ∈ X} X.length
    (by
      rw [show {c | c ∈ X} = (X.toFinset : Set (F × F)) by ext; simp, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast X.toFinset_card_le)
  simpa using this
theorem met_fillOne_le (t : LState m) : mean (unif (F × F)) (fun c => ind (Met (fillOne t c))) ≤ ψ t := by
  rcases t with ⟨ph, tc, X, gU⟩
  rcases ph with ((_ | ⟨v, cel, C, u⟩ | _) | (_ | s))
  · cases tc
    · simp [fillOne, Met]
    · simpa [fillOne, Met, ψ] using mean_mem_le X
  · simpa [fillOne, Met, ψ] using mean_mem_le X
  · simpa [fillOne, Met, ψ] using mean_mem_le X
  · simpa [fillOne, Met, ψ] using mean_mem_le X
  · simp [fillOne, Met, ψ]
theorem mean_coord {n : ℕ} (b : Fin n) (f : F × F → ℝ≥0∞) :
    mean (unif (Fin n → F × F)) (fun κ => f (κ b)) = mean (unif (F × F)) f := by
  rw [mean_unif_update b fun c _ => f c]; simp
theorem bad_fill_le {n : ℕ} (rL : Fin n → LState m) :
    mean (unif (Fin n → F × F)) (fun κ => ind (Bad (fill rL κ))) ≤ ∑ b, ψ (rL b) := by
  calc mean (unif (Fin n → F × F)) (fun κ => ind (Bad (fill rL κ)))
      ≤ mean (unif (Fin n → F × F)) (fun κ => ∑ b, ind (Met (fillOne (rL b) (κ b)))) :=
        mean_mono _ fun κ _ => by simpa [Bad, fill] using ind_exists_mem_le univ fun b => Met (fillOne (rL b) (κ b))
    _ = ∑ b, mean (unif (F × F)) (fun c => ind (Met (fillOne (rL b) c))) := by
        rw [mean_sum]; exact sum_congr rfl fun b _ => mean_coord b fun c => ind (Met (fillOne (rL b) c))
    _ ≤ ∑ b, ψ (rL b) := sum_le_sum fun b _ => met_fillOne_le (rL b)

theorem one_pot (x : Call m) (t : LState m) :
    mean (gL ρ p x t) (fun r => ψ r.2) ≤ ψ t + (Call.isHide x).toNat * ε := by
  rcases t with ⟨ph, tc, X, gU⟩
  rcases ph with ((_ | ⟨v, cel, C, u⟩ | _) | (_ | s))
  all_goals cases x
  all_goals simp [gL, ideal, noteL, keepU, LState.shown, ψ, Call.isHide, add_mul]
  rename_i v' δ₂ z
  generalize (if v' = v ∧ δ₂ = u then Option.map (fun x => (x, z)) (outcome ρ v cel) else none) = o
  rcases o with _ | ⟨l, z⟩
  · simp [simThird]
  · simpa [simThird] using mean_mem_le X

/-- The potential of all attempts. -/
def Ψ {n : ℕ} (rL : Fin n → LState m) : ℝ≥0∞ := ∑ b, ψ (rL b)
theorem pot_step {n : ℕ} (x : Fin n × Call m) (rL : Fin n → LState m) :
    mean (pars (gL ρ p) x rL) (fun r => Ψ r.2) ≤ Ψ rL + (x.2.isHide).toNat * ε := by
  obtain ⟨a, y⟩ := x
  have e (t : LState m) : Ψ (update rL a t) = ψ t + ∑ b ∈ univ \ {a}, ψ (rL b) := by
    simp only [Ψ]
    rw [show (fun b => ψ (update rL a t b)) = update (fun b => ψ (rL b)) a (ψ t) from
      funext fun b => by by_cases hb : b = a <;> simp [hb, update_of_ne]]
    exact Finset.sum_update_of_mem (mem_univ a) _ _
  have e0 : Ψ rL = ψ (rL a) + ∑ b ∈ univ \ {a}, ψ (rL b) := by
    simp only [Ψ]; exact (Finset.add_sum_erase univ _ (mem_univ a)).symm.trans (by rw [Finset.sdiff_singleton_eq_erase])
  simp only [pars, mean_map, e, e0]
  rw [mean_add_const]
  calc mean (gL ρ p y (rL a)) (fun r => ψ r.2) + ∑ b ∈ univ \ {a}, ψ (rL b)
      ≤ ψ (rL a) + (y.isHide).toNat * ε + ∑ b ∈ univ \ {a}, ψ (rL b) := by gcongr; exact one_pot ρ p y (rL a)
    _ = _ := by ring

/-- After `q` calls of `hide` the mean of the potential is `q ε` at most. -/
theorem pot_le {n q : ℕ} (A : Prog (Fin n × Call m) (fun x => x.2.Reply) Prop) (hA : A.Calls (fun x => x.2.isHide) q) :
    mean (lawWith (pars (gL ρ p)) A fun _ => ⟨.inl .start, false, [], none⟩) (fun r => Ψ r.2) ≤ q * ε := by
  have hh : ∀ (x : Fin n × Call m) (s : Fin n → LState m) (k : ℕ), (x.2.isHide).toNat ≤ k → True →
      mean (pars (gL ρ p) x s) (fun r => Ψ r.2) ≤ Ψ s + (x.2.isHide).toNat * ε := fun x s _ _ _ => pot_step ρ p x s
  have hl : Law.Calls (fun x : Fin n × Call m => x.2.isHide) A q := hA.law
  have := mean_lawWith_le_calls (h := pars (gL ρ p)) (Ψ := Ψ) (δ := ε) (Inv := fun _ _ => True)
    (c := fun x : Fin n × Call m => x.2.isHide) (o := fun x : Fin n × Call m => x.2.isHide)
    (fun _ _ _ _ _ _ _ => trivial) hh hl hl (s := fun _ => ⟨.inl .start, false, [], none⟩) trivial
  have h0 : Ψ (fun _ : Fin n => (⟨.inl .start, false, [], none⟩ : LState m)) = 0 := by simp [Ψ, ψ]
  rwa [h0, zero_add] at this

/-! ## The ideal game is the ideal game with the records -/
theorem gL_forget (x : Call m) (t : LState m) : (gL ρ p x t).map (fun r => (r.1, r.2.ph)) = ideal ρ p x t.ph := by
  simp only [gL, PMF.map_comp]
  exact PMF.map_id _
theorem pr_ideal {n : ℕ} (A : Prog (Fin n × Call m) (fun x => x.2.Reply) Prop) :
    (attempts n (.inl .start) (ideal ρ p)).Pr A =
      (mean (lawWith (pars (gL ρ p)) A fun _ => ⟨.inl .start, false, [], none⟩) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]
  simp only [attempts, mean_pure]
  let hI := fun (x : Fin n × Call m) (s : Fin n → Phase (Fp × Fin 120 × Shares m × F) ⊕ Option Seed) =>
    (ideal ρ p x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)
  have e (x : Fin n × Call m) (s : Fin n → LState m) :
      (pars (gL ρ p) x s).map (fun r => (r.1, fun b => (r.2 b).ph)) = hI x (fun b => (s b).ph) := by
    simp only [pars, hI, PMF.map_comp]
    rw [← gL_forget ρ p x.2 (s x.1), PMF.map_comp]
    congr 1; funext r
    refine Prod.ext rfl (funext fun b => ?_)
    by_cases hb : b = x.1
    · subst hb; simp
    · simp [update_of_ne hb]
  have := lawWith_abs (fun (s : Fin n → LState m) b => (s b).ph) e A (fun _ => ⟨.inl .start, false, [], none⟩)
  exact congrArg ENNReal.toReal ((congrArg (mean · fun r => ind r.1) this).symm.trans (mean_map _ _ _))

/-! ## The second step -/
theorem split_bad {ω : Type} (μ : PMF ω) (B G : ω → Prop) :
    mean μ (fun w => ind (G w)) = mean μ (fun w => ind (¬ B w) * ind (G w)) + mean μ (fun w => ind (B w) * ind (G w)) := by
  rw [← mean_add]; congr 1; funext w
  rw [← add_mul, add_comm, ind_add_ind_not, one_mul]
theorem abs_toReal_le {a b₁ b₂ β : ℝ≥0∞} (ha : a ≠ ⊤) (h₁ : b₁ ≤ β) (h₂ : b₂ ≤ β) (hβ : β ≠ ⊤) :
    |(a + b₁).toReal - (a + b₂).toReal| ≤ β.toReal := by
  have f₁ := ne_top_of_le_ne_top hβ h₁; have f₂ := ne_top_of_le_ne_top hβ h₂
  rw [ENNReal.toReal_add ha f₁, ENNReal.toReal_add ha f₂, add_sub_add_left_eq_sub]
  have := ENNReal.toReal_mono hβ h₁; have := ENNReal.toReal_mono hβ h₂
  have := ENNReal.toReal_nonneg (a := b₁); have := ENNReal.toReal_nonneg (a := b₂)
  rw [abs_le]; constructor <;> linarith
theorem toReal_q_eps (q : ℕ) : ((q : ℝ≥0∞) * ε).toReal = q / (P : ℝ) ^ 6 := by
  have hF : Fintype.card F = P ^ 3 := Moulin.Cover.fieldSize
  rw [ε, Fintype.card_prod, hF, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]
  push_cast; ring

/-- **Second step.** The hybrid game and the ideal game differ by `q P^-6` at most, for `q` calls of `hide`. -/
theorem second_step' (ρ : Row) (m : ℕ) (p : Fin m) (_hρ : ρ ∈ [Row.small, Row.large]) (n q : ℕ)
    (A : Prog (Fin n × Call m) (fun x => x.2.Reply) Prop) (hA : A.Calls (fun x => x.2.isHide) q) :
    |(attempts n (none, .startH) (mix ρ p)).Pr A - (attempts n (.inl .start) (ideal ρ p)).Pr A| ≤ q / (P : ℝ) ^ 6 := by
  let σ₀ : Fin n → GState m := fun _ => ⟨none, .startH, false, []⟩
  let l₀ : Fin n → LState m := fun _ => ⟨.inl .start, false, [], none⟩
  have hfill : ∀ κ, fill l₀ κ = σ₀ := fun κ => funext fun b => by simp [fill, fillOne, l₀, σ₀]
  have hinv : ∀ b, LInv (l₀ b) := fun b s hs => by simp [l₀] at hs
  have good (Fn : Prop → ℝ≥0∞) : mean (lawWith (pars (gH ρ p)) A σ₀) (fun r => ind (¬ Bad r.2) * Fn r.1) =
      mean (lawWith (pars (gI ρ p)) A σ₀) (fun r => ind (¬ Bad r.2) * Fn r.1) :=
    mean_good_eq (h := pars (gH ρ p)) (h' := pars (gI ρ p)) (Bad := Bad)
      (fun x s hs G => agree ρ p (⟨none, .startH, false, []⟩ : GState m) x s hs G)
      (bad_stays (t₀ := (⟨none, .startH, false, []⟩ : GState m)) (gH ρ p) (met_gH ρ p))
      (bad_stays (t₀ := (⟨none, .startH, false, []⟩ : GState m)) (gI ρ p) (met_gI ρ p)) A σ₀ fun r => Fn r.1
  -- the chances of a met seed agree
  have tot (g : (x : Call m) → GState m → PMF (x.Reply × GState m)) :
      mean (lawWith (pars g) A σ₀) (fun r => ind (¬ Bad r.2) * 1) + mean (lawWith (pars g) A σ₀) (fun r => ind (Bad r.2)) = 1 := by
    rw [← mean_add]; simp only [mul_one]
    rw [show (fun r : Prop × (Fin n → GState m) => ind (¬ Bad r.2) + ind (Bad r.2)) = fun _ => 1 from
      funext fun r => by rw [add_comm, ind_add_ind_not]]
    exact mean_const _ _
  have hβ : mean (lawWith (pars (gH ρ p)) A σ₀) (fun r => ind (Bad r.2)) =
      mean (lawWith (pars (gI ρ p)) A σ₀) (fun r => ind (Bad r.2)) := by
    have h1 := tot (gH ρ p); have h2 := tot (gI ρ p)
    rw [good fun _ => 1] at h1
    exact (ENNReal.add_right_inj (mean_ne_top _ fun r => by simp only [mul_one]; exact ind_le_one _)).1 (h1.trans h2.symm)
  -- the chance of a met seed is small
  have hbad : mean (lawWith (pars (gI ρ p)) A σ₀) (fun r => ind (Bad r.2)) ≤ q * ε := by
    have c := completion ρ p A l₀ hinv fun r => ind (Bad r.2)
    simp only [hfill, mean_const] at c
    rw [c]
    exact (mean_mono _ fun r _ => bad_fill_le r.2).trans (pot_le ρ p A hA)
  -- the ideal game is the second game in the mean of its result
  have hid : (attempts n (.inl .start) (ideal ρ p)).Pr A = (mean (lawWith (pars (gI ρ p)) A σ₀) fun r => ind r.1).toReal := by
    rw [pr_ideal ρ p A]
    have c := completion ρ p A l₀ hinv fun r => ind r.1
    simp only [hfill, mean_const] at c
    rw [c]
  have hhy : (attempts n (none, .startH) (mix ρ p)).Pr A =
      (mean (lawWith (pars (gH ρ p)) A σ₀) fun r => ind r.1).toReal := pr_hybrid ρ p A
  have e1 := split_bad (lawWith (pars (gH ρ p)) A σ₀) (fun r => Bad r.2) (fun r => r.1)
  have e2 := split_bad (lawWith (pars (gI ρ p)) A σ₀) (fun r => Bad r.2) (fun r => r.1)
  rw [hid, hhy, e1, e2, good ind]
  have fin : (q : ℝ≥0∞) * ε ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have cut (g : (x : Call m) → GState m → PMF (x.Reply × GState m)) :
      mean (lawWith (pars g) A σ₀) (fun r => ind (Bad r.2) * ind r.1) ≤ mean (lawWith (pars g) A σ₀) fun r => ind (Bad r.2) :=
    mean_mono _ fun r _ => mul_le_of_le_one_right' (ind_le_one _)
  exact (abs_toReal_le (mean_ne_top _ fun r => mul_le_one' (ind_le_one _) (ind_le_one _))
    (((cut (gH ρ p)).trans_eq hβ).trans hbad) ((cut (gI ρ p)).trans hbad) fin).trans_eq (toReal_q_eps q)
end Moulin.Locks
