import Pingo.Game.Stock
import Pingo.Scores.Proof.Cheaters
import Glaze.Witness.KeyCheck
import Common.Threshold.Proof.Serve

/-! # Pingo: the premises of the claims on forgery can be met, and the game can be won

On each row and for each set of at most `f` corrupt parties, one string under twist, a constant `κ` and the dealer of stock pieces meet
all premises of the claims on forgery together. The numbers `Z` and `t` are crude, since a cheater knows the one rotation ahead, and `R` is only finite.
Under a dealer of the zero key an adversary forges from the public key. The same output is no win once all honest members
of a signer set have approved the message, and nothing is a win with more than `f` corrupt parties. -/
noncomputable section
namespace Pingo.Witness
open Classical Finset
open Common hiding whole
open Relation hiding delta_pos
open Pingo.Coin
open Common.Threshold Common.Threshold.Witness Scores Scores.Proof Glaze.Witness Glaze.Proof
open scoped ENNReal

/-! ## The premises -/
/-- One string: no shift, the identity, and `2²⁴` times the unit matrix. -/
def still : Twists := ⟨Unit, fun _ => 0, fun _ => .refl _ _, fun _ i t => if i = t then 2 ^ 24 else 0, fun _ => False⟩
theorem still_fit : still.Fit := fun _ => ⟨by simp [still], fun _ v => by
  have : (WithLp.toLp 2 fun i => ∑ t, ((if i = t then 2 ^ 24 else 0 : ℤ) : ℝ) / 2 ^ 24 * v t) = v := by
    ext i; simp [ite_div, ite_mul]; norm_num
  simp only [still, this, LinearIsometryEquiv.coe_refl, id, sub_self, norm_zero, Squares.close]
  positivity⟩
/-- The rule that gives the constant `κ = 6,000`. -/
def flat (_ : Fin 11 → Fin 256 → ℝ) (t : Fin 128) : ℤ := if t.val = 0 then 6000 else 0
/-- The part of the zero key. -/
def empty : Part := ⟨0, 0, flat 0⟩
theorem empty_passes {ρ : Row} (row : ρ ∈ rows) : empty.Passes ρ := by
  obtain ⟨a, b⟩ := delta_mem
  have d := delta_pos
  have vp : 0 < varpi := by unfold varpi; positivity
  have hκ : (empty.checked ρ).kappa = const (6000 / varpi) := funext fun m => by
    simp only [Part.checked, empty, flat, whole, const]
    by_cases h : m = 0
    · subst h; simp
    · have : m.val ≠ 0 := fun e => h (Fin.ext e)
      have : 256 - m.val ≠ 0 := by omega
      rw [if_neg h]
      split_ifs <;> simp_all
  have hk : (empty.checked ρ).kappaSq = fun _ => (6000 / varpi) ^ 2 := funext fun j => by
    simp only [Glaze.Checked.kappaSq, hκ, value_const, Complex.ofReal_re]
  refine ⟨hκ ▸ selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_⟩
  · rw [hκ, value_const, Complex.ofReal_re, le_div_iff₀ vp, varpi, ← mul_div_assoc, div_le_iff₀ d]; linarith
  · rw [hk, show (empty.checked ρ).load j = 0 by simp [Glaze.Checked.load, Part.checked, empty, Glaze.value], zero_div]
    positivity
  · have : ∀ ρ ∈ rows, 42000 ≤ ρ.Bt := by decide
    have : (42000 : ℝ) ≤ ρ.Bt := by exact_mod_cast this ρ row
    rw [hk, avg_const, sd_const, mul_zero, add_zero]
    show _ ≤ (ρ.Bt / varpi) ^ 2
    rw [div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
theorem zero_mem_key : 0 ∈ Stock.key.support := by
  have (n : ℕ) : 0 ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, rfl⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, this 5, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, this 6, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
/-- The deal of zero pieces passes. -/
theorem deal_passes {ρ : Row} (row : ρ ∈ rows) : ∃ d ∈ (allSets ρ.N ρ.f flat).deal.support, AllPass ρ d := by
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨0, ?_, rfl⟩, fun A _ i _ => ?_⟩
  · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => zero_mem_key
  · have a : ((allSets ρ.N ρ.f flat).part 0 i A).share = 0 := funext fun c => by simp [Pieces.part]
    have b : ((allSets ρ.N ρ.f flat).part 0 i A).rest = 0 := funext₂ fun p k => by simp [Pieces.part, Pieces.coeff]
    have e : (allSets ρ.N ρ.f flat).part 0 i A = empty := (congr (congr (congrArg Part.mk a) b) rfl :)
    exact (congrArg (Part.Passes ρ) e).mpr (empty_passes row)

variable {Γ : Family} {C : Finset (Party Γ)}
/-- Under all strings that fit, a cheater proves at most 4.1 nats, so the lack has a finite mass. -/
theorem lacks (row : Γ.row ∈ rows) (few : #C ≤ Γ.row.f) (fit : Γ.tw.Fit) : Lacks Γ C (1 + 2 * (Real.exp (4.1 * Γ.row.f) + 1)) := by
  intro A e c _
  refine mean_le _ fun ω _ => ?_
  by_cases o : Open C A e ω c
  swap; · simp [lackAt, o]
  have tuned := allTuned _ row
  have one (j) (hj : j ∈ A.1 ∩ C) : (sSup (provable e ω c j) : ℤ) * delta ≤ 4.1 := by
    have ne := o j hj
    have v : ¬ Γ.tw.void (ω j) := fun v => by simp [provable, v] at ne
    rw [provable, if_neg v] at ne ⊢
    have a := ((extremes Γ.row c).2 (reach 257) _ _ (Γ.tw.shift (ω j)) (e j) tuned ends' fun y => ((fit _).2 v y).trans
      (mul_le_mul_of_nonneg_right (by norm_num [Squares.close, near]) (norm_nonneg y))).2
    rw [largest, if_pos ne] at a
    have b := WithBot.coe_le_coe.1 (a.trans (plus_le (rot := fun _ : Unit => Γ.tw.turn (ω j)) Γ.row c (e j) ((), _)).1)
    refine (mul_le_mul_of_nonneg_right (Int.cast_le.2 b) delta_pos.le).trans (upper_le tuned _ ?_)
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
    rw [LinearIsometryEquiv.norm_map, norm_unit, norm_unit, one_mul]
  have all : top C A e ω c * delta ≤ 4.1 * Γ.row.f := by
    rw [top, Int.cast_sum, sum_mul]
    refine (sum_le_card_nsmul _ _ _ one).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((card_le_card inter_subset_right).trans few)) (by norm_num)
  simp only [lackAt, if_pos o, add_sub_cancel_left]
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one, ENNReal.ofReal_one]
  refine (lack_le _ _ le_rfl le_rfl).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (add_le_add (deltaPlus_le _ _ _ all) (deltaMinus_le _ _ _)))
  have : eps ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  linarith
theorem tails : Tails Γ C 1 := fun _ _ _ _ => (mean_le_one _ fun _ => mean_ind_le_one _ _).trans_eq ENNReal.ofReal_one.symm
theorem few_signers {ρ : Row} (row : ρ ∈ rows) : ρ.T < prime :=
  (Coin.Proof.rowSizes.2 ρ row).corrupt.2.2.2.trans_lt (by norm_num)

/-- On each row and for each set of at most `f` corrupt parties, the premises of `StockKey` and `UnforgeableStock` on strings, dealer and
numbers hold together, with a string that is not void, and the design is proper. -/
theorem premises_met {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) :
    let K := allSets ρ.N ρ.f flat
    let Γ := design ρ (few_signers row) still Unit ((given K.deal (AllPass ρ)).map Prod.swap)
    ∃ (x : K.ι) (R Z t : ℝ), 0 < ρ.active ∧ still.Fit ∧ (∀ w, ¬ still.void w) ∧
      (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) ∧ Disjoint (K.holders x) C ∧ (∃ d ∈ K.deal.support, AllPass ρ d) ∧
      (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧ 1 ≤ Z ∧ 0 ≤ t ∧ Lacks Γ C Z ∧ Tails Γ C t ∧
      Γ.Proper C (ownParts Γ C ()) (given K.deal (AllPass ρ)) := by
  intro K Γ
  have size := Coin.Proof.rowSizes.2 ρ row
  obtain ⟨meet, x, apart⟩ := Game.stockKey.2 ρ.N ρ.f ρ.active flat C size.active.1
    (by have := size.corrupt; omega) few
  have some := deal_passes row
  refine ⟨x, _, _, 1, by have := size.active; omega, still_fit, fun _ => id, meet, apart, some, mul_inv_cancel₀ ?_, ?_, zero_le_one,
    lacks (Γ := Γ) row few still_fit, tails, (Game.stockKey.1 ρ _ still K C x row few still_fit meet apart some).1⟩
  · exact ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 (some.imp fun _ h => h.symm), mean_ind _ _ ▸ mean_ind_ne_top _ _⟩
  · exact le_add_of_nonneg_right (by positivity)

/-! ## Sure results under random oracles -/
section Sure
variable {Z α β σ : Type} {V : Z → Type}
/-- Each result that the program can return, when the oracles are the functions `g`, meets `P`. -/
def Under (g : (z : Z) → V z) (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Under g P (k b)
  | .ask z k => Under g P (k (g z))
theorem Under.bind {g : (z : Z) → V z} {P : β → Prop} {I : α → Prop} {p : Prog Z V α} {k : α → Prog Z V β} (h : Leaves I p)
    (hk : ∀ a, I a → Under g P (k a)) : Under g P (p >>= k) := by
  induction p with
  | ret a => exact hk a h
  | draw p f ih => exact fun b _ => ih b (h b)
  | ask z f ih => exact ih _ (h _)
theorem lazy_sure (ν : (z : Z) → PMF (V z)) {P : α → Prop} (p : Prog Z V α) (T : (z : Z) → Option (V z))
    (h : ∀ g, (∀ z v, T z = some v → g z = v) → Under g P p) : ∀ a ∈ (Common.lazy ν p T).support, P a := by
  induction p generalizing T with
  | ret a =>
    intro b hb
    exact (PMF.mem_support_pure_iff _ _).1 hb ▸ h (fun z => (T z).getD (ν z).support_nonempty.some) fun z v e => by simp [e]
  | draw p k ih =>
    intro a ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b T (fun g hg => h g hg b hb) a ha
  | ask z k ih =>
    intro a ha
    rw [Common.lazy] at ha
    split at ha
    · next v e => exact ih v T (fun g hg => hg z v e ▸ h g hg) a ha
    · next e =>
      obtain ⟨v, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      refine ih v _ (fun g hg => hg z v (Function.update_self ..) ▸ h g fun y w e' => hg y w ?_) a ha
      rwa [Function.update_of_ne fun c => by subst c; simp [e] at e']
theorem pr_one (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, Under g id p) : (Env.random ν).Pr p = 1 := by
  rw [Env.Pr, Env.law_random, ← mean_ind_true, mean_congr (g' := fun _ => 1) _ fun a ha => by
    rw [eq_true (show a from lazy_sure ν p _ (fun g _ => h g) a ha), ind_true], mean_const, ENNReal.toReal_one]
theorem pr_zero (E : Env Z V) {p : Prog Z V Prop} (h : Leaves Not p) : E.Pr p = 0 := by
  rw [Env.pr_eq_mean, mean_congr (g' := fun _ => 0) _ fun s _ => (mean_ind_eq_zero _ _).2 (lawWith_leaves h s), mean_const,
    ENNReal.toReal_zero]
theorem leaves_served {Q : Type} {R : Q → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Z V (R x × σ)) {p : Prog Q R α}
    (hp : Leaves P p) (s : σ) : Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r.1 (hp _) r.2)
end Sure

/-! ## The log of the game -/
/-- The model of `forgery`. -/
abbrev model (Γ : Family) : Model (scheme Γ) := .static fun _ => Γ.row.f
theorem honest_iff (w : Log (scheme Γ)) (h c) : (model Γ).Honest w h c ↔ ¬ w.Corrupt c := by
  simp [Model.Honest, Log.Party, Model.static]
/-- A move adds at most one step to the log, with no note. A refused step is that of a corrupt party or a second start. -/
theorem answer_log (x : Move (scheme Γ)) (g : Config (scheme Γ)) : Leaves (fun r =>
    r.2.log = g.log ∧ (∀ i n y, x = .step i n y → g.log.Corrupt i ∨ ∃ t, g.log.Started i n t) ∨
    ∃ i n y o, x = .step i n y ∧ r.2.log = g.log.add (.step i n y o [])) ((model Γ).answer x g) := by
  cases x with
  | oracle x => exact fun _ => .inl ⟨rfl, nofun⟩
  | corrupt i => exact .inl ⟨by simp [Model.static], nofun⟩
  | ideal c x =>
    rw [Model.answer]; split_ifs
    exacts [.inl ⟨rfl, nofun⟩, .inl ⟨rfl, nofun⟩]
  | step i n y =>
    rw [Model.answer]; split_ifs with c
    · intro u
      refine leaves_bind (((scheme Γ).step i n y u (g.state i)).serve ((scheme Γ).link g.log.Corrupt i) g.shared) _ (leaves_mono _ (leaves_served (P := fun a => a.1.2 = []) _
        (leaves_map _ _ (leaves_all _ fun _ => rfl)) _) fun ⟨⟨a, s⟩, z⟩ e => .inr ⟨i, n, y, a.1, rfl, ?_⟩)
      rw [← show a.2 = [] from e]
    · refine .inl ⟨rfl, fun _ _ _ e => ?_⟩
      cases e
      by_contra! k
      exact c ⟨k.1, trivial, fun _ => k.2⟩
/-- Control: with more than `f` corrupt parties no adversary wins. -/
theorem too_many (many : Γ.row.f < #C) (A : Adversary (scheme Γ) (Forgery (types Γ))) : forgery Γ C A = 0 := by
  let I (g : Config (scheme Γ)) : Prop := (∀ i ∈ C, g.log.Corrupt i) ∧ ∀ i n y, ¬ g.log.Noted i n y
  refine pr_zero _ (leaves_bind _ _ (leaves_bind _ _ (leaves_all _ fun ⟨pub, state, shared⟩ => leaves_mono _
    (leaves_serve _ I (fun x g hg => leaves_mono _ (answer_log x g) ?_) _ _ ⟨fun i hi => ?_, fun i n y => ?_⟩) fun ⟨f, g⟩ hg =>
      leaves_bind _ _ (leaves_bind _ _ (leaves_all _ fun _ ⟨⟨_, born, fit⟩, _⟩ => ?_)))))
  · rintro r (⟨e, -⟩ | ⟨i, n, y, o, -, e⟩) <;> simp only [I, e]
    · exact hg
    · refine ⟨fun j hj => List.mem_cons_of_mem _ (hg.1 j hj), fun j m z ⟨a, b, c, d, k⟩ => ?_⟩
      rcases List.mem_cons.1 d with d | d
      · cases d; cases k
      · exact hg.2 j m z ⟨a, b, c, d, k⟩
  · simpa [Log.Corrupt] using hi
  · simp [Log.Noted]
  · obtain e | ⟨_, _, i, _, n, _, _, k⟩ := born
    swap; · exact hg.2 _ _ _ k
    refine many.not_ge ((card_le_card fun i hi => ?_).trans (fit _ .first).2)
    rw [mem_filter, honest_iff, show f.origin = holding g.log.pub from e]
    exact ⟨mem_univ _, not_not.2 (hg.1 i hi)⟩

/-! ## A forger under the zero key -/
/-- A call of the hash of FIPS 204. -/
def hashing (y : Bytes) : Prog (Move (scheme Γ)) Move.Reply Out := 
  call (Q := Move (scheme Γ)) (R := Move.Reply) (.oracle (Folding.Call.other (.fips y)))
/-- The signature with `z = 0` and no hint, whose commitment hash is that of `w₁ = 0`. -/
def fromKey (m : Bytes) : Adversary (scheme Γ) (Forgery (types Γ)) := fun v => do
  let mu ← digest hashing v.1.key.pk (format ([], m)); let o ← hashing (mu ++ w1Encode 0)
  pure ⟨holding v.1, ([], m), take 48 o, 0, fun _ => false⟩
/-- Asks the parties of a list to approve a request. -/
def approve (r : Request (types Γ)) : List (Party Γ) → Prog (Move (scheme Γ)) Move.Reply Unit
  | [] => pure ()
  | i :: l => .ask (.step i 0 (.inl (.sign r))) fun _ => approve r l
/-- Asks the parties of `l` to approve the message for the signers `D`, and gives the same signature. -/
def after (D : Finset (Party Γ)) (l : List (Party Γ)) (m : Bytes) : Adversary (scheme Γ) (Forgery (types Γ)) := fun v => do
  approve ⟨holding v.1, D, ([], m), none⟩ l; fromKey m v
/-- It makes three calls of the hash and one move for each party of the list. -/
theorem after_holds (D : Finset (Party Γ)) (l : List (Party Γ)) (m : Bytes) :
    (⟨3, l.length, 0, 0, 0, 0, 0⟩ : Budget).Holds (after D l m) := fun v => by
  unfold after
  generalize ((fun _ _ => none, ∅) : Named Γ) = s
  induction l generalizing s with
  | nil => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by simp [Move.isOracle, naming], fun _ =>
      ⟨by simp [Move.isOracle, naming], fun _ => ⟨by simp [Move.isOracle, naming], fun _ => trivial⟩⟩⟩
  | cons i l ih =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ih (naming (.step i 0 (.inl (.sign ⟨holding v.1, D, ([], m), none⟩))) s).2
    exact ⟨⟨Nat.zero_le _, fun _ => a⟩, ⟨Nat.le_add_left 1 _, fun _ => b⟩, ⟨le_rfl, fun _ => c⟩, ⟨le_rfl, fun _ => d⟩,
      ⟨le_rfl, fun _ => e⟩, ⟨le_rfl, fun _ => f⟩, ⟨le_rfl, fun _ => g⟩⟩

/-- The log shows the corrupt parties `C`, no note, and no start but approvals of `r` by the honest parties that meet `P`. -/
structure Shows (C : Finset (Party Γ)) (r : Request (types Γ)) (P : Party Γ → Prop) (w : Log (scheme Γ)) : Prop where
  share : r.share = holding w.pub
  bad : ∀ i, w.Corrupt i ↔ i ∈ C
  quiet : ∀ i n y, ¬ w.Noted i n y
  only : ∀ i n t, w.Started i n t → P i ∧ t = .sign r
  all : ∀ i, P i → i ∈ C ∨ w.Approved i r
theorem approve_log {r : Request (types Γ)} (l : List (Party Γ)) {P} {g : Config (scheme Γ)} (h : Shows C r P g.log) :
    Leaves (fun x => x.2.log.pub = g.log.pub ∧ Shows C r (fun i => i ∈ l ∨ P i) x.2.log) ((approve r l).serve (model Γ).answer g) := by
  induction l generalizing P g with
  | nil => exact ⟨rfl, by simpa using h⟩
  | cons i l ih =>
    refine leaves_bind _ _ (leaves_mono _ (answer_log _ g) fun x hx => leaves_mono _ (ih (P := fun j => j = i ∨ P j) ?_) fun y hy =>
      ⟨hy.1.trans ?_, by simpa only [List.mem_cons, or_assoc, or_left_comm] using hy.2⟩)
    · obtain ⟨e, k⟩ | ⟨_, _, _, o, ⟨⟩, e⟩ := hx <;> rw [e]
      · refine ⟨h.share, h.bad, h.quiet, fun j n t s => (h.only j n t s).imp_left .inr, ?_⟩
        rintro j (rfl | p)
        · exact (k _ _ _ rfl).imp (h.bad _).1 fun ⟨t, s⟩ => ⟨j, rfl, 0, (h.only _ _ _ s).2 ▸ s⟩
        · exact h.all j p
      · refine ⟨h.share, fun j => by simpa [Log.Corrupt, Log.add] using h.bad j, fun j n z ⟨a, b, c, d, k⟩ => ?_,
          fun j n t ⟨a, b, d⟩ => ?_, ?_⟩
        · rcases List.mem_cons.1 d with d | d
          · cases d; cases k
          · exact h.quiet j n z ⟨a, b, c, d, k⟩
        · rcases List.mem_cons.1 d with d | d
          · cases d; exact ⟨.inl rfl, rfl⟩
          · exact (h.only j n t ⟨a, b, d⟩).imp_left .inr
        · rintro j (rfl | p)
          · exact .inr ⟨j, rfl, 0, o, [], List.mem_cons_self⟩
          · exact (h.all j p).imp_right fun ⟨_, e, n, a, b, d⟩ => ⟨_, e, n, a, b, List.mem_cons_of_mem _ d⟩
    · obtain ⟨e, -⟩ | ⟨_, _, _, o, -, e⟩ := hx <;> rw [e] <;> rfl
theorem shows_first (p : Public Γ.X) (D m) :
    Shows C ⟨holding p, D, m, none⟩ (fun _ => False) (⟨p, C.toList.map .corrupt⟩ : Log (scheme Γ)) :=
  ⟨rfl, by simp [Log.Corrupt], by simp [Log.Noted], by simp [Log.Started], nofun⟩

section Log
variable {r : Request (types Γ)} {P : Party Γ → Prop} {w : Log (scheme Γ)} (h : Shows C r P w)
include h
theorem Shows.not_enough (few : #C < Γ.row.T) {Q : Party Γ → Prop} (no : ∀ c, ¬ Q c) : ¬ (model Γ).Enough w r.share Q := fun e => by
  rw [Model.Enough, h.share] at e
  refine few.not_ge (e.trans (card_le_card fun i hi => ?_))
  simpa [no, honest_iff, h.bad] using (mem_filter.1 hi).2
theorem Shows.not_agreed (few : #C < Γ.row.T) (new) : ¬ (model Γ).Agreed w (strictAt 4) r.share new := fun ⟨_, e⟩ =>
  h.not_enough few (fun _ ⟨_, _, _, s⟩ => nomatch (h.only _ _ _ s).2) e
theorem Shows.protects (few : #C ≤ Γ.row.f) (lt : Γ.row.f < Γ.row.T) : (model Γ).Protects w (strictAt 4) r.share := by
  refine ⟨.inl h.share, fun k hk => ?_⟩
  obtain rfl : k = r.share := by
    induction hk with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (h.not_agreed (few.trans_lt lt) _)
  have : #{c ∈ r.share.com.parties | ¬ (model Γ).Honest w r.share c} ≤ Γ.row.f :=
    (card_le_card fun i hi => by simpa [honest_iff, h.bad] using (mem_filter.1 hi).2).trans few
  exact ⟨this.trans_lt (h.share ▸ lt), this⟩
theorem Shows.new (few : #C < Γ.row.T) {c} (hc : c ∈ r.signers) (good : c ∉ C) (no : ¬ P c) (s : Sig) :
    (model Γ).New w w.Approved false 4 ⟨r.share, r.msg, s⟩ := fun k hk => by
  obtain rfl : k = r.share := by
    induction hk with
    | first => rfl
    | next _ a _ _ ih => exact absurd (ih ▸ a) (h.not_agreed few _)
  rintro ⟨r', -, e, all, -⟩
  by_cases k : r' = r
  · obtain ⟨_, rfl, _, s⟩ := all c (k ▸ hc) ((honest_iff ..).2 (mt (h.bad c).1 good))
    exact no (h.only _ _ _ s).1
  · exact h.not_enough few (fun _ ⟨_, _, _, s⟩ => k (Command.sign.inj (h.only _ _ _ s).2)) e
theorem Shows.not_new (size : Γ.row.T ≤ #r.signers) (all : ∀ c ∈ r.signers, c ∈ C ∨ P c) (s : Sig) :
    ¬ (model Γ).New w w.Approved false 4 ⟨r.share, r.msg, s⟩ := fun n => by
  have did (c) (hc : c ∈ r.signers) : w.Approved c r ∨ ¬ (model Γ).Honest w r.share c := by
    rw [honest_iff, not_not, h.bad]; exact ((all c hc).elim .inl (h.all c)).symm
  refine n _ .first ⟨r, ⟨rfl, rfl⟩, ?_, fun c hc k => (did c hc).resolve_right (not_not.2 k), nofun⟩
  refine (show r.share.com.T = Γ.row.T by rw [h.share]; rfl).trans_le (size.trans (card_le_card fun c hc => ?_))
  exact mem_filter.2 ⟨h.share ▸ mem_univ c, did c hc⟩
end Log

theorem high_zero (A : Mat) (c : Fin 256 → ℤ) :
    (fun i => useHint false ((A.app 0 - scale c fun i => ((Common.high (Common.image A 0) i).val * 2 ^ 13 : Fq)) i)) = 0 := by
  have a : Common.image A 0 = 0 := by rw [Common.image, show modq (0 : Pair).1 = 0 from rfl, app_zero, zero_add]; rfl
  have b : (fun i => ((Common.high (0 : Vec 6 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by
    simp [Common.high_form, modpm]
  rw [a, b, app_zero, scale_zero, sub_zero]
  exact funext fun i => (by decide : useHint false 0 = 0)
variable {D : Finset (Party Γ)} {l : List (Party Γ)} (m : Bytes)
/-- Under a dealer of the zero key the signature wins with chance one, if some honest member of `D` was not asked. -/
theorem wins (zero : ∀ d ∈ Γ.deal.support, d.1 = 0) (few : #C ≤ Γ.row.f) (lt : Γ.row.f < Γ.row.T) {c} (hc : c ∈ D) (good : c ∉ C)
    (no : c ∉ l) : forgery Γ C (after D l m) = 1 := by
  refine pr_one _ fun g a _ ⟨s, x, parts⟩ hd tapes _ fair _ => ?_
  obtain rfl : s = 0 := zero _ hd
  show Under g id (Prog.serve _ (approve _ l >>= fun _ => fromKey m _) _ >>= _)
  rw [serve_seq, Pg.bind_assoc]
  refine Under.bind (approve_log l (shows_first _ D ([], m))) fun y hy => ?_
  show ((_ ∧ (_ ∧ _) ∧ _) ∧ _) ∧ _
  refine ⟨⟨⟨by simp, ⟨?_, ?_⟩, ?_⟩, hy.2.protects few lt⟩, hy.2.new (few.trans_lt lt) hc good (by simpa using no) _⟩
  · simp [size, centred]
  · refine congrArg (take 48) (congrArg (fun y => (g (.other (.fips y)) : Out)) (congrArg₂ (· ++ ·) rfl (congrArg w1Encode ?_)))
    exact (high_zero a.2 _).symm
  · simp [Common.weight]
/-- Control: the same signature is no win once each member of a signer set is corrupt or has approved the message. -/
theorem approved (size : Γ.row.T ≤ #D) (all : ∀ c ∈ D, c ∈ C ∨ c ∈ l) : forgery Γ C (after D l m) = 0 := by
  refine pr_zero _ fun a d tapes fair => ?_
  show Leaves Not (Prog.serve _ (approve _ l >>= fun _ => fromKey m _) _ >>= _)
  rw [serve_seq, Pg.bind_assoc]
  refine leaves_bind _ _ (leaves_mono _ (approve_log l (shows_first _ D ([], m))) fun y hy _ _ _ => ?_)
  exact leaves_bind ((model Γ).valid y.2.log 4 _) _ (leaves_all _ fun _ k => hy.2.not_new size (by simpa using all) _ k.2)

/-- The design with a dealer of the zero key. -/
def zeroKey {ρ : Row} (row : ρ ∈ rows) : Family := design ρ (few_signers row) still Unit (pure (0, (), fun _ _ => empty))
/-- On each row and for each set of at most `f` corrupt parties, the design with the zero key meets the premises of `Unforgeable`, and
an adversary with three calls of the hash and no other move forges with chance one. -/
theorem goal_met {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (m : Bytes) :
    let Γ := zeroKey row
    let deal : PMF (Dealt Γ × Pair) := pure (((), fun _ _ => empty), 0)
    Γ.Proper C (ownParts Γ C ()) (given deal fun _ => True) ∧ (deal.toOuterMeasure {_d | True}).toReal * 1 = 1 ∧
    (∃ Z t, 1 ≤ Z ∧ 0 ≤ t ∧ Lacks Γ C Z ∧ Tails Γ C t) ∧
    (⟨3, 0, 0, 0, 0, 0, 0⟩ : Budget).Holds (after (Γ := Γ) univ [] m) ∧ forgery Γ C (after univ [] m) = 1 := by
  intro Γ deal
  have one : deal.toOuterMeasure {_d | True} = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ => trivial
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  obtain ⟨c, -, good⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨⟨row, few, rfl, still_fit, ?_, fun d hd => ?_⟩, by rw [one]; simp, ⟨_, 1, le_add_of_nonneg_right (by positivity), zero_le_one,
    lacks (Γ := Γ) row few still_fit, tails⟩, after_holds _ _ _, wins m (fun d hd => ?_) few (show ρ.f < ρ.T by omega) (mem_univ c) good
      List.not_mem_nil⟩
  · rw [show given deal (fun _ => True) = deal from PMF.ext fun x => by rw [given_apply (one ▸ one_ne_zero), one]; simp]
    exact (PMF.pure_map Prod.swap (((), fun _ _ => empty), 0)).symm
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
    refine ⟨rfl, fun i hi => if_pos hi, fun A => Game.sum_honest A.1 C (fun _ _ => empty) _ (fun o => (o A.1).pair) ?_,
      fun A => Game.sum_honest A.1 C (fun _ _ => empty) _ (fun o => (o A.1).share) ?_, fun _ _ _ => empty_passes row⟩
    · exact (sum_eq_zero fun _ _ => rfl).trans (Prod.ext (funext fun _ => Int.cast_zero.symm) (funext fun _ => Int.cast_zero.symm))
    · exact sum_eq_zero fun _ _ => rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 hd]
/-- Controls on each row, under the zero key. The signature is no win once all members of a signer set were asked, it still wins if one
honest member was left out, and it is no win with `f + 1` corrupt parties. -/
theorem controls {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (m : Bytes) :
    let Γ := zeroKey row
    (∃ D : Finset (Fin ρ.N), #D = ρ.T ∧ forgery Γ C (after D D.toList m) = 0 ∧ (∃ c ∈ D, c ∉ C) ∧
      ∀ c ∈ D, c ∉ C → forgery Γ C (after D (D.erase c).toList m) = 1) ∧
    ∃ C' : Finset (Fin ρ.N), #C' = ρ.f + 1 ∧ forgery Γ C' (after univ [] m) = 0 := by
  intro Γ
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.T) (by simpa using size.2.2.1)
  obtain ⟨C', -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.f + 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨⟨D, hD, approved (Γ := Γ) m hD.ge fun c hc => .inr (mem_toList.2 hc), exists_mem_notMem_of_card_lt_card (by omega),
    fun c hc good => wins (Γ := Γ) m (fun d hd => by rw [(PMF.mem_support_pure_iff _ _).1 hd]) few (show ρ.f < ρ.T by omega) hc good
      (fun k => notMem_erase c D (mem_toList.1 k))⟩, C', hC, too_many (Γ := Γ) (hC ▸ Nat.lt_succ_self _) _⟩
end Pingo.Witness
