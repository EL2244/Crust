import Refine.Glaze.Statement.CarriedMore
import Refine.Glaze.Proof.Reasons.Top
import Refine.Glaze.Proof.Game.Fair
import Glaze.Game.Proof.Closed
import Glaze.Game.Fixed.Series
import Glaze.Game.Proof.InNumbers
/-! # Equal replies, and the figures at chosen parts -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Threshold.Witness (fixed_bind fixed_bind')
variable {Y : Setup} {α β : Type}

theorem replies_eq (K : Calls Y) (g : Y.Tables) (pub dealt) (hf : ∀ y, Coupled K g pub dealt y) (F : α → Hosted Y → β) (F' : α → Config Y.S → β)
    (hF : ∀ a s t c, Sim g pub dealt s t c → F a s = F' a c) (p : Prog (Y.Point ⊕ Move Y) (Replies Y) α) :
    ∀ s t c, Sim g pub dealt s t c → ((lawWith (host K g dealt) p s).bind fun z => .pure (F z.1 z.2)) =
      (below g (p.serve (front K.φ pub.1) t) c).bind fun z => .pure (F' z.1.1 z.2) := by
  induction p with
  | ret a =>
    intro s t c h
    rw [lawWith, PMF.pure_bind, show below g ((Prog.ret a).serve (front K.φ pub.1) t) c = .pure ((a, t), c) from rfl, PMF.pure_bind, hF a s t c h]
  | draw l k ih =>
    intro s t c h
    rw [lawWith, PMF.bind_bind, show below g ((Prog.draw l k).serve (front K.φ pub.1) t) c =
      l.bind fun b => below g ((k b).serve (front K.φ pub.1) t) c from rfl, PMF.bind_bind]
    exact congrArg _ (funext fun b => ih b s t c h)
  | ask x k ih =>
    intro s t c h
    obtain ⟨p, e1, e2, hp⟩ := hf x s t c h
    rw [lawWith, Prog.serve, below_bind', PMF.bind_bind, PMF.bind_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_same fun a ha => ih _ _ _ _ (hp a ha)

theorem sameReplies_of (h : Handles fun _ => True) : SameReplies := by
  intro Y K R hr hs g hg α A
  have e : fixed g (Y.model.play Y.C fun x => Prod.fst <$> (A x).serve (front K.φ x.1.1) {}) = (fixed g Y.S.setup).bind fun d =>
      (below g ((A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)).serve (front K.φ d.1.1) {})
        ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩).bind fun z => .pure (z.1.1, z.2) := by
    unfold Common.Threshold.Model.play
    rw [fixed_bind]
    refine congrArg _ (funext fun d => ?_)
    show below g (Prog.bind _ _) _ = _
    rw [below_bind']
    dsimp only
    congr 1
    congr!
  rw [e, PMF.map_bind]
  refine bind_same fun x hx => ?_
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rw [setup_law] at hx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
  refine replies_eq K g _ _ (coupled_all K g _ _ h hg ⟨hr, fun i S ⟨_, hi, hS, hl⟩ => ?_⟩) (fun o s => (o, s.broke, s.answered))
    (fun o c => (o, false, c.log.events.filterMap fun
      | .step _ _ (.inr (.answer id b _, _)) (.inner (.response _), _) _ => some (str id, b) | _ => none)) (fun o s t c hh => ?_) _ _ _ _ ?_
  · have : Y.Δ.rest (d.heldBy i) S i = Y.Δ.rest d S i := by unfold Dealer.rest; rw [held_twice]
    show Short (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i)) ∧
      (Y.ρ.checked (Y.Δ.rest (d.heldBy i) S i) (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i))).Passes 49 44.76 0.0159925
    rw [this]
    exact hs.check d (passes hs hd) S hS hl i hi
  · rw [hh.sound, ← hh.answered, answersOf, List.map_filterMap]
    refine congrArg (fun l => (o, false, l)) (List.filterMap_congr ?_)
    rintro (⟨_, _, _ | ⟨x, _⟩, ⟨y, _⟩, _⟩ | _) -
    · rfl
    · cases x <;> try rfl
      cases y <;> try rfl
      rename_i y; cases y <;> rfl
    · rfl
  · refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun, ?_, nofun, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · simp [joinsOf, List.filterMap_map]
    · simp [answersOf, List.filterMap_map]
    · rintro i run x ⟨o, n, m⟩; simp at m
    · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩)
      exacts [(n rfl).elim, n.elim, n.elim, nomatch n]

theorem small_terms {t Qr Qa q qM : ℕ} (ht : t ≤ 2 ^ 128) (hr : Qr ≤ 2 ^ 64) (ha : Qa ≤ 2 ^ 72) (hq : q + qM ≤ t) :
    ((q : ℝ) + qM) / 2 ^ 256 + 2⁻¹ ^ 219 + Qa / 2 ^ 204 +
      1.053 * ((t : ℝ) / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) ≤ 2⁻¹ ^ 63 := by
  have low {n : ℕ} {e : ℝ} (k : ℕ) (c : ℝ) (hc : 0 < c) (h : c ^ k ≤ 2 ^ n) (he : e * k = n) (hk : k ≠ 0) : c ≤ (2 : ℝ) ^ e :=
    le_of_pow_le_pow_left₀ hk (by positivity) (by rw [← Real.rpow_natCast ((2 : ℝ) ^ e), ← Real.rpow_mul (by norm_num), he, Real.rpow_natCast]; exact h)
  have a : (2 : ℝ) ^ 191 * 1.74 ≤ 2 ^ (191.8 : ℝ) := by
    rw [show (191.8 : ℝ) = (191 : ℕ) + 0.8 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (low 5 _ (by positivity) (n := 4) (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  have b : (2 : ℝ) ^ 130 * 1.62 ≤ 2 ^ (130.7 : ℝ) := by
    rw [show (130.7 : ℝ) = (130 : ℕ) + 0.7 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (low 10 _ (by positivity) (n := 7) (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  have t' : (t : ℝ) ≤ 2 ^ 128 := by exact_mod_cast ht
  have r' : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have a' : (Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have q' : (q : ℝ) + qM ≤ 2 ^ 128 := le_trans (by exact_mod_cast hq) t'
  have s : (t : ℝ) / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + Qa / 2 ^ 162 ≤ 0.66 * 2⁻¹ ^ 63 := by
    have h1 : (t : ℝ) / 2 ^ (191.8 : ℝ) ≤ 2 ^ 128 / (2 ^ 191 * 1.74) := by gcongr
    have h2 : (Qr : ℝ) / 2 ^ (130.7 : ℝ) ≤ 2 ^ 64 / (2 ^ 130 * 1.62) := by gcongr
    have h3 : (Qa : ℝ) / 2 ^ 162 ≤ 2 ^ 72 / 2 ^ 162 := by gcongr
    norm_num at h1 h2 h3 ⊢
    linarith
  have p : ((0.66 : ℝ) * 2⁻¹ ^ 63) ^ (1 - 1 / 16384 : ℝ) ≤ 0.9 * 2⁻¹ ^ 63 := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_le_iff₀ (by positivity)]
    have : (0.75 : ℝ) ≤ (0.66 * 2⁻¹ ^ 63) ^ (1 / 16384 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (show (1 / 16384 : ℝ) ≤ 1 / 256 by norm_num))
      refine le_of_pow_le_pow_left₀ (n := 256) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast (_ ^ (1 / 256 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith [show (0 : ℝ) < 2⁻¹ ^ 63 by positivity]
  have := (Real.rpow_le_rpow (by positivity) s (show (0 : ℝ) ≤ 1 - 1 / 16384 by norm_num)).trans p
  have h1 : ((q : ℝ) + qM) / 2 ^ 256 ≤ 2 ^ 128 / 2 ^ 256 := by gcongr
  have h3 : (Qa : ℝ) / 2 ^ 204 ≤ 2 ^ 72 / 2 ^ 204 := by gcongr
  norm_num at h1 h3 this ⊢
  linarith

theorem written_sound {ρ} (row : ρ ∈ rows) (listed rc rt L C) {Qa Qs Qr q qM} (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64)
    (tot : (Setup.written ρ listed rc rt L C Qa Qs Qr q qM).n.total ≤ 2 ^ 180) (U : PieceSet ρ) (hU : C ⊆ U.1) :
    (∃ R, (Setup.written ρ listed rc rt L C Qa Qs Qr q qM).Δ.Sound R) ∧ C.card < ρ.T := by
  obtain ⟨x, -, -, sp⟩ := written_specified row listed a s tot
  have := Finset.card_le_card hU
  have t : ∀ ρ ∈ rows, 1 ≤ ρ.T := by simp [rows]
  have := t _ row
  rw [U.2] at *
  exact ⟨⟨x, sp.dealer⟩, by omega⟩
attribute [local irreducible] Common.Law.Calls Draws.recast hardness Streams.unstreamed in
/-- The closed form, for each adversary of the game on streams. -/
theorem closed_draws (tabled : Tabled) (fresh : Streams.Fresh) {rc rt} (st : Starts rc rt) {ρ} (row : ρ ∈ rows) (listed L C) {Qa Qs Qr q qM}
    (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64) : let Y := Setup.written ρ listed rc rt L C Qa Qs Qr q qM
    Y.n.total ≤ 2 ^ 180 → ∀ (D : Adversary Y.S (Forgery (types Y.G))) (U : PieceSet Y.ρ) j, Y.C ⊆ U.1 →
    (∀ x, Common.Law.Calls Common.Threshold.Move.isOracle (D x) q ∧ Common.Law.Calls (!·.isOracle) (D x) qM) → let B := solving₅ D U j
    (routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C Y.n Y.Qr (Streams.unstreamed D) + (Y.n.q + Y.n.qM) / 2 ^ 256 ≤ printed D U j 204 1.053 0.56 ∧
    (Y.n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 →
      printed D U j 204 1.053 0.56 ≤ 2⁻¹ ^ 63 + 2 ^ (1.2 : ℝ) * max (2⁻¹ ^ 192) (hardness (Γ := Y.G) U B + 2⁻¹ ^ 199)) ∧
    ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.total + 2 ^ 22 * Qa) := by
  intro Y tot D U j hU cnt B
  obtain ⟨x, one, le, sp⟩ := written_specified row listed a s tot
  obtain ⟨-, f2⟩ := fresh Y.G (routine Y.ρ Y.shape) Y.N Y.C Y.n Y.Qr D (fair _ _ _ _ _ _ ⟨_, row, rfl⟩).1 cnt
  have sharp : Y.shape.Sharp Y.ρ := fun x κ p j => by
    have := Fixed.Main.newtonSteps ρ row rc rt st x κ p j
    simpa [series, Y, Setup.written] using this
  have finer : (2 : ℝ) ^ (-44.25 : ℝ) ≤ 2⁻¹ ^ 44 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have meets := Fixed.Meets.mono (tabled _ row _ sharp) (by positivity) finer
  have any := (Fixed.Main.sampledPrinted Y.G (routine Y.ρ Y.shape) Y.C).1 meets { Y.n with R := x } Y.Qr U j _ sp hU f2 tot
  have calls := (Fixed.Main.sampledUnforgeable Y.G (routine Y.ρ Y.shape) (2⁻¹ ^ 44) Y.C { Y.n with R := x } Y.Qr _ row sp.dealer (by positivity)
    (by norm_num) meets f2 U j sp hU).2
  have grow : (2 : ℝ) ^ (0.56 : ℝ) * x * max (2⁻¹ ^ 192) (hardness (Γ := Y.G) U B + Y.n.Qa * Y.n.spill + (Y.n.total + 2 ^ 102) ^ 2 / 2 ^ 513) ≤
      2 ^ (0.56 : ℝ) * Y.n.R * max (2⁻¹ ^ 192) (hardness (Γ := Y.G) U B + Y.n.Qa * Y.n.spill + (Y.n.total + 2 ^ 102) ^ 2 / 2 ^ 513) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
  refine ⟨?_, fun t r => ?_, fun o k => Common.Law.calls_mono (calls o k) ?_⟩
  · generalize hz : Streams.unstreamed D = Z at any
    have e1 : (routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C { Y.n with R := x } Y.Qr Z =
      (routine Y.ρ Y.shape).draws.advantage (Γ := Y.G) Y.C Y.n Y.Qr Z := rfl
    have e2 : forger (Γ := Y.G) (Numbers.extracted { Y.n with R := x }).realized Y.C U j (realize Y.C Y.n.Qa Y.n.Qs Y.Qr (extracting Y.C Y.n.Qa Y.n.Qs Y.Qr
      (Draws.recast (Γ := Y.G) (routine Y.ρ Y.shape).draws Z))) = B := by rw [← hz]; rfl
    have e3 : Numbers.total { Y.n with R := x } = Y.n.total := rfl
    dsimp only at any
    rw [e1, e2, e3] at any
    unfold printed
    dsimp only
    linarith
  · have small := small_terms (q := Y.n.q) (qM := Y.n.qM) t r a (by unfold Numbers.total; omega)
    have f : (2 : ℝ) ^ (0.56 : ℝ) * 1.55 ≤ 2 ^ (1.2 : ℝ) := by
      rw [show (1.2 : ℝ) = 0.56 + 0.64 by norm_num, Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_) (by positivity)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.64 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have t' : (Y.n.total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast t
    have a' : (Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
    have z0 : (0 : ℝ) ≤ Y.n.total := Nat.cast_nonneg _
    have inner : (Qa : ℝ) * 2⁻¹ ^ 272 + (Y.n.total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ 2⁻¹ ^ 199 := by
      generalize (Y.n.total : ℝ) = z at t' z0
      have w (n k : ℕ) : (2⁻¹ : ℝ) ^ (n + k) = 2⁻¹ ^ n * 2⁻¹ ^ k := pow_add ..
      have h1 : (Qa : ℝ) * 2⁻¹ ^ 272 ≤ 2⁻¹ ^ 200 := by
        rw [w 72 200, ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (by norm_num; linarith)
      have h2 : (z + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ 2⁻¹ ^ 200 := by
        have : (z + 2 ^ 102) ^ 2 ≤ (2 ^ 129) ^ 2 := pow_le_pow_left₀ (by positivity) (by norm_num at t' ⊢; linarith) 2
        rw [div_le_iff₀ (by positivity), show (513 : ℕ) = 200 + 129 * 2 + 55 from rfl, pow_add, pow_add, pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
        exact this.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [w 199 1]; ring
    unfold printed
    refine add_le_add small (mul_le_mul f (max_le_max_left _ ?_) (le_max_of_le_left (by positivity)) (by positivity))
    rw [add_assoc]
    exact add_le_add_right inner _
  · simp only [Y, Setup.written, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Refine.Glaze.Play
