import GyreHelped.Engine.Witness.Relay.Signed
import GyreHelped.Engine.Witness.Relay.RateDefs
import GyreHelped.Engine.Proof.Circuit.Draws
import Nunatak.Proof.Rate.KeyUniform
/-! # The relay's attempt passes as often as one attempt on a live lane

The tapes of batch 1 of key generation and of the signing batch, read in the clear from the game's uniform table, are uniform and
independent, since a shift of streams between honest helpers moves either by any value. The bijection of `Key.Generates` makes the
key and the seed uniform apart from voidness, and that of `Circuit.Prepares` makes the hidden values of a live lane uniform apart
from its `D`. So the chance that the relay's attempt passes in the clear is a product (`passing_tie`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Gyre.Online (cOf muOf pr_eq_law law_map)
open GyreHelped.Witness.Rate (passRate overKeys muAt worstRate)
open Nunatak.Protocol.RateProof (expect_toReal)
open scoped BigOperators ENNReal

namespace Tie
section Means
variable {α β : Type}

/-- A map that some shift of its input moves by any value sends a uniform input to a uniform value. -/
theorem mean_shift [Fintype α] [AddGroup α] [Fintype β] [AddGroup β] (f : α → β) (h : ∀ v, ∃ s, ∀ x, f (x + s) = f x + v)
    (g : β → ℝ≥0∞) : mean (unif α) (fun x => g (f x)) = mean (unif β) g := by
  choose s hs using h
  calc mean (unif α) (fun x => g (f x)) = mean (unif β) fun v => mean (unif α) fun x => g (f x + v) := by
        refine (mean_const (unif β) _).symm.trans (mean_congr _ fun v _ => ?_)
        rw [← mean_unif_equiv (Equiv.addRight (s v)) fun x => g (f x)]
        simp only [Equiv.coe_addRight, hs]
    _ = mean (unif β) g := by
        rw [mean_comm]
        exact (mean_congr _ fun x _ => mean_unif_equiv (Equiv.addLeft (f x)) g).trans (mean_const _ _)

/-- A bijection on pairs: a uniform first part is the first part of the image of a uniform pair. -/
theorem mean_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α × β ≃ α × β) (g : α → ℝ≥0∞) :
    mean (unif α) g = mean (unif α) fun a => mean (unif β) fun b => g (e (a, b)).1 := by
  rw [← mean_unif_prod fun x => g (e x).1, mean_unif_equiv e fun x => g x.1, mean_unif_prod]
  simp only [mean_const]

/-- One entry of a uniform function is uniform. -/
theorem mean_entry {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (i : ι) (g : α → ℝ≥0∞) :
    mean (unif (ι → α)) (fun f => g (f i)) = mean (unif α) g := by
  have e := mean_unif_congr (Equiv.funSplitAt i α) fun z => g z.1
  rw [mean_unif_prod] at e
  simp only [mean_const] at e
  exact e

theorem ofReal_expect [Fintype α] [Nonempty α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (𝔼 a, f a) = mean (unif α) fun a => .ofReal (f a) := by
  rw [mean_unif, Fintype.expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ => h a]

theorem mean_draw (g : Rho → Pair → ℝ≥0∞) :
    mean (unif KeyDraw) (fun k => g k.2.2 k.key) = mean (unif Rho) fun rho => mean Stock.key (g rho) := by
  simp only [Stock.key, boxInt, mean_bind', mean_map', mean_pure']
  rw [mean_unif_prod]
  simp only [mean_unif_prod]
  rw [mean_comm (unif Rho)]
  refine mean_congr _ fun a _ => ?_
  rw [mean_comm (unif Rho)]
  rfl
end Means

variable (H : Bytes → Out)
theorem rate_mean (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : ENNReal.ofReal (passRate H A s d mu) =
    mean (unif Circuit.Draw) fun δ => ind ((tryOut H A s d mu δ.hid.2.1 δ.hid.1 δ.hid.2.2).2.isSome = true) := by
  have e := congrArg (mean · fun y => ind ((tryOut H A s d mu y.2.1 y.1 y.2.2).2.isSome = true)) Circuit.draws
  simp only [mean_map, mean_bind', mean_pure'] at e
  rw [e, mean_comm, passRate, pr_eq_law, law_map, law_attempt, ← mean_ind_true, ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]
  simp only [mean_map, mean_bind, mean_pure]
theorem rate_mem (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : 0 ≤ passRate H A s d mu ∧ passRate H A s d mu ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_le_one.1 (by rw [rate_mean]; exact mean_ind_le_one _ _)⟩

/-- Two draws that give a lane the same values pass alike. -/
theorem tryOut_lane {A : Mat} {s : Pair} {d : Vec 6 Fq} {mu : Bytes} {δ δ' : Circuit.Draw} (h : δ.lane A d = δ'.lane A d) :
    (tryOut H A s d mu δ.hid.2.1 δ.hid.1 δ.hid.2.2).2.isSome = (tryOut H A s d mu δ'.hid.2.1 δ'.hid.1 δ'.hid.2.2).2.isSome := by
  have h1 : δ.hid.1 = δ'.hid.1 := congrArg Circuit.Lane.xi h
  have h2 : scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2 = scaled A δ'.hid.1 (image A δ'.hid.2.1) δ'.hid.2.2 :=
    congrArg Circuit.Lane.x h
  have h3 := congrArg (fun y : Circuit.Lane => Layer.highOfPacked d (Layer.packE y.e)) h
  simp only [Circuit.Draw.lane, Layer.highOfPacked_packE] at h3
  unfold tryOut viewOf
  dsimp only
  rw [h3, h2, h1]
  split_ifs <;> rfl

theorem drawn_inj {k k' : KeyDraw} {o o' : Key.Out1 (Fin 1 → Fq)} (h : Key.Out1.drawn k o = Key.Out1.drawn k' o') : k = k' := by
  have small {n : ℕ} (hn : n ≤ 256) {a b : Fin n} (e : ((a.val : ℕ) : Fq) = (b.val : ℕ)) : a = b := by
    have := a.2; have := b.2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by simp only [q]; omega), Nat.mod_eq_of_lt (by simp only [q]; omega)] at e
    exact Fin.ext e
  have shift {a b : Fin 9} (e : ((-4 + a.val : ℤ) : Fq) = ((-4 + b.val : ℤ) : Fq)) : a = b := by
    push_cast at e
    exact small (by norm_num) (add_left_cancel e)
  refine Prod.ext (funext fun i => shift (congrFun (congrFun (congrArg Key.Out1.s1 h) i) 0))
    (Prod.ext (funext fun i => shift (congrFun (congrFun (congrArg Key.Out1.s2 h) i) 0))
      (funext fun i => small le_rfl (congrFun (congrFun (congrArg Key.Out1.rho h) i) 0)))

attribute [local irreducible] Circuit.groups Circuit.size Key.circuit

/-- A tape of one group, with zeros past its end. -/
def spread {κ : ℕ} (τ : GroupTape κ) : ℕ → Fin κ → Fq := fun i => if h : i < Circuit.size κ then τ ⟨i, h⟩ else 0

/-- The bijection of `Circuit.Prepares` on the tapes of one group: it keeps `D` and the void flags, and gives lane `l`, if it is
live, the values of the draw. -/
theorem exists_redraw (κ : ℕ) (A : Mat) (l : Fin κ) :
    ∃ Θ : GroupTape κ × (Fin 1 × Fin κ → Circuit.Draw) ≃ GroupTape κ × (Fin 1 × Fin κ → Circuit.Draw), ∀ τ δ,
      ((Θ (τ, δ)).1.out A).d = (τ.out A).d ∧ ((Θ (τ, δ)).1.out A).void = (τ.out A).void ∧
      ((τ.out A).void l = false → ((Θ (τ, δ)).1.out A).lane l = (δ (0, l)).lane A fun c => (τ.out A).d c l) := by
  obtain ⟨Θ, h1, h2⟩ := Circuit.prepares κ 1 A univ
  let F (x : GroupTape κ × (Fin 1 × Fin κ → Circuit.Draw)) : GroupTape κ × (Fin 1 × Fin κ → Circuit.Draw) :=
    (fun i => (Θ (spread x.1, x.2)).1 i.val, (Θ (spread x.1, x.2)).2)
  have hs (x) : spread (F x).1 = (Θ (spread x.1, x.2)).1 := funext fun i => by
    by_cases hi : i < Circuit.size κ
    · simp only [spread, dif_pos hi, F]
    · rw [h1 _ i (by omega)]
      simp only [spread, dif_neg hi]
  have inj : Injective F := fun x x' e => by
    have e1 : Θ (spread x.1, x.2) = Θ (spread x'.1, x'.2) :=
      Prod.ext (by rw [← hs, ← hs, e]) (congrArg Prod.snd e :)
    obtain ⟨e2, e3⟩ := Prod.mk.inj (Θ.injective e1)
    refine Prod.ext (funext fun i => ?_) e3
    have := congrFun e2 i.val
    simpa only [spread, dif_pos i.2] using this
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.1 inj), fun τ δ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := (h2 (spread τ) δ).2 0
  have e : ((F (τ, δ)).1.out A) = (Circuit.groups LinearMap.id 1 A (Θ (spread τ, δ)).1).run.2 0 := by
    rw [← hs (τ, δ)]; rfl
  rw [Equiv.ofBijective_apply, e]
  exact ⟨a1, a2, fun hv => (a3 l).1.trans (if_pos ⟨mem_univ _, hv⟩)⟩

/-- On a uniform tape of one group, the lane is live and holds a draw that passes as often as it is live and one attempt passes
after its `D`. -/
theorem lane_mean {κ : ℕ} (A : Mat) (s : Pair) (mu : Bytes) (l : Fin κ) :
    mean (unif (GroupTape κ)) (fun τ => ind (∃ δ : Circuit.Draw, DrawsLane A (τ.out A) l δ ∧
      (tryOut H A s (fun c => (τ.out A).d c l) mu δ.hid.2.1 δ.hid.1 δ.hid.2.2).2.isSome = true)) =
    .ofReal (𝔼 τ : GroupTape κ, if (τ.out A).void l = false then passRate H A s (fun c => (τ.out A).d c l) mu else 0) := by
  obtain ⟨Θ, hΘ⟩ := exists_redraw κ A l
  rw [mean_fst Θ, ofReal_expect fun τ => by split_ifs; exacts [(rate_mem H _ _ _ _).1, le_rfl]]
  refine mean_congr _ fun τ _ => ?_
  split_ifs with hv
  · rw [rate_mean]
    refine Eq.trans ?_ (mean_entry (ι := Fin 1 × Fin κ) (0, l) _)
    refine mean_congr _ fun δ _ => ind_congr ?_
    obtain ⟨a1, a2, a3⟩ := hΘ τ δ
    simp only [DrawsLane, a1, a2, a3 hv]
    exact ⟨fun ⟨δ', h1, h2⟩ => (tryOut_lane H h1.2).trans h2, fun h => ⟨_, ⟨hv, rfl⟩, h⟩⟩
  · rw [ENNReal.ofReal_zero]
    refine (mean_congr _ fun δ _ => ind_neg ?_).trans (mean_const _ _)
    rintro ⟨δ', h1, -⟩
    exact hv ((hΘ τ δ).2.1 ▸ h1.1)

/-- On a uniform tape of batch 1, the batch gives a draw with a property as often as it is not void and a uniform draw has it. -/
theorem key_mean (g : KeyDraw → ℝ≥0∞) (G : Key.Tape → ℝ≥0∞) (h1 : ∀ τ k, DrawsKey (Key.clear τ) k → G τ = g k)
    (h0 : ∀ τ, (¬ ∃ k, DrawsKey (Key.clear τ) k) → G τ = 0) :
    mean (unif Key.Tape) G = .ofReal keyLive * mean (unif KeyDraw) g := by
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  rw [mean_fst Ψ, keyLive, ofReal_expect fun τ => by split_ifs <;> norm_num, ← mean_mul_const]
  refine mean_congr _ fun τ _ => ?_
  cases ho : (Key.circuit LinearMap.id (Key.clear τ)).run.2 with
  | none =>
    rw [if_neg (by simp), ENNReal.ofReal_zero, zero_mul]
    refine (mean_congr _ fun k _ => h0 _ ?_).trans (mean_const _ _)
    rintro ⟨k', o, h⟩
    rw [(hΨ τ k).2.1, ho] at h
    cases h
  | some o =>
    rw [if_pos (by simp), ENNReal.ofReal_one, one_mul]
    exact mean_congr _ fun k _ => h1 _ k ⟨o, by rw [(hΨ τ k).2.1, ho]; rfl⟩

variable {p : Setup} {L : Layer.LockField} (w : Own p L)
/-- The two tapes that the relay's attempt reads in the clear: that of batch 1 of key generation, and that of the signing batch. -/
def tapes (rid : Rid p) (ω : Table p L) : Key.Tape × GroupTape p.κ :=
  (fun i => w.lanes ω 1 rid.run (.inr ()) 1 i.val 0, fun i => w.lanes ω p.κ rid.run (ridDealing rid) 0 i.val)

theorem tapes_shift (hp : p.Ok) (rid : Rid p) (v : Key.Tape × GroupTape p.κ) :
    ∃ s, ∀ ω, tapes w rid (ω + s) = tapes w rid ω + v := by
  have hs : Circuit.size p.κ ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  obtain ⟨δ₁, -, a⟩ := exists_shift w hp (geo_ok hp) rid.run (.inr ()) (k := 1) (by norm_num) (n := Key.tapeLen)
    (by norm_num [Key.tapeLen]) (Key.clear v.1)
  obtain ⟨δ₂, -, b⟩ := exists_shift w hp hp.1 rid.run (ridDealing rid) (k := 0) (by norm_num) (n := Circuit.size p.κ)
    (by omega) (spread v.2)
  refine ⟨slotShift rid.run (.inr ()) 1 δ₁ + slotShift rid.run (ridDealing rid) 0 δ₂, fun ω => ?_⟩
  rw [← add_assoc]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have t1 : w.lanes (ω + slotShift rid.run (.inr ()) 1 δ₁ + slotShift rid.run (ridDealing rid) 0 δ₂) 1 rid.run (.inr ()) 1 =
        w.lanes (ω + slotShift rid.run (.inr ()) 1 δ₁) 1 rid.run (.inr ()) 1 := by
      unfold Own.lanes Own.tape; rw [among_shift_ne w _ (by simp)]
    simp only [tapes, t1, (a ω i.val i.2).1, Prod.fst_add, Pi.add_apply, Key.clear, Gyre.Circuit.nth, dif_pos i.2]
  · have t2 : w.lanes (ω + slotShift rid.run (.inr ()) 1 δ₁) p.κ rid.run (ridDealing rid) 0 =
        w.lanes ω p.κ rid.run (ridDealing rid) 0 := by
      unfold Own.lanes Own.tape; rw [among_shift_ne w _ (by simp)]
    simp only [tapes, (b _ i.val i.2).1, t2, Prod.snd_add, Pi.add_apply, spread, dif_pos i.2]

theorem drawsKey_tapes (rid : Rid p) (ω : Table p L) (k : KeyDraw) :
    DrawsKey (w.lanes ω 1 rid.run (.inr ()) 1) k ↔ DrawsKey (Key.clear (tapes w rid ω).1) k := by
  unfold DrawsKey
  rw [Key.circuit_reads _ _ (Key.clear (tapes w rid ω).1) fun i hi => ?_]
  funext s
  obtain rfl : s = 0 := Subsingleton.elim _ _
  simp [Key.clear, Gyre.Circuit.nth, hi, tapes]

theorem clearOut_tapes (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val) (ω : Table p L) (A : Mat) :
    clearOut w ω r t h0 A = (tapes w (relayRid w r t) ω).2.out A := by
  obtain ⟨t, ht'⟩ := t
  obtain rfl : t = 1 := ht
  have e : Circuit.groups LinearMap.id 1 A (w.lanes ω p.κ r (ridDealing (relayRid w r ⟨1, ht'⟩)) 0) =
      Circuit.groups LinearMap.id 1 A (spread (tapes w (relayRid w r ⟨1, ht'⟩) ω).2) :=
    Circuit.reads _ _ _ _ _ _ fun x hx => by
      rw [one_mul] at hx
      simp only [spread, dif_pos hx, tapes]
      rfl
  exact congrArg (fun c : Circ p.κ _ (Fin 1 → _) => c.run.2 0) e
end Tie
open Tie

variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (w : Own p L)

attribute [local irreducible] Circuit.groups Circuit.size Key.circuit in
/-- **The tie to one attempt.** Over the game's uniform table, the relay's attempt passes in the clear exactly as often as batch 1 of
key generation is not void, times the chance, under a fresh key, that the lane is live and one attempt passes after its `D`. -/
theorem passing_tie (hp : p.Ok) (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val) (l : Fin p.κ) (msg : Bytes) :
    Env.closed.Pr ((fun ω => ∃ k δ σ, Passing H E w ω r t h0 l msg k δ σ) <$> sample (unif (Table p L))) =
      keyLive * laneRate H E msg p.κ l := by
  let Ev (τ : GroupTape p.κ) (k : KeyDraw) : Prop := ∃ δ : Circuit.Draw, DrawsLane (E k.2.2) (τ.out (E k.2.2)) l δ ∧
    (tryOut H (E k.2.2) k.key (fun c => (τ.out (E k.2.2)).d c l) (muAt H E msg k.2.2 k.key) δ.hid.2.1 δ.hid.1 δ.hid.2.2).2.isSome = true
  have e (ω : Table p L) : (∃ k δ σ, Passing H E w ω r t h0 l msg k δ σ) ↔
      ∃ k, DrawsKey (Key.clear (tapes w (relayRid w r t) ω).1) k ∧ Ev (tapes w (relayRid w r t) ω).2 k := by
    refine exists_congr fun k => ?_
    simp only [Passing, Drawn, clearSig, clearOut_tapes w r ht h0, Ev, Option.isSome_iff_exists,
      ← drawsKey_tapes w (relayRid w r t) ω k]
    exact ⟨fun ⟨δ, σ, ⟨a, b⟩, c⟩ => ⟨a, δ, b, σ, c⟩, fun ⟨a, δ, b, σ, c⟩ => ⟨δ, σ, ⟨a, b⟩, c⟩⟩
  rw [Env.Pr, Env.law_map, Env.law_sample, ← mean_ind_true, mean_map]
  simp only [e]
  rw [mean_shift (tapes w (relayRid w r t)) (tapes_shift w hp _) fun x => ind (∃ k, DrawsKey (Key.clear x.1) k ∧ Ev x.2 k),
    mean_unif_prod, key_mean (fun k => mean (unif (GroupTape p.κ)) fun τ => ind (Ev τ k)) _ (fun τ k hk => ?_) fun τ hk => ?_,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (r := keyLive) (expect_nonneg fun _ _ => by split_ifs <;> norm_num)]
  · simp only [Ev, lane_mean]
    rw [mean_draw fun rho s => .ofReal (𝔼 τ : GroupTape p.κ, if (τ.out (E rho)).void l = false then
      passRate H (E rho) s (fun c => (τ.out (E rho)).d c l) (muAt H E msg rho s) else 0), laneRate, overKeys, expect_toReal]
    exact fun rho => mean_ne_top _ fun s => ENNReal.ofReal_le_one.2 (expect_le univ_nonempty fun τ _ => by
      split_ifs; exacts [(rate_mem H _ _ _ _).2, zero_le_one])
  · refine mean_congr _ fun τ₂ _ => ind_congr ⟨?_, fun h => ⟨k, hk, h⟩⟩
    rintro ⟨k', ⟨o', h'⟩, h⟩
    obtain ⟨o, ho⟩ := hk
    rwa [drawn_inj (Option.some.inj (ho.symm.trans h'))]
  · exact (mean_congr _ fun τ₂ _ => ind_neg fun ⟨k, h, _⟩ => hk ⟨k, h⟩).trans (mean_const _ _)

attribute [local irreducible] Circuit.groups Circuit.size in
/-- **A live lane keeps the rate.** If a lane is live with chance at least `c` under every matrix, an attempt on it passes with at
least `c` times the rate of one attempt after the worst `D`. -/
theorem laneRate_ge (msg : Bytes) {κ : ℕ} (l : Fin κ) {c : ℝ} (h : ∀ A, c ≤ laneLive κ A l) (hc : 0 ≤ c) :
    c * worstRate H E msg ≤ laneRate H E msg κ l := by
  unfold worstRate laneRate overKeys
  rw [mul_expect]
  refine expect_le_expect fun rho _ => ?_
  rw [← ENNReal.toReal_ofReal_mul _ _ hc, ← mean_mul]
  refine ENNReal.toReal_mono (mean_ne_top _ fun s => ENNReal.ofReal_le_one.2 (expect_le univ_nonempty fun τ _ => by
    split_ifs; exacts [(rate_mem H _ _ _ _).2, zero_le_one])) (mean_mono _ fun s _ => ?_)
  rw [← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  have m0 : 0 ≤ ⨅ d, passRate H (E rho) s d (muAt H E msg rho s) := le_ciInf fun d => (rate_mem H _ _ _ _).1
  refine (mul_le_mul_of_nonneg_right (h (E rho)) m0).trans ?_
  rw [laneLive, expect_mul]
  refine expect_le_expect fun τ _ => ?_
  split_ifs
  · rw [one_mul]; exact ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact (rate_mem H _ _ _ _).1⟩ _
  · rw [zero_mul]
end GyreHelped.Engine.Witness
