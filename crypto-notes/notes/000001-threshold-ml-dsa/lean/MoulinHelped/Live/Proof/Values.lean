import MoulinHelped.Live.Proof.GoodAttempt
/-! # The values of one attempt -/
open MoulinMajority
open Moulin Moulin.Proof Moulin.Proof.Nonce
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.FirstBatch
open Moulin.Engine (nth)
variable {G : Setup}

structure Values where (x : Pair) (coin : Fp) (cell : ℕ) (k : Pair) (y : Both Fq)
def Values.wt (v : Values) (A : Mat) : Digits := enc' 14 (A.app v.y.1 + v.y.2)
def Values.gv (v : Values) (r : Row) (c : Shared.Gauss.Chal) : Fp := (logRatio r v.x v.k c : ℤ) + v.coin
def Values.sig (v : Values) (A : Mat) (key : KeyInfo) (p : Pick) : Sig :=
  Correct.assemble (key.pk A) (v.wt A) p (v.y.1 + Correct.offset p.k + Common.scale p.c (modq v.k.1))
def Values.Good (v : Values) (r : Row) (A : Mat) (key : KeyInfo) (p : Pick) : Prop :=
  Admitted r (v.gv r p.c) v.cell ∧ Correct.Short A v.k v.y p (v.sig A key p)

def centredP (x : ℕ → Fp) : Pair := both fun i => (x i).valMinAbs
def cellOf (x : ℕ → Fp) : ℕ := ∑ j ∈ range 120, if x j = 1 then j else 0
def Values.of (tot : OutputShares) (pub : Both Fq) (τ : ℕ) : Values :=
  ⟨centredP fun i => (tot (.nonce τ) i).1, (tot (.noise τ) 0).1, cellOf fun j => (tot (.noise τ) (1 + j)).1,
    centredP fun i => (tot .key i).1, both (fun i => (tot (.nonce τ) i).2) + pub⟩
def Formed (r : Row) (tot : OutputShares) (τ : ℕ) : Prop :=
  (∀ i < 256, (tot (.cross τ) i).1 = ∑ b ∈ range 11, scaleOf r b * slot (fun n => (tot (.nonce τ) n).1) b i * slot (fun n => (tot .keyMask n).1) b (255 - i)) ∧
    ∃ gr, ∀ j, (tot (.noise τ) (1 + j)).1 = hotOf gr j

theorem flat_centredP (x : ℕ → Fp) {i : ℕ} (hi : i < 2816) : flat (modP (centredP x)) i = x i := by
  simp only [flat, nth_eq, modP, centredP, both]
  split_ifs with h1 h2
  · simp
  · simp [Nat.add_sub_cancel' (not_lt.1 h1)]
  · omega
theorem centredP_eq {x : ℕ → Fp} {y : Pair} (h : ∀ i < 2816, x i = (flat y i : ℤ)) (small : ∀ i, |flat y i| ≤ 11264 * 200000) :
    centredP x = y := pair_of_flat fun n hn => by
  have e : flat (centredP x) n = (x n).valMinAbs := by
    simp only [flat, nth_eq, centredP, both]
    split_ifs with h1 h2
    · rfl
    · rw [Nat.add_sub_cancel' (not_lt.1 h1)]
    · omega
  have s := abs_le.1 (small n)
  rw [e, ZMod.valMinAbs_spec]
  refine ⟨h n hn, ?_, ?_⟩ <;> simp only [Moulin.P] <;> omega
theorem cellOf_hot (gr : Fp) : cellOf (hotOf gr) = gr.val / 2 ^ 37 := by
  have lt : gr.val / 2 ^ 37 < 120 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt gr) (by norm_num [Moulin.P]))
  rw [cellOf, Finset.sum_eq_single (gr.val / 2 ^ 37)]
  · rw [if_pos (show hotOf gr _ = 1 from if_pos ⟨lt, rfl⟩)]
  · intro j _ hj
    rw [show hotOf gr j = 0 from if_neg fun c => hj c.2.symm, if_neg zero_ne_one]
  · intro hn; exact absurd (Finset.mem_range.2 lt) hn
theorem tv_le (ω : Om) : |tv ω| ≤ 200000 := by
  have s (w : Fin 14 → ℤ) : |dot w ω.1| ≤ ∑ k, |w k| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul]; cases ω.1 k <;> simp [sg])
  have a := s M; have b := s V
  rw [show ∑ k, |M k| = 56090 by decide] at a
  rw [show ∑ k, |V k| = 14728 by decide] at b
  have n0 : (0 : ℤ) ≤ lc ω := sum_nonneg fun k _ => by unfold bt; split <;> norm_num
  have n7 : lc ω ≤ ∑ _k : Fin 7, 1 := sum_le_sum fun k _ => by unfold bt; split <;> norm_num
  rw [show ∑ _k : Fin 7, (1 : ℤ) = 7 by decide] at n7
  have h1 : |la ω| ≤ 56090 := by unfold la; rw [abs_le] at a ⊢; omega
  have h2 : |lb ω| ≤ 14728 := by unfold lb; rw [abs_le] at b ⊢; omega
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg n0]
  nlinarith [abs_nonneg (lb ω)]
theorem nonce_le (β : Block) (n : Fin 11264) : |β.nonce n| ≤ 11264 * 200000 := by
  have m (h : Fin 11264) : |Hd n h| = 1 := by unfold Hd Pal; split_ifs <;> norm_num
  have s : |sign (β.1 n)| = 1 := by cases β.1 n <;> rfl
  rw [Block.nonce, abs_mul, s, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 200000 fun h _ => ?_).trans_eq ?_)
  · rw [abs_mul, m, one_mul]; exact tv_le _
  · rw [card_univ, Fintype.card_fin]; norm_num
theorem flat_modP (y : Pair) (i : ℕ) : flat (modP y) i = (flat y i : ℤ) := by
  simp only [flat, nth_eq, modP]; split_ifs <;> simp
theorem centredP_slice (β : Block) (i : Fin 4) : centredP (flat (modP (Proof.slice β.nonce i))) = Proof.slice β.nonce i :=
  centredP_eq (fun n _ => flat_modP _ n) fun n => by
    simp only [flat, nth_eq, Proof.slice]; split_ifs
    exacts [nonce_le .., nonce_le .., by norm_num]

theorem of_key {r : Row} {tot : OutputShares} {k : Pair} (rng : InRange k) (hk : ∀ i < 2816, (tot .key i).1 = (keyAndGram r k i).1) (pub τ) :
    (Values.of tot pub τ).k = k :=
  centredP_eq (fun i hi => (hk i hi).trans (plain_P r k hi)) fun i => (flat_small rng i).trans (by norm_num)
theorem of_gv {t : Task G} {tot : OutputShares} {k : Pair} {τ : ℕ} (F : Formed t.row tot τ) (rng : InRange k)
    (hk : ∀ i < 2944, (tot .key i).1 = (keyAndGram t.row k i).1) (pub c) :
    testShare t (fun i => (cut (2816, 0) (tot .key - tot .keyMask) i).1) c τ tot = (Values.of tot pub τ).gv t.row c := by
  rw [Values.gv, of_key rng (fun i hi => hk i (by omega))]
  refine gv_true t (centredP fun n => (tot (.nonce τ) n).1) k (m := fun n => (tot .keyMask n).1) (fun i hi => ?_)
    (fun i hi => (flat_centredP (fun n => (tot (.nonce τ) n).1) hi).symm) (fun i hi => ?_) (fun i hi => ?_) c
  · simp only [cut, hi, if_true, Pi.sub_apply, Prod.fst_sub, hk i (by omega), plain_low _ _ hi, add_sub_cancel]
  · rw [F.1 i hi]
    exact sum_congr rfl fun b hb => by rw [slot_congr (fun n hn => flat_centredP (fun n => (tot (.nonce τ) n).1) hn) (mem_range.1 hb)]
  · rw [hk _ (by omega)]
    simp [keyAndGram, cut, show 2816 + i < 2944 by omega]

variable {w : World G} {a : PrepRun G} {κ : PrepResult G} {h : Party G} {m : Fin 2816 → Fp} {z : Fin 8 → FirstBatch.Drawn} {δ : Fin 32 → Pair} {τ : ℕ}
theorem formed_aimL (ho : (κ.revealed τ).isSome) (v : Vals) : Formed a.transcript.task.row (update (aimL w a κ h m z δ) .macKeys v) τ := by
  suffices Formed a.transcript.task.row (aimL w a κ h m z δ) τ by
    simpa only [Formed, update_of_ne (show Output.nonce τ ≠ .macKeys from nofun), update_of_ne (show Output.noise τ ≠ .macKeys from nofun),
      update_of_ne (show Output.cross τ ≠ .macKeys from nofun), update_of_ne (show Output.keyMask ≠ .macKeys from nofun)] using this
  refine ⟨fun i hi => ?_, ((z (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)).2, fun j => ?_⟩
  · simp only [aimL, ho, if_true, ofP, below, hi]
  · simp only [aimL, ho, if_true, Nat.add_comm 1]; rfl
theorem of_aimL (ho : (κ.revealed τ).isSome) (K : Vals) (pub : Both Fq) :
    let x := Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ); let u := (z (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)
    Values.of (update (aimL w a κ h m z δ) .key K) pub τ = ⟨x, u.1.gn + u.2, u.2.val / 2 ^ 37, centredP fun i => (K i).1,
      both (w.mq Task.plan a κ h τ (flat (modP x)) (nth δ τ)) + pub⟩ := by
  intro x u
  simp only [Values.of, update_self, update_of_ne (show Output.nonce τ ≠ .key from nofun), update_of_ne (show Output.noise τ ≠ .key from nofun),
    aimL, ho, if_true, Nat.add_comm 1]
  exact Values.mk.injEq .. ▸ ⟨centredP_slice .., rfl, cellOf_hot _, rfl, rfl⟩
theorem ideal_support {S key K} (ht : a.transcript.task = .batch S key K) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) {law : Task G → PMF Pair} {aim}
    (ha : aim ∈ (w.idealOn law a κ).support) : ∃ m z δ v, aim = update (aimL w a κ h m z δ) .macKeys v := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  subst ht
  simp only [World.idealOn, hh] at ha
  simp only [bind, Functor.map, Function.comp_def, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at ha
  obtain ⟨_, ⟨m, -, rfl⟩, z, -, δ, -, y, -, rfl⟩ := ha
  exact ⟨m, z, δ, cut (Task.batch S key K : Task G).macCount (nth y), funext fun x => by
    cases x <;> first | (rw [update_self]) | (rw [update_of_ne (by nofun)]; rfl)⟩
end MoulinHelped.Live
