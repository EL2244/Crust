import MoulinHelped.Witness.Fast.CompleteTot
open Common MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
variable {G : Setup} {t : Task G} {p : ReadyBatch} {c : ℕ → OutputShares} {o : Party G → OutputShares}

structure Honest (t : Task G) (p : ReadyBatch) (c : ℕ → OutputShares) (o : Party G → OutputShares) : Prop where
  ok : G.Ok
  task : t.Ok
  batch : ∃ S key K, t = .batch S key K ∧ K.slots = 0
  fit : ∀ j ∈ t.holders, ∀ x, Reads x → o j x = curve t.f c (G.point j) x
  pad : ∑ j ∈ t.holders, o j .pad = 0

abbrev veiled (t : Task G) (p : ReadyBatch) (c : ℕ → OutputShares) : OutputShares := veilKeep t p (c 0) (c 0 .macKeys)

variable (H : Honest t p c o)
include H
theorem Honest.read {x : Output} (hx : Reads x) : total t p o x = c 0 x := by
  obtain ⟨S, key, K, hb, hk⟩ := H.batch; exact total_read H.ok H.task hb hk H.fit hx
theorem Honest.part : total t p o .part = cut t.terms (depositProducts t p (c 0)) := by
  obtain ⟨S, key, K, hb, hk⟩ := H.batch; exact total_part H.ok H.task hb hk H.fit H.pad
theorem Honest.veiled : total t p o .macKeys = Witness.veiled t p c .macKeys ∧ total t p o .part = Witness.veiled t p c .part := by
  refine ⟨H.read (.inl rfl), ?_⟩
  rw [H.part]; show _ = cut t.terms (depositProducts t p (update (c 0) .macKeys (c 0 .macKeys))); rw [update_eq_self]

theorem Honest.w_snd (A : Mat) {ts : List ℕ} {τ : ℕ} (hτ : τ ∈ ts) {g : ℕ} (hg : g < 1536) :
    (((sentW (G := G) A ts (p.on ts)).body (total t p o)).sum (1536 * ts.idxOf τ + g)).2 = imaged A τ (c 0) g := by
  rw [sentW, briefSent_sum]
  exact (rows_two (0, 1536) _ (List.getElem?_idxOf hτ) hg).trans
    (congrArg (fun v : Vals => (v g).2) (fieldW_congr (o := total t p o) (o' := c 0) A τ (H.read (.inr (.inr ⟨τ, .inl rfl⟩)))))

omit H in
theorem idx_one {l : List ℕ} {τ : ℕ} (h : τ ∈ l) : l[l.idxOf τ]? = some τ := List.getElem?_idxOf h
omit H in
theorem fieldGv_snd (d : ℕ → Moulin.Fp) (ch : ℕ → Option Chal) (ts : List ℕ) (w : Vals) {o o' : OutputShares}
    (h : o .macKeys = o' .macKeys ∧ o .part = o' .part) (τ k : ℕ) :
    (fieldGv t d ch ts w o τ k).2 = (fieldGv t d ch ts w o' τ k).2 := by
  unfold fieldGv depositOf macOf; rw [h.1, h.2]; simp [ofP, ofQ]
omit H in
theorem inner_zero (u : Vals) : inner u 0 = 0 := by simpa using inner_sub u 0 0

theorem Honest.gv_fst (ch : ℕ → Option Chal) (ts live : List ℕ) (w : Vals) {τ : ℕ} (hτ : τ ∈ live) :
    (((sentGv t p.maskedKey ch ts live w).body (total t p o)).sum (live.idxOf τ)).1 = testShare t p.maskedKey ((ch τ).getD 0) τ (c 0) := by
  rw [sentGv, briefSent_sum]
  have e := rows_one (1, 8) (fieldGv t p.maskedKey ch ts w (total t p o)) (idx_one hτ) (show 0 < 1 by norm_num)
  rw [one_mul, add_zero] at e
  rw [e]
  simp only [fieldGv, Pi.add_apply, Prod.fst_add, ofP, ofQ, add_zero]
  exact gvPoint_congr t _ _ τ ⟨H.read (.inr (.inr ⟨τ, .inl rfl⟩)), H.read (.inr (.inr ⟨τ, .inr (.inl rfl)⟩)),
    H.read (.inr (.inr ⟨τ, .inr (.inr rfl)⟩)), H.read (.inr (.inl rfl))⟩

theorem Honest.gv_snd (ch : ℕ → Option Chal) (ts live : List ℕ) (hl : ∀ τ ∈ live, τ < t.attempts ∧ τ ∈ ts) (w : Vals)
    (hw : ∀ τ ∈ ts, ∀ g < 1536, (w (1536 * ts.idxOf τ + g)).2 = imaged p.A τ (c 0) g) {τ : ℕ} (hτ : τ ∈ live) {k : ℕ} (hk : k < 8) :
    (((sentGv t p.maskedKey ch ts live w).body (total t p o)).sum (8 * live.idxOf τ + k)).2 = -(macOf t τ (fun _ => c 0 .macKeys) k).2 := by
  rw [sentGv, briefSent_sum, rows_two (1, 8) _ (idx_one hτ) hk, fieldGv_snd p.maskedKey ch ts w H.veiled τ k]
  have e := congrArg (fun v : Vals => (v k).2) (fieldGv_veil t p (c 0) (c 0 .macKeys) (hl τ hτ).1 ch ts w)
  simp only [cut, if_pos hk] at e
  rw [e, Pi.sub_apply, Prod.snd_sub, inner_congr (x' := c 0 .macKeys) (y' := 0) (fun _ _ => rfl) (fun g hg => ?_), inner_zero]
  · simp
  · simp only [Pi.sub_apply, Prod.snd_sub, skip, Pi.zero_apply, Prod.snd_zero, fieldW, ofQ, zero_add]
    rw [hw τ (hl τ hτ).2 g hg, sub_self]

omit H in
theorem guarded_snd (τ : ℕ) (o : OutputShares) {X : MacField.K × MacField.Kq} (hX : X.2 = 0) (k : ℕ) : (macTimes t τ o X k).2 = 0 := by
  simp [macTimes, MacField.byCoef, cut, hX, Moulin.Engine.nth]

theorem Honest.acc_snd (ch : ℕ → Option Chal) (live : List ℕ) (hl : ∀ τ ∈ live, τ < t.attempts) (x : Vals)
    (hx : ∀ τ ∈ live, ∀ k < 8, (x (8 * live.idxOf τ + k)).2 = -(macOf t τ (fun _ => c 0 .macKeys) k).2) (i : Party G)
    {k : ℕ} (hk : k < 8 * #t.signers * live.length) : (((sentAcc t i ch live x).body (total t p o)).sum k).2 = 0 := by
  have hn : 0 < 8 * #t.signers := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at hk; omega
  obtain ⟨e, g, hg, rfl⟩ : ∃ e g, g < 8 * #t.signers ∧ k = 8 * #t.signers * e + g :=
    ⟨_, _, Nat.mod_lt _ hn, (Nat.div_add_mod k _).symm⟩
  have he : e < live.length := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ _) hk)
  obtain ⟨τ, hτ⟩ : ∃ τ, live[e]? = some τ := ⟨_, List.getElem?_eq_getElem he⟩
  have hτl := List.mem_of_getElem? hτ
  rw [sentAcc, briefSent_sum, rows_two (4, 8 * #t.signers) _ hτ hg, fieldAcc_congr t ch live x τ H.veiled]
  have e' := congrArg (fun v : Vals => (v g).2) (fieldAcc_veil t p (c 0) (c 0 .macKeys) (hl τ hτl) ch live x)
  simp only [cut, if_pos hg] at e'
  rw [e', Pi.add_apply, Prod.snd_add, narrow_right, zero_add, ofQ]
  refine guarded_snd τ _ ?_ g
  show (MacField.wide (macOf t τ fun _ => c 0 .macKeys)).2 + (MacField.wide (skip (4 * live.idxOf τ, 8 * live.idxOf τ) x)).2 = 0
  simp only [MacField.wide, skip]
  rw [← map_add, ← map_zero MacField.coordsq.symm]
  congr 1
  funext a
  rw [Pi.add_apply, hx τ hτl a a.2, add_neg_cancel, Pi.zero_apply]
end MoulinHelped.Fast.Witness
