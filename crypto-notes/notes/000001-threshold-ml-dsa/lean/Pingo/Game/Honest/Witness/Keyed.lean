import Pingo.Game.Honest.Witness.Gate
import Pingo.Game.Honest.Witness.Lax
import Pingo.Witness.Ramp
import Pingo.Ramp.Main

/-! # Pingo, an honest run: a proper family signs under a key that is not zero

The design with exact draws, the string that turns nothing and the constant `κ = 6,000` is proper, with stock pieces on each row and on a
ramp on the ten main rows. Its printed network reaches a valid signature on random oracles, with a key and nonces that are not zero, on a block
that gives nothing once the shares are erased (`StockNeeds`, `RampNeeds`). Shares that miss the key meet this goal too. Three controls stand beside it. Combine gives nothing on the same block without
the shares. If the dealer erases the shares, a run with the same key, matrix, nonces and pick gives nothing and is broken. If signers take
approvals from the coordinator, the network forges.

**Limits.** The chances are only shown to be above zero. The proved path needs one matrix, of mass `q^(-7680) < 2^(-176629)`, a small key and chosen
answers of the hash, so a guess meets such a goal too, and no rate of signing follows. The coins are ideal. -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold Toy
open Pingo.Coin (Row rows)
open Pingo.Witness
open JointTest (parts)
variable {Γ : Family}

/-- The first signature is valid, `t₁` and the summed nonce of its block are not zero, and Combine gives nothing on this block if the
responses hold the nonces alone. -/
def Job.needs (J : Job Γ) : Goal (scheme Γ) (Report Γ × Kept Γ) := fun r c => do
  let p := c.log.pub; let y := fun b => J.nonce b fun i => (r.2 i).getD (c.state i)
  pure ((← J.first r c) ∧ p.key.pk.t1 ≠ 0 ∧ ∃ b u k x v, (b, .answered u k x v) ∈ r.1.tried ∧
    J.signature p b (.answered u k x v) = some (J.output p r.1) ∧ y b k ≠ 0 ∧
    J.signature p b (.answered u k x { v with sum := modq (y b k).1 }) = none)

namespace Keyed
/-- The run takes the chosen path: its key, opened sum, pick and nonces are the chosen ones, all signers answer, and Combine gives `σ`. -/
def Takes (J : Job Γ) (r : (Report Γ × Honest.Kept Γ) × Config (scheme Γ)) (σ : Option Sig) : Prop :=
  r.2.log.pub.key = key ∧ J.nonce 0 (fun i => (r.1.2 i).getD (r.2.state i)) 0 = Γ.row.active • parts nonce ∧
  ∃ x u v, r.1.1 = ⟨.ready x, [(0, .answered u 0 pick v)]⟩ ∧ u.sum 0 = 0 ∧ J.signature r.2.log.pub 0 (.answered u 0 pick v) = σ
variable {ρ : Row} {X : Type}
/-- The deal with all shares set to zero. -/
def erase (d : Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) : Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part) :=
  (d.1, d.2.1, fun i A => { d.2.2 i A with share := 0 })
/-- What is shown of a dealer, with the parties in `C` corrupt, for each signer set and message and one block of one attempt. -/
def Needs (h : ρ.T < prime) (deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))) (off : X → Finset (Fin ρ.N) → Vec 5 Fq)
    (C : Finset (Fin ρ.N)) : Prop :=
  Nonempty ((Fin ρ.T ↪o Fin ρ.N) × Fin ρ.T) ∧ ∀ (S : Fin ρ.T ↪o Fin ρ.N) (j : Fin ρ.T) (msg : Bytes × Bytes), msg.1.length < 256 →
    let Γ := plain h deal; let J := one (Γ := Γ) S j msg off
    let Γ₀ := plain h (deal.map erase); let J₀ := one (Γ := Γ₀) S j msg off
    let M : Model (lax Γ) := .static fun _ => ρ.f
    J.Fit C ∧ J.Deals ∧ 0 < (static Γ).adv (rom Γ) C J.needs J.network ∧
    (∃ r ∈ (fixed table (J.run C)).support, ∃ r₀ ∈ (fixed table (J₀.run C)).support, ∃ σ, Takes J r (some σ) ∧ Takes J₀ r₀ none) ∧
    J₀.Fit C ∧ 0 < (static Γ₀).adv (rom Γ₀) C J₀.broken J₀.network ∧ 0 < M.adv (rom Γ) C (M.unapproved 4) J.thief
/-- **Stock pieces**, on each row and for each set of at most `f` corrupt parties. -/
def StockNeeds : Prop := ∀ (ρ : Row) (row : ρ ∈ rows) (C : Finset (Fin ρ.N)), #C ≤ ρ.f →
  let deal := given (allSets ρ.N ρ.f flat).deal (AllPass ρ); let Γ := plain (few_signers row) (deal.map Prod.swap)
  Γ.Proper C (ownParts Γ C ()) deal ∧ Needs (few_signers row) (deal.map Prod.swap) 0 C
/-- **A ramp**, on the ten rows with the numbers of the table. The coordinator takes off the fraction, which is not zero in the deal of the proof. -/
def RampNeeds : Prop := ∀ (ρ : Row) (row : ρ ∈ rows), ρ.key = .ramp → ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f →
  let deal := given ((rampOf ρ).deal ρ flat) (AllPass ρ); let Γ := plain (few_signers row) (deal.map Prod.swap)
  (∃ U, Γ.Proper C ((rampOf ρ).handed flat U C) deal) ∧
    Needs (few_signers row) (deal.map Prod.swap) (fun φ _ => (1024 : Fq)⁻¹ • modq φ.1) C

theorem positive {J : Job Γ} {C win r} (m : r ∈ (fixed table (J.run C)).support) (h : Can (fix table) (win r.1 r.2) () True ()) :
    0 < (static Γ).adv (rom Γ) C win J.network :=
  ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (to_random table_mem (mem_fixed.2 (can_bind.2 ⟨r, (), mem_fixed.1 m, h⟩))))
    (PMF.apply_ne_top _ _)
theorem first_valid {J : Job Γ} {r : (Report Γ × Honest.Kept Γ) × Config (scheme Γ)} {p x u c v σ} (len : J.msg.1.length < 256)
    (pub : r.2.log.pub = p) (rep : r.1.1 = ⟨.ready x, [(0, .answered u 0 c v)]⟩)
    (hc : chooseOf (hashOf (Γ := Γ) table) Γ.rules p.key (muOf (hashOf (Γ := Γ) table) p.key.pk (format J.msg)) (u.sum 0) = some c)
    (hσ : J.signature p 0 (.answered u 0 c v) = some σ) : J.output p r.1.1 = σ ∧ Gives (fix table) (J.first r.1 r.2) () True := by
  have out : J.output p r.1.1 = σ := by
    rw [Job.output, rep]
    simp only [List.filterMap_cons, hσ, List.head?_cons, Option.getD_some]
  refine ⟨out, ?_⟩
  rw [Job.first, pub, out]
  rw [Job.signature] at hσ
  exact combine_accepts len hc hσ
theorem astray_broken {J : Job Γ} {r : (Report Γ × Honest.Kept Γ) × Config (scheme Γ)} {p x t} (pub : r.2.log.pub = p)
    (rep : r.1.1 = ⟨x, [(0, t)]⟩) (z : J.signature p 0 t = none) (h : J.Astray p (fun i => (r.1.2 i).getD (r.2.state i)) r.1.1) :
    Can (fix table) (J.broken r.1 r.2) () True () := by
  have e : (r.1.1.tried.filterMap fun t => J.signature p t.1 t.2) = [] := by
    rw [rep]; simp only [List.filterMap_cons, z, List.filterMap_nil]
  rw [Job.broken, pub, e]
  exact can_pure.2 ⟨(eq_true (.inr (.inr (.inr h)))).symm, rfl⟩
theorem nonce_ne {T : ℕ} (pos : 0 < T) : T • parts nonce ≠ 0 := fun e => by
  have := congrFun (congrArg Prod.fst e) 768
  rw [Prod.smul_fst, Pi.smul_apply, show (parts nonce).1 768 = 1000 by decide +kernel, nsmul_eq_mul] at this
  exact absurd this (by positivity)
theorem other_share (x : Part) (v) : (Full ρ x → Full ρ { x with share := v }) ∧ (x.Passes ρ → Part.Passes ρ { x with share := v }) :=
  ⟨id, id⟩
section Signature
variable {h : ρ.T < prime} {deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))} (T : ρ.active ≤ 17) (J : Job (plain h deal))
  (φ : (plain h deal).X) {u : Opened (plain h deal)} {v : Answered (plain h deal)} (s : u.sum 0 = 0)
include T s
theorem signature_eq {a : Vec 5 Fq} (e : v.sum = modq (ρ.active • parts nonce).1 + scale challenge (a + J.off φ (J.L.team 0))) :
    J.signature ⟨key, φ⟩ 0 (.answered u 0 pick v) = combine key.pk 0 pick.2 (modq (JointTest.offsetVec
      ((plain h deal).rules.offset key 0)) + (modq (ρ.active • parts nonce).1 + scale challenge a)) := by
  have w : (plain h deal).rules.high key 0 pick.1 = 0 := high_key T ρ.dev2
  rw [Job.signature, s, w, Job.response, e, scale_add, show pick.2.c = challenge from rfl, ← add_assoc (modq _) (scale _ a),
    ← add_assoc]
  exact congrArg _ (add_sub_cancel_right ..)
theorem signature_some (e : v.sum = modq (ρ.active • parts nonce).1 + scale challenge (modq unit + J.off φ (J.L.team 0))) :
    (J.signature ⟨key, φ⟩ 0 (.answered u 0 pick v)).isSome := signature_eq T J φ s e ▸ signs T _
theorem signature_none {m : Fq} (hm : J.off φ (J.L.team 0) = -m • modq unit) (far : ∀ h, useHint h ((m - 1) * 2 ^ 22) ≠ 0)
    (e : v.sum = modq (ρ.active • parts nonce).1) : J.signature ⟨key, φ⟩ 0 (.answered u 0 pick v) = none :=
  (signature_eq T J φ s (a := m • modq unit) (by rw [e, hm, neg_smul, add_neg_cancel, scale_zero, add_zero])).trans (silent _ m far)
theorem signature_tied {y z} (t : J.Ties ⟨key, φ⟩ 0 z y u 0 pick v) (hy : y = ρ.active • parts nonce) (hz : z = (unit, 0)) :
    (J.signature ⟨key, φ⟩ 0 (.answered u 0 pick v)).isSome := by
  subst hy hz; exact signature_some T J φ s t.sum
end Signature
theorem needs_of (hr : ρ ∈ rows) {h deal} {off : X → Finset (Fin ρ.N) → Vec 5 Fq} {d} (hd : d ∈ PMF.support deal) (k : d.1 = (unit, 0))
    (full : ∀ i A, Full ρ (d.2.2 i A)) (good : ∀ A, #A = ρ.active → ∀ i ∈ A, (d.2.2 i A).Passes ρ ∧ (d.2.2 i A).kappa = flat 0) {m : Fq}
    (hm : ∀ A, off d.2.1 A = -m • modq unit) (far : ∀ h, useHint h ((m - 1) * 2 ^ 22) ≠ 0)
    (deals : ∀ S j msg, (one (Γ := plain h deal) S j msg off).Deals) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) : Needs h deal off C := by
  have size := Coin.Proof.rowSizes.2 ρ hr
  have lt : ρ.f < ρ.T := by have := size.corrupt; omega
  have T : ρ.active ≤ 17 := size.active.2.1.trans size.corrupt.2.2.2
  refine ⟨⟨Fin.castLEOrderEmb size.corrupt.2.2.1, ⟨0, by omega⟩⟩, fun S j msg len => ?_⟩
  intro Γ J Γ₀ J₀ M
  have fit {deal} : (one (Γ := plain h deal) S j msg off).Fit C :=
    ⟨roomy_of hr, rfl, few.trans_lt lt, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩
  have hd₀ : erase d ∈ (deal.map erase).support := (PMF.mem_support_map_iff ..).2 ⟨d, hd, rfl⟩
  obtain ⟨r, m₁, pub, -, x, u, v, rep, s, y, sum⟩ := path hr hd full good (few.trans_lt lt) S j len off
  obtain ⟨r₀, m₀, pub₀, part₀, x₀, u₀, v₀, rep₀, s₀, y₀, sum₀⟩ := path (h := h) hr hd₀ (fun i A => (other_share _ 0).1 (full i A))
    (fun A hA i hi => ⟨(other_share _ 0).2 (good A hA i hi).1, (good A hA i hi).2⟩) (few.trans_lt lt) S j len off
  have kk : ((0, gate), image gate d.1) = key := by rw [k]; rfl
  replace pub : r.2.log.pub = (⟨key, d.2.1⟩ : Public Γ.X) := kk ▸ pub
  replace pub₀ : r₀.2.log.pub = (⟨key, d.2.1⟩ : Public Γ₀.X) := kk ▸ pub₀
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (signature_some T J d.2.1 s (sum.trans (congrArg _ (congrArg _
    (((sum_team J.L 0 fun i => (d.2.2 i (J.L.team 0)).share).symm.trans (deals S j msg d hd 0).1).trans (by rw [k]))))))
  obtain ⟨out, ok⟩ := first_valid (J := J) len pub rep (by rw [s]; exact chooses ..) hσ
  have z₀ := signature_none T J₀ d.2.1 s₀ (hm _) far (sum₀.trans (by simp [erase, scale_zero]))
  refine ⟨fit, deals S j msg, positive m₁ (ok.seq.2 (can_pure.2 ⟨(eq_true ⟨trivial, pub ▸ key_ne, 0, u, 0, pick, v, ?_, ?_, ?_, ?_⟩).symm, rfl⟩)),
    ⟨r, m₁, r₀, m₀, σ, ⟨congrArg (·.key) pub, y, x, u, v, rep, s, pub ▸ hσ⟩, congrArg (·.key) pub₀, y₀, x₀, u₀, v₀, rep₀, s₀, pub₀ ▸ z₀⟩,
    fit, positive m₀ ?_, (positive m₁ ((ok _ _).2 ⟨rfl, rfl⟩)).trans_le (laxWins Γ J C few lt)⟩
  · rw [rep]; exact List.mem_singleton_self _
  · rw [pub, out]; exact hσ
  · exact y.trans_ne (nonce_ne (by have := size.active; omega))
  · rw [pub]; exact signature_none T J d.2.1 s (hm _) far (congrArg (modq ·.1) y)
  · have e : key.2 = image key.1.2 d.1 := k ▸ rfl
    refine astray_broken pub₀ rep₀ z₀ ⟨erase d, hd₀, e, rfl, part₀, 0, u₀, 0, pick, v₀, rep₀ ▸ List.mem_singleton_self _, fun t => ?_⟩
    have := signature_tied T J₀ d.2.1 s₀ t y₀ k
    rw [z₀] at this
    exact Bool.false_ne_true this

/-! ## The two dealers -/
theorem coeff_unit (n : ℤ) (p k) : Pieces.coeff (n • unit, 0) p k = if p = 2 ∧ k = 0 then n else 0 := by
  have := k.2
  simp only [Pieces.coeff, unit, Pi.smul_apply, Pi.single_apply, Fin.ext_iff, smul_eq_mul, Pi.zero_apply, Fin.val_zero,
    show ((2 : Fin 11) : ℕ) = 2 from rfl, show ((512 : Fin (5 * 256)) : ℕ) = 512 from rfl]
  split_ifs <;> first | omega | simp
theorem div_small {a b : ℝ} (ha : |a| ≤ b) (n : ℕ) : |a / n| ≤ b := by
  rcases n.eq_zero_or_pos with rfl | p
  · simpa using (abs_nonneg a).trans ha
  · rw [abs_div, Nat.abs_cast]; exact (div_le_self (abs_nonneg _) (by exact_mod_cast p)).trans ha
theorem stockNeeds : StockNeeds := fun ρ row C few => by
  intro deal Γ
  obtain ⟨x, -, -, -, -, -, -, meet, -, some, -, -, -, -, -, proper⟩ := premises_met row few
  let K := allSets ρ.N ρ.f flat
  let s : K.ι → Pair := Pi.single x (unit, 0)
  have pass i A : (K.part s i A).Passes ρ := by
    refine small_passes row rfl (t := if i ∈ K.holders x then 1 / #(A ∩ K.holders x) else 0) ?_ fun p k => ?_
    · split_ifs
      exacts [div_small (by norm_num) _, by simp]
    · have c := coeff_unit 1 p k
      rw [one_smul] at c
      simp only [Pieces.part, sum_filter]
      rw [sum_eq_single x (fun u _ hu => by simp [s, hu, Game.Ramp.coeff_zero]) (by simp)]
      simp only [s, Pi.single_eq_same, c]
      split_ifs <;> simp
  have mem : (unit, 0) ∈ Stock.key.support := (PMF.mem_support_bind_iff ..).2 ⟨unit, (PMF.mem_support_map_iff ..).2
    ⟨Pi.single 512 1 + fun _ => 4, PMF.mem_support_uniformOfFintype _, funext fun i => by
      simp only [unit, Pi.add_apply, Pi.single_apply]; split_ifs <;> rfl⟩, (PMF.mem_support_bind_iff ..).2 ⟨0, (PMF.mem_support_map_iff ..).2
    ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  have hd : (((), K.part s), ∑ u, s u) ∈ deal.support := mem_given ((PMF.mem_support_map_iff ..).2 ⟨s, by
    rw [PMF.mem_support_iff, indep_apply]
    refine prod_ne_zero_iff.2 fun u _ => ?_
    by_cases e : u = x
    · subst e; simpa only [s, Pi.single_eq_same] using (PMF.mem_support_iff ..).1 mem
    · simpa only [s, Pi.single_eq_of_ne e] using (PMF.mem_support_iff ..).1 zero_mem_key, rfl⟩) fun A _ i _ => pass i A
  have far : ∀ h, useHint h (((0 : Fq) - 1) * 2 ^ 22) ≠ 0 := by decide +kernel
  exact ⟨proper, needs_of row (d := (∑ u, s u, (), K.part s)) ((PMF.mem_support_map_iff ..).2 ⟨_, hd, rfl⟩) (by simp [s])
    (fun i A => full_of row (pass i A)) (fun A _ i _ => ⟨pass i A, rfl⟩) (m := 0) (fun _ => by rw [neg_zero, zero_smul]; rfl) far
    (fun S j msg => (stockDeals ρ _ still K row still_fit meet some).2.2 _ rfl) few⟩
theorem rampNeeds : RampNeeds := fun ρ row ramp C few => by
  intro deal Γ
  obtain ⟨U, -, -, -, -, -, -, -, keep, -, -, -, -, -, -, proper⟩ := ramp_met row ramp few
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.active - 1) (by
    have size := Coin.Proof.rowSizes.2 ρ row
    have := size.active; have := size.corrupt
    rw [card_univ, Fintype.card_fin]; omega)
  let d : (rampOf ρ).Draw ρ := ⟨Pi.single ⟨V, hV⟩ ((1025 : ℤ) • unit, 0), 0⟩
  have total : d.total = ((1025 : ℤ) • unit, 0) := by simp [Ramp.Draw.total, d]
  have pass i A : (d.part flat i A).Passes ρ := by
    refine small_passes row rfl (t := (if i ∉ V then (1025 : ℝ) / #(A \ V) else 0) / 1024) ?_ fun p k => ?_
    · rw [abs_div, div_le_iff₀ (by norm_num)]
      split_ifs
      · norm_num
      · exact div_small (by norm_num) _
    · simp only [Ramp.Draw.part, sum_filter]
      rw [sum_eq_single ⟨V, hV⟩ (fun u _ hu => by simp [d, hu, Game.Ramp.coeff_zero]) (by simp)]
      simp only [d, Pi.single_eq_same, coeff_unit, Pi.zero_apply, smul_zero, ite_self, sum_const_zero, Game.Ramp.coeff_zero]
      split_ifs <;> simp
  obtain ⟨-, -, v1, v2, w1, w2⟩ := keep.pos
  have all {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) (z) : Ramp.wide x z ≠ 0 := by
    rw [Ramp.wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  have hd : ((Ramp.frac d.total, d.store flat), Ramp.int d.total) ∈ deal.support := mem_given ((PMF.mem_support_map_iff ..).2
    ⟨d, (PMF.mem_support_bind_iff ..).2 ⟨d.piece, by
      rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => all v1 v2 _, (PMF.mem_support_bind_iff ..).2 ⟨0, by
      rw [PMF.mem_support_iff, indep_apply]
      exact prod_ne_zero_iff.2 fun _ _ => by rw [Game.Ramp.map_add_apply]; exact all w1 w2 _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, rfl⟩)
    fun A _ i hi => (congrArg (Part.Passes ρ) (if_pos hi)).mpr (pass i A)
  have u : (1024 : Fq) * (1024 : Fq)⁻¹ = 1 := by decide +kernel
  refine ⟨⟨U, proper⟩, needs_of row (d := (Ramp.int d.total, Ramp.frac d.total, d.store flat))
    ((PMF.mem_support_map_iff ..).2 ⟨_, hd, rfl⟩) ?_ (fun i A => ?_)
    (fun A _ i hi => (congrArg (fun x : Part => x.Passes ρ ∧ x.kappa = flat 0) (if_pos hi)).mpr ⟨pass i A, rfl⟩) (m := -(1024 : Fq)⁻¹) (fun _ => ?_) ?_
    (fun S j msg => (Ramp.rampSigns ρ _ still _ flat _ _ row keep still_fit (fun _ _ => id) (ramp_passes row keep) _ rfl).1) few⟩
  · rw [total]
    refine Prod.ext (funext fun i => ?_) (funext fun _ => rfl)
    simp only [Prod.swap, Ramp.int, unit, Pi.smul_apply, Pi.single_apply]; split_ifs <;> rfl
  · show Full ρ (d.store flat i A)
    unfold Ramp.Draw.store
    split_ifs
    exacts [full_of row (pass i A), full_zero row rfl, full_zero row rfl, full_zero row rfl]
  · rw [total, neg_neg]
    refine congrArg (_ • modq ·) (funext fun i => ?_)
    simp only [Prod.swap, Ramp.frac, unit, Pi.smul_apply, Pi.single_apply]; split_ifs <;> rfl
  · rw [show (-(1024 : Fq)⁻¹ - 1) * 2 ^ 22 = -4198400 by linear_combination -4096 * u]
    decide +kernel
end Keyed
end Pingo.Honest
