import Freshet.Witness.Design
import Freshet.Witness.HonestPlay
/-! # The control that takes the locks away

One forger, `opener`, plays at 25 parties, 8 of them corrupt, with one key. It takes the keys `Φ(0, Y)` and `Ψ(0, Y)` of
both locks to be 0. It gives the view a known part of 0, asks 9 honest parties for notarize votes, computes the checks of the
notarization and the pads by its own calls of `G`, and asks 5 honest parties for finalize votes. It takes the pads off and
interpolates the response from these 5 shares and the 8 corrupt ones. Five honest finalize votes are fewer than `D = 9`.

* `OpenLocksForge`: if a corrupt party holds the point 0, the free part `Z(X) Z(Y) φ` vanishes at `X = 0`, the keys are 0, and
  the forger wins for sure. The reduction sends uniform ciphertexts until a view opens, so it wins the core with chance at
  most `2^-767`, and the loss of the locks is under `2^-195`. So `Reduces` fails without the premise that no point is 0.
* `LocksInPlace`, the twin at the points 1 to 25: `Reduces` bounds the same forger by `2^-194`. It still wins by luck, when
  both keys are 0, with chance at least `2^-414`. That is more than the reduction carries, so `Reduces` fails with
  `lockLoss` struck out. This shows that the term is needed, not that it is tight.

The honest lot of the key has the row's own distribution. The honest lot of the nonce is 0, so that every response passes
the verifier with no hint. `Reduces` asks nothing of the signer, so such a signer is a case of it. No run on the row's own
nonces is shown, and the claims with consent at the notarize vote have no such control here. -/
set_option exponentiation.threshold 2000
set_option maxRecDepth 4000
noncomputable section
namespace Freshet.Witness.NoLock
open Common Freshet Freshet.Views Finset Function
open Freshet.Witness.Design
open ShortLived (Signer)
open Freshet.Locks.Witness (xDesign)

/-! ## The forger -/
/-- The row's signer with the nonce 0. -/
abbrev still : Signer := { row.signer with nonce := .pure 0 }
/-- The design's sizes with one key, that signer and the points `x`. -/
abbrev oneKey (x : Fin 25 → F9) : Setting := setting 1 still x
/-- The points 0 to 24, so that the corrupt party 0 holds the point 0. -/
def xZero : Fin 25 → F9 := fun i => xDesign i - 1

variable {x : Fin 25 → F9}
/-- The honest parties 8 to 16, which the forger asks for votes. -/
def voter (u : Fin 9) : Fin 25 := ⟨8 + u, by omega⟩
/-- The table that each voter gets: view 0 takes nonce 0, with `w₁ = 0`. -/
def ents : ℕ → Fin (oneKey x).L → Option (Fin (oneKey x).L × Vec 6 (ZMod 16)) :=
  fun _ v => if (v : ℕ) = 0 then some (v, 0) else none
/-- Nonce 0. -/
def nonce0 : Fin (oneKey x).L := ⟨0, show 0 < 1024 by omega⟩
/-- The 17 parties of the notarization: the 8 corrupt ones and the 9 voters. -/
def listed : Finset (Fin 25) := univ.filter fun i => (i : ℕ) < 17
/-- The 13 parties whose shares give the response: the 8 corrupt ones and the first 5 voters. -/
def holders : Finset (Fin 25) := univ.filter fun i => (i : ℕ) < 13
/-- At `ν = 5` one polynomial holds all five ring elements. -/
def poly0 : Fin (oneKey x).Gp := ⟨0, by simp [Setting.Gp]⟩
/-- The response from the holders' shares, by interpolation at the five slots. -/
def assemble (sh : Fin 25 → Share (oneKey x)) : Vec 5 Fq := fun idx =>
  (Lagrange.interpolate holders (ptq (St := oneKey x)) fun p =>
    sh p (finProdFinEquiv (poly0, idx.modNat))).eval (slotq (St := oneKey x) idx.divNat)
/-- What the forger holds before the finalize votes: the corrupt shares of the key and of the nonce, the checks, the salt,
the pads, `c~` and `c`. -/
structure Seen (x : Fin 25 → F9) where
  (ofKey ofNonce : (oneKey x).C → Share (oneKey x)) (chks : Fin 25 → Fin 32 → Fin 256) (salt : Core.Salt)
  (pads : Fin 5 → Share (oneKey x)) (ct : Bytes) (c : Fin 256 → ℤ)
/-- A program that makes moves of the views game. -/
abbrev Pg (x : Fin 25 → F9) := Prog (Move (oneKey x)) Move.Reply
/-- The forger's calls of `H` and `G`. -/
def askH (y : Bytes) : Pg x Out := call (Move.hash y)
def askG (z : GIn (oneKey x)) : Pg x z.Ans := call (Move.oracle z)
/-- The key, its table, the view, the voters' tables and their notarize votes; then the checks, the salt and the pads at
the value 0, and the challenge. -/
def prepare (a : Rho × Mat) : Pg x (Seen x) := do
  let key ← call (Move.key 0 0 0)
  let nonces ← call (Move.table 0 fun _ => 0)
  let _ ← call (Move.deal 0 0)
  let _ ← each 9 fun u => call (Move.entry (voter u) 0 [] ents)
  let _ ← each 9 fun u => call (Move.notarize (voter u) 0 M0)
  let tab ← askG (.table [] ents)
  let dig ← askG (.digest (List.ofFn tab ++ M0))
  let chks ← each 25 fun j => askG (.check dig j 0)
  let salt ← askG (.salt dig 0)
  let pads ← each 5 fun u => askG (.pad dig (voter (u.castLE (by omega))) 0)
  let mu ← digest askH (PK.of a (key.elim 0 (·.1))) (Core.formatted salt M0)
  let (ct, c) ← challengeOf askH mu 0
  pure ⟨key.elim 0 (·.2), nonces.elim 0 fun n => (n nonce0).2, chks, salt, pads, ct, c⟩
/-- The shares of the response: a corrupt party's from its shares of the lots, and a voter's ciphertext less its pad. -/
def shares (s : Seen x) (votes : Fin 5 → Option (Vote3 (oneKey x))) (p : Fin 25) : Share (oneKey x) :=
  if h : p ∈ (oneKey x).C then s.ofNonce ⟨p, h⟩ + scale s.c (s.ofKey ⟨p, h⟩)
  else (votes (.ofNat 5 (p - 8))).elim 0 (·.ct) - s.pads (.ofNat 5 (p - 8))
/-- The finalization `(c~, z, h)` with no hint. If a vote was refused, all hints are set, which the verifier refuses. -/
def forge (s : Seen x) (votes : Fin 5 → Option (Vote3 (oneKey x))) : Forgery :=
  ⟨0, M0, s.salt, ⟨s.ct, assemble (shares s votes), fun _ => ∃ u, votes u = none⟩⟩
variable (x)
/-- **The forger that takes both keys of the locks to be 0.** -/
def opener : Adversary (oneKey x) := fun a => do
  let s ← prepare a
  let votes ← each 5 fun u => call (Move.finalize (voter (u.castLE (by omega))) 0 M0 0 listed s.chks)
  pure (forge s votes)

/-! ## The claims -/
/-- `Valid` without the premise that no point is 0. -/
def ValidAnyPoints (St : Setting) : Prop := 3 * St.f + 1 ≤ St.N ∧ St.C.card = St.f ∧ Function.Injective St.x ∧
  1 ≤ St.ν ∧ St.ν ≤ 5 ∧ St.ν ≤ St.N - 2 * St.f ∧ St.N + St.ν < Common.q ∧ 1 ≤ St.L
/-- `Reduces` without that premise. -/
def ReducesAnyPoints : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (qG qV : ℕ), ValidAnyPoints St →
  (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  chance St fewFinal 𝒜 ≤
    ∑ κ ∈ range St.U, Core.chance St.S Core.consentAnswer (toCore κ 𝒜) + lockLoss St (gCalls St qG qV)
/-- `Reduces` without the loss of the locks. -/
def ReducesNoLoss : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (qG qV : ℕ), St.Valid →
  (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  chance St fewFinal 𝒜 ≤ ∑ κ ∈ range St.U, Core.chance St.S Core.consentAnswer (toCore κ 𝒜)

/-- **With the locks taken away, five finalize votes forge.** The points 0 to 24 meet every premise of `Valid` but one. With
4 calls of `H`, 33 of `G` and 14 requests for votes the forger wins for sure, and neither the core nor the loss pays for it. -/
def OpenLocksForge : Prop :=
  (∀ St : Setting, St.Valid ↔ ValidAnyPoints St ∧ ∀ i, St.x i ≠ 0) ∧ ValidAnyPoints (oneKey xZero) ∧
  (∀ x a, (opener x a).Calls Move.isH 4 ∧ (opener x a).Calls Move.isG 33 ∧ (opener x a).Calls Move.isVote 14) ∧
  chance (oneKey xZero) fewFinal (opener xZero) = 1 ∧
  Core.chance still Core.consentAnswer (toCore 0 (opener xZero)) ≤ 1 / 2 ^ 767 ∧
  lockLoss (oneKey xZero) (gCalls (oneKey xZero) 33 14) ≤ 1 / 2 ^ 195 ∧ ¬ ReducesAnyPoints
/-- **With the locks in place, the same forger needs luck, and the loss pays for it.** At the points 1 to 25 the setting is
valid and `Reduces` bounds the forger by `2^-194`. Its chance is at least `2^-414`, above the term of the core. -/
def LocksInPlace : Prop :=
  (oneKey xDesign).Valid ∧ (Reduces → chance (oneKey xDesign) fewFinal (opener xDesign) ≤ 1 / 2 ^ 194) ∧
  1 / 2 ^ 414 ≤ chance (oneKey xDesign) fewFinal (opener xDesign) ∧
  Core.chance still Core.consentAnswer (toCore 0 (opener xDesign)) ≤ 1 / 2 ^ 767 ∧ ¬ ReducesNoLoss

/-! ## Proofs: the worst case over answers -/
section Worst
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The chance of the event `E` over the program's own draws, when each call gets the worst answer. -/
def worst (E : α → Prop) : Prog Q R α → ℝ≥0∞
  | .ret a => ind (E a)
  | .draw p k => mean p fun b => worst E (k b)
  | .ask _ k => ⨆ r, worst E (k r)

theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_seq {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) :
    Leaves P' (p >>= f) := leaves_bind (leaves_true p) fun a _ => hf a
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  simpa using leaves_bind (f := pure) hp h
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_seq fun r => ih r (hp r)

theorem worst_bind_le {E : β → Prop} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {c : ℝ≥0∞} (hp : Leaves P p)
    (hf : ∀ a, P a → worst E (f a) ≤ c) : worst E (p >>= f) ≤ c := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact mean_le _ fun b _ => ih b (hp b)
  | ask x k ih => exact iSup_le fun b => ih b (hp b)
theorem worst_seq_le {E : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {c : ℝ≥0∞}
    (hf : ∀ a, worst E (f a) ≤ c) : worst E (p >>= f) ≤ c := worst_bind_le (leaves_true p) fun a _ => hf a
theorem worst_sample (E : β → Prop) (l : PMF α) (f : α → Prog Q R β) :
    worst E (sample l >>= f) = mean l fun a => worst E (f a) := rfl
theorem worst_leaves {E : α → Prop} {F : Prop} {p : Prog Q R α} (hp : Leaves (fun a => E a → F) p) : worst E p ≤ ind F := by
  simpa using worst_bind_le (E := E) (f := pure) hp fun a h => ind_mono h
theorem worst_then {E : β → Prop} {E' : α → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (hf : ∀ a, Leaves (fun b => E b → E' a) (f a)) : worst E (p >>= f) ≤ worst E' p := by
  induction p with
  | ret a => exact worst_leaves (hf a)
  | draw l k ih => exact mean_mono _ fun b _ => ih b
  | ask x k ih => exact iSup_mono ih
theorem worst_serve (E : α → Prop) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    worst (fun r => E r.1) (p.serve h s) ≤ worst E p := by
  induction p generalizing s with
  | ret a => exact le_rfl
  | draw l k ih => exact mean_mono _ fun b _ => ih b s
  | ask x k ih => exact worst_seq_le fun r => (ih r.1 r.2).trans (le_iSup (fun r => worst E (k r)) r.1)
theorem law_le_worst (p : P Prop) (T : Bytes → Option Out) : law p T True ≤ worst id p := by
  rw [← mean_ind_true]
  induction p generalizing T with
  | ret a => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind ..).le.trans (mean_mono _ fun b _ => ih b T)
  | ask x k ih =>
    rw [law]
    cases T x with
    | some o => exact (ih o T).trans (le_iSup (fun r => worst id (k r)) o)
    | none => exact (mean_bind ..).le.trans (mean_le _ fun o _ => (ih o _).trans (le_iSup (fun r => worst id (k r)) o))

theorem each_snoc {n : ℕ} (f : Fin (n + 1) → Prog Q R α) : each (n + 1) f =
    each n (fun i => f i.castSucc) >>= fun v => f (Fin.last n) >>= fun a => pure (Fin.snoc (α := fun _ => α) v a) := by
  induction n with
  | zero =>
    simp only [each_succ, each_zero, pure_bind]
    exact congrArg _ (funext fun a => congrArg pure (funext fun i => by fin_cases i; rfl))
  | succ n ih =>
    rw [each_succ, ih, each_succ]
    simp only [Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, Fin.succ_castSucc, Fin.succ_last,
      Fin.castSucc_zero, Fin.cons_snoc_eq_snoc_cons]
end Worst

/-! ## Proofs: the reduction before a view opens -/
section Closed
open scoped ENNReal
variable {St : Setting}

/-- The party that a move asks for a finalize vote. -/
def asked : Move St → Option (Fin St.N) | .finalize i .. => some i | _ => none
def isFinal (m : Move St) : Bool := (asked m).isSome
/-- No view has opened, and at most `k` parties sent a finalize vote. -/
def Closed (k : ℕ) (u : State St × Extra St) : Prop :=
  (∀ v, u.2.opened v = none) ∧ ∃ A : Finset (Fin St.N), A.card ≤ k ∧ ∀ i ∉ A, ∀ v, u.1.v3 i v = none

theorem step_v3 (a : Rho × Mat) (m : Move St) (s : State St) :
    Leaves (fun r => ∀ j, asked m ≠ some j → r.2.v3 j = s.v3 j) (step St a m s) := by
  cases m <;> simp only [step]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  all_goals repeat' first
    | exact fun _ _ => rfl
    | exact fun j hj => update_of_ne (fun e => hj (congrArg some e.symm)) _ _
    | refine leaves_seq fun _ => ?_
    | split

theorem lift_v3 (a : Rho × Mat) (m : Move St) (s : State St) (e : Extra St) :
    Leaves (fun r => r.2.2 = e ∧ ∀ j, asked m ≠ some j → r.2.1.v3 j = s.v3 j) (Views.lift (step St a m s) e) :=
  leaves_bind (leaves_via (step_v3 a m s) _) fun _ h => ⟨rfl, h⟩

theorem red_v3 (a : Rho × Mat) (κ : ℕ) (m : Move St) (s : State St) (e : Extra St) (he : ∀ v, e.opened v = none)
    (hD : ∀ i, asked m = some i → ∀ v M, (finalizers { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) } v M).card ≠ St.D) :
    Leaves (fun r => (∀ v, r.2.2.opened v = none) ∧ ∀ j, asked m ≠ some j → r.2.1.v3 j = s.v3 j) (redStep St a κ m (s, e)) := by
  have l := fun m => leaves_mono (lift_v3 a m s e) (P' := fun r => (∀ v, r.2.2.opened v = none) ∧
    ∀ j, asked m ≠ some j → r.2.1.v3 j = s.v3 j) fun r h => ⟨h.1 ▸ he, h.2⟩
  cases m <;> simp only [redStep]
  case notarize i v M =>
    refine leaves_bind (l (.notarize i v M)) fun r hr => ?_
    repeat' first
      | exact hr
      | refine leaves_seq fun _ => ?_
      | split
  case finalize i v M φ listed chks =>
    simp only [he, if_neg (hD i rfl v M)]
    repeat' first
      | exact l _
      | exact ⟨he, fun _ _ => rfl⟩
      | exact ⟨he, fun j hj => update_of_ne (fun e => hj (congrArg some e.symm)) _ _⟩
      | refine leaves_seq fun _ => ?_
      | split
  all_goals repeat' first
    | exact l _
    | exact ⟨he, fun _ _ => rfl⟩
    | refine leaves_seq fun _ => ?_
    | split

theorem closed_step (a : Rho × Mat) (κ : ℕ) (m : Move St) (u : State St × Extra St) {k : ℕ} (h : Closed k u)
    (hk : k + (isFinal m).toNat < St.D) : Leaves (fun r => Closed (k + (isFinal m).toNat) r.2) (redStep St a κ m u) := by
  obtain ⟨s, e⟩ := u
  obtain ⟨he, A, hA, hv⟩ := h
  refine leaves_mono (red_v3 a κ m s e he fun i hi v M => ?_) fun r hr => ⟨hr.1, ?_⟩
  · refine (lt_of_le_of_lt ((card_le_card (t := insert i A) fun j hj => ?_).trans (card_insert_le _ _)) ?_).ne
    · by_contra hn
      rw [mem_insert, not_or] at hn
      have := (mem_filter.1 hj).2.2
      simp only [update_of_ne hn.1] at this
      rw [hv j hn.2] at this
      exact absurd this (by simp)
    · simp only [isFinal, hi, Option.isSome_some, Bool.toNat_true] at hk; omega
  · cases hm : asked m with
    | none => exact ⟨A, hA.trans (Nat.le_add_right _ _), fun j hj v => by rw [hr.2 j (by simp [hm])]; exact hv j hj v⟩
    | some i =>
      refine ⟨insert i A, (card_insert_le _ _).trans (by simp [isFinal, hm, hA]), fun j hj v => ?_⟩
      rw [mem_insert, not_or] at hj
      rw [hr.2 j (by simp [hm, Ne.symm hj.1])]; exact hv j hj.2 v

theorem closed_serve (a : Rho × Mat) (κ : ℕ) {α : Type} (p : Prog (Move St) Move.Reply α) {n k : ℕ}
    (hp : p.Calls isFinal n) (hk : k + n < St.D) (u : State St × Extra St) (h : Closed k u) :
    Leaves (fun r => Closed (k + n) r.2) (p.serve (redStep St a κ) u) := by
  induction p generalizing n k u with
  | ret x => exact ⟨h.1, h.2.imp fun A hA => ⟨hA.1.trans (Nat.le_add_right _ _), hA.2⟩⟩
  | draw l f ih => exact fun b => ih b (hp b) hk u h
  | ask m f ih =>
    have := hp.1
    refine leaves_bind (closed_step a κ m u h (by omega)) fun r hr => ?_
    have := ih r.1 (hp.2 r.1) (by omega) r.2 hr
    rwa [show k + (isFinal m).toNat + (n - (isFinal m).toNat) = k + n by omega] at this

/-- Before its view opens, a finalize vote of the reduction carries a uniform ciphertext. -/
theorem worst_final (a : Rho × Mat) (i : Fin St.N) {v κ : ℕ} (hv : v / St.L = κ) (M : Bytes) (φ listed chks) (u : State St × Extra St)
    (he : u.2.opened v = none) (G : Share St → Prop) :
    worst (fun r => ∃ w, r.1 = some w ∧ G w.ct) (redStep St a κ (.finalize i v M φ listed chks) u) ≤
      mean (unif (Share St)) fun ct => ind (G ct) := by
  subst hv
  obtain ⟨s, e⟩ := u
  simp only at he
  have z : ∀ u' : State St × Extra St, worst (fun r : Option (Vote3 St) × State St × Extra St => ∃ w, r.1 = some w ∧ G w.ct)
      (pure (none, u') : Prog (Call St) Call.Reply _) ≤ mean (unif (Share St)) fun ct => ind (G ct) :=
    fun _ => (ind_neg (by simp)).le.trans zero_le
  have o (w : Vote3 St) (u' : State St × Extra St) : Leaves (fun r : Option (Vote3 St) × State St × Extra St =>
      (∃ w', r.1 = some w' ∧ G w'.ct) → G w.ct) (pure (some w, u') : Prog (Call St) Call.Reply _) := by
    rintro ⟨w', hw, h⟩
    obtain rfl : w = w' := Option.some.inj hw
    exact h
  simp only [redStep, ne_eq, not_true_eq_false, if_false, he]
  repeat' first
    | exact z _
    | refine (worst_sample ..).le.trans (mean_mono _ fun ct _ => worst_leaves ?_)
    | refine worst_seq_le fun _ => ?_
    | split
  all_goals repeat' first
    | exact o ⟨_, _, _, _⟩ _
    | refine leaves_seq fun _ => ?_
    | split
end Closed

/-! ## Proofs: the reduction does not carry the forger -/
section Core
open scoped ENNReal
variable {x : Fin 25 → F9}

/-- The tests of the verifier on the norm of `z` and the number of hints. -/
def Short (sig : Sig) : Prop := size (centred sig.z) < 524288 - 196 ∧ weight sig.h ≤ 55

theorem wins_short {S : Signer} (consent) (a : Rho × Mat) (out : Bytes × Core.Salt × Sig) (st : Core.State S) :
    Leaves (fun ok : Prop => id ok → Short out.2.2) (Core.wins consent a out st) := by
  unfold Core.wins
  split
  · exact False.elim
  · refine leaves_bind (P := fun ok => ok → Short out.2.2) ?_ fun ok h h' => h h'.1
    refine leaves_bind (P := fun ok => ok → size (centred out.2.2.z) < 524288 - 196) ?_ fun ok h h' => ⟨h h'.1, h'.2⟩
    exact leaves_seq fun _ => leaves_seq fun _ => And.left

theorem Gp_eq : (oneKey x).Gp = 1 := by simp [Setting.Gp]

/-- A uniform ring element has all coefficients under the verifier's bound with chance at most `2^-767`. -/
theorem short_rare : mean (unif (Share (oneKey x))) (fun u => ind (∀ j, (u j).valMinAbs.natAbs < 524092)) ≤ 1 / 2 ^ 767 := by
  obtain ⟨T, hT, mem⟩ : ∃ T : Finset Fq, T.card ≤ 1048183 ∧ ∀ z : Fq, z.valMinAbs.natAbs < 524092 → z ∈ T :=
    ⟨(Icc (-524091 : ℤ) 524091).image Int.cast, card_image_le.trans (by simp), fun z _ =>
      mem_image.2 ⟨z.valMinAbs, mem_Icc.2 (by omega), ZMod.coe_valMinAbs _⟩⟩
  have hS : {u : Share (oneKey x) | ∀ j, (u j).valMinAbs.natAbs < 524092}.encard ≤ (1048183 ^ 256 : ℕ) := by
    refine (Set.encard_le_encard (t := ↑(Fintype.piFinset fun _ : Fin ((oneKey x).Gp * 256) => T)) fun u hu => ?_).trans ?_
    · exact mem_coe.2 (Fintype.mem_piFinset.2 fun j => mem _ (hu j))
    · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Gp_eq]
      exact_mod_cast Nat.pow_le_pow_left hT _
  refine (mean_unif_set _ _ hS).trans ?_
  have hc : Fintype.card (Share (oneKey x)) = 8380417 ^ 256 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Gp_eq]
  rw [hc, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have : 1048183 ^ 256 * 2 ^ 767 ≤ 8380417 ^ 256 := by decide +kernel
  exact_mod_cast this

/-- The weight of the last voter's share in the first ring element. -/
def lam (x : Fin 25 → F9) : Fq := (Lagrange.basis holders (ptq (St := oneKey x)) 12).eval (slotq (St := oneKey x) 0)
theorem lam_ne : lam x ≠ 0 := by
  have h : (oneKey x).N + (oneKey x).ν < Common.q := show 25 + 5 < 8380417 by norm_num
  rw [lam, Lagrange.basis, Polynomial.eval_prod, prod_ne_zero_iff]
  intro p hp
  rw [HonestRun.eval_basisDivisor]
  exact div_ne_zero (sub_ne_zero.2 (HonestRun.slotq_ne_ptq h _ _))
    (sub_ne_zero.2 fun e => (mem_erase.1 hp).1 (HonestRun.ptq_injective (by omega) e).symm)

theorem assemble_last (sh : Fin 25 → Share (oneKey x)) : ∃ A : Share (oneKey x), ∀ (u : Share (oneKey x)) (j : Fin 256),
    assemble (update sh 12 u) (finProdFinEquiv (0, j)) = (A + lam x • u) (finProdFinEquiv (poly0, j)) := by
  refine ⟨fun i => ∑ p ∈ holders.erase 12, sh p i * (Lagrange.basis holders (ptq (St := oneKey x)) p).eval (slotq (St := oneKey x) 0),
    fun u j => ?_⟩
  have h12 : (12 : Fin 25) ∈ holders := by decide
  simp only [assemble, HonestRun.divNat_fpf, HonestRun.modNat_fpf, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_erase_add _ _ h12, update_self, mul_comm (lam x)]
  exact congrArg₂ (· + ·) (sum_congr rfl fun p hp => by rw [update_of_ne (mem_erase.1 hp).1]) rfl

theorem assemble_congr {sh sh' : Fin 25 → Share (oneKey x)} (h : ∀ p ∈ holders, sh p = sh' p) :
    assemble sh = assemble sh' := funext fun idx => by
  unfold assemble
  rw [Lagrange.interpolate_eq_of_values_eq_on _ _ fun p hp => congrFun (h p hp) _]

theorem shares_snoc (s : Seen x) (v : Fin 4 → Option (Vote3 (oneKey x))) (w : Vote3 (oneKey x)) :
    assemble (shares s (Fin.snoc (α := fun _ => Option (Vote3 (oneKey x))) v (some w))) =
      assemble (update (shares s (Fin.snoc (α := fun _ => Option (Vote3 (oneKey x))) v none)) 12 (w.ct - s.pads 4)) := by
  refine assemble_congr fun p hp => ?_
  have hp : (p : ℕ) < 13 := (mem_filter.1 hp).2
  by_cases h : p = 12
  · subst h; rw [update_self]; rfl
  · rw [update_of_ne h]
    unfold shares
    split
    · rfl
    · have h' : (p : ℕ) ≠ 12 := fun e => h (Fin.ext e)
      have e : (Fin.ofNat 5 (p - 8)) = Fin.castSucc (⟨p - 8, by omega⟩ : Fin 4) := Fin.ext (by simp; omega)
      simp only [e, Fin.snoc_castSucc]

theorem last_rare (s : Seen x) (v : Fin 4 → Option (Vote3 (oneKey x))) :
    ∃ G : Share (oneKey x) → Prop, mean (unif (Share (oneKey x))) (fun ct => ind (G ct)) ≤ 1 / 2 ^ 767 ∧
      ∀ last, Short (forge s (Fin.snoc (α := fun _ => Option (Vote3 (oneKey x))) v last)).sig → ∃ w, last = some w ∧ G w.ct := by
  obtain ⟨A, hA⟩ := assemble_last (shares s (Fin.snoc (α := fun _ => Option (Vote3 (oneKey x))) v none))
  refine ⟨fun ct => ∀ j, ((A + lam x • (ct - s.pads 4)) j).valMinAbs.natAbs < 524092, ?_, fun last h => ?_⟩
  · let e : Share (oneKey x) ≃ Share (oneKey x) :=
      ((Equiv.subRight (s.pads 4)).trans (Equiv.smulRight (lam_ne (x := x)))).trans (Equiv.addLeft A)
    exact (mean_unif_equiv e fun u => ind (∀ j, (u j).valMinAbs.natAbs < 524092)).le.trans short_rare
  · cases last with
    | none =>
      have : (forge s (Fin.snoc (α := fun _ => Option (Vote3 (oneKey x))) v none)).sig.h = fun _ => true :=
        funext fun _ => decide_eq_true ⟨Fin.last 4, Fin.snoc_last ..⟩
      have := this ▸ h.2
      simp [weight] at this
    | some w =>
      refine ⟨w, rfl, fun j => ?_⟩
      have := (size_lt_iff (by norm_num)).1 h.1 (finProdFinEquiv (0, j.modNat))
      simp only [forge, centred, shares_snoc, hA] at this
      have e : finProdFinEquiv (poly0, j.modNat) = j := by
        rw [← HonestRun.fpf_eta j, HonestRun.modNat_fpf]
        exact congrArg (fun i => finProdFinEquiv (i, j.modNat)) (Fin.ext (Nat.lt_one_iff.1 (Gp_eq (x := x) ▸ j.divNat.isLt)).symm)
      rwa [e] at this

theorem prepare_calls (o : Move (oneKey x) → Bool) {h g v : ℕ} (hh : ∀ y, (askH y : Pg x Out).Calls o h)
    (hg : ∀ z, (askG z : Pg x _).Calls o g) (hn : ∀ i, (call (Move.notarize i 0 M0) : Pg x _).Calls o v)
    (h0 : o (.key 0 0 0) = false ∧ o (.table 0 fun _ => 0) = false ∧ o (.deal 0 0) = false ∧
      ∀ i, o (.entry i 0 [] ents) = false) (a : Rho × Mat) : (prepare a).Calls o (4 * h + 33 * g + 9 * v) := by
  unfold prepare
  refine .bind_le (b := 4 * h + 33 * g + 9 * v) (.call_zero h0.1 0) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 33 * g + 9 * v) (.call_zero h0.2.1 0) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 33 * g + 9 * v) (.call_zero h0.2.2.1 0) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 33 * g + 9 * v) (.each fun _ => .call_zero (h0.2.2.2 _) 0) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 33 * g) (.each fun _ => hn _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 32 * g) (hg _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 31 * g) (hg _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 6 * g) (.each fun _ => hg _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h + 5 * g) (hg _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * h) (.each fun _ => hg _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 2 * h) (.digest hh _ _) (fun _ => ?_) (by omega)
  exact .bind_le (b := 0) (.challengeOf hh _ _) (fun _ => .pure _ _) (by omega)
theorem prepare_final (a : Rho × Mat) : (prepare (x := x) a).Calls isFinal 0 :=
  prepare_calls isFinal (h := 0) (g := 0) (v := 0) (fun _ => .call_zero rfl _) (fun _ => .call_zero rfl _)
    (fun _ => .call_zero rfl _) ⟨rfl, rfl, rfl, fun _ => rfl⟩ a

theorem core_rare (consent) : Core.chance still consent (toCore 0 (opener x)) ≤ 1 / 2 ^ 767 := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((law_le_worst _ _).trans (le_of_le_of_eq ?_
    (show (1 : ℝ≥0∞) / 2 ^ 767 = _ by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat])))
  refine worst_seq_le fun a => worst_seq_le fun s => ?_
  refine (worst_then (E' := fun r => Short r.1.2.2) _ fun r => wins_short consent a r.1 r.2).trans ?_
  refine (worst_serve (fun out : Bytes × Core.Salt × Sig => Short out.2.2) _ _ _).trans ?_
  refine (worst_then (E' := fun r => Short r.1.1.sig) _ fun r => id).trans ?_
  refine (worst_serve (fun r : Forgery × State (oneKey x) × Extra (oneKey x) => Short r.1.sig) _ _ _).trans ?_
  simp only [opener, each_snoc (n := 4), serve_seq, serve_call, serve_pure, LawfulMonad.bind_assoc, pure_bind]
  have hD : (oneKey x).D = 9 := rfl
  refine worst_bind_le (closed_serve a 0 _ (prepare_final a) (k := 0) (by omega) _
    ⟨fun _ => rfl, ∅, le_rfl, fun _ _ _ => rfl⟩) fun r hr => ?_
  refine worst_bind_le (closed_serve a 0 _ (n := 4 * 1) ?_ (by omega) _ hr) fun r' hr' => ?_
  · exact Prog.Calls.each fun _ => Prog.Calls.call_one _
  obtain ⟨G, hG, h⟩ := last_rare r.1 r'.1
  refine (worst_then (E' := fun r => ∃ w, r.1 = some w ∧ G w.ct) _ fun r'' => ?_).trans
    ((worst_final a _ (Nat.zero_div _) M0 _ _ _ r'.2 (hr'.1 0) G).trans hG)
  exact h r''.1
end Core

/-! ## Proofs: the forger wins when both keys are 0 -/
section Real
open scoped ENNReal
open HonestPlay (Holds)
open ShortLived.Witness (fixed_bind fixed_pure fixed_sample fixed_call fixed_map muAt fixed_recompute fixed_digest)
variable {x : Fin 25 → F9}

theorem holds_each {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (m : Q) → σ → Prog Z V (R m × σ))
    {n : ℕ} (f : Fin n → Prog Q R α) (I : ℕ → σ → Prop) (P : Fin n → α → Prop)
    (hs : ∀ (u : Fin n) s, I u s → Holds g ((f u).serve h s) fun r => P u r.1 ∧ I (u + 1) r.2) (s : σ) (h0 : I 0 s) :
    Holds g ((each n f).serve h s) fun r => (∀ u, P u (r.1 u)) ∧ I n r.2 := by
  induction n generalizing I s with
  | zero => exact Holds.pure ⟨fun u => u.elim0, h0⟩
  | succ n ih =>
    rw [each_succ, serve_seq]
    refine Holds.bind (hs 0 s h0) fun r hr => ?_
    rw [serve_seq]
    refine Holds.bind (ih (fun i => f i.succ) (fun k => I (k + 1)) (fun u => P u.succ) (fun u s => hs u.succ s) r.2 hr.2)
      fun r' hr' => Holds.pure ⟨Fin.cases hr.1 hr'.1, hr'.2⟩
theorem holds_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (l : PMF α) :
    Holds g (sample l : Prog Z V α) (· ∈ l.support) := fun _ h => by rwa [fixed_sample] at h
theorem holds_any {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) : Holds g p fun _ => True :=
  fun _ _ => trivial

/-- Under the fixed functions `g`, the result of `p` meets `P` with chance at least `c`. -/
def AtLeast {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (c : ℝ≥0∞) (p : Prog Z V α) (P : α → Prop) : Prop :=
  c ≤ mean (fixed g p) fun r => ind (P r)
section
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {c : ℝ≥0∞} {p : Prog Z V α} {f : α → Prog Z V β}
  {P : α → Prop} {P' : β → Prop}
theorem AtLeast.after (hp : Holds g p P) (hf : ∀ a, P a → AtLeast g c (f a) P') : AtLeast g c (p >>= f) P' := by
  rw [AtLeast, fixed_bind, mean_bind]
  exact le_mean _ fun a ha => hf a (hp a ha)
theorem AtLeast.then (hp : AtLeast g c p P) (hf : ∀ a, P a → Holds g (f a) P') : AtLeast g c (p >>= f) P' := by
  rw [AtLeast, fixed_bind, mean_bind]
  refine le_trans hp (mean_mono _ fun a _ => ?_)
  by_cases h : P a
  · exact le_mean _ fun b hb => (ind_le_one _).trans (ind_pos (hf a h b hb)).ge
  · exact (ind_neg h).le.trans zero_le
theorem AtLeast.sample {l : PMF α} (h : c ≤ mean l fun a => ind (P a)) : AtLeast g c (sample l : Prog Z V α) P := by
  rwa [AtLeast, fixed_sample]
end

/-- An additive map onto `W` sends a uniform value to 0 with chance `1/|W|`. -/
theorem zero_of_onto {V W : Type} [AddGroup V] [AddGroup W] [Fintype V] [Fintype W] (φ : V →+ W) (h : Surjective φ) :
    (Fintype.card W : ℝ≥0∞)⁻¹ ≤ mean (unif V) fun v => ind (φ v = 0) := by
  have e (w : W) : mean (unif V) (fun v => ind (φ v = w)) = mean (unif V) fun v => ind (φ v = 0) := by
    obtain ⟨u, rfl⟩ := h w
    rw [← mean_unif_equiv (Equiv.addRight u)]
    simp
  have := mean_ind_exists_le univ (unif V) fun w v => φ v = w
  simp only [mem_univ, true_and, exists_eq', ind_true, mean_const, e, sum_const, card_univ, nsmul_eq_mul] at this
  rwa [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]

/-! ### The sampler's values are short, so a response on the nonce 0 passes -/
theorem value_short (ws : List ℕ) : ∀ v ∈ (ShortLived.Draw.value ws).support, v.natAbs ≤ 143 * ws.sum := by
  have b : ∀ a ∈ ShortLived.Draw.base.support, a.natAbs ≤ 143 := fun a ha => by
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    have : ShortLived.Draw.size (ShortLived.Draw.num v / 2) ≤ 143 := (List.length_filter_le _ _).trans (by simp)
    unfold ShortLived.Draw.signed; split <;> omega
  suffices h : ∀ (p : PMF ℤ) (B : ℕ), (∀ v ∈ p.support, v.natAbs ≤ B) → ∀ v ∈ (ws.foldl (fun p (w : ℕ) => do
      let v ← p; let a ← ShortLived.Draw.base; pure (v + w * a)) p).support, v.natAbs ≤ B + 143 * ws.sum from
    fun v hv => (h (pure 0) 0 (fun v hv => by rw [(PMF.mem_support_pure_iff ..).1 hv]; rfl) v hv).trans (zero_add _).le
  induction ws with
  | nil => exact fun _ _ h => h
  | cons w ws ih =>
    intro p B h v hv
    refine (ih _ (B + 143 * w) (fun u hu => ?_) v hv).trans (by simp only [List.sum_cons]; omega)
    obtain ⟨u, hu, h'⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨a, ha, h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
    rw [(PMF.mem_support_pure_iff ..).1 h']
    refine (Int.natAbs_add_le _ _).trans (add_le_add (h u hu) ?_)
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul_right _ (b a ha)
theorem mem_each {n : ℕ} {α : Type} {p : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n p).support) (i : Fin n) :
    v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact prod_ne_zero_iff.1 h i (mem_univ i)
theorem share_short {s : Pair} (h : s ∈ still.share.support) : size s.1 ≤ 1144 ∧ size s.2 ≤ 572 := by
  obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rw [(PMF.mem_support_pure_iff ..).1 h]
  exact ⟨size_le_iff.2 fun i => value_short [1, 7] _ (mem_each hu i), size_le_iff.2 fun i => value_short [1, 3] _ (mem_each hv i)⟩

theorem w1At_still (a : Rho × Mat) {s : Pair} (h : size s.2 ≤ 572) (ct : Bytes) (o : Out) :
    w1At (PK.of a (Common.image a.2 s)) ⟨ct, modq (scale (sampleInBall o) s.1), fun _ => false⟩ o = 0 := by
  have e := gap_of_response a.2 (sampleInBall o) 0 s
  simp only [image_zero, Prod.fst_zero, Prod.snd_zero, zero_add, zero_sub] at e
  have h1 := size_challenge_low o (Common.image a.2 s)
  have h2 := (size_centred_modq _).trans (size_scale_challenge_int o h)
  have h3 := size_sub (modq (scale (sampleInBall o) s.2)) (scale (sampleInBall o) (modq (low (Common.image a.2 s))))
  rw [← e, size_neg] at h3
  have l0 : lowBits (0 : Vec 6 Fq) = 0 := by funext i; simp [lowBits_form, decompose_form, modpm, q]
  have k0 : highBits (0 : Vec 6 Fq) = 0 := by funext i; simp [highBits_form, useHint_form, decompose_form, modpm, q]
  have := highBits_stable (w := 0) (s := a.2.app (modq (scale (sampleInBall o) s.1)) -
    scale (sampleInBall o) (scaleUp (high (Common.image a.2 s)))) (by rw [l0, size_zero]; omega)
  rw [zero_add, k0, highBits_fun] at this
  exact this

variable (g : (z : Point (oneKey x)) → z.Ans) (a : Rho × Mat)
/-! ### The values that the hash functions fix -/
def tab0 : Dig := g (.g (.table [] ents))
def dig0 : Dig := g (.g (.digest (List.ofFn (tab0 g) ++ M0)))
def α0 : Fin 2 → (oneKey x).F := g (.g (.mult (dig0 g)))
def chk0 (j : Fin 25) : Fin 32 → Fin 256 := g (.g (.check (dig0 g) j 0))
def salt0 : Core.Salt := g (.g (.salt (dig0 g) 0))
def pad0 (j : Fin 25) : Share (oneKey x) := g (.g (.pad (dig0 g) j 0))
def ct0 (t : Vec 6 Fq) : Bytes :=
  take 48 (g (.h (muAt (fun y => g (.h y)) (PK.of a t) (Core.formatted (salt0 g) M0) ++ w1Encode 0)))
def c0 (t : Vec 6 Fq) : Fin 256 → ℤ := sampleInBall (g (.h (ct0 g a t)))
def seen0 (k : Key (oneKey x)) (nc : (oneKey x).C → Share (oneKey x)) : Seen x :=
  ⟨k.coins, nc, chk0 g, salt0 g, fun u => pad0 g (voter (u.castLE (by omega))), ct0 g a k.t, c0 g a k.t⟩

theorem accepts_still {s : Pair} (h : size s.1 ≤ 1144 ∧ size s.2 ≤ 572) :
    fixed g (accepts hashH 55 (PK.of a (Common.image a.2 s)) (Core.formatted (salt0 g) M0)
      ⟨ct0 g a (Common.image a.2 s), modq (scale (c0 g a (Common.image a.2 s)) s.1), fun _ => false⟩) = .pure True := by
  have e : ∀ y, fixed g (hashH y : O (oneKey x) Out) = .pure (g (.h y)) := fun _ => rfl
  have z := (size_centred_modq _).trans (size_scale_challenge_int (g (.h (ct0 g a (Common.image a.2 s)))) h.1)
  simp only [accepts, verify, fixed_bind, fixed_recompute e, e, PMF.pure_bind, fixed_pure]
  have w := w1At_still a h.2 (ct0 g a (Common.image a.2 s)) (g (.h (ct0 g a (Common.image a.2 s))))
  exact congrArg PMF.pure (eq_true ⟨⟨z.trans_lt (by norm_num), congrArg (fun w => take 48 (g (.h (muAt (fun y => g (.h y))
    (PK.of a (Common.image a.2 s)) (Core.formatted (salt0 g) M0) ++ w1Encode w)))) w.symm⟩, by simp [weight]⟩)

/-! ### The run -/
/-- The first `n` voters hold the record `val`, and no other party holds one. -/
def Upto {β : Type} (n : ℕ) (w : Fin 25 → ℕ → Option β) (val : Fin 25 → β) : Prop :=
  ∀ i : Fin 25, w i 0 = if 8 ≤ (i : ℕ) ∧ (i : ℕ) < 8 + n then some (val i) else none
theorem Upto.has {β : Type} {n : ℕ} {w : Fin 25 → ℕ → Option β} {val : Fin 25 → β} (h : Upto n w val) {i : Fin 25}
    (h1 : 8 ≤ (i : ℕ)) (h2 : (i : ℕ) < 8 + n) : w i 0 = some (val i) := by rw [h, if_pos ⟨h1, h2⟩]
theorem Upto.free {β : Type} {u : Fin 9} {w : Fin 25 → ℕ → Option β} {val : Fin 25 → β} (h : Upto u w val) :
    w (voter u) 0 = none := by rw [h, if_neg (by simp [voter])]
theorem Upto.next {β : Type} {u : Fin 9} {w : Fin 25 → ℕ → Option β} {val : Fin 25 → β} (h : Upto u w val) :
    Upto (u + 1) (update w (voter u) (update (w (voter u)) 0 (some (val (voter u))))) val := fun i => by
  by_cases e : i = voter u
  · subst e; rw [update_self, update_self, if_pos (by simp [voter])]
  · have : (i : ℕ) ≠ 8 + u := fun e' => e (Fin.ext e')
    rw [update_of_ne e, h]
    exact if_congr (by omega) rfl rfl

/-- The state after `ne` tables, `nn` notarize votes and `nf` finalize votes. -/
structure At (k : Key (oneKey x)) (nc : (oneKey x).C → Share (oneKey x)) (P : Fin 4 → (oneKey x).F → (oneKey x).F → (oneKey x).F) (ne nn nf : ℕ)
    (s : State (oneKey x)) : Prop where
  key : s.keys 0 = some k
  nonce : s.nonces 0 0 = some ⟨0, 0, nc⟩
  locks : s.locks 0 = some P
  tabs : Upto ne s.tabs fun _ => (tab0 g, ents 0)
  v1 : Upto nn s.v1 fun i => (M0, dig0 g, chk0 g i)
  v3 : Upto nf s.v3 fun _ => M0

/-- The free parts of a view's four polynomials, and the polynomials when the known part is 0. -/
abbrev Free (x : Fin 25 → F9) := Fin 4 → Fin ((oneKey x).N - 2 * (oneKey x).f) → Fin 1 → (oneKey x).F
def dealt0 (φ : Free x) : Fin 4 → (oneKey x).F → (oneKey x).F → (oneKey x).F :=
  fun j a b => poly2 (St := oneKey x) ((0 : Fin 4 → _) j) a b + Locks.shift (oneKey x).x (oneKey x).C (φ j) a b
/-- The keys of both locks are 0, as the forger takes them to be. -/
def Opens (P : Fin 4 → (oneKey x).F → (oneKey x).F → (oneKey x).F) : Prop :=
  (∀ b, firstLock P (α0 g) 0 b = 0) ∧ ∀ b, P 3 0 b = 0
/-- The place of the constant coefficient of a free part. -/
def const0 : Fin ((oneKey x).N - 2 * (oneKey x).f) := ⟨0, show 0 < 25 - 2 * 8 by omega⟩
theorem dealt0_zero (φ : Free x) (j : Fin 4) (b : (oneKey x).F) :
    dealt0 φ j 0 b = Locks.Z (oneKey x).x (oneKey x).C 0 * Locks.Z (oneKey x).x (oneKey x).C b * φ j const0 0 := by
  simp only [dealt0, poly2, Locks.shift, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  rw [sum_eq_single (const0 (x := x)) (fun l _ hl => by
    simp only [zero_pow (show (l : ℕ) ≠ 0 from fun e => hl (Fin.ext e)), mul_zero, zero_mul, sum_const_zero]) (by simp)]
  simp [const0]
theorem opens_sure (hx : x 0 = 0) (φ : Free x) : Opens g (dealt0 φ) := by
  have : Locks.Z (oneKey x).x (oneKey x).C 0 = 0 := prod_eq_zero (i := (0 : Fin 25)) (by simp) (by simp [hx])
  exact ⟨fun b => by simp only [firstLock, dealt0_zero, this, zero_mul, mul_zero, add_zero],
    fun b => by simp only [dealt0_zero, this, zero_mul]⟩
theorem opens_by_luck : (Fintype.card (F9 × F9) : ℝ≥0∞)⁻¹ ≤ mean (unif (Free x)) fun φ => ind (Opens g (dealt0 φ)) := by
  let L : Free x →+ F9 × F9 := AddMonoidHom.mk'
    (fun φ => (φ 0 const0 0 + α0 g 0 * φ 1 const0 0 + α0 g 1 * φ 2 const0 0, φ 3 const0 0)) fun φ ψ => by
      simp only [Pi.add_apply, Prod.mk_add_mk]; congr 1; ring
  refine (zero_of_onto L fun w => ⟨fun j _ _ => ![w.1, 0, 0, w.2] j, by simp [L]⟩).trans (mean_ind_mono _ fun φ _ h => ?_)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine ⟨fun b => ?_, fun b => by rw [dealt0_zero, h2, mul_zero]⟩
  simp only [firstLock, dealt0_zero]
  linear_combination Locks.Z (oneKey x).x (oneKey x).C 0 * Locks.Z (oneKey x).x (oneKey x).C b * h1

theorem voter_honest (u : Fin 9) : voter u ∉ (oneKey x).C := by simp [voter]
theorem rising : Rising (St := oneKey x) (ents 0) := by
  intro a b hab y z _ hz
  have hb : (b : ℕ) ≠ 0 := by have : (a : ℕ) < b := hab; omega
  simp [ents, hb] at hz
theorem entAt_zero : entAt (St := oneKey x) (ents 0) 0 = some (nonce0, 0) := rfl
theorem zero_div_L : 0 / (oneKey x).L = 0 := Nat.zero_div _

variable {k : Key (oneKey x)} {nc : (oneKey x).C → Share (oneKey x)} {P : Fin 4 → (oneKey x).F → (oneKey x).F → (oneKey x).F}
theorem entry_step (u : Fin 9) (s : State (oneKey x)) (h : At g k nc P u 0 0 s) :
    Holds g (step (oneKey x) a (.entry (voter u) 0 [] ents) s) fun r => True ∧ At g k nc P (u + 1) 0 0 r.2 := by
  simp only [step]
  rw [if_pos ⟨voter_honest u, by rw [h.nonce]; rfl, h.tabs.free, rising⟩]
  exact Holds.bind (Holds.call (P := fun t => t = tab0 g) rfl) fun t ht =>
    Holds.pure ⟨trivial, h.key, h.nonce, h.locks, ht ▸ h.tabs.next, h.v1, h.v3⟩

theorem notarize_step (hP : Opens g P) (u : Fin 9) (s : State (oneKey x)) (h : At g k nc P 9 u 0 s) :
    Holds g (step (oneKey x) a (.notarize (voter u) 0 M0) s) fun r => True ∧ At g k nc P 9 (u + 1) 0 r.2 := by
  simp only [step, zero_div_L, h.locks, h.tabs.has (i := voter u) (Nat.le_add_right _ _) (Nat.add_lt_add_left u.2 8)]
  rw [if_pos ⟨voter_honest u, rfl, h.v1.free, rfl⟩]
  refine Holds.bind (Holds.call (P := fun d => d = dig0 g) rfl) fun d hd => ?_
  subst hd
  refine Holds.bind (Holds.call (P := fun d => d = α0 g) rfl) fun d hd => ?_
  subst hd
  refine Holds.bind (holds_any g _) fun _ _ => ?_
  refine Holds.bind (Holds.call (P := fun c => c = chk0 g (voter u)) 
    (congrArg (fun v => g (.g (.check (dig0 g) (voter u) v))) (hP.1 _)))
    fun c hc => ?_
  subst hc
  exact Holds.pure ⟨trivial, h.key, h.nonce, h.locks, h.tabs, h.v1.next, h.v3⟩

theorem passes_holds (nf : ℕ) (s : State (oneKey x)) (h : At g k nc P 9 9 nf s) :
    Holds g (passes s 0 M0 (dig0 g) 0 listed (chk0 g)) fun ok => ok := by
  unfold passes
  refine Holds.bind (P := fun ok => ∀ j, ok j) ?_ fun ok hok => Holds.pure ⟨show listed.card = 17 by decide, fun j _ => hok j,
    fun j hj hC => h.v1.has (by simpa using hC) (mem_filter.1 hj).2⟩
  refine Holds.of_fixed (HonestPlay.fixed_each' g (v := fun j => chk0 g j =
    g (.g (.check (dig0 g) j (Locks.evalRow (0 : Fin (8 + 1) → F9) (x j))))) fun j => rfl) fun j => ?_
  rw [show Locks.evalRow (0 : Fin (8 + 1) → F9) (x j) = 0 from sum_eq_zero fun _ _ => zero_mul _]; rfl

/-- The share of the response that party `i` holds. -/
def share0 (k : Key (oneKey x)) (nc : (oneKey x).C → Share (oneKey x)) (i : Fin 25) : Share (oneKey x) :=
  rot 0 (shareOf (modq (0 : Pair).1) nc i) + scale (c0 g a k.t) (rot k.r (shareOf (modq k.s.1) k.coins i))

theorem finalize_step (hP : Opens g P) (u : Fin 9) (s : State (oneKey x)) (h : At g k nc P 9 9 u s) :
    Holds g (step (oneKey x) a (.finalize (voter u) 0 M0 0 listed (chk0 g)) s) fun r =>
      (∃ w, r.1 = some w ∧ w.ct = share0 g a k nc (voter u) + pad0 g (voter u)) ∧ At g k nc P 9 9 (u + 1) r.2 := by
  have e : ∀ y, fixed g (hashH y : O (oneKey x) Out) = .pure (g (.h y)) := fun _ => rfl
  simp only [step, zero_div_L, h.locks, h.key, h.tabs.has (i := voter u) (Nat.le_add_right _ _) (Nat.add_lt_add_left u.2 8), entAt_zero,
    show ((nonce0 : Fin (oneKey x).L) : ℕ) = 0 from rfl, h.nonce]
  rw [if_pos ⟨voter_honest u, rfl, h.v3.free⟩]
  refine Holds.bind (Holds.call (P := fun d => d = dig0 g) rfl) fun d hd => ?_
  subst hd
  refine Holds.bind (passes_holds g u s h) fun ok hok => ?_
  rw [if_pos hok]
  refine Holds.bind (Holds.call (P := fun d => d = salt0 g) rfl) fun d hd => ?_
  subst hd
  refine Holds.bind (Holds.of_fixed (fixed_digest e _ _) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (Holds.of_fixed (a := (ct0 g a k.t, c0 g a k.t))
    (by simp only [challengeOf, fixed_bind, e, PMF.pure_bind, fixed_pure, c0, ct0]) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (holds_any g _) fun _ _ => Holds.bind (holds_any g _) fun _ _ => ?_
  refine Holds.bind (Holds.call (P := fun d => d = pad0 g (voter u))
    (congrArg (fun v => g (.g (.pad (dig0 g) (voter u) v))) (hP.2 _))) fun d hd => ?_
  subst hd
  exact Holds.pure ⟨⟨_, rfl, by simp only [share0]⟩, h.key, h.nonce, h.locks, h.tabs, h.v1, h.v3.next⟩

theorem serve_G (z : GIn (oneKey x)) (s : State (oneKey x)) :
    fixed g ((askG z).serve (step (oneKey x) a) s) = .pure (g (.g z), s) := rfl
theorem serve_H (y : Bytes) (s : State (oneKey x)) :
    fixed g ((askH y).serve (step (oneKey x) a) s) = .pure (g (.h y), s) := rfl
theorem serve_digest (pk : PK) (m : Bytes) (s : State (oneKey x)) :
    fixed g ((digest askH pk m).serve (step (oneKey x) a) s) = .pure (muAt (fun y => g (.h y)) pk m, s) := by
  simp only [digest, serve_seq, serve_pure, fixed_bind, serve_H, PMF.pure_bind, fixed_pure, muAt]
theorem serve_challenge (t : Vec 6 Fq) (s : State (oneKey x)) :
    fixed g ((challengeOf askH (muAt (fun y => g (.h y)) (PK.of a t) (Core.formatted (salt0 g) M0)) 0).serve
      (step (oneKey x) a) s) = .pure ((ct0 g a t, c0 g a t), s) := by
  simp only [challengeOf, serve_seq, serve_pure, fixed_bind, serve_H, PMF.pure_bind, fixed_pure, ct0, c0]
theorem serve_eachG {n : ℕ} {β : Type} (f : Fin n → Pg x β) (v : Fin n → β) (s : State (oneKey x))
    (h : ∀ i, fixed g ((f i).serve (step (oneKey x) a) s) = .pure (v i, s)) :
    Holds g ((each n f).serve (step (oneKey x) a) s) fun r => r = (v, s) :=
  Holds.mono (holds_each g _ f (fun _ s' => s' = s) (fun i y => y = v i)
    (fun u _ hs => Holds.of_fixed (hs ▸ h u) ⟨rfl, hs⟩) s rfl) fun _ hr => Prod.ext (funext hr.1) hr.2

theorem prepare_run {c : ℝ≥0∞} (hc : c ≤ mean (unif (Free x)) fun φ => ind (Opens g (dealt0 φ))) :
    AtLeast g c ((prepare a).serve (step (oneKey x) a) .empty) fun r => ∃ k nc P,
      (k.r = 0 ∧ k.t = Common.image a.2 k.s ∧ k.s ∈ still.share.support) ∧ Opens g P ∧ r.1 = seen0 g a k nc ∧
      At g k nc P 9 9 0 r.2 := by
  have u0 {β : Type} (val : Fin 25 → β) : Upto 0 (fun _ _ => none) val := fun i => (if_neg (by omega)).symm
  simp only [prepare, serve_seq, serve_call, step]
  rw [if_pos ⟨Nat.one_pos, rfl⟩]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine .after (holds_sample g _) fun sh hsh => .after (holds_any g _) fun kc _ => ?_
  rw [if_pos ⟨by simp, fun _ => rfl⟩]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine .after (holds_sample g _) fun ys hys => .after (holds_any g _) fun ncs _ => ?_
  rw [if_pos (show State.empty.locks 0 = none from rfl)]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine .then (.sample hc) fun φ hP => ?_
  have y0 : ys nonce0 = 0 := (PMF.mem_support_pure_iff ..).1 (mem_each hys _)
  have hL : 0 < (oneKey x).L := (nonce0 (x := x)).2
  set k : Key (oneKey x) := ⟨sh, 0, Common.image a.2 (ShortLived.rotP 0 sh) + 0, kc⟩
  set P := dealt0 φ
  refine Holds.bind (holds_each g _ _ (fun n => At g k (ncs nonce0) P n 0 0) (fun _ _ => True)
    (fun u s h => by rw [serve_call]; exact entry_step g a u s h) _
    ⟨by simp only [update_self], by simp only [update_self, dif_pos hL]; rw [← y0]; rfl, by simp only [update_self]; rfl, u0 _, u0 _, u0 _⟩) fun r hr => ?_
  refine Holds.bind (holds_each g _ _ (fun n => At g k (ncs nonce0) P 9 n 0) (fun _ _ => True)
    (fun u s h => by rw [serve_call]; exact notarize_step g a hP u s h) _ hr.2) fun r hr => ?_
  refine Holds.bind (Holds.of_fixed (serve_G g a _ _) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (Holds.of_fixed (serve_G g a _ _) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (serve_eachG g a _ (chk0 g) _ fun _ => rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (Holds.of_fixed (serve_G g a _ _) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (serve_eachG g a _ (fun u => pad0 g (voter (u.castLE (by omega)))) _ fun _ => rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (Holds.of_fixed (serve_digest g a _ _ _) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  refine Holds.bind (Holds.of_fixed (serve_challenge g a k.t _) (P := fun m => m = _) rfl) fun m hm => ?_
  subst hm
  exact Holds.pure ⟨k, _, P, ⟨rfl, by simp [k, ShortLived.rotP, rot_zero], hsh⟩, hP,
    by simp only [seen0, Option.elim_some, k]; rfl, hr.2⟩

theorem shareOf_corrupt {St : Setting} (h : St.N + St.ν < Common.q) (v : Vec 5 Fq) (coins : St.C → Share St) (c : St.C) :
    shareOf v coins c.1 = coins c := funext fun idx => by
  rw [HonestRun.shareOf_eq_eval h, HonestRun.sharePoly, show ptq c.1 = HonestRun.bpt (Sum.inr c) from rfl,
    Lagrange.eval_interpolate_at_node _ (HonestRun.bpt_injective h).injOn (mem_univ _)]
  rfl

theorem assembled (hr : k.r = 0) (votes : Fin 5 → Option (Vote3 (oneKey x)))
    (hv : ∀ u : Fin 5, ∃ w, votes u = some w ∧ w.ct = share0 g a k nc (voter (u.castLE (by omega))) +
      pad0 g (voter (u.castLE (by omega)))) :
    assemble (shares (seen0 g a k nc) votes) = modq (scale (c0 g a k.t) k.s.1) := by
  have h : (oneKey x).N + (oneKey x).ν < Common.q := show 25 + 5 < 8380417 by norm_num
  funext idx
  have := HonestRun.assemble_response h (0 : Pair).1 k.s.1 0 k.r (c0 g a k.t) nc k.coins holders
    (show holders.card = 5 + (univ.filter fun i : Fin 25 => (i : ℕ) < 8).card by decide)
    (finProdFinEquiv (poly0, idx.modNat)) idx.divNat
  rw [assemble_congr (sh' := share0 g a k nc) fun p hp => ?_]
  · refine this.trans ?_
    simp only [slotVal, poly0, HonestRun.divNat_fpf, HonestRun.modNat_fpf, hr, rot_zero, Prod.fst_zero, zero_add, zero_mul, Fin.is_lt, dif_pos,
      Fin.eta, HonestRun.fpf_eta]
  · have hp : (p : ℕ) < 13 := (mem_filter.1 hp).2
    unfold shares
    split
    · rename_i hC
      simp only [share0, hr, rot_zero, shareOf_corrupt h _ _ ⟨p, hC⟩, seen0]
    · rename_i hC
      have h8 : 8 ≤ (p : ℕ) := by simpa using hC
      obtain ⟨w, hw, hct⟩ := hv (.ofNat 5 (p - 8))
      have e : voter ((Fin.ofNat 5 (p - 8)).castLE (by omega)) = p := Fin.ext (by simp [voter]; omega)
      simp only [hw, Option.elim_some, hct, seen0, e, add_sub_cancel_right]

theorem opener_run {c : ℝ≥0∞} (hc : c ≤ mean (unif (Free x)) fun φ => ind (Opens g (dealt0 φ))) :
    AtLeast g c (game (oneKey x) fewFinal (opener x)) id := by
  simp only [game, opener, serve_seq, serve_pure, LawfulMonad.bind_assoc, pure_bind]
  refine .after (holds_any g _) fun a _ => .then (prepare_run g a hc) fun r ⟨k, nc, P, hk, hP, hs, h⟩ => ?_
  rw [hs]
  refine Holds.bind (holds_each g _ _ (fun n => At g k nc P 9 9 n) (fun u r => ∃ w, r = some w ∧
      w.ct = share0 g a k nc (voter (u.castLE (by omega))) + pad0 g (voter (u.castLE (by omega))))
    (fun u s h => by rw [serve_call]; exact finalize_step g a hP (u.castLE (by omega)) s h) _ h) fun r' hr' => ?_
  have hh : (fun _ : Fin (6 * 256) => decide (∃ u, r'.1 u = none)) = fun _ => false :=
    funext fun _ => decide_eq_false fun ⟨u, hu⟩ => by obtain ⟨w, hw, -⟩ := hr'.1 u; simp [hw] at hu
  simp only [valid, forge, hr'.2.key, assembled g a hk.1 r'.1 hr'.1, hh, LawfulMonad.bind_assoc, pure_bind]
  simp only [seen0, hk.2.1]
  refine Holds.bind (Holds.of_fixed (accepts_still g a (share_short hk.2.2)) (P := fun b => b) trivial) fun ok hok =>
    Holds.pure ⟨⟨Nat.one_pos, Nat.zero_div _, hok⟩, ?_⟩
  refine lt_of_le_of_lt (card_le_card (t := univ.filter fun i : Fin 25 => 8 ≤ (i : ℕ) ∧ (i : ℕ) < 13) fun i hi => ?_)
    (show _ < 9 by decide)
  have := (mem_filter.1 hi).2.2
  rw [show (oneKey x).view M0 = 0 from rfl, hr'.2.v3] at this
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hn
  rw [if_neg hn] at this
  exact absurd this (by simp)

theorem opener_chance {c : ℝ≥0∞} (hc : ∀ g, c ≤ mean (unif (Free x)) fun φ => ind (Opens g (dealt0 φ))) :
    c ≤ lazy Point.law (game (oneKey x) fewFinal (opener x)) (fun _ => none) True :=
  (mean_const _ c).ge.trans ((averaged _ Unit Prop _ Point.law (.ret ()) _ (fun _ => c) ind fun g =>
    (mean_const (fixed g (.ret ())) c).le.trans (opener_run g (hc g))).trans (mean_ind_true _).le)

theorem opener_wins (hx : x 0 = 0) : chance (oneKey x) fewFinal (opener x) = 1 :=
  congrArg ENNReal.toReal (le_antisymm (PMF.coe_le_one _ _)
    (opener_chance fun g => le_mean _ fun φ _ => (ind_pos (opens_sure g hx φ)).ge))

theorem opener_lucky : 1 / 2 ^ 414 ≤ chance (oneKey x) fewFinal (opener x) := by
  refine le_trans ?_ (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (opener_chance fun g => opens_by_luck g))
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul, card_F9]
  norm_num
end Real

/-! ## Proofs: the claims -/
section Claims
variable {x : Fin 25 → F9}
open Prog.Calls (call_zero call_one)

theorem opener_calls (o : Move (oneKey x) → Bool) {h g v : ℕ} (hh : ∀ y, (askH y : Pg x Out).Calls o h)
    (hg : ∀ z, (askG z : Pg x _).Calls o g) (hn : ∀ i, (call (Move.notarize i 0 M0) : Pg x _).Calls o v)
    (hf : ∀ i c, (call (Move.finalize i 0 M0 0 listed c) : Pg x _).Calls o v)
    (h0 : o (.key 0 0 0) = false ∧ o (.table 0 fun _ => 0) = false ∧ o (.deal 0 0) = false ∧
      ∀ i, o (.entry i 0 [] ents) = false) (a : Rho × Mat) : (opener x a).Calls o (4 * h + 33 * g + 14 * v) := by
  unfold opener
  refine .bind_le (b := 5 * v) (prepare_calls o hh hg hn h0 a) (fun _ => ?_) (by omega)
  exact .bind_le (b := 0) (.each fun _ => hf _ _) (fun _ => .pure _ _) (by omega)

theorem counts (a : Rho × Mat) :
    (opener x a).Calls Move.isH 4 ∧ (opener x a).Calls Move.isG 33 ∧ (opener x a).Calls Move.isVote 14 :=
  ⟨opener_calls _ (h := 1) (g := 0) (v := 0) (fun _ => call_one _) (fun _ => call_zero rfl _) (fun _ => call_zero rfl _)
      (fun _ _ => call_zero rfl _) ⟨rfl, rfl, rfl, fun _ => rfl⟩ a,
    opener_calls _ (h := 0) (g := 1) (v := 0) (fun _ => call_zero rfl _) (fun _ => call_one _) (fun _ => call_zero rfl _)
      (fun _ _ => call_zero rfl _) ⟨rfl, rfl, rfl, fun _ => rfl⟩ a,
    opener_calls _ (h := 0) (g := 0) (v := 1) (fun _ => call_zero rfl _) (fun _ => call_zero rfl _) (fun _ => call_one _)
      (fun _ _ => call_one _) ⟨rfl, rfl, rfl, fun _ => rfl⟩ a⟩

theorem loss_opener : lockLoss (oneKey x) (gCalls (oneKey x) 33 14) ≤ 1 / 2 ^ 195 := by
  refine (loss_le _ _ _ _ (show 870 ≤ 2 ^ 200 by norm_num)).trans ?_
  show ((870 : ℕ) : ℝ) / 2 ^ 205 ≤ _
  norm_num

/-- The right side of the claim at the forger, whatever the points. -/
theorem right_side : ∑ κ ∈ range (oneKey x).U, Core.chance (oneKey x).S Core.consentAnswer (toCore κ (opener x)) +
    lockLoss (oneKey x) (gCalls (oneKey x) 33 14) ≤ 1 / 2 ^ 194 := by
  rw [show range (oneKey x).U = {0} from rfl, sum_singleton]
  exact (add_le_add (core_rare _) loss_opener).trans (by norm_num)

theorem xZero_zero : xZero 0 = 0 := by simp [xZero, xDesign]
theorem anyPoints_zero : ValidAnyPoints (oneKey xZero) := by
  obtain ⟨h1, h2, h3, -, h⟩ := valid_of 1 still (show 1 ≤ 1024 by norm_num)
  exact ⟨h1, h2, fun i j e => h3 (sub_left_injective e), h⟩

theorem openLocksForge : OpenLocksForge := by
  refine ⟨fun St => ⟨fun ⟨h1, h2, h3, h4, h⟩ => ⟨⟨h1, h2, h3, h⟩, h4⟩, fun ⟨⟨h1, h2, h3, h⟩, h4⟩ => ⟨h1, h2, h3, h4, h⟩⟩,
    anyPoints_zero, fun _ => counts, opener_wins xZero_zero, core_rare _, loss_opener, fun h => ?_⟩
  have := (h _ (opener xZero) 33 14 anyPoints_zero (fun a => (counts a).2.1) fun a => (counts a).2.2).trans right_side
  rw [opener_wins xZero_zero] at this
  norm_num at this

theorem locksInPlace : LocksInPlace := by
  have hv := valid_of 1 still (show 1 ≤ 1024 by norm_num)
  refine ⟨hv, fun h => (h _ (opener xDesign) 33 14 hv (fun a => (counts a).2.1) fun a => (counts a).2.2).trans right_side,
    opener_lucky, core_rare _, fun h => ?_⟩
  have := h _ (opener xDesign) 33 14 hv (fun a => (counts a).2.1) fun a => (counts a).2.2
  rw [show range (oneKey xDesign).U = {0} from rfl, sum_singleton] at this
  have := opener_lucky.trans (this.trans (core_rare _))
  norm_num at this
end Claims
end Freshet.Witness.NoLock
