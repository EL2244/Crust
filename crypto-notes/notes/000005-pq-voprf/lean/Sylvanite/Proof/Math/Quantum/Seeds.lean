import Sylvanite.Spec.Math.Quantum.Seeds
import Sylvanite.Proof.Math.Quantum.SeedCC
import Sylvanite.Proof.Math.Protocol.Bytes.Seeds
import Sylvanite.Spec.Bridge
/-! The tapes that KeyGen and Blind derive from their seeds, against quantum adversaries. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy Suite Seeds Seeding
variable {Q Sd : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β : Type} {M : Reg Q}

theorem hon_bind (c : Comp Q R α) (k : α → Comp Q R β) :
    hon (M := M) (c >>= k) = hon c >>= fun a => hon (k a) := by
  simp only [hon, inGame, reads, subst_bind]

theorem hon_coin (p : PMF α) : hon (M := M) (R := R) (coin p) = coin p := rfl

theorem hon_forFin {n : ℕ} (c : Fin n → Comp Q R α) :
    hon (M := M) (forFin c) = forFin fun i => hon (c i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [forFin_succ, hon_bind, ih]; rfl

open Classical in
/-- Counts the inputs in `rel`. -/
noncomputable def wIn (rel : Q → Prop) (q : Q) : ℕ := if rel q then 1 else 0

open Classical in
theorem cost_hon (rel : Q → Prop) {c : Comp Q R α} {n : ℕ}
    (h : c.Cost (wIn rel) n) : (hon (M := M) c).Cost (wq rel) n :=
  Cost.subst (w := fun | .ask q => if rel q then 1 else 0 | .prog q _ => if rel q then 1 else 0)
    (fun x => by cases x <;> exact Cost.ask _) (Cost.subst (fun q => Cost.ask _) h)

theorem cost_hon_le (rel : Q → Prop) {c : Comp Q R α} {n : ℕ} (h : c.QBound n) :
    (hon (M := M) c).Cost (wq rel) n := cost_hon rel (h.mono_weight fun q => by unfold wIn; split <;> simp)

theorem freshLaw_ask (q : Q) : freshLaw (ask (R := R) q) = unif R q := by
  simp only [freshLaw, run_ask, PMF.map_comp]; exact PMF.map_id _

theorem freshLaw_bind (c : Comp Q R α) (k : α → Comp Q R β) :
    freshLaw (c >>= k) = (freshLaw c).bind fun a => freshLaw (k a) := by
  simp [freshLaw, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem freshLaw_forFin {n : ℕ} {c : Fin n → Comp Q R α} {p : PMF α} (h : ∀ i, freshLaw (c i) = p) :
    freshLaw (forFin c) = piPMF fun _ => p := by
  induction n with
  | zero =>
    rw [show (piPMF fun _ : Fin 0 => p) = PMF.pure Fin.elim0 from by
      rw [← piPMF_pure]; congr; exact Subsingleton.elim _ _]
    simp [freshLaw, forFin_zero, PMF.pure_map]
  | succ n ih =>
    rw [forFin_succ, freshLaw_bind, h, piPMF_fin_succ]
    congr 1; funext a
    rw [freshLaw_bind, ih fun i => h _]
    congr 1; funext r; simp [freshLaw, PMF.pure_map]

theorem slots_mono {c : Comp Q R α} {A B : Set Q} (h : Within c A) (e : A ⊆ B) : Within c B := by
  induction h generalizing B with
  | pure a A => exact .pure _ _
  | query q k A hq _ ih => exact .query _ _ _ (e hq) fun r => ih r (Set.sdiff_subset_sdiff_left e)
  | sample p k A _ ih => exact .sample _ _ _ fun b hb => ih b hb e

/-- `c` is one query at `q`, up to the type of its answer. -/
def One (c : Comp Q R α) (q : Q) : Prop := ∃ f : R q → α, c = .query q fun r => .pure (f r)

theorem One.slots {c : Comp Q R α} {q : Q} (h : One c q) {A : Set Q} (hq : q ∈ A) : Within c A := by
  obtain ⟨f, rfl⟩ := h; exact .query _ _ _ hq fun _ => .pure _ _

theorem One.qbound {c : Comp Q R α} {q : Q} (h : One c q) : c.QBound 1 := by
  obtain ⟨f, rfl⟩ := h; exact .query q _ 0 fun _ => .pure _ _

theorem slots_forFin {n : ℕ} {e : Fin n → Q} (he : Function.Injective e) {c : Fin n → Comp Q R α}
    (hc : ∀ i, One (c i) (e i)) {β} (k : (Fin n → α) → β) :
    Within (forFin c >>= fun r => Comp.pure (k r)) (Set.range e) := by
  induction n generalizing β with
  | zero => exact .pure _ _
  | succ n ih =>
    obtain ⟨f, hf⟩ := hc 0
    rw [forFin_succ, hf]
    refine .query _ _ _ ⟨0, rfl⟩ fun r => ?_
    have := ih (he.comp (Fin.succ_injective n)) (fun i => hc i.succ)
      fun t => k (Fin.cons (f r) t)
    refine slots_mono ?_ (A := Set.range (e ∘ Fin.succ)) ?_
    · convert this using 1
      exact bind_assoc' (forFin fun i => c i.succ) _ _
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, rfl⟩, fun h => Fin.succ_ne_zero i (he h)⟩

variable [Fintype Sd] [Nonempty Sd] (seedOf : Q → Option Sd)

theorem tapes_ACC {T : Type} [Fintype T] [Nonempty T] {n TL TK : ℕ} (x : Fin n → Sd → Comp Q R Sd)
    (e : Fin n → Sd → Q) (he : ∀ s, Function.Injective (e · s))
    (hs : ∀ a s, seedOf (e a s) = some s) (hx : ∀ a s, One (x a s) (e a s))
    (hx' : ∀ a s, freshLaw (x a s) = PMF.uniformOfFintype _)
    (y : Sd → Comp Q R T) (e' : Sd → Q) (hs' : ∀ s, seedOf (e' s) = some s)
    (hy : ∀ s, One (y s) (e' s)) (hy' : ∀ s, freshLaw (y s) = PMF.uniformOfFintype _) :
    ACC (M := M) (fun q => seedOf q ≠ none) ((n + 1 : ℕ) * seedErr Sd TL (n + TK)) TL TK
      (coin (PMF.uniformOfFintype Sd) >>= fun s => hon (forFin (x · s) >>= fun σ =>
        forFin fun a => y (σ a)))
      (coin (piPMF fun _ => PMF.uniformOfFintype T)) := by
  have h1 := (seed_ACC (M := M) (TL := TL) (TK := n + TK) seedOf (F := fun s => forFin (x · s)) (n := n)
    (fun s => slots_mono (by simpa using slots_forFin (he s) (hx · s) id)
      (by rintro _ ⟨a, rfl⟩; exact hs a s))
    (fun s => (cost_forFin fun a => (hx a s).qbound).mono (by omega))
    fun s => freshLaw_forFin (hx' · s)).left
      (f := fun σ => forFin fun a => hon (y (σ a))) fun σ =>
        (cost_forFin fun a => cost_hon_le _ (hy (σ a)).qbound).mono (by omega)
  have h2 : ACC (fun q => seedOf q ≠ none) 0 TL TK _ _ :=
    (WE.pi_forFin (M := M) (PMF.uniformOfFintype Sd) (fun s => hon (y s)) n).acc
  have h3 := ACC.forFin (M := M) (TL := TL) (TK := TK)
    ((Cost.coin _ 0).bind fun s => cost_hon_le _ (hy s).qbound) n fun m hm =>
    (seed_ACC seedOf (fun s => (hy s).slots (hs' s)) (fun s => (hy s).qbound) hy').mono
      (seedErr_mono le_rfl (by omega : m + TK ≤ n + TK))
  rw [bind_assoc'] at h1
  simp only [hon_bind, hon_forFin] at h1 ⊢
  refine ((h1.trans h2).trans h3).mono ?_
  rw [add_zero, Nat.cast_succ, add_mul, one_mul, add_comm]

end Sylvanite.Quantum

namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Seeds Quantum Bridge
variable {S : Suite} (Z : Seeding S) {Bq A : Type}

/-- The secret seed of a query. -/
def seedQ : Bq ⊕ Z.Q → Option Z.Sd
  | .inr (.inr x) => Z.seedOf x
  | _ => none
/-- The inputs under a seed. -/
abbrev seeded (q : Bq ⊕ Z.Q) : Prop := Z.seedQ q ≠ none

variable {Z} [DecidableEq (Bq ⊕ Z.Q)] [∀ q, Fintype (Z.BR Bq A q)] [∀ q, Nonempty (Z.BR Bq A q)]
  {M : Reg (Bq ⊕ Z.Q)} {α : Type}

/-- A typed program inside a game. -/
abbrev up (c : Z.M α) : Game (Z.BR Bq A) M α := hon (liftR c)

theorem one_extra (q : Z.XQ) :
    One (R := Z.BR Bq A) (liftR (extra q)) (.inr (.inr q)) := ⟨id, rfl⟩
theorem law_extra (q : Z.XQ) : freshLaw (R := Z.BR Bq A) (liftR (extra q)) = unif Z.XR q := by
  refine (freshLaw_ask (R := Z.BR Bq A) (.inr (.inr q))).trans ?_
  unfold unif; congr 1; exact Subsingleton.elim _ _

theorem liftR_forFin {n : ℕ} (c : Fin n → Z.M α) :
    liftR (Q := Bq) (R := RB Bq A) (forFin c) = forFin fun i => liftR (c i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [forFin_succ, liftR, subst_bind] at ih ⊢; simp only [ih]; rfl

theorem cost_upSeed {c : Z.M α} {n : ℕ} (h : c.Cost Z.wSeed n) :
    (up (A := A) (M := M) c).Cost (wq Z.seeded) n :=
  cost_hon _ (Cost.subst (fun q => (Cost.ask _).mono (by
    rcases q with q | x
    · simp [wIn, seedQ]
    · cases e : Z.seedOf x <;> simp [wIn, seedQ, wS, e])) h)

variable (Z) in
/-- The loss in amplitude for the seeds of KeyGen. -/
noncomputable def qKeyErr (TL TK : ℕ) : ℝ≥0∞ :=
  (S.P.keyTries + 1 : ℕ) * seedErr Z.Sd TL (S.P.keyTries + TK)

theorem keyTapes_ACC (TL TK : ℕ) :
    ACC (M := M) Z.seeded (Z.qKeyErr TL TK) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= fun s => up (A := A) (Z.keyTapes s))
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.KT)) := by
  have := tapes_ACC (M := M) (TL := TL) (TK := TK) (R := Z.BR Bq A) Z.seedQ
    (fun a s => liftR (extra (.kseed a s))) (fun a s => .inr (.inr (.kseed a s)))
    (fun _ _ _ e => (XQ.kseed.inj (Sum.inr.inj (Sum.inr.inj e))).1) (fun _ _ => rfl)
    (fun _ _ => one_extra _) (fun a s => law_extra (.kseed a s))
    (fun s => liftR (extra (.ktape s))) (fun s => .inr (.inr (.ktape s)))
    (fun _ => rfl) (fun _ => one_extra _) fun s => law_extra (.ktape s)
  simp only [← liftR_forFin] at this
  have e : ∀ s, up (A := A) (M := M) (Z.keyTapes s) = _ := fun s => congrArg hon (subst_bind _ _ _)
  simp only [e]
  exact this

variable (Z) in
/-- The loss in amplitude for the seeds of one run of Blind. -/
noncomputable def qBlindErr (TL TK : ℕ) : ℝ≥0∞ :=
  (S.P.blindTries + 2 : ℕ) * seedErr Z.Sd TL (2 * S.P.blindTries + TK)

theorem blindTapes_ACC (TL TK : ℕ) (kid tag inputs) :
    ACC (M := M) Z.seeded (Z.qBlindErr TL TK) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= fun s => up (A := A) (Z.blindTapes s kid tag inputs))
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.BT)) := by
  have h0 := (seed_ACC (M := M) (R := Z.BR Bq A) (TL := TL) (TK := 2 * S.P.blindTries + TK) Z.seedQ
    (μ := PMF.uniformOfFintype Z.Sd)
    (F := fun s => liftR (extra (.hedge s kid tag inputs) : Z.M Z.Sd))
    (fun s => (one_extra _).slots rfl)
    (fun s => (one_extra _).qbound) fun s => law_extra (.hedge s kid tag inputs)).left
    fun g => cost_upSeed (cost_hedgeTapes g)
  have h1 := tapes_ACC (M := M) (TL := TL) (TK := TK) (R := Z.BR Bq A) Z.seedQ
    (fun a s => liftR (extra (.bseed a s))) (fun a s => .inr (.inr (.bseed a s)))
    (fun _ _ _ e => (XQ.bseed.inj (Sum.inr.inj (Sum.inr.inj e))).1) (fun _ _ => rfl)
    (fun _ _ => one_extra _) (fun a s => law_extra (.bseed a s))
    (fun s => liftR (extra (.btape s))) (fun s => .inr (.inr (.btape s)))
    (fun _ => rfl) (fun _ => one_extra _) fun s => law_extra (.btape s)
  simp only [← liftR_forFin] at h1
  have e1 : ∀ s, up (A := A) (M := M) (hedgeTapes s) = _ := fun s => congrArg hon (subst_bind _ _ _)
  rw [bind_assoc'] at h0
  have e : ∀ s, up (A := A) (M := M) (Z.blindTapes s kid tag inputs) =
      up (extra (.hedge s kid tag inputs) : Z.M Z.Sd) >>= fun g => up (hedgeTapes g) :=
    fun s => (congrArg hon (subst_bind _ _ _)).trans (hon_bind _ _)
  simp only [e]
  simp only [e1] at h0 ⊢
  refine ACC.mono (h0.trans h1) ?_
  rw [qBlindErr, show ((S.P.blindTries + 2 : ℕ) : ℝ≥0∞) = 1 + (S.P.blindTries + 1 : ℕ) by
    push_cast; ring, add_mul, one_mul]
  gcongr
  exact seedErr_mono le_rfl (by omega)

end Sylvanite.Seeding
