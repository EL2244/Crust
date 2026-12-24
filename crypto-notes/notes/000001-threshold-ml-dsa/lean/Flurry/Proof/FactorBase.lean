import Flurry.Proof.Base
import Flurry.Proof.Base.BaseOra
import Common.Prog
import Common.Laws
import Common.Oracle
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.CountLaw
import Common.Basic
import Common.MLDSA
/-! # Codes whose acts make no call of a marked kind, and a renaming of the points that a program calls -/
noncomputable section
open Common
namespace Flurry.Factored
open Classical Finset Function
variable {G : Setting} {Q Q' Z Z' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- A renaming may merge points that the program never calls. -/
theorem lazy_renamed_on {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z') (m : (z : Z) → V' (e z) → V z)
    (bad : Z → Bool) (inj : ∀ z y, bad z = false → bad y = false → e z = e y → z = y)
    (laws : ∀ z, bad z = false → (ν' (e z)).map (m z) = ν z) (p : Prog Z V α) :
    ∀ (T : Tab V) (T' : Tab V'), Law.Calls bad p 0 → (∀ z, bad z = false → T z = (T' (e z)).map (m z)) →
      lazy ν' (p.via fun z => m z <$> call (e z)) T' = lazy ν p T := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih => exact fun T T' h h1 => bind_congr_on fun b hb => ih b T T' (h b hb) h1
  | ask z k ih =>
    intro T T' h h1
    have hz : bad z = false := by have := h.1; cases hb : bad z <;> simp_all
    have hk : ∀ v, Law.Calls bad (k v) 0 := fun v => by simpa using h.2 v
    have hT := h1 z hz
    show lazy ν' (.ask (e z) fun v => (k (m z v)).via _) T' = _
    cases h' : T' (e z) with
    | some v =>
      rw [h'] at hT
      rw [lazy_ask_some _ h', lazy_ask_some k hT]
      exact ih _ T T' (hk _) h1
    | none =>
      rw [h'] at hT
      rw [lazy_ask_none _ h', lazy_ask_none k hT, ← laws z hz, PMF.bind_map]
      refine congrArg _ (funext fun v => ih _ _ _ (hk _) fun y hy => ?_)
      by_cases e' : y = z
      · subst e'; simp only [update_self, Option.map_some]
      · rw [update_of_ne e', update_of_ne fun u => e' (inj y z hy hz u), h1 y hy]

/-! ## Counts -/
variable {o : Q → Bool} {o' : Q' → Bool}
theorem calls_via_zero {ρ : (x : Q) → Prog Q' R' (R x)} (hρ : ∀ x, o x = false → Law.Calls o' (ρ x) 0) {p : Prog Q R α}
    (h : Law.Calls o p 0) : Law.Calls o' (p.via ρ) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have hx : o x = false := by have := h.1; cases hb : o x <;> simp_all
    exact calls_add (a := 0) (b := 0) (hρ x hx) fun r => ih r (by simpa using h.2 r)
theorem calls_false (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem calls_serve_zero {τ : Type} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} (hh : ∀ x s, Law.Calls o' (h x s) 0)
    (p : Prog Q R α) (s : τ) : Law.Calls o' (p.serve h s) 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b s
  | ask x k ih => exact calls_add (a := 0) (b := 0) (hh x s) fun r => ih r.1 r.2
/-- Only the part g may make a call that o marks. -/
structure Quiet (o : Q → Bool) (c : Code G σ R) : Prop where
  f : ∀ y s, Law.Calls o (c.h y s) 0
  offer : ∀ m grp i, ACalls o (c.offer m grp i) 0
  «open» : ∀ m n k, ACalls o (c.open m n k) 0
  keep : ∀ m κ k r g s, ACalls o (c.keep m κ k r g s) 0
  enter : ∀ m κ k r g s v, ACalls o (c.enter m κ k r g s v) 0
  commit : ∀ m k, ACalls o (c.commit m k) 0
  reveal : ∀ m τ k a ct, ACalls o (c.reveal m τ k a ct) 0
  answer : ∀ m τ k a ct g e β, ACalls o (c.answer m τ k a ct g e β) 0
  give : ∀ m k j x, ACalls o (c.give m k j x) 0
  take : ∀ m k j x tag, ACalls o (c.take m k j x tag) 0
theorem quiet_false (c : Code G σ R) : Quiet (fun _ => false) c := by
  constructor <;> intros <;> first | exact calls_false _ | exact fun _ => calls_false _
theorem Quiet.via {c : Code G σ R} (h : Quiet o c) {ρ : (x : Q) → Prog Q' R' (R x)}
    (hρ : ∀ x, o x = false → Law.Calls o' (ρ x) 0) : Quiet o' (c.via ρ) :=
  ⟨fun _ _ => calls_via_zero hρ (h.f ..), fun _ _ _ s => calls_via_zero hρ (h.offer _ _ _ s),
    fun _ _ _ s => calls_via_zero hρ (h.open _ _ _ s), fun _ _ _ _ _ _ s => calls_via_zero hρ (h.keep _ _ _ _ _ _ s),
    fun _ _ _ _ _ _ _ s => calls_via_zero hρ (h.enter _ _ _ _ _ _ _ s), fun _ _ s => calls_via_zero hρ (h.commit _ _ s),
    fun _ _ _ _ _ s => calls_via_zero hρ (h.reveal _ _ _ _ _ s),
    fun _ _ _ _ _ _ _ _ s => calls_via_zero hρ (h.answer _ _ _ _ _ _ _ _ s),
    fun _ _ _ _ s => calls_via_zero hρ (h.give _ _ _ _ s), fun _ _ _ _ _ s => calls_via_zero hρ (h.take _ _ _ _ _ s)⟩
theorem bind0 {p : Act σ R α} {f : α → Act σ R β} {b : ℕ} (hp : ACalls o p 0) (hf : ∀ x, ACalls o (f x) b) :
    ACalls o (p >>= f) b := (hp.bind hf).mono (by omega)
theorem each0 {n : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, ACalls o (f i) 0) : ACalls o (each n f) 0 := ACalls.each h
theorem Quiet.guard {c : Code G σ R} (h : Quiet o c) : Quiet o (guard c) :=
  { h with
    «open» := fun _ _ _ => bind0 (.test _) fun _ => h.open _ _ _
    enter := fun _ _ _ _ _ _ _ => bind0 (.test _) fun _ => bind0 (h.enter _ _ _ _ _ _ _) fun _ => bind0 (.test _) fun _ => .pure _
    reveal := fun _ _ _ _ _ => bind0 (.test _) fun _ => h.reveal _ _ _ _ _
    take := fun _ _ _ _ _ => bind0 (h.take _ _ _ _ _) fun _ => .pure _ }
variable {c : Code G σ R} {a : ℕ} (hq : Quiet o c) (hh : ∀ x s, Law.Calls o (c.g x s) a)
include hh in
theorem calls_H (x : GIn G) : ACalls o (c.callG x) a := fun s => Law.calls_map.2 (hh x s)
include hq in
theorem calls_fips (y : Bytes) (s : σ) : Law.Calls o (c.callH y s) 0 := Law.calls_map.2 (hq.f y s)
include hh in
theorem calls_pads (S st sd d) : ACalls o (c.pads S st sd d) (G.N * a) :=
  ACalls.each fun _ => .ite _ ((calls_H hh _).bind (b := 0) fun _ => bind0 (.test _) fun _ => .pure _)
    ((ACalls.pure _).mono (Nat.zero_le _))
theorem state_pure0 (x : α) (s : σ) : Law.Calls o ((pure x : StateT σ (Prog Q R) α) s) 0 := trivial
theorem state_bind0 {p : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} (hp : ∀ s, Law.Calls o (p s) 0)
    (hf : ∀ x s, Law.Calls o (f x s) 0) (s : σ) : Law.Calls o ((p >>= f) s) 0 :=
  calls_add (a := 0) (b := 0) (hp s) fun r => hf r.1 r.2
include hq in
theorem calls_muOf (pk msg : Bytes) (s : σ) : Law.Calls o (muOf c.callH pk msg s) 0 :=
  state_bind0 (calls_fips hq _) (fun _ => state_bind0 (calls_fips hq _) fun _ => state_pure0 _) s
include hq hh in
/-- A step calls the part g at most N + 2 times. -/
theorem calls_step (rho A) (x : Call G) : ACalls o (step c rho A x) ((G.N + 2) * a) := by
  have z {γ : Type} {p : Act (Mem G × σ) R γ} (h : ACalls o p 0) : ACalls o p ((G.N + 2) * a) := h.mono (Nat.zero_le _)
  have one : a ≤ (G.N + 2) * a := Nat.le_mul_of_pos_left _ (by omega)
  cases x with
  | g x => exact fun s => Law.calls_map.2 (Law.calls_mono (hh x s.2) one)
  | h y => exact fun s => Law.calls_map.2 (Law.calls_mono (hq.f y s.2) (Nat.zero_le _))
  | name i p => exact z (bind0 .mem fun _ => .put _)
  | peek => exact z .mem
  | offer grp i =>
    exact z (bind0 .mem fun _ => bind0 (.test _) fun _ => bind0 (hq.offer _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _)
  | «open» n e sum =>
    exact (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => (calls_H hh _).sec.bind (b := 0) fun _ =>
      bind0 (hq.open _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _).mono one
  | finish κ sp sum =>
    refine bind0 .mem fun s => bind0 (.need _) fun k => ?_
    cases k.done with
    | some d => exact z (.pure _)
    | none =>
      exact ((calls_pads hh _ _ _ _).sec.bind fun _ => ((calls_H hh _).map _).sec.bind (b := 0) fun _ =>
        bind0 (hq.keep _ _ _ _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _).mono (by nlinarith)
  | agree κ j =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => bind0 (hq.give _ _ _ _).sec fun _ =>
      bind0 (.put _) fun _ => .pure _)
  | vouch κ =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => .put _)
  | check κ tag =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ =>
      bind0 (each0 fun _ => .ite _ (hq.take _ _ _ _ _) (.pure _)).sec fun _ => bind0 (.test _) fun _ => .put _)
  | commit κ =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (hq.commit _ _).sec fun _ => bind0 (.put _) fun _ => .pure _)
  | reveal κ τ salt S L sum msg =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ =>
      bind0 (.test _) fun _ => bind0 (ACalls.lift (calls_muOf hq _ _)).sec fun _ => bind0 (hq.reveal _ _ _ _ _).sec fun _ =>
      bind0 (.put _) fun _ => .pure _)
  | answer τ sd =>
    exact (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ =>
      bind0 (.put _) fun _ => (calls_pads hh _ _ _ _).sec.bind fun _ => ((calls_H hh _).map _).sec.bind fun _ =>
      bind0 (ACalls.lift (calls_fips hq _)).sec fun _ => bind0 (ACalls.lift (calls_fips hq _)).sec fun _ =>
      (calls_H hh _).sec.bind (b := 0) fun _ => bind0 (hq.answer _ _ _ _ _ _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _).mono
      (by nlinarith)
  | enter grp i r ds sum v =>
    exact (bind0 .mem fun _ => bind0 (.test _) fun _ => ((calls_H hh _).map _).sec.bind (b := 0) fun _ =>
      bind0 (hq.enter _ _ _ _ _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _).mono one
  | give κ j nu γ =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => bind0 (hq.give _ _ _ _).sec fun _ =>
      bind0 (.put _) fun _ => .pure _)
  | take κ J γ tag =>
    exact z (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ =>
      bind0 (each0 fun _ => .ite _ (hq.take _ _ _ _ _) (.pure _)).sec fun _ => bind0 (.put _) fun _ => .pure _)
include hq in
theorem calls_reading (A) (W : Forgery G → Prop → Read → Mem G → σ → α) (rho f) (s : σ) :
    Law.Calls o (reading c A W rho f s) 0 := by
  have r (k msg sg) (s : σ) : Law.Calls o (recompute c.callH k msg sg s) 0 :=
    state_bind0 (calls_muOf hq _ _) (fun _ => state_bind0 (calls_fips hq _) fun _ => state_pure0 _) s
  exact state_bind0 (state_bind0 (r _ _ _) fun _ => state_bind0 (calls_fips hq _) fun _ => state_pure0 _)
    (fun _ => state_bind0 (r _ _ _) fun _ => state_pure0 _) s
/-- A game makes no marked call if no part of its code does. -/
theorem calls_game {c : Mat → Code G σ R} (hq : ∀ A, Quiet o (c A)) (hh : ∀ A x s, Law.Calls o ((c A).g x s) 0)
    (start : PMF σ) (W) (𝒜 : Attacker G) : Law.Calls o (game c start W 𝒜) 0 := by
  unfold game play
  refine calls_add (a := 0) (b := 0) (calls_sample _) fun A => calls_add (a := 0) (b := 0) (calls_sample _) fun s =>
    calls_add (a := 0) (b := 0) (calls_sample _) fun rho => calls_add (a := 0) (b := 0)
      (calls_serve_zero (fun x s => calls_step (hq A) (hh A) rho A x s) _ _) fun r => ?_
  exact calls_add (a := 0) (b := 0) (calls_reading (hq A) A W rho r.1 r.2.2) fun _ => trivial
end Flurry.Factored
