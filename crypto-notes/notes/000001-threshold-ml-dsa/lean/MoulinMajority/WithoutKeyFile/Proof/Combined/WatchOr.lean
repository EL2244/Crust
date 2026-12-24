import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchSpent
import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchSteps
open Common.Hop Moulin.Proof.Box MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing Gains onSide)
open Common.Hop (Seen raise tools)
open Shared.Gauss.Tool
variable {G : Setup} (k : Kit G)

theorem odd_rare (level : ℕ) (z : (game k level).Z) :
    ((game k level).ν z).toOuterMeasure {y | Odd k level z y} ≤ .ofReal (1 / 2 ^ 310) := by
  have none {Y : Type} (p : PMF Y) : p.toOuterMeasure {_y | False} ≤ .ofReal (1 / 2 ^ 310) := by simp
  rcases z with (e | e | z) | f | e
  · exact e.elim
  · exact e.elim
  · cases z
    case h y => exact short_rare_law y
    all_goals exact none _
  · cases f
    case hash => exact none _
    all_goals exact spent_rare
  · exact e.elim
def flagOr (level : ℕ) : Game (Party G → Bytes) (Approvals.Reply (G := G)) (End G) :=
  let Γ : Game _ _ (End G) := (approvalLayer k fun o => tested o.1).comp (game k level)
  { Γ with last := fun o s => (o.2.2 || ·) <$> Γ.last o s }
def watch (level : ℕ) : (flagOr k level).Z → Bool | .inr (.inl (.inr (.inr z))) => notA z | _ => true
def oddIn (level : ℕ) : (z : (flagOr k level).Z) → Set ((flagOr k level).V z) | .inr z => {y | Odd k level z y} | _ => ∅

theorem spends_less {Q β : Type} {R : Q → Type} {c c' : Q → Bool} {p : Prog Q R β} {n : ℕ} {P : β → Prop}
    (h : Law.Spends c p n fun y _ => P y) (u : ∀ x, (c' x).toNat ≤ (c x).toNat) : Law.Spends c' p n fun y _ => P y := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨(u x).trans h.1, fun y => spends_mono (ih y (h.2 y)) (by have := u x; omega)⟩
theorem calls_right {Q Z Z₀ β : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} (c : Q ⊕ Z₀ ⊕ Z → Bool)
    {p : Prog (Q ⊕ Z) (Two R V) β} {n : ℕ} (h : Law.Calls (fun y => c (y.map id .inr)) p n) : Law.Calls c (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask y f ih => rcases y with y | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩

section
variable {I Q α I' Q' α' I'' Q'' α'' Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem inner_eq (L : Layer I' R' α' I'' R'' α'') {f h l} (e : h = L.host) (V₀ : Z₀ → Type) :
    ({ L with first := f, host := h, last := l } : Layer I' R' α' I'' R'' α'').inner V₀ = L.inner V₀ := by
  subst e
  funext y s
  cases y <;> rfl
theorem host_eq (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') {f h l} (e : h = L'.host) :
    (L.comp ({ L' with first := f, host := h, last := l } : Layer I' R' α' I'' R'' α'')).host = (L.comp L').host :=
  congrArg (Law.nest L.host) (inner_eq L' e _)
end
theorem bytes_host {α : Type} (l l' : α → State G → X Bool) : (onBytes k l).host = (onBytes k l').host := by
  let V := vault (G := G) false (Party G → Bytes) α
  have low : (V.comp (core l)).host = (V.comp (core l')).host :=
    host_eq V (core l') (f := (core l).first) (h := (core l).host) (l := (core l).last) rfl
  have mid : (above k l).host = (above k l').host :=
    host_eq (wire k α) (V.comp (core l')) (f := (V.comp (core l)).first) (l := (V.comp (core l)).last) low
  exact congrArg (Law.nest · (((safe k true).comp (kemGame k)).inner (above k l).V)) mid
theorem game_inner (level : ℕ) {Z₀ : Type} (V₀ : Z₀ → Type) : (game k level).inner V₀ = (bare k _).inner V₀ :=
  inner_eq (bare k _) (f := (game k level).first) (l := (game k level).last) (bytes_host k (lost level) _) V₀
theorem flagOr_host (level : ℕ) : (flagOr k level).host = (gatedBare k).host :=
  congrArg (Law.nest (approvalLayer k fun o : End G => tested o.1).host) (game_inner k level _)

theorem watch_less (level : ℕ) (x : Empty ⊕ (flagOr k level).Z) : (onSide (watch k level) x).toNat ≤ (sides x).toNat := by
  rcases x with e | z
  exacts [e.elim, Bool.toNat_le _]
theorem bytes_last {α : Type} (last : α → State G → X Bool) (c : Empty ⊕ (onBytes k last).Z → Bool) (a : α)
    (s : (onBytes k last).σ) {n : ℕ} (h : Law.Calls (fun z => c (.inr (oraPt k last z))) (last a s.1.2.2.2) n) :
    Law.Calls c ((onBytes k last).last a s) n := last_calls k c h a s
theorem game_last (level : ℕ) (o : LayerOutput G (End G)) (t : (game k level).σ) :
    Law.Calls (fun y => onSide (watch k level) (y.map id .inr)) ((game k level).last o t) 2048 :=
  Law.calls_map.2 (bytes_last k (lost level) _ o t (lost_calls level o _))
theorem flagOr_last (level : ℕ) (o : End G) (t : (gatedBare k).σ) {n : ℕ} (h : Law.Calls sides ((gatedBare k).last o t) n) :
    Law.Calls (onSide (watch k level)) ((flagOr k level).last o t) (n + 2048) := by
  have a := Law.calls_iff.2 ((Law.calls_bind.1 h).imp fun _ _ _ => trivial)
  rw [← game_inner k level] at a
  exact Law.calls_map.2 (calls_add (Join.calls_less a (watch_less k level)) fun r => calls_right _ (game_last k level r.1 r.2))
theorem flagOr_steps (ok : k.Ok) (level : ℕ) : ∃ Inv, (flagOr k level).Steps Approvals.isOra (onSide (watch k level)) Inv (2 ^ 42) := by
  obtain ⟨Inv, s⟩ := gated_steps k ok
  refine ⟨Inv, fun i => spends_mono (spends_less (s.first i) (watch_less k level)) (by norm_num), fun x t c i => ?_,
    fun o t i => Law.calls_mono (flagOr_last k level o t (s.last o t i)) (by norm_num)⟩
  rw [flagOr_host]
  exact spends_mono (spends_less (s.host x t c i) (watch_less k level)) (by norm_num)
theorem flagOr_profile (level : ℕ) : (flagOr k level).Profile Approvals.isOra (fun _ => false) fun _ => 2 := by
  intro x s hx
  rw [flagOr_host]
  exact gated_profile k x s hx
end MoulinMajority.WithoutKeyFile.OnBytes
