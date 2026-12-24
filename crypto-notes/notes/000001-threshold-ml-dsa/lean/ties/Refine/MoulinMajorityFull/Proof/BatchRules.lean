import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.StartSeam
open MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
variable {T₁ T L γ β S : Type} {X : Tables} {line : L → Line}

theorem meets_exec_bind {kind : T → Halt → Prop} {R : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {x : Prg γ}
    {f : γ → Prg β} {l : Line} {a : γ} (he : exec X x.run l = (.ok (.ok a), l)) (h : Meets X line kind c (f a) l R) :
    Meets X line kind c (x >>= f) l R := by
  unfold Meets at h ⊢
  intro hg
  rw [exec_prg_bind, he]
  exact h fun z hz => hg z (by rw [pointsAsked_prg_bind, he]; exact List.mem_append_right _ hz)

theorem meets_exec_bind_asked {kind : T → Halt → Prop} {R : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {x : Prg γ}
    {f : γ → Prg β} {l : Line} {a : γ} (he : exec X x.run l = (.ok (.ok a), l))
    (h : (∀ z ∈ pointsAsked X x.run l, Risky z → ¬ Bad X z) → Meets X line kind c (f a) l R) :
    Meets X line kind c (x >>= f) l R := by
  intro hg
  have hx : ∀ z ∈ pointsAsked X x.run l, Risky z → ¬ Bad X z := fun z hz => hg z (by
    rw [pointsAsked_prg_bind]; exact List.mem_append_left _ hz)
  have h' := h hx
  unfold Meets at h'
  rw [exec_prg_bind, he]
  exact h' fun z hz => hg z (by rw [pointsAsked_prg_bind, he]; exact List.mem_append_right _ hz)

theorem meets_bind_fun {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L → γ → Prop}
    {R : T → L → β → Prop} {c₁ : Aeneas.Std.Result (T₁ × L)} {K : T₁ × L → Aeneas.Std.Result (T × L)} {p : Prg γ}
    {f : γ → Prg β} {l : Line} (h₁ : Meets X line kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (K (t, L₁)) (f a) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', K (t, L₁) = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= K) (p >>= f) l R :=
  meets_bind (k := fun t L => K (t, L)) h₁ hok herr

section
open Aeneas Aeneas.Std Result
variable {G : Setup} {δ : Type} (p : Role G S) (keep : OutputShares) (serve : (x : Ask) → StateT S Prg x.Ans)
theorem lateP_ask_bind (x : Ask) (f : x.Ans → PostCommit G δ) :
    lateP p keep serve (ask x >>= f) = serve x >>= fun y => lateP p keep serve (f y) := rfl
theorem lateP_round_bind (s : Outgoing G OutputShares) (f : Broadcast G × (Party G → Vals) → PostCommit G δ) :
    lateP p keep serve (exchange s >>= f) = lateP p keep serve (.send s fun r l => f (r, l)) := rfl

theorem meets_late_step {Self T T₁ α γ β : Type} {line : Self → Line} {R₁ : T₁ → Self → Last γ × S → Prop}
    {R : core.result.Result T End → Self → Last β × S → Prop} {c₀ : Aeneas.Std.Result α} {Q : α → Prop}
    (h0 : c₀ ⦃ Q ⦄) {c₁ : α → Aeneas.Std.Result (T₁ × Self)}
    {K : T₁ × Self → Aeneas.Std.Result (core.result.Result T End × Self)} {x : PostCommit G γ} {g : γ → PostCommit G β}
    {s : S} {l : Line} {kind₁ : T₁ → Halt → Prop}
    (h1 : ∀ a, Q a → Meets X line kind₁ (c₁ a) ((lateP p keep serve x).run s) l R₁)
    (hok : ∀ t L₁ v, R₁ t L₁ v → Meets X line endKind (K (t, L₁))
      ((match v.1 with | .done a => lateP p keep serve (g a) | .last m => pure (.last m)).run v.2) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', K (t, L₁) = .ok (t', L₁) ∧ endKind t' h) :
    Meets X line endKind (c₀ >>= fun a => c₁ a >>= K) ((lateP p keep serve (x >>= g)).run s) l R := by
  obtain ⟨a, e, ha⟩ := Aeneas.Std.WP.spec_imp_exists h0
  rw [e, Aeneas.Std.bind_tc_ok]
  have := lateP_bind p keep serve x g
  rw [this, StateT.run_bind]
  exact meets_bind_fun (h1 a ha) hok herr
end
end Refine.MoulinMajorityFull
