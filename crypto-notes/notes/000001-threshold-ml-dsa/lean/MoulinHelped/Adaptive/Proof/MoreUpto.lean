import MoulinHelped.Adaptive.Proof.MoreDefs
/-! # Steps after the commit point, part by part -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {t : Task G} {Rv Nm : ℕ → Prop} {i : Party G} {past : List (Broadcast G)} {lev : ℕ → ℕ} {β γ : Type}

theorem Safe.mono {Rv' Nm' : ℕ → Prop} {p : PostCommit G (Option ReadyBatch)} (h : Safe g t Rv Nm p past lev) (le : ∀ τ, Rv τ → Rv' τ)
    (le' : ∀ τ, Nm τ → Nm' τ) : Safe g t Rv' Nm' p past lev := by
  induction p generalizing past lev with
  | done b => exact fun pool hp => ⟨(h pool hp).1, fun τ e => le τ ((h pool hp).2 τ e)⟩
  | fail => trivial
  | send f k ih => exact ⟨fun τ e => le' τ (h.1 τ e), h.2.1, fun r e => ih r e (h.2.2 r e)⟩
  | ask x k ih => exact ⟨h.1, fun y hy => ih y (h.2 y hy)⟩
variable (g t Rv Nm) in
/-- The same, but after an echo among all parties, where F holds, the steps are safe once S holds. -/
def Soft (F S : Prop) : PostCommit G (Option ReadyBatch) → List (Broadcast G) → (ℕ → ℕ) → Prop
  | .done b, _, _ => ∀ pool ∈ b, Ready g t Rv pool
  | .fail, _, _ => True
  | .ask x k, past, lev => (∀ key share, x = .store key share → ∀ o e, Veiled g t lev e → share (o + e) = share o) ∧
      ∀ y, Fair g x y → Soft F S (k y) past lev
  | .send f k, past, lev => let ts := (past.getD 1 {}).request.1; let lev' := raise lev ts f.step
      (∀ τ, Names ts f.step τ → Nm τ) ∧ (∀ o e, Veiled g t lev' e → f.body (o + e) = f.body o) ∧
        ∃ q : Prop, (q ∨ F ∧ f.echo = t.parties ∧ (S → q)) ∧ (q → ∀ r e, Safe g t Rv Nm (k r e) (r :: past) lev')
theorem Safe.soft {F S : Prop} {p : PostCommit G (Option ReadyBatch)} (h : Safe g t Rv Nm p past lev) : Soft g t Rv Nm F S p past lev := by
  induction p with
  | done b => exact h
  | fail => trivial
  | send f k _ => exact ⟨h.1, h.2.1, True, .inl trivial, fun _ => h.2.2⟩
  | ask x k ih => exact ⟨h.1, fun y hy => ih y (h.2 y hy)⟩

variable (g t Rv) in
/-- The same for a part of the steps, with a condition on its end. -/
def Upto (post : β → List (Broadcast G) → (ℕ → ℕ) → Prop) : PostCommit G β → List (Broadcast G) → (ℕ → ℕ) → Prop
  | .done b, past, lev => post b past lev
  | .fail, _, _ => True
  | .ask x k, past, lev => (∀ key share, x = .store key share → ∀ o e, Veiled g t lev e → share (o + e) = share o) ∧
      ∀ y, Fair g x y → Upto post (k y) past lev
  | .send f k, past, lev => let ts := (past.getD 1 {}).request.1; let lev' := raise lev ts f.step
      (∀ τ, Names ts f.step τ → Rv τ) ∧ (∀ o e, Veiled g t lev' e → f.body (o + e) = f.body o) ∧ ∀ r e, Upto post (k r e) (r :: past) lev'
variable {post : γ → List (Broadcast G) → (ℕ → ℕ) → Prop}
theorem Upto.safe {p : PostCommit G (Option ReadyBatch)} (h : Upto g t Nm (fun b _ _ => ∀ pool ∈ b, Ready g t Rv pool) p past lev) :
    Safe g t Rv Nm p past lev := by
  induction p generalizing past lev with
  | done b => exact h
  | fail => trivial
  | send f k ih => exact ⟨h.1, h.2.1, fun r e => ih r e (h.2.2 r e)⟩
  | ask x k ih => exact ⟨h.1, fun y hy => ih y (h.2 y hy)⟩
theorem Upto.bind {p : PostCommit G β} {f : β → PostCommit G γ} (h : Upto g t Rv (fun a => Upto g t Rv post (f a)) p past lev) :
    Upto g t Rv post (p >>= f) past lev := by
  induction p generalizing past lev with
  | done b => exact h
  | fail => trivial
  | send f k ih => exact ⟨h.1, h.2.1, fun r e => ih r e (h.2.2 r e)⟩
  | ask x k ih => exact ⟨h.1, fun y hy => ih y (h.2 y hy)⟩
theorem Upto.map {p : PostCommit G β} {f : β → γ} (h : Upto g t Rv (fun a => post (f a)) p past lev) :
    Upto g t Rv post (f <$> p) past lev := Upto.bind (f := fun a => .done (f a)) h
theorem upto_fitted {post : (ℕ → Vals) → List (Broadcast G) → (ℕ → ℕ) → Prop} {s : Finset (Party G)} {f : ℕ} {l : Party G → Vals}
    (h : ∀ c, post c past lev) : Upto g t Rv post (fitted s f l) past lev := by
  unfold fitted; cases fit G.point s f l
  · trivial
  · exact h _
theorem upto_require {post : Unit → List (Broadcast G) → (ℕ → ℕ) → Prop} {p : Prop} (h : p → post () past lev) :
    Upto g t Rv post (require p) past lev := by
  unfold require; split_ifs with e
  · exact h e
  · trivial
theorem upto_ask {x : Ask} {post : x.Ans → List (Broadcast G) → (ℕ → ℕ) → Prop}
    (h : ∀ key share, x = .store key share → ∀ o e, Veiled g t lev e → share (o + e) = share o) (h' : ∀ y, Fair g x y → post y past lev) :
    Upto g t Rv post (ask x) past lev := ⟨h, h'⟩
theorem upto_exchange {post : Broadcast G × (Party G → Vals) → List (Broadcast G) → (ℕ → ℕ) → Prop} {f : Outgoing G OutputShares}
    (st : f.step = .other) (blind : ∀ o e, Veiled g t lev e → f.body (o + e) = f.body o) (h : ∀ r l, post (r, l) (r :: past) lev) :
    Upto g t Rv post (exchange f) past lev := by
  have e : raise lev (past.getD 1 {}).request.1 f.step = lev := by rw [st]; rfl
  refine ⟨fun τ => by rw [st]; exact False.elim, ?_, ?_⟩ <;> rw [e]
  exacts [blind, h]
theorem upto_listing {post : (Party G → Vals) → List (Broadcast G) → (ℕ → ℕ) → Prop} {s echo : Finset (Party G)} {x : OutputShares → Vals} {st : Step}
    {lev' : ℕ → ℕ} (e : raise lev (past.getD 1 {}).request.1 st = lev') (names : ∀ τ, Names (past.getD 1 {}).request.1 st τ → Rv τ)
    (blind : ∀ o e, Veiled g t lev' e → x (o + e) = x o) (h : ∀ r l, post l (r :: past) lev') :
    Upto g t Rv post (listing i s echo x st) past lev := by
  subst e
  exact ⟨names, fun o e he => by simp only [blind o e he], h⟩
theorem upto_checked {post : Vals → List (Broadcast G) → (ℕ → ℕ) → Prop} {t' : Task G} {x : OutputShares → Vals} {st : Step}
    {lev' : ℕ → ℕ} (e : raise lev (past.getD 1 {}).request.1 st = lev') (names : ∀ τ, Names (past.getD 1 {}).request.1 st τ → Rv τ)
    (blind : ∀ o e, Veiled g t lev' e → x (o + e) = x o) (h : ∀ r v, post v (r :: past) lev') :
    Upto g t Rv post (openChecked t' i x st) past lev :=
  Upto.bind (upto_listing e names blind fun r _ => Upto.bind (upto_fitted fun _ => h r _))
theorem upto_batched {post : Vals × Vals → List (Broadcast G) → (ℕ → ℕ) → Prop} {t' : Task G} {m : ℕ × ℕ} {x more : OutputShares → Vals} {st : Step}
    {lev' : ℕ → ℕ} (e : raise lev (past.getD 1 {}).request.1 st = lev') (names : ∀ τ, Names (past.getD 1 {}).request.1 st τ → Rv τ)
    (blind : ∀ o e, Veiled g t lev' e → x (o + e) = x o ∧ more (o + e) = more o) (h : ∀ r r' v, post v (r' :: r :: past) lev') :
    Upto g t Rv post (openBatched t' i m x more st) past lev := by
  subst e
  refine ⟨names, fun o e he => by simp only [(blind o e he).1], fun r l => ?_⟩
  generalize raise lev (past.getD 1 {}).request.1 st = lev' at blind h
  refine Upto.bind (p := fitted t'.parties t'.f l) (upto_fitted fun own => ?_)
  refine Upto.bind (upto_listing (past := r :: past) (lev' := lev') rfl (fun _ => False.elim) (fun o e he => ?_) fun r' l' => ?_)
  · simp only [(blind o e he).2]
  · exact Upto.bind (upto_fitted fun c => h r r' _)
theorem upto_tags {post : Unit → List (Broadcast G) → (ℕ → ℕ) → Prop} {t' : Task G} {of n : ℕ} {x : OutputShares → Vals} {s : Vals} {more}
    (blind : ∀ o e, Veiled g t lev e → x (o + e) = x o ∧ (o + e) .tagTest = o .tagTest ∧ ∀ r, more r (o + e) = more r o) (h : ∀ past, post () past lev) :
    Upto g t Rv post (tagTest t' i of n x s more) past lev := by
  have list {post : Vals → List (Broadcast G) → (ℕ → ℕ) → Prop} {k y past} (b : ∀ o e, Veiled g t lev e → y (o + e) = y o)
      (h : ∀ r v, post v (r :: past) lev) : Upto g t Rv post (tagList t' i k of x s y) past lev :=
    Upto.bind (upto_listing (lev' := lev) rfl (fun _ => False.elim) b fun r _ => Upto.bind (upto_fitted fun _ => h r _))
  rw [@tested_eq ⟨fun _ => False⟩]
  refine Upto.bind (list (fun o e he => ?_) fun _ _ => Upto.bind (list (fun o e he => ?_) fun _ _ => Upto.bind (list (fun o e he => ?_) fun _ _ =>
    Upto.bind (list (fun o e he => ?_) fun _ _ => upto_require fun _ => h _)))) <;> obtain ⟨h1, h2, h3⟩ := blind o e he
  · simp only [entryCoin, h2]
  · simp only [entryKey, h1, h2, h3]
  · simp only [entryGap, h1, h2]
  · simp only [entryTest, h2]
theorem upto_storing {post : Unit → List (Broadcast G) → (ℕ → ℕ) → Prop} {s : Finset (Party G)} {key : KeyInfo} {share : OutputShares → Vals}
    (blind : ∀ o e, Veiled g t lev e → share (o + e) = share o) (h : ∀ r, post () (r :: past) lev) :
    Upto g t Rv post (storing s key share) past lev :=
  ⟨fun _ _ e => by cases e; exact blind, fun _ _ => ⟨fun _ => False.elim, fun _ _ _ => rfl, fun r _ => ⟨nofun, fun _ _ => h r⟩⟩⟩
end MoulinHelped.Adaptive.More
