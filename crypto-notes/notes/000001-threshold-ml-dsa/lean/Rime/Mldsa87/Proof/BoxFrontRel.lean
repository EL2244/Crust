import Rime.Mldsa87.Proof.BoxBook
import Rime.Mldsa87.Proof.BoxFrontBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop}
  {Z Q β γ σ τ : Type} {V : Z → Type} {R : Q → Type}
def down (s : Front ρ W (Kept ρ W)) : Above ρ W := ⟨s.k, s.asked, s.img, s.shares, s.lost, s.book, (s.x.body, s.x.bares)⟩
variable (serves) in
structure Ok (s : Front ρ W (Kept ρ W)) (t : Shown ρ W.qC) : Prop where
  A : t.A = s.k.A
  served : Served serves t
  heads : ∀ θ h, t.heads θ = some h → s.x.head θ = h
  lead : ∀ θ i S, s.book.toks θ = some (i, S) → Leads i S → (t.heads θ).isSome
  fresh : ∀ θ : Fin W.qC, s.book.next ≤ θ.val → t.heads θ = none
  asked : ∀ θ ∈ t.asked, θ ∈ s.book.asked
  book : s.book.Ok
variable (serves) in
abbrev Rel (s : Front ρ W (Kept ρ W)) (p : Above ρ W × Shown ρ W.qC) : Prop :=
  (s.lost = true → p.1.lost = true ∨ ¬ Served serves p.2) ∧ (s.lost = false → p.1 = down s ∧ Ok serves s p.2)
def Dead (s : Front ρ W (Kept ρ W)) : Prop := s.lost = true
variable (serves) in
def Dead' (p : Above ρ W × Shown ρ W.qC) : Prop := p.1.lost = true ∨ ¬ Served serves p.2

def Eqv (dead : σ → Prop) (dead' : τ → Prop) (Rel : σ → τ → Prop) (μ : PMF (β × σ)) (ν : PMF (β × τ)) : Prop :=
  ∀ F F', Next Rel dead dead' F F' → avg μ F = avg ν F'
variable {dead : σ → Prop} {dead' : τ → Prop} {Rel' : σ → τ → Prop}
theorem eqv_pure {r : β} {s t} (h : Rel' s t ∨ dead s ∧ dead' t) : Eqv dead dead' Rel' (PMF.pure (r, s)) (PMF.pure (r, t)) :=
  fun F F' N => by rw [avg_pure, avg_pure]; exact h.elim (N.same r s t) fun d => (N.left r s d.1).trans (N.right r t d.2).symm
theorem avg_eq_of {p : PMF γ} {f g : γ → ℝ≥0∞} (h : ∀ c ∈ p.support, f c = g c) : avg p f = avg p g := by
  unfold avg; refine tsum_congr fun c => ?_
  by_cases hc : c ∈ p.support
  · rw [h c hc]
  · rw [(PMF.apply_eq_zero_iff p c).2 hc, zero_mul, zero_mul]
theorem eqv_bind {p : PMF γ} {f : γ → PMF (β × σ)} {g : γ → PMF (β × τ)} (h : ∀ c ∈ p.support, Eqv dead dead' Rel' (f c) (g c)) :
    Eqv dead dead' Rel' (p.bind f) (p.bind g) := fun F F' N => by
  rw [avg_bind', avg_bind']; exact avg_eq_of fun c hc => h c hc F F' N
theorem eqv_map {p : PMF γ} {f : γ → β × σ} {g : γ → β × τ} (h : ∀ c ∈ p.support, (f c).1 = (g c).1 ∧
    (Rel' (f c).2 (g c).2 ∨ dead (f c).2 ∧ dead' (g c).2)) : Eqv dead dead' Rel' (p.map f) (p.map g) := by
  rw [PMF.map, PMF.map]
  refine eqv_bind fun c hc => ?_
  show Eqv _ _ _ (PMF.pure (f c)) (PMF.pure (g c))
  rw [show f c = ((g c).1, (f c).2) from Prod.ext (h c hc).1 rfl]
  exact eqv_pure (h c hc).2

theorem served_of {t t' : Shown ρ W.qC} (hA : t'.A = t.A) (hh : ∀ θ h, t.heads θ = some h → t'.heads θ = some h)
    (h : Served serves t') : Served serves t :=
  ⟨hA ▸ h.1, fun θ x hx k => h.2 θ x (hh θ x hx) k⟩
theorem head_support {t : Shown ρ W.qC} {θ} {r} (hr : r ∈ (t.head H θ).support) :
    r.2.A = t.A ∧ r.2.asked = t.asked ∧ ∀ θ' x, t.heads θ' = some x → r.2.heads θ' = some x := by
  unfold Shown.head at hr
  cases e : t.heads θ with
  | none =>
    rw [e] at hr; obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨rfl, rfl, fun θ' y hy => ?_⟩
    by_cases c : θ' = θ
    · subst c; rw [e] at hy; cases hy
    · exact (update_of_ne c ..).trans hy
  | some x => rw [e] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl, fun _ _ h => h⟩
def Grows (t t' : Shown ρ W.qC) : Prop := t'.A = t.A ∧ ∀ θ h, t.heads θ = some h → t'.heads θ = some h
theorem Grows.trans {t t' t'' : Shown ρ W.qC} (a : Grows t t') (b : Grows t' t'') : Grows t t'' :=
  ⟨b.1.trans a.1, fun θ h e => b.2 θ h (a.2 θ h e)⟩
theorem mem_map_eq {p : PMF γ} {f : γ → β} {b} (h : b ∈ (p.map f).support) : ∃ c ∈ p.support, f c = b :=
  (PMF.mem_support_map_iff ..).1 h
theorem mem_bind_eq {p : PMF γ} {f : γ → PMF β} {b} (h : b ∈ (p.bind f).support) : ∃ c ∈ p.support, b ∈ (f c).support :=
  (PMF.mem_support_bind_iff ..).1 h
theorem mem_pure_eq {a b : β} (h : b ∈ (PMF.pure a).support) : b = a := (PMF.mem_support_pure_iff ..).1 h
theorem tok_grows (g : (z : Deep ρ W) → z.Ans) (y) (t : Shown ρ W.qC) : ∀ r ∈ (fixed g (tok H y t)).support, Grows t r.2 := by
  intro r hr
  rcases y with (θ | ⟨θ, mu⟩ | ⟨θ, mu, k'⟩ | ⟨θ, mu⟩) | (_ | _ | _)
  all_goals simp only [tok, fixed_map, fixed_bind, fixed_sample, fixed_pure] at hr
  · obtain ⟨x, hx, rfl⟩ := mem_map_eq hr; exact ⟨(head_support hx).1, (head_support hx).2.2⟩
  · obtain ⟨x, -, rfl⟩ := mem_map_eq hr; exact ⟨rfl, fun _ _ h => h⟩
  · obtain ⟨x, -, rfl⟩ := mem_map_eq hr; exact ⟨rfl, fun _ _ h => h⟩
  · obtain ⟨x, hx, hr⟩ := mem_bind_eq hr
    have a := head_support hx
    obtain ⟨v, -, hr⟩ := mem_bind_eq hr
    split_ifs at hr
    · obtain ⟨w, -, rfl⟩ := mem_map_eq hr; exact ⟨a.1, a.2.2⟩
    · obtain rfl := mem_pure_eq hr; exact ⟨a.1, a.2.2⟩
  all_goals obtain ⟨x, -, rfl⟩ := mem_map_eq hr; exact ⟨rfl, fun _ _ h => h⟩
theorem serve_grows (g : (z : Deep ρ W) → z.Ans) (p : Prog (Tokens.Call ρ W.qC ⊕ Low ρ W) (Two Tokens.Call.Reply Low.Ans) β)
    (t : Shown ρ W.qC) : ∀ r ∈ (fixed g (p.serve (tok H) t)).support, Grows t r.2 := by
  exact serve_keeps (g := g) (h := tok H) (P := Grows t) (fun y t' e r hr => e.trans (tok_grows g y t' r hr)) p t
    ⟨rfl, fun _ _ h => h⟩
theorem serve_leaves {g : (z : Z) → V z} {h : (x : Q) → τ → Prog Z V (R x × τ)} {P : β → Prop} {p : Prog Q R β} (l : Leaves P p)
    (t : τ) : ∀ r ∈ (fixed g (p.serve h t)).support, P r.1 := by
  induction p generalizing t with
  | ret a => intro r hr; obtain rfl := mem_pure_eq hr; exact l
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := mem_bind_eq hr; exact ih b (l b) t r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := mem_bind_eq ((fixed_bind g (h x t) _).subst (motive := fun q => r ∈ q.support) hr)
    exact ih b.1 (l b.1) b.2 r hr
end Rime.Mldsa87.Box
