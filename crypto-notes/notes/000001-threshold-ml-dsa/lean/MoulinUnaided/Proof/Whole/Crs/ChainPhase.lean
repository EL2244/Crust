import Moulin.Proof.Majority.Roster.LoneChainPhase
import MoulinUnaided.Proof.Whole.Crs.ChainAfter
import MoulinUnaided.Proof.Whole.Crs.ChainSteps
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_ask val_le_one avg_map avg_bind' avg_mono avg_comm avg_const avg_add)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open MoulinUnaided.Whole.KeyStore.Chain (Couples)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β ι X σ τ κ : Type}

variable {P : β → β → ℕ → Prop} {p p' : Telling F ι X β} {i : ℕ} {h : (x : Tell F ι X) → σ → PMF (x.Reply × σ)}
  {h' : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {f : β → σ → ℝ≥0∞} {g : β → τ → ℝ≥0∞} {Rel : ℕ → σ → τ → Prop}
theorem Twin.val_le (hx : ∀ x i s t, Plain x → Rel i s t → Couples (h x s) (h' x t) (Rel i))
    (hm : ∀ m i s t, m.Keys → i ≤ m.n → Rel i s t → Couples (h (.lead m) s) (h' (.lead m) t) (Rel (m.n + 1)))
    (hf : ∀ a i s t, Rel i s t → f a s ≤ g a t) (w : Twin P p p' i) {s t} (r : Rel i s t) : val h f p s ≤ val h' g p t := by
  induction w generalizing s t with
  | ret _ => rw [val_ret, val_ret]; exact hf _ _ _ _ r
  | draw q _ ih => rw [val_draw, val_draw]; exact avg_mono _ fun b => ih b r
  | ask x e _ ih => rw [val_ask, val_ask]; exact hx x _ s t (fun m q => absurd q (e m)) r _ _ fun b _ _ k => ih b k
  | idle m _ e _ ih => rw [val_ask, val_ask]; exact hx _ _ s t (fun _ q => by cases q; exact e) r _ _ fun b _ _ k => ih b k
  | lead m _ q e _ ih => rw [val_ask, val_ask]; exact hm m _ s t q e r _ _ fun b _ _ k => ih b k
theorem Twin.phases {n : ℕ} (μ : PMF κ) {H : κ → (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {e : ℝ≥0∞} {Rel' : σ → τ → Prop}
    (hH : ∀ c ∈ μ.support, ∀ x, (∀ m, x = .lead m → m.Keys → m.n ≠ n) → H c x = h' x)
    (hx : ∀ x i s t, Plain x → Rel i s t → Couples (h x s) (h' x t) (Rel i))
    (hm : ∀ m i s t, m.Keys → i ≤ m.n → m.n ≠ n → Rel i s t → Couples (h (.lead m) s) (h' (.lead m) t) (Rel (m.n + 1)))
    (hn : ∀ m i s t φ (φ' : κ → _ → ℝ≥0∞), m.Keys → i ≤ m.n → m.n = n → Rel i s t → (∀ r, φ r ≤ 1) →
      (∀ c ∈ μ.support, ∀ r s t, Rel' s t → φ (r, s) ≤ φ' c (r, t)) →
      avg (h (.lead m) s) φ ≤ avg μ (fun c => avg (H c (.lead m) t) (φ' c)) + e)
    (hx' : ∀ x s t, (∀ m, x = .lead m → m.Keys → n < m.n) → Rel' s t → Couples (h x s) (h' x t) Rel')
    (hf : ∀ a i s t, Rel i s t → f a s ≤ g a t) (hf' : ∀ a s t, Rel' s t → f a s ≤ g a t) (one : ∀ a s, f a s ≤ 1)
    (w : Twin P p p' i) {s t} (r : Rel i s t) : val h f p s ≤ avg μ (fun c => val (H c) g p t) + e := by
  have step {x : Tell F ι X} (hx : ∀ m, x = .lead m → m.Keys → m.n ≠ n) {k : x.Reply → Telling F ι X β} {s t j}
      (c : Couples (h x s) (h' x t) (Rel j))
      (ih : ∀ b {s t}, Rel j s t → val h f (k b) s ≤ avg μ (fun c => val (H c) g (k b) t) + e) :
      val h f (.ask x k) s ≤ avg μ (fun c => val (H c) g (.ask x k) t) + e := by
    simp only [val_ask]
    refine (c _ (fun r => avg μ (fun c => val (H c) g (k r.1) r.2) + e) fun b _ _ q => ih b q).trans_eq ?_
    rw [avg_add, avg_const, avg_comm]
    exact congrArg (· + e) (Moulin.Base.mean_congr μ fun c hc => by rw [hH c hc x hx])
  induction w generalizing s t with
  | ret _ => simp only [val_ret, avg_const]; exact (hf _ _ _ _ r).trans le_self_add
  | draw q _ ih =>
    simp only [val_draw]
    rw [avg_comm, ← avg_const q e, ← avg_add]
    exact avg_mono _ fun b => ih b r
  | ask x k _ ih => exact step (fun m q => absurd q (k m)) (hx x _ s t (fun m q => absurd q (k m)) r) ih
  | idle m _ k _ ih => exact step (fun _ e a => by cases e; exact absurd a k) (hx _ _ s t (fun _ q => by cases q; exact k) r) ih
  | lead m _ key k w ih =>
    by_cases q : m.n = n
    swap
    · exact step (fun _ e _ => by cases e; exact q) (hm m _ s t key k q r) ih
    simp only [val_ask]
    refine hn m _ s t _ _ key k q r (fun _ => val_le_one _ _ one ..) fun c hc b s t r' => ?_
    refine Twin.val_le (Rel := fun j s t => n < j ∧ Rel' s t) (fun x j s t k r φ φ' e => ?_) (fun m j s t _ k r φ φ' e => ?_)
      (fun a _ s t r => hf' a s t r.2) (w b) ⟨by omega, r'⟩
    · rw [hH c hc x fun m q a => absurd a (k m q)]
      exact hx' x s t (fun m q a => absurd a (k m q)) r.2 _ _ fun b s t q => e b s t ⟨r.1, q⟩
    · rw [hH c hc _ fun _ q _ => by cases q; omega]
      exact hx' _ s t (fun _ q _ => by cases q; omega) r.2 _ _ fun b s t q => e b s t ⟨by omega, q⟩

variable (K : Taking F α) (ρ : Moulin.Engine.Rules G) {S : Keeper G σ} {S' : Keeper G τ}
def Both (Rel : σ → τ → Prop) (z : Base K × σ) (z' : Base K × τ) : Prop := z.1 = z'.1 ∧ Rel z.2 z'.2
theorem couples_bind {γ σ' τ' : Type} {Rel : σ → τ → Prop} {Rel' : σ' → τ' → Prop} {p : PMF (γ × σ)} {p' : PMF (γ × τ)}
    (h : Couples p p' Rel) {g : γ × σ → PMF (β × σ')} {g' : γ × τ → PMF (β × τ')}
    (e : ∀ r s t, Rel s t → Couples (g (r, s)) (g' (r, t)) Rel') : Couples (p.bind g) (p'.bind g') Rel' := fun f f' hf => by
  rw [avg_bind', avg_bind']; exact h _ _ fun r s t k => e r s t k f f' hf
theorem host_couples {Rel : σ → τ → Prop} (hr : ∀ s z z', Rel z z' → Couples (S.read s z) (S'.read s z') Rel)
    (x : Tell F (ComKeys G) Unit) (hx : Plain x) {z z'} (r : Both K Rel z z') :
    Couples (host K ρ S x z) (host K ρ S' x z') (Both K Rel) := by
  obtain ⟨b, z⟩ := z
  obtain ⟨b', z'⟩ := z'
  obtain ⟨rfl, r⟩ : b = b' ∧ Rel z z' := r
  rcases x with y | ⟨j, a, c | ⟨s, _⟩⟩ | y | ⟨e, d, c⟩ | _ | s | (c | ⟨s, _⟩) | m
  · exact .map _ fun _ _ => ⟨rfl, rfl, r⟩
  · exact couples_bind (hr none z z' r) fun _ _ _ q => .map _ fun _ _ => ⟨rfl, rfl, q⟩
  · exact couples_bind (hr none z z' r) fun _ _ _ q => couples_bind (hr (some s) _ _ q) fun _ _ _ q => .map _ fun _ _ => ⟨rfl, rfl, q⟩
  · exact .map _ fun _ _ => ⟨rfl, rfl, r⟩
  · exact .pure ⟨rfl, r⟩
  · exact .pure ⟨rfl, r⟩
  · exact (hr s z z' r).after id fun _ _ q => ⟨rfl, q⟩
  · exact (hr none z z' r).after (fun y => (y.keys c, y.keys c)) fun _ _ q => ⟨rfl, q⟩
  · exact (hr (some s) z z' r).after (fun y => (y.keys false, y.keys false)) fun _ _ q => ⟨rfl, q⟩
  · simp only [host, if_neg (hx m rfl)]
    exact .pure ⟨rfl, r⟩
theorem moment_couples {Rel : σ → τ → Prop} {m z z'} (q : m.Keys) (e : z.1 = z'.1) (h : Couples (S.lead m z.2) (S'.lead m z'.2) Rel) :
    Couples (host K ρ S (.lead m) z) (host K ρ S' (.lead m) z') (Both K Rel) := by
  simp only [host, if_pos q]
  exact h.after id fun _ _ q => ⟨e, q⟩
theorem ending_le {z z'} (e : z.1 = z'.1) (h : S'.lost z'.2 → S.lost z.2) (a : α) : ending K S a z ≤ ending K S' a z' := by
  unfold ending
  by_cases h1 : S.lost z.2
  · rw [if_pos h1]; exact zero_le
  · rw [if_neg h1, if_neg fun h2 => h1 (h h2), e]
theorem ending_one (a : α) (z) : ending K S a z ≤ 1 := by
  unfold ending
  split_ifs
  exacts [zero_le_one, PMF.coe_le_one _ _]

theorem worth_le {D name gate μ B u b z z'} {Rel : σ → τ → Prop} (hr : ∀ s z z', Rel z z' → Couples (S.read s z) (S'.read s z') Rel)
    (hm : ∀ m z z', Rel z z' → Couples (S.lead m z) (S'.lead m z') Rel) (hl : ∀ z z', Rel z z' → S'.lost z' → S.lost z)
    (r : Rel z z') : worth D name gate K ρ S μ B u (b, z) ≤ worth D name gate K ρ S' μ B u (b, z') :=
  Twin.val_le (Rel := fun _ => Both K Rel) (h := host K ρ S) (h' := host K ρ S') (fun x _ _ _ hx r => host_couples K ρ hr x hx r)
    (fun m _ _ _ q _ r => moment_couples K ρ q r.1 (hm m _ _ r.2)) (fun a _ _ _ r => ending_le K r.1 (hl _ _ r.2) a.1)
    (serve_twin _ (.refl _)) ⟨rfl, r⟩

theorem enters : Enters := fun G F α D name gate K ρ A n k => by
  let Rel (z : Written × Blocks) (z' : Written × (ℕ × Blocks) × Blocks) : Prop := z.1 = z'.1 ∧ z.2 = z'.2.2 ∧ z'.2.1.2 = fun _ => none
  refine avg_mono _ fun y => worth_le K ρ (Rel := Rel) (fun s z z' r => ?_) (fun m z z' r => ?_)
    (fun z z' r h => (congrArg (·.2) r.1).trans h) ⟨rfl, rfl, rfl⟩
  · obtain ⟨T, t⟩ := z
    obtain ⟨T', ⟨c, s'⟩, t'⟩ := z'
    obtain ⟨rfl, rfl, rfl⟩ : T = T' ∧ t = t' ∧ s' = fun _ => none := r
    simp only [keeper, boxer]
    cases T.1 s
    exacts [.map _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, .pure ⟨rfl, rfl, rfl⟩]
  · obtain ⟨T, t⟩ := z
    obtain ⟨T', ⟨c, s'⟩, t'⟩ := z'
    obtain ⟨rfl, rfl, rfl⟩ : T = T' ∧ t = t' ∧ s' = fun _ => none := r
    simp only [keeper, boxer]
    by_cases e : m.n = n
    · simp only [e, if_true, lt_irrefl, if_false, PMF.pure_map]
      refine .bind _ fun y => ?_
      split
      · exact fun φ φ' h => by
          rw [avg_pure, avg_map, ← avg_const (unif Block) (φ _)]
          exact avg_mono _ fun _ => h _ _ _ ⟨rfl, rfl, rfl⟩
      · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [e, if_false, PMF.pure_bind]
      exact .map _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
end MoulinUnaided.Whole.CrsLayer.Chain
