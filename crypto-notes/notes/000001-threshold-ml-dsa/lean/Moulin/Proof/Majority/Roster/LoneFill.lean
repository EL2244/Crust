import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Link.ComCoinTop
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Majority.Roster.LoneChainBase
import Moulin.Proof.Majority.Roster.LoneKey
open _root_.Common Moulin.Engine MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Function MoulinUnaided.Whole.KeyStore.Chain
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg)
open Common.Hop (val)
open _root_.Common (odds Closed)
open MoulinUnaided.Whole.LatticeCommit (odds_draws plants)
open Shared.Gauss.Tool.Hyb (avg_comm avg_const avg_map val_ret val_draw val_ask val_bind')
variable {G : Setup} {F : Face G} {α β γ τ Q κ : Type} {R : Q → Type}

def Only (good : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only good (k b) | .ask x k => good x ∧ ∀ r, Only good (k r)
variable {good : Q → Prop}
theorem only_bind {p : Prog Q R β} {f : β → Prog Q R γ} (hp : Only good p) (hf : ∀ b, Only good (f b)) :
    Only good (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem only_map {p : Prog Q R β} {f : β → γ} (hp : Only good p) : Only good (f <$> p) := only_bind hp fun _ => trivial
theorem only_call {x : Q} (h : good x) : Only (R := R) good (call x) := ⟨h, fun _ => trivial⟩
theorem val_only {h h' : (x : Q) → τ → PMF (R x × τ)} (e : ∀ x t, good x → h x t = h' x t) {p : Prog Q R β}
    (hp : Only good p) (g) (t) : val h g p t = val h' g p t := by
  induction p generalizing t with
  | ret b => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b (hp b) t)
  | ask x k ih => rw [val_ask, val_ask, e x t hp.1]; exact congrArg _ (funext fun r => ih r.1 (hp.2 _) r.2)
theorem only_ite {c : Prop} [Decidable c] {p q : Prog Q R β} (hp : c → Only good p) (hq : Only good q) :
    Only good (if c then p else q) := by
  split_ifs with h
  exacts [hp h, hq]
variable {D : Finset (Fin 256)}

variable (K : Taking F α)
def Store.retrap (k : Store D G) (n : Fin G.R) (s : Trap (numbers univ)) : Store D G :=
  { k with blocks := update k.blocks n ((k.blocks n).1, (k.blocks n).2.1, s) }
theorem retrap_keys (k : Store D G) (n s i) : ((k.retrap n s).ring i).1 = (k.ring i).1 := by
  rcases i with b | i
  · rfl
  · by_cases e : i = n
    · subst e; funext j; simp only [Store.ring, Store.retrap, update_self, Rows.ring]; split_ifs <;> rfl
    · simp only [Store.ring, Store.retrap, update_of_ne e]
def Store.bare (k : Store D G) : Store D G := { k with blocks := fun _ => ((fun _ => keyOf 0, 0), (fun _ => keyOf 0, 0)) }
theorem bare_keyed {k : Store D G} (h1 : k.fixed ∈ (distM 0 (comKeys (G := numbers D) 256)).support)
    (h3 : k.spare ∈ (distM 0 (rows (comKeys 256))).support) : Chain.Keyed 0 k.bare := by
  refine ⟨fun x => keys_cells (G := numbers D) h1 x, fun i j => ?_, fun s hs => ?_⟩
  · rcases i with c | i
    · simp only [Store.ring, Store.bare, Rows.ring]
      split_ifs
      exacts [keys_cells h1 _, keys_cells (mem_rows h3).2 _, keys_cells (mem_rows h3).1 _]
    · simp only [Store.ring, Store.bare, Rows.ring, ite_self, cells_key]
  · cases s with
    | string _ n => exact absurd hs (Nat.not_lt_zero n)
    | fixed c =>
      intro j hj u x l o
      by_cases ha : Covered (G := G) D c (G.home j)
      · simp only [Source.slot, Store.ring, Store.bare, if_pos ha] at o ⊢
        exact (planted_holds (numbers D)).1 _ h1 _ (ha.1 j (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hj⟩)) u x l o
      · simp only [Source.slot, Store.ring, Store.bare, if_neg ha] at o ⊢
        exact rows_bound h3 c j hj u x l o

theorem plant_of (E : Setup) (f : ComKeys E → ℝ≥0∞) (Γ : ∀ κ : Type, (κ → M (ComKeys E × Trap E)) → κ → Closed Bool)
    (hΓ : ∀ κ k i, ENNReal.ofReal (odds (Γ κ k i)) = avg (distM 0 (k i)) fun y => f y.1) :
    (avg (distM 0 (comKeys 0)) fun y => f y.1).toReal ≤ (∑ c ∈ E.C, learning 64 p 6 142 (Γ _ (challenged c)) + E.n / 2 ^ 431) +
      (avg (distM 0 (comKeys E.n)) fun y => f y.1).toReal := by
  obtain ⟨Φ, e⟩ : ∃ Φ : ComKeys E → Closed Bool, ∀ K, fixed (fun _ => ()) (Φ K) true = f K := by
    refine ⟨Γ _ fun K => pure (K, 0), fun K => ?_⟩
    have h := hΓ _ (fun K => pure (K, 0)) K
    rwa [odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lawM_pure, avg_pure] at h
  have h := plants E Φ
  rw [odds_draws, odds_draws] at h
  simp only [e] at h
  refine h.trans_eq (congrArg (· + _ + _) (sum_congr rfl fun c _ => ?_))
  have e' (x) : fixed (fun _ => ()) (draws (challenged c x) >>= fun k => Φ k.1) true =
      fixed (fun _ => ()) (Γ _ (challenged c) x) true := by
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
    refine (odds_draws _ _).trans (Eq.trans ?_ (Maj.Com.of_ofReal (hΓ _ (challenged c) x)).symm)
    simp only [e]; rfl
  simp only [learning, odds_draws, e']
end MoulinUnaided.Whole.KeyStore
