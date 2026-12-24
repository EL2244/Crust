import MoulinUnaided.Proof.Whole.Committees.LinesPartOthers
import MoulinUnaided.Proof.Whole.Committees.ToldBaseSide
import MoulinUnaided.Whole.Digest.Handed
open Common Common.Hop MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares under relay val_sim val_relay inv_law avg_line)
open Common (Game Layer Nothing onBelow)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Says G It} {nb : ℕ} {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
open MoulinUnaided.Whole.DigestLayer.Handed.Side (start)
open Common.Hop (val)
open Shared.Gauss.Tool

variable {ask : (z : Λ.Z) → Prog Q R (Λ.V z)} {x : Fin (n + 1)} {Inv : ∀ x, Λ.σ x → Prop}
variable (keeps : ∀ x q s, Inv x s → Leaves (Inv x ·.2) (Λ.host x q s))
  (asks : ∀ x z s, Inv x s → (ask z).serve (Λ.host x) s = (·, s) <$> call (Sum.inr z))
  (same : ∀ q, B.free q → ∃ f, ∀ x s, Inv x s → Λ.host x q s = (·, s) <$> f)
variable (x Inv) in
structure Joins (s : P × Side.St G It Λ) (t : (Λ.σ x × Tab Λ.V) × Tab Nothing) (u : (P × Side.St G It Λ) × Tab Λ.V) : Prop where
  (par : u.1.1 = s.1) (tab : u.2 = t.1.2) (own : u.1.2 x = ((s.2 x).1, t.1.1)) (rest : ∀ x' ≠ x, u.1.2 x' = s.2 x')
  (inv : ∀ x', Inv x' (u.1.2 x').2)
theorem Joins.book {s t u} (h : Joins (G := G) (It := It) (P := P) x Inv s t u) (x') : (u.1.2 x').1 = (s.2 x').1 := by
  by_cases e : x' = x
  exacts [by rw [e, h.own], by rw [h.rest x' e]]
include keeps asks same in
theorem line_sim {s t u} (h : Joins (G := G) (It := It) (P := P) x Inv s t u) (x') (L : Prog Q R (β × Seeded.Book G It))
    {F : β × P × Side.St G It Λ → _ → ℝ≥0∞} {F' : β × (P × Side.St G It Λ) × Tab Λ.V → ℝ≥0∞}
    (fin : ∀ r s' t' u', Joins x Inv s' t' u' → F' (r, u') ≤ F (r, s') t') :
    Hop.val (Λ.at x').law (fun r z => F' (r.1, (u.1.1, Function.update u.1.2 x' (r.2, z.1)), z.2)) L ((u.1.2 x').2, u.2) ≤
      Hop.val (under Λ x) (fun r => F (r.1.1, s.1, Function.update s.2 x' (r.1.2, r.2))) (L.serve (relay B ask x x') (s.2 x').2) t := by
  have inv {b w} (hw : Inv x' w) (x'') : Inv x'' (Function.update u.1.2 x' (b, w) x'').2 := by
    by_cases e : x'' = x'
    exacts [by subst e; simpa using hw, by rw [Function.update_of_ne e]; exact h.inv _]
  by_cases hx : x' = x
  · subst hx
    refine val_sim (fun _ t z => t.1 = z ∧ Inv x' z.1) (fun q w t z F F' ⟨e, hz⟩ le => ?_) L
      (fun r w t z ⟨e, hz⟩ => fin _ _ _ _ ⟨h.par, by rw [e], by simp [e], fun y hy => by simp [hy, h.rest y hy], inv hz⟩) _ _ _
      ⟨by rw [h.own, h.tab], h.inv _⟩
    subst e
    rw [relay, if_pos (.inl rfl)]
    refine (avg_le_avg fun r hr => le r.1 w (r.2, t.2) r.2 ⟨rfl, inv_law keeps hz r hr⟩).trans (ge_of_eq ?_)
    exact (val_ask ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun r => val_ret ..)))
  · have own : Inv x t.1.1 := by simpa [h.own] using h.inv x
    refine val_sim (fun w t' z => t' = ((t.1.1, z.2), t.2) ∧ w = z.1 ∧ Inv x' z.1) (fun q w t' z F F' ⟨e, e', hz⟩ le => ?_) L
      (fun r w t' z ⟨e, e', hz⟩ => fin _ _ _ _ ⟨h.par, by rw [e], by simp [e, Ne.symm hx, h.own], fun y hy => ?_, inv hz⟩) _ _ _
      ⟨by rw [h.tab], by rw [h.rest x' hx], h.inv _⟩
    · subst e e'
      rw [val_relay asks same hx own hz]
      exact avg_le_avg fun r hr => le _ _ _ _ ⟨rfl, rfl, inv_law keeps hz r hr⟩
    · by_cases e : y = x'
      exacts [by subst e; simp [e'], by simp [e, h.rest y hy]]
variable (B A Y nb Λ) in
def line {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (p : P) (x : Fin (n + 1))
    (y : Seeded.Call B) (s : Side.St G It Λ) : Prog Q' R' (y.Reply × Side.St G It Λ) :=
  (fun r => (r.1.1, Function.update s x (r.1.2, r.2))) <$> (ofCoins (Seeded.layer (A p) B Y nb y (s x).1)).serve (serve x) (s x).2
variable (x Inv) in
structure Joined (s : P × All G It Λ) (t : (Λ.σ x × Tab Λ.V) × Tab Nothing) (u : (P × All G It Λ) × Tab Λ.V) : Prop where
  (lines : Joins x Inv (s.1, s.2.lines) t ((u.1.1, u.1.2.lines), u.2)) (born : u.1.2.born = s.2.born) (ended : u.1.2.ended = s.2.ended)
include keeps asks same in
theorem step_sim {p l e s u t T} (h : Joins x Inv (p, s) t ((p, u), T)) (x') (y : Seeded.Call B) (g : y.Reply → β) (b : y.Reply → List ℕ)
    {F : β × P × All G It Λ → _ → ℝ≥0∞} {F' : β × (P × All G It Λ) × Tab Λ.V → ℝ≥0∞}
    (fin : ∀ r s' t' u', Joined x Inv s' t' u' → F' (r, u') ≤ F (r, s') t') :
    avg (lazyT Λ.ν (raise ((fun r => (g r.1, p, ⟨b r.1, e, r.2.lines⟩)) <$> (fun r => (r.1, (⟨l, e, r.2⟩ : All G It Λ))) <$>
      line B A Y nb Λ Λ.host p x' y u)) T) (fun r => F' (r.1.1, r.1.2, r.2)) ≤
      Hop.val (under Λ x) F ((fun r => (g r.1, p, ⟨b r.1, e, r.2.lines⟩)) <$> (fun r => (r.1, (⟨l, e, r.2⟩ : All G It Λ))) <$>
        line B A Y nb Λ (relay B ask x) p x' y s) t := by
  rw [line, line, Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, avg_line, Hyb.val_map,
    show (u x').1 = (s x').1 from h.book x']
  exact line_sim keeps asks same h x' _ (F := fun r => F (g r.1, r.2.1, ⟨b r.1, e, r.2.2⟩))
    (F' := fun r => F' (g r.1, (r.2.1.1, ⟨b r.1, e, r.2.1.2⟩), r.2.2)) fun _ _ _ _ e => fin _ _ _ _ ⟨e, rfl, rfl⟩
include keeps asks same in
theorem call_sim {p l e s u t T} (h : Joins x Inv (p, s) t ((p, u), T)) (y : Call B Λ)
    {F : y.Reply × P × All G It Λ → _ → ℝ≥0∞} {F' : y.Reply × (P × All G It Λ) × Tab Λ.V → ℝ≥0∞}
    (fin : ∀ r s' t' u', Joined x Inv s' t' u' → F' (r, u') ≤ F (r, s') t')
    (flat : ∀ r r' u', x ∈ u'.1.2.ended → F' (r, u') = F' (r', u')) :
    avg (lazyT Λ.ν (raise ((fun r => (r.1, p, r.2)) <$> host B A Y nb route Λ Λ.host p y ⟨l, e, u⟩)) T) (fun r => F' (r.1.1, r.1.2, r.2)) ≤
      Hop.val (under Λ x) F ((fun r => (r.1, p, r.2)) <$> host B A Y nb route Λ (relay B ask x) p y ⟨l, e, s⟩) t := by
  have plain {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (x' y v) :
      (fun r => (r.1, p, (⟨l, e, r.2.lines⟩ : All G It Λ))) <$> (fun r => (r.1, (⟨l, e, r.2⟩ : All G It Λ))) <$> line B A Y nb Λ serve p x' y v =
      (fun r => (r.1, p, r.2)) <$> (fun r => (r.1.1, (⟨l, e, Function.update v x' (r.1.2, r.2)⟩ : All G It Λ))) <$>
        (ofCoins (Seeded.layer (A p) B Y nb y (v x').1)).serve (serve x') (v x').2 := by
    simp only [line, Functor.map_map]
  cases y with
  | pass x' y off =>
    have shape {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (v) :
        (fun r => (r.1, p, r.2)) <$> host B A Y nb route Λ serve p (.pass x' y off) ⟨l, e, v⟩ = if Admits B A route Λ p ⟨l, e, v⟩ x' y then
          (fun r => ((r.1.1, widen x' r.1.2), p, ⟨births B l y r.1.2, e, r.2.lines⟩)) <$> (fun r => (r.1, (⟨l, e, r.2⟩ : All G It Λ))) <$>
            line B A Y nb Λ serve p x' (.pass y off) v
        else pure (((none, (v x').1), .nothing), p, ⟨l, e, v⟩) := by
      simp only [host]
      split_ifs
      exacts [by simp only [line, Functor.map_map], rfl]
    have ad : Admits B A route Λ p ⟨l, e, u⟩ x' y ↔ Admits B A route Λ p ⟨l, e, s⟩ x' y := by
      have e : ∀ x, (u x).1 = (s x).1 := h.book
      simp only [Admits, e]
    rw [shape, shape, show (u x').1 = (s x').1 from h.book x', if_congr ad rfl rfl]
    split_ifs
    · exact step_sim keeps asks same h x' (.pass y off) (fun r => (r.1, widen x' r.2)) (fun r => births B l y r.2) fin
    · exact (avg_pure ..).trans_le ((fin _ (p, ⟨l, e, s⟩) t ((p, ⟨l, e, u⟩), T) ⟨h, rfl, rfl⟩).trans (val_ret (under Λ x) F _ t).ge)
  | book x' =>
    simp only [host]
    split_ifs
    · rw [show (u x').1 = (s x').1 from h.book x']
      exact (avg_pure ..).trans_le ((fin _ (p, ⟨l, e, s⟩) t ((p, ⟨l, e, u⟩), T) ⟨h, rfl, rfl⟩).trans (val_ret (under Λ x) F _ t).ge)
    · rw [← plain Λ.host x' .book, ← plain (relay B ask x) x' .book]
      exact step_sim keeps asks same h x' .book id (fun _ => l) fin
  | free y =>
    simp only [host]
    rw [← plain Λ.host 0 (.free y), ← plain (relay B ask x) 0 (.free y)]
    exact step_sim keeps asks same h 0 (.free y) id (fun _ => l) fin
  | drop x' =>
    refine (avg_pure ..).trans_le (le_trans ?_ (val_ret (under Λ x) F _ t).ge)
    show F' ((u x').2, (p, ⟨l, insert x' e, u⟩), T) ≤ F ((s x').2, p, ⟨l, insert x' e, s⟩) t
    refine le_trans (le_of_eq ?_) (fin _ _ t ((p, ⟨l, insert x' e, u⟩), T) ⟨h, rfl, rfl⟩)
    by_cases hx : x' = x
    exacts [flat _ _ _ (hx ▸ mem_insert_self ..), by rw [show u x' = s x' from h.rest x' hx]]
end MoulinUnaided.Whole.DigestLayer.Handed
