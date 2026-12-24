import SeedEngine.Statement.Pages
import SeedEngine.Proof.PagesRun
import SeedEngine.Proof.PagesEager
import SeedEngine.Proof.PagesCalls
import Common.Tools.Hybrid
/-! A world with pages lies near the plain world behind a layer that makes digests and pages. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical Setting
open Setting.Paging (layer layered)
open scoped ENNReal
variable {G : Setting} {Y : G.Paging} {α σ : Type}

attribute [-instance] instDecidableEqSum instDecidableEqProd

variable (G) in
/-- A name with the reply at its first coin. -/
abbrev Pt := G.Dg × G.K.Λ
variable (Y) in
abbrev Pgs := Fin Y.count → Y.Page
variable (G) in
/-- The answer for a coin. -/
abbrev Exp := G.Expansion × G.Tail

/-! ## First coins as a family of their own -/

def split : (z : G.Hash) → Prog (G.Hash ⊕ Pt G) (Two (Hash.Ans G) fun _ => Exp G) (Hash.Ans G z)
  | .coin rid false o => call (R := Two (Hash.Ans G) fun _ => Exp G) (.inr (rid, o))
  | z => call (R := Two (Hash.Ans G) fun _ => Exp G) (.inl z)

/-- The hash, with another distribution at first coins. -/
def lawP (ρ : PMF (Exp G)) : (z : G.Hash) → PMF (Hash.Ans G z)
  | .coin _ false _ => ρ
  | z => Hash.law G z

def lawS (ρ : PMF (Exp G)) : (c : G.Hash ⊕ Pt G) → PMF (Two (Hash.Ans G) (fun _ => Exp G) c)
  | .inl z => Hash.law G z
  | .inr _ => ρ

def merged (T : Tab (Two (Hash.Ans G) fun _ : Pt G => Exp G)) : Tab (Hash.Ans G)
  | .coin rid false o => T (.inr (rid, o))
  | z => T (.inl z)

theorem split_law (ρ : PMF (Exp G)) (p : Prog G.Hash (Hash.Ans G) α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro (lawP ρ)) p fun _ => none) (fun r => φ r.1) =
      mean (lawWith (ro (lawS ρ)) (p.via split) fun _ => none) fun r => φ r.1 := by
  have := lawWith_abs (h := fun z T => lawWith (ro (lawS ρ)) (split z) T) merged (h' := ro (lawP ρ)) (fun z T => by
    have step (c : G.Hash ⊕ Pt G) (f : Two (Hash.Ans G) (fun _ => Exp G) c → Hash.Ans G z)
        (e₀ : merged T z = (T c).map f) (e₁ : lawP ρ z = (lawS ρ c).map f)
        (e₂ : ∀ v, merged (update T c (some v)) = update (merged T) z (some (f v))) :
        (ro (lawS ρ) c T).map (fun r => (f r.1, merged r.2)) = ro (lawP ρ) z (merged T) := by
      cases e : T c with
      | some v => rw [ro_some _ e, ro_some _ (e₀.trans (by rw [e]; rfl)), PMF.pure_map]
      | none =>
        rw [ro_none _ e, ro_none _ (e₀.trans (by rw [e]; rfl)), e₁, PMF.map_comp, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk (f v)) (e₂ v))
    have plain (hz : ¬ first z) (e₀ : merged T z = T (.inl z)) (e₁ : lawP ρ z = Hash.law G z) :
        (ro (lawS ρ) (.inl z) T).map (fun r => (r.1, merged r.2)) = ro (lawP ρ) z (merged T) := by
      refine step (.inl z) id (e₀.trans (Option.map_id_apply ..).symm) (e₁.trans (PMF.map_id _).symm) fun v => funext fun z' => ?_
      by_cases c : z' = z
      · subst c
        rw [update_self]
        rcases z' with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> first | exact absurd rfl hz | simp [merged]
      · rw [update_of_ne c]
        rcases z' with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> simp [merged, c]
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> simp only [split, lawWith_call] <;>
      try exact plain nofun rfl rfl
    refine step (.inr (rid, o)) id (Option.map_id_apply ..).symm (PMF.map_id _).symm fun v => funext fun z' => ?_
    by_cases c : z' = .coin rid false o
    · subst c; simp [merged]
    · rw [update_of_ne c]
      rcases z' with x | ⟨r, g, e⟩ | ⟨rid', _ | _, o'⟩ | ⟨g, j, i, h, b⟩ <;> simp [merged]
      rw [update_of_ne fun a => c (by cases a; rfl)]) p fun _ => none
  have e : merged (fun _ => none) = (fun _ => none : Tab (Hash.Ans G)) := by
    funext z; rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> rfl
  rw [lawWith_via, ← e, ← this, mean_map]

theorem law_near {ρ : PMF (Exp G)} {δ : ℝ} (near : statDist ρ (unif (Exp G)) ≤ δ) {p : Prog G.Hash (Hash.Ans G) α} {n : ℕ}
    (hp : p.Calls first n) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (lawWith (ro (lawP ρ)) p fun _ => none) (fun r => φ r.1) ≤
      mean (lawWith (ro (Hash.law G)) p fun _ => none) (fun r => φ r.1) + n * .ofReal δ := by
  refine (mean_le_add_excess _ _ fun r => hφ _).trans (add_le_add_right (excess_lawWith (Inv := fun _ => True) (o := first)
    (fun _ _ _ _ _ => trivial) (fun z T _ hz => ?_) (fun z T _ hz => ?_) p n _ hp.law trivial) _)
  · have : lawP ρ z = Hash.law G z := by
      rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> first | rfl | exact absurd rfl hz
    cases e : T z with
    | some v => rw [ro_some _ e, ro_some _ e]
    | none => rw [ro_none _ e, ro_none _ e, this]
  · cases e : T z with
    | some v => rw [ro_some _ e, ro_some _ e]; simp
    | none =>
      rw [ro_none _ e, ro_none _ e]
      refine (excess_map ..).trans ?_
      rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> first | exact excess_le_ofReal near | cases hz

/-! ## The run in the form of the general bound -/

def toCore (Y : G.Paging) : (z : G.Hash) → Prog (G.Hash ⊕ Ask (Pt G) G.Dg) (Two (Hash.Ans G) (Ask.Ans (Pgs Y))) (Hash.Ans G z)
  | .coin rid false o => Y.read <$> call (R := Two (Hash.Ans G) (Ask.Ans (Pgs Y))) (.inr (.inl (rid, o)))
  | z => call (R := Two (Hash.Ans G) (Ask.Ans (Pgs Y))) (.inl z)

variable (k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ))

def coreHost : (c : G.Call ⊕ Y.Raw) → σ →
    Prog (G.Hash ⊕ Ask (Pt G) G.Dg) (Two (Hash.Ans G) (Ask.Ans (Pgs Y))) (Two (Call.Ans G) Y.Ans c × σ)
  | .inl c, s => (k c s).via (toCore Y)
  | .inr (.inl i), s => (·, s) <$> call (R := Two (Hash.Ans G) (Ask.Ans (Pgs Y))) (.inr (.inr (.inl i)))
  | .inr (.inr (κ, p)), s => (fun w : Pgs Y => (w p, s)) <$> call (R := Two (Hash.Ans G) (Ask.Ans (Pgs Y))) (.inr (.inr (.inr κ)))

/-- Digests and pages as one table. -/
def tables : (Pt G → G.Dg) × (G.Dg → Pgs Y) ≃ ((r : Y.Raw) → Y.Ans r) where
  toFun x := fun | .inl i => x.1 i | .inr y => x.2 y.1 y.2
  invFun t := (fun i => t (.inl i), fun κ p => t (.inr (κ, p)))
  left_inv _ := rfl
  right_inv t := funext fun | .inl _ => rfl | .inr _ => rfl

variable (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (s : σ) (φ : α → ℝ≥0∞)

theorem paged_eq (start : PMF σ) :
    mean (lawWith (Y.world start k).answer A (s, fun _ => none)) (fun r => φ r.1) =
      mean (unif (Pt G → G.Dg)) fun d => mean (unif (G.Dg → Pgs Y)) fun g =>
        left (ro (Hash.law G)) (fun a : α × σ => φ a.1) (A.serve (coreHost k) s) (fun _ => none) d g := by
  refine (mean_lawWith_serve Y.oracle.answer (Y.host k) A s (fun _ => none) fun r => φ r.1.1).symm.trans ?_
  refine (eager (ν := Hash.law G) (U := Y.Ans) (fun _ => id) (fun _ => rfl) (fun _ => (PMF.map_id _).symm) _ _
    fun a : α × σ => φ a.1).trans ?_
  rw [← mean_unif_congr tables, mean_unif_prod]
  refine mean_congr _ fun d _ => mean_congr _ fun g _ => ?_
  unfold left
  rw [via_serve, via_serve]
  congr 3
  funext c s
  rcases c with c | i | ⟨κ, p⟩
  · simp only [coreHost, Paging.host, via_via]
    congr 1
    funext z
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> try rfl
    simp only [Paging.expand, toCore, via_bind, via_map, via_call, via_each, answered, chained, pure_bind, each_pure]
    rfl
  · rfl
  · rfl

variable {k} (hk : ∀ z s, k (.hash z) s = (·, s) <$> call z)
include hk

theorem layer_eq (τ : Y.Draws) (g' : Pt G → Pgs Y) (T : Pt G → Option G.Dg) :
    (·.1.1) <$> (A.serve (coreHost k) s).serve (apart τ.1 τ.2.1 fun i => (τ.2.2 i).1 (Y.read (g' i))) T =
      (·.1.1) <$> (((A.serve (layer τ) T).serve k s).via split).via (answered fun i => Y.read (g' i)) := by
  have one (z : G.Hash) (T : Pt G → Option G.Dg) : (toCore Y z).serve (apart τ.1 τ.2.1 fun i => (τ.2.2 i).1 (Y.read (g' i))) T =
      (·, T) <$> (split z).via (answered fun i => Y.read (g' i)) := by
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> try rfl
    simp only [toCore, split, serve_map, serve_call, via_call, apart, answered, map_pure, (τ.2.2 _).2]
  induction A using Prog.induction_do generalizing s T with
  | hp a => rfl
  | hs β p f ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, via_bind, via_sample, map_bind, ih]
  | hc c f ih =>
    rcases c with c | i | ⟨κ, p⟩
    · simp only [serve_seq, serve_call, coreHost, layer, serve_via, one, serve_still, bind_map_left, via_bind, map_bind, ih, via_via]
    · simp only [serve_seq, serve_call, serve_map, coreHost, layer, apart, map_pure, pure_bind, ih]
      congr!
    · simp only [serve_seq, serve_call, serve_map, coreHost, layer, apart, map_pure, pure_bind, ih]
      split_ifs with h
      · simp only [bind_map_left, serve_map, serve_seq, serve_call, hk, via_map, via_bind, via_call, split, answered, pure_bind, map_pure]
      · simp only [serve_pure, via_pure, pure_bind]

/-- The calls that touch a first coin, a digest or a page. -/
def touches : G.Call ⊕ Y.Raw → Bool := Sum.elim active fun _ => true

omit hk in
theorem layer_calls (τ : Y.Draws) {o : G.Call → Bool} {o' : G.Call ⊕ Y.Raw → Bool} (h₁ : ∀ c, o c → o' (.inl c))
    (h₂ : (∃ z, o (.hash z)) → ∀ r, o' (.inr r)) {n : ℕ} (hn : A.Calls o' n) : (layered τ A).Calls o n := by
  refine .map ((Prog.Calls.serve (k := 1) (fun c T => ?_) hn _).mono (one_mul _).le)
  rcases c with c | i | ⟨κ, p⟩
  · exact .map ((Prog.Calls.call c).mono (by cases e : o c <;> simp [h₁ c, e]))
  · trivial
  · simp only [layer]
    split_ifs with h
    · refine .map ((Prog.Calls.call _).mono ?_)
      cases e : o (.hash (.coin h.choose.1 false h.choose.2))
      · simp
      · simp [h₂ ⟨_, e⟩]
    · trivial

variable {A φ}
theorem world_le (hc : ∀ c s, (k c s).Calls first (active c).toNat) (start : PMF σ) {δ : ℝ} (near : Y.Near δ) {n : ℕ}
    (hn : A.Calls touches n) (hφ : ∀ a, φ a ≤ 1) :
    mean ((Y.world start k).law A) φ ≤ mean ((unif Y.Draws).bind fun τ => (direct start k).law (layered τ A)) φ +
      (n * (n / Fintype.card G.Dg) + n * .ofReal δ) := by
  simp only [mean_bind, Env.mean_law]
  rw [mean_comm, ← mean_add_const]
  refine le_trans (le_of_eq (mean_bind ..)) (le_trans (mean_mono _ fun s _ => ?_) (le_of_eq (mean_bind ..).symm))
  refine le_trans (le_of_eq ((mean_map ..).trans (mean_pure ..))) (le_trans ?_ (le_of_eq ((mean_map ..).trans (mean_pure ..)).symm))
  refine (paged_eq k A s φ start).trans_le ((run_le (fun a => hφ _) (n := n) ?_).trans ?_)
  · refine (Prog.Calls.serve (k := 1) (fun c s => ?_) hn _).mono (one_mul _).le
    rcases c with c | i | ⟨κ, p⟩
    · refine Prog.Calls.via (k := 1) (fun z => ?_) (hc c s)
      rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> first | exact .map (.call_one _) | exact .call_zero rfl _
    · exact .map (.call_one _)
    · exact .map (.call_one _)
  rw [add_comm (_ * (_ / _)), ← add_assoc]
  refine add_le_add_left ?_ _
  simp only [← mean_add_const, mean_unif_prod]
  refine mean_mono _ fun d _ => mean_mono _ fun g _ => ?_
  rw [← mean_sections Y.read]
  refine mean_mono _ fun r _ => ?_
  have calls : ((A.serve (layer (d, g, r)) fun _ => none).serve k s).Calls first n :=
    (Prog.Calls.serve (k := 1) (fun c s => (hc c s).mono (one_mul _).ge)
      (layer_calls A (d, g, r) (o := active) (fun _ => id) (fun _ _ => rfl) hn).of_map _).mono (one_mul _).le
  refine le_trans (le_of_eq ?_) ((law_near near calls (φ := fun a => φ a.1.1) fun _ => hφ _).trans (le_of_eq ?_))
  · rw [split_law _ _ fun a : (α × _) × σ => φ a.1.1, eager (ν := Hash.law G) (U := fun _ => Pgs Y) (fun _ => Y.read) (fun _ => rfl) (fun _ => rfl) _ _
      fun a : (α × _) × σ => φ a.1.1]
    refine mean_congr _ fun g' _ => ?_
    have := congrArg (fun p => mean (lawWith (ro (Hash.law G)) p fun _ => none) fun r => φ r.1)
      (layer_eq A s hk (d, g, r) g' fun _ => none)
    simpa only [mean_lawWith_map, Option.getD_none] using this
  · rw [layered, mean_add_const]
    congr 1
    exact (mean_lawWith_serve G.oracle.answer k (A.serve (layer (d, g, r)) fun _ => none) s (fun _ => none)
      fun r => φ r.1.1.1).trans (mean_lawWith_map (under G.oracle.answer k) (fun r => φ r.1) Prod.fst _ _).symm

end SeedEngine.Proof.Pages
