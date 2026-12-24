import Common.Channels.Quantum.Proof.Joins
import Common.Channels.Quantum.Proof.CoreTools
import Common.OracleGames.Proof.Move
/-! # World A' is world true of the hiding host

Fix all openings. Then world true reads the pair of `(c, i)` in place of `G` at the opening of `(c, i)`, and `G` at each
other point. This map from points to cells is one to one, so both worlds read one uniform table. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop Common.Prog Fixed
open scoped ENNReal

section Tools
variable {X X' N Q Q' α σ : Type} {Y : X → Type} {Y' : X' → Type} {U : N → Type} {R : Q → Type} {R' : Q' → Type}
theorem lazy_split (μ : (x : X) → PMF (Y x)) (ω : (n : N) → PMF (U n)) (p : Prog (X ⊕ N) (Two Y U) α) :
    lazy (laws μ ω) p (fun _ => none) = (lazy ω (inline (lazyAns μ) p fun _ => none) fun _ => none).map Prod.fst := by
  have e : lazy μ (aside ω p) (fun _ => none) = lazy (laws μ ω) p fun _ => none := by
    refine (moved _ _ _ _ _ μ ω p _ _).trans ?_
    congr 1 <;> funext c <;> cases c <;> rfl
  rw [← e, lazy_inline, lazy_eq_lawAns, aside, lawWith_map]
/-- A bound at each table of the second family holds where both families are drawn as they are read. -/
theorem le_of_pinned [∀ n, Countable (U n)] (μ : (x : X) → PMF (Y x)) (μ' : (x : X') → PMF (Y' x)) (ω : (n : N) → PMF (U n))
    (p : Prog (X ⊕ N) (Two Y U) α) (p' : Prog (X' ⊕ N) (Two Y' U) α) (F : α → ℝ≥0∞)
    (h : ∀ g, lazy μ (p.via (pinH g)) (fun _ => none) = lazy μ' (p'.via (pinH g)) fun _ => none) :
    mean (lazy (laws μ ω) p fun _ => none) F ≤ mean (lazy (laws μ' ω) p' fun _ => none) F := by
  rw [lazy_split, lazy_split, mean_map, mean_map]
  refine (lazy_le_of_fixed ω _ _ _ _ 0 fun g => ?_).trans_eq (add_zero _)
  have := congrArg (mean · F) (h g)
  simp only [lazy_eq_lawAns, mean_map] at this
  rw [fixed_inline, fixed_inline, add_zero]
  exact this.le
/-- A host whose answers do not read its state. -/
theorem serve_blind {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → Prog Q' R' (R x)} (e : ∀ x s, Prod.fst <$> h x s = g x)
    (p : Prog Q R α) (s : σ) : Prod.fst <$> p.serve h s = p.via g := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => rw [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind]; simp only [ih]
  | hc x k ih => rw [serve_seq, serve_call, via_bind, via_call, ← e x s, bind_map_left, _root_.map_bind]; simp only [ih]
end Tools

variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {Q κ β : Type} {R : Q → Type} (bad : τ.Id → Prop)
theorem winOver_eq (m : Meets Γ Q R κ) (k₀ : κ) (B : Box Q R) (Z : Prog (Core Γ) Core.Ans Prop) : winOver m k₀ B bad Z =
    mean (lazy B.ν (Prod.fst <$> (Z.serve (coreW m bad) (WSt.init k₀)).serve B.host B.b₀) fun _ => none) fun r => ind r.1 := by
  have e : lawOf (inlineCore m B bad) = under (H1 B) (coreW m bad) := by
    funext x u
    exact law_inlineCore m B bad x u.1 u.2.1 u.2.2
  rw [winOver, e, lazy_eq_lawAns, mean_map, mean_lawWith_map, mean_lawWith_serve]
  exact (mean_lawWith_serve (H1 B) (coreW m bad) Z _ _ fun r => ind r.1.1).symm

/-! ## The needs of the parties' code, as calls -/
inductive Need (Γ : Suite ρ) | get (x : Pt Γ) | commit (a : ρ.At) (i : τ.Id) | release (a : ρ.At) (i : τ.Id) (r : Γ.Rnd)
abbrev Need.Ans : Need Γ → Type | .get _ => Γ.Com | .commit .. => (Γ.Rnd × Γ.Com) × Unit | .release .. => Γ.Rnd × Unit
def asking : Meets Γ (Need Γ) Need.Ans Unit :=
  ⟨fun _ x => call (Need.get x), fun a i _ => call (Need.commit a i), fun a i r _ => call (Need.release a i r)⟩
def Meets.meet (m : Meets Γ Q R Unit) : (x : Need Γ) → Prog Q R x.Ans
  | .get x => m.get () x | .commit a i => m.commit a i () | .release a i r => m.release a i r ()
variable (m : Meets Γ Q R Unit)
theorem run_asking (s : WSt Γ Unit) (c) (p : Γ.Code β) : (s.run asking bad c p).via m.meet = s.run m bad c p := by
  rw [WSt.run, via_serve, WSt.run]
  congr 1
  funext y s
  rcases y with ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · cases c with
    | none => rfl
    | some i => simp only [wserve, via_ite, via_map, lookup_via, via_pure]
  · simp only [wserve, asking, via_map, via_call]; rfl
  · rfl
theorem core_asking (x : Core Γ) (s : WSt Γ Unit) : (coreW asking bad x s).via m.meet = coreW m bad x s := by
  rcases x with ⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩
  · simp only [coreW, via_ite, via_map, run_asking, via_pure]
  · simp only [coreW, via_ite, via_pure]
    congr 1
    cases x with
    | commit a δ => simp only [WSt.emit, via_ite, via_bind, run_asking, via_pure]; simp only [asking, via_call]; rfl
    | release a =>
      simp only [WSt.emit]
      split
      · simp only [via_bind, run_asking, via_pure]; simp only [asking, via_call]; rfl
      · rfl
    | _ => simp only [WSt.emit, via_map, run_asking]
  · simp only [coreW, via_ite, run_asking, via_pure]
theorem serve_asking (Z : Prog (Core Γ) Core.Ans Prop) (s : WSt Γ Unit) :
    Z.serve (coreW m bad) s = (Z.serve (coreW asking bad) s).via m.meet := by
  rw [via_serve]; congr 1; funext x s; exact (core_asking bad m x s).symm

/-! ## The two worlds at fixed openings -/
abbrev Stem (Γ : Suite ρ) := ρ.Cx × τ.Id
/-- World true answers a need without reading its state. -/
def trueMeet : (x : Need Γ) → Prog (HCell Γ) HCell.Ans x.Ans
  | .get x => hcell (.name x.1 x.2.1) >>= fun r => if r = x.2.2 then hcell (.own x.1 x.2.1) else hcell (.base x)
  | .commit a i => (fun y => ((default, y), ())) <$> hcell (.own (ρ.ctx a.1) i)
  | .release a i _ => hcell (.own (ρ.ctx a.1) i) >>= fun _ => (·, ()) <$> hcell (.name (ρ.ctx a.1) i)
/-- The host's cells in two families. -/
def sorted : HCell Γ → (Pt Γ ⊕ Stem Γ) ⊕ Stem Γ | .base x => .inl (.inl x) | .own c i => .inl (.inr (c, i)) | .name c i => .inr (c, i)
def back : (z : HCell Γ) → Two (fun _ : Pt Γ ⊕ Stem Γ => Γ.Com) (fun _ : Stem Γ => Γ.Rnd) (sorted z) → z.Ans
  | .base _ => id | .own .. => id | .name .. => id
/-- The cell that world true reads for a point, at the openings `g`. -/
def cellOf (g : Stem Γ → Γ.Rnd) (x : Pt Γ) : Pt Γ ⊕ Stem Γ := if g (stem x) = x.2.2 then .inr (stem x) else .inl x
omit [LinearOrder τ.Id] in
theorem cellOf_injective (g : Stem Γ → Γ.Rnd) : Injective (cellOf g) := fun x y e => by
  unfold cellOf at e
  split_ifs at e with h h'
  · have s : stem x = stem y := Sum.inr.inj e
    have r : x.2.2 = y.2.2 := h.symm.trans (s ▸ h')
    exact Prod.ext (congrArg (·.1) s :) (Prod.ext (congrArg (·.2) s :) r)
  · exact Sum.inl.inj e
theorem simA2 : SimA2 Γ := fun bad Z => by
  rw [winOver_eq, winOver_eq, serve_asking bad meetsA, serve_asking bad meetsH, serve_via, serve_via]
  generalize Z.serve (coreW asking bad) (WSt.init ()) = Y
  rw [serve_blind (h := fun x s => (meetsA.meet x).serve (nameBox Γ).host s) (g := meetsA.meet) (fun x s => by cases x <;> rfl),
    serve_blind (h := fun x s => (meetsH.meet x).serve (hideBox Γ true).host s) (g := trueMeet) fun x s => by
    rcases x with x | _ | _
    · show Prod.fst <$> Prog.ask (HCell.name x.1 x.2.1) _ = Prog.ask _ _
      refine congrArg (Prog.ask _) (funext fun r => ?_)
      show Prod.fst <$> (((·, s) <$> (if r = x.2.2 then hcell (.own x.1 x.2.1) else hcell (.base x))) >>= fun y => pure (y.1, y.2)) =
        if r = x.2.2 then hcell (.own x.1 x.2.1) else hcell (.base x)
      split_ifs <;> rfl
    · rfl
    · rfl]
  have t := Hop.tables.1 _ _ _ _ _ (HCell.law (Γ := Γ)) (laws (fun _ => unif Γ.Com) fun _ => unif Γ.Rnd) sorted back (Y.via trueMeet)
    (fun a b e => by cases a <;> cases b <;> cases e <;> rfl) fun z => by cases z <;> exact PMF.map_id _
  have l : (nameBox Γ).ν = laws (fun _ => unif Γ.Com) fun _ => unif Γ.Rnd := funext fun z => by cases z <;> rfl
  rw [l]
  refine (le_of_pinned (fun _ : Pt Γ => unif Γ.Com) (fun _ : Pt Γ ⊕ Stem Γ => unif Γ.Com) (fun _ : Stem Γ => unif Γ.Rnd) (Y.via meetsA.meet)
    ((Y.via trueMeet).via fun z => back z <$> call (sorted z)) _ fun g => ?_).trans_eq (congrArg (mean · _) t)
  rw [← Hop.tables.1 _ _ _ (fun _ => Γ.Com) (fun _ => Γ.Com) (fun _ => unif Γ.Com) (fun _ => unif Γ.Com) (cellOf g) (fun _ => id) _
    (cellOf_injective g) fun _ => PMF.map_id _]
  simp only [via_via]
  congr 2
  funext x
  rcases x with x | ⟨a, i⟩ | ⟨a, i, r⟩
  · show Prog.ask (cellOf g x) _ = (if g (stem x) = x.2.2 then hcell (.own x.1 x.2.1) else hcell (.base x)).via _
    unfold cellOf
    split_ifs <;> rfl
  all_goals
    show Prog.ask (cellOf g (ρ.ctx a.1, i, g (ρ.ctx a.1, i))) _ = Prog.ask (.inr (ρ.ctx a.1, i)) _
    rw [show cellOf g (ρ.ctx a.1, i, g (ρ.ctx a.1, i)) = .inr (ρ.ctx a.1, i) from if_pos rfl]
    rfl
end Common.Channels.Quantum
