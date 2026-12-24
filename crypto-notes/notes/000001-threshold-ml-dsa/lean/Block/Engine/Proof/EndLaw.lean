import Block.Engine.Proof.EndPlan
import Moulin.Proof.Engine.EndLaw
open Common Common.Coin Shared.Circuit Shared.Circuit.Stock
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.mean_bind Sampler.draw)
export Moulin.Engine (End.belowP End.byH End.byM End.eltP End.ev_bind End.familyP End.lawM_bind End.lawM_map
  End.lawM_serve End.plantP table)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.End
open Classical Finset
open _root_.Common (each gauss)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ τ ι Q' Q'' : Type} {R : Q' → Type}
variable {h : (x : Q') → σ → PMF (R x × σ)} {H : Bytes → Out}

theorem Has.pure (a : α) : Has h (Pure.pure a) (.pure a) := fun s => (PMF.pure_map (·, s) a).symm
theorem Has.bind {p : Coin.Prog Q' R α} {μ : PMF α} {f : α → Coin.Prog Q' R β} {ν : α → PMF β} (hp : Has h p μ)
    (hf : ∀ a, Has h (f a) (ν a)) : Has h (p >>= f) (μ.bind ν) := fun s => by
  rw [ev_bind, hp, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun a => hf a s)
theorem Has.map {p : Coin.Prog Q' R α} {μ : PMF α} (hp : Has h p μ) (f : α → β) : Has h (f <$> p) (μ.map f) :=
  hp.bind fun _ => .pure _
theorem Has.call {x : Q'} {μ : PMF (R x)} (hx : ∀ s, h x s = μ.map (·, s)) : Has h (Coin.call x) μ := fun s => by
  rw [← hx]; exact PMF.bind_pure _
theorem Has.each {n : ℕ} {p : Fin n → Coin.Prog Q' R α} {μ : Fin n → PMF α} (hp : ∀ i, Has h (p i) (μ i)) :
    Has h (Common.each n p) (Common.each n μ) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (hp 0).bind fun a => (ih fun i => hp i.succ).bind fun v => .pure _
theorem Has.family [Fintype ι] {p : ι → Coin.Prog Q' R α} {μ : ι → PMF α} (hp : ∀ i, Has h (p i) (μ i)) :
    Has h (Engine.family p) (familyP μ) := (Has.each fun _ => hp _).map _
theorem Has.elt {p : Coin.Prog Q' R ℤ} {μ : PMF ℤ} (hp : Has h p μ) (d : ℕ) : Has h (Engine.elt d p) (eltP d μ) :=
  (Has.each fun _ => hp).map _
theorem Has.below (N : ℕ) : Has h (Engine.below N) (belowP N) := fun s => by
  rw [belowP, PMF.map_comp]; rfl
theorem Has.unif (β : Type) [Fintype β] [Nonempty β] : Has h (Coin.unif β) (PMF.uniformOfFintype β) := fun s => by
  rw [← lawH_unif (H := 0) β, Coin.unif, Coin.unif, lawH_coin, PMF.map_bind]
  simp only [ev, lawH_ret, PMF.pure_map]
theorem Has.table (s : ℝ) (K n : ℕ) : Has h (Engine.table s K n) (Sampler.draw s K n) := (Has.unif _).map _
theorem Has.value {p : Coin.Prog Q' R ℤ} {μ : PMF ℤ} (hp : Has h p μ) (ws : List ℕ) {a : Coin.Prog Q' R ℤ} {ν : PMF ℤ}
    (ha : Has h a ν) : Has h (ws.foldl (fun acc (k : ℕ) => do Pure.pure ((← acc) + k * (← p))) a)
      (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← μ; Pure.pure (v + k * x)) ν) := by
  induction ws generalizing a ν with
  | nil => exact ha
  | cons k ws ih => exact ih (ha.bind fun v => hp.bind fun x => .pure _)
def stringP (G : Setup) : PMF (Crs G) := let u (d N : ℕ) := eltP d (belowP N)
  (familyP fun _ => u 1 Q).bind fun a => (familyP fun _ => u 1 Q).bind fun ka => (u 1 Q0).bind fun ca =>
    (u 1 Q0).bind fun cb => (u 1 Q).bind fun cm => (familyP fun _ => familyP fun _ => u 16 Q0).bind fun Ae =>
      (familyP fun _ => familyP fun _ => familyP fun _ => u 16 Q0).bind fun W => .pure ⟨a, ka, ca, cb, cm, Ae, W⟩
attribute [local irreducible] Engine.elt Engine.family eltP familyP in
theorem Has.string : Has h crs (stringP G) :=
  have u (d N : ℕ) : Has h (Engine.elt d (Engine.below N)) (eltP d (belowP N)) := (Has.below N).elt d
  (Has.family fun _ => u _ _).bind fun _ => (Has.family fun _ => u _ _).bind fun _ => (u _ _).bind fun _ =>
    (u _ _).bind fun _ => (u _ _).bind fun _ => (Has.family fun _ => .family fun _ => u _ _).bind fun _ =>
      (Has.family fun _ => .family fun _ => .family fun _ => u _ _).bind fun _ => .pure _

theorem has_lawH (p : Coin.P α) : Has (byH H) p (lawH H p) := fun u => by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | coin n k ih => simp only [ev, ih, lawH_coin, PMF.map_bind]
  | ask x k ih => simp only [ev, byH, PMF.pure_bind, ih, lawH_ask]
theorem has_lawM (p : M α) : Has (byM H) p (distM H p) := fun u => by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | coin n k ih => simp only [ev, ih, distM, PMF.map_bind]
  | ask x k ih => cases x <;> simp [ev, byM, ih, distM, PMF.map_bind, PMF.bind_map, Function.comp_def]
theorem Has.unique {p : Coin.Prog Q' R α} {μ ν : PMF α} (h1 : Has h p μ) (h2 : Has h p ν) (s : σ) : μ = ν := by
  have := congrArg (PMF.map Prod.fst) ((h1 s).symm.trans (h2 s))
  simpa only [PMF.map_comp, Function.comp_def, show (fun a : α => a) = id from rfl, PMF.map_id] using this
theorem Has.lawH {p : Coin.P α} {μ : PMF α} (hp : Has (byH H) p μ) : Stock.lawH H p = μ := (has_lawH p).unique hp ()
theorem Has.lawM {p : M α} {μ : PMF α} (hp : Has (byM H) p μ) : distM H p = μ := (has_lawM p).unique hp ()
theorem Has.of_lawH {p : Coin.Prog Q' R α} {p' : Coin.P α} {μ : PMF α} (hp : Has h p μ) (hp' : Has (byH H) p' μ) :
    Has h p (Stock.lawH H p') := hp'.lawH ▸ hp
theorem lawH_string : lawH H crs = stringP G := Has.string.lawH
theorem lawM_string : distM H crs = stringP G := Has.string.lawM
theorem Has.gauss (s c : ℝ) : Has (byM H) (Coin.call (Ask.gauss s c)) (Common.gauss s c) := .call fun _ => rfl
theorem Has.built (l : Dist) : Has h l.built (l.pmf false) := by
  cases l with
  | small => exact (Has.table 4.2 48 16).of_lawH (.table 4.2 48 16)
  | wide i last => exact ((Has.table 13.2 155 16).value _ (.pure 0)).of_lawH ((Has.table 13.2 155 16).value _ (.pure 0))
  | around s c => exact .pure _

variable (U : Upper F)
theorem lawM_around (p : Mid F α) (u : U.σ) : distM H (p.serve (around U) u) = ev (top H U (fun e l => l.pmf e) true) p u := by
  refine lawM_serve _ (fun x u => ?_) p u
  cases x with
  | base x => rfl
  | enter v e => rfl
  | draw e l =>
    refine (lawM_map _ _).trans (congrArg (PMF.map _) ?_)
    cases e
    · exact (Has.built l).lawM
    · exact (Has.gauss _ _).lawM
theorem lawM_shut (p : Mid F α) (u : U.σ) : distM H (p.serve (shut U) u) = ev (top H U (fun e l => l.pmf e) false) p u := by
  refine lawM_serve _ (fun x u => ?_) p u
  cases x with
  | base x => rfl
  | enter v e => rfl
  | draw e l =>
    refine (lawM_map _ _).trans (congrArg (PMF.map _) ?_)
    cases e
    · exact (Has.built l).lawM
    · exact (Has.gauss _ _).lawM
theorem Has.draw (δ : Bool → Dist → PMF ℤ) (ent e : Bool) (l : Dist) :
    Has (top H U δ ent) (Coin.call (Top.draw e l)) (δ e l) := .call fun _ => rfl
attribute [local irreducible] Engine.elt Engine.family eltP familyP in
theorem Has.plant (δ : Bool → Dist → PMF ℤ) (ent : Bool) :
    Has (top H U δ ent) trapdoor (plantP G (δ true (.around 3.2 0))) :=
  have g := Has.family fun _ : Fin 6 => (Has.draw (H := H) U δ ent true (.around 3.2 0)).elt 16
  .family fun _ => .family fun _ => g.bind fun _ => g.bind fun _ => .pure _
def pays (H : Bytes → Out) (δ : Bool → Dist → PMF ℤ) (ent : Bool) (p : F.I → Mid F α) (g : α × U.σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (distM H U.init) fun r => mean (ev (top H U δ ent) (p r.1) r.2) g
theorem mean_play (p : F.I → Mid F α) (g : α × U.σ → ℝ≥0∞) :
    mean (distM H (U.play p)) g = pays U H (fun e l => l.pmf e) true p g := by
  simp only [Upper.play, lawM_bind, Base.mean_bind, lawM_around, pays]
end MoulinBlock.Engine.End
