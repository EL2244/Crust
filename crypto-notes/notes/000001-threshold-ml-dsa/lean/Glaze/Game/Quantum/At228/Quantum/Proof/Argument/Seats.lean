import Glaze.Game.Quantum.At228.Quantum.Statement.Argument
import Glaze.Game.Quantum.Proof.Argument.Averages
import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Ideal
import Quantum.Proof.BaseLive
import Glaze.Game.Quantum.Proof.Argument.Seats
/-! # The simulator and the board under any host of queries, extractions and private calls -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Tied bindAs blocks filled first game₂ ideal_prove leaves_seq proveAs pure_map' radius)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (maps)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Quantum.Argument.Reduce
export Glaze.Game.Quantum.Argument.Reduce (law_fixed leaves_then leaves_via)
end Glaze.Game.At228.Quantum.Argument.Reduce
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument At228.Argument.Host
open _root_.Quantum.Extract (Call lift)
open _root_.Quantum.Extract renaming beside → besides
open Finset hiding image
variable {Γ : Setting} {α β τ : Type}
attribute [local irreducible] HashTree.grow each work

/-- A host of the calls of the simulator. -/
abbrev Depth (Γ : Setting) (τ : Type) := (y : Call (Cell Γ) (Tag Γ) (Apart Γ)) → τ → PMF (y.Reply Dig Apart.Ans × τ)
/-- The simulator with the state of its host. -/
abbrev Seat (Γ : Setting) (τ : Type) := Bench Γ × τ
variable (H : Depth Γ τ) (C : Finset (Party Γ.ρ)) (d : Seat Γ τ)
def seated (p : Deep Γ (α × Bench Γ)) : PMF (α × Seat Γ τ) := (lawWith H p d.2).map fun r => (r.1.1, r.1.2, r.2)
def madeLaw (r : Root Γ) (B : ℕ) : PMF (Seat Γ τ) := lawWith H (d.1.made r B) d.2
def lookLaw (r : Root Γ) (B : ℕ) := seated H d (d.1.look C r B)
def openLaw (id : B32) (i : Party Γ.ρ) (s : Shown) := seated H d (d.1.opening id i s)
def checkLaw (o : Opening) (r : Root Γ) (B : ℕ) (s : Shown) : PMF (Prop × τ) := lawWith H (d.1.reads (o.check r B s)) d.2
/-- The honest pools, in the form that the classical lemmas read. -/
def deskOf (g : Bench Γ) : Desk Γ := { faked := g.faked }

section Leaves
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
theorem leaves_pen {p : Pen Γ α} (h : Leaves P p) (g : Bench Γ) (toils : Bool) : Leaves (fun r => P r.1 ∧ r.2.faked = g.faked) (g.pen toils p) := by
  induction p generalizing g with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b => ih b (h b) g
  | ask x k ih =>
    refine leaves_then (P := fun r => r.2.faked = g.faked) ?_ fun r e => _root_.Quantum.Live.imp (ih r.1 (h r.1) r.2) fun _ y => ⟨y.1, y.2.trans e⟩
    rcases x with z | ⟨z, v⟩ <;> cases z <;> first | exact rfl | exact leaves_seq fun _ => rfl | skip
    refine leaves_seq fun _ => ?_
    show Bench.faked (if _ then _ else _) = _
    split <;> rfl
theorem leaves_plant {n x p top} (h : 0 < n) : Leaves (fun r => r.1.top = top) (plant (Γ := Γ) n x p top) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  refine leaves_seq fun _ => ?_
  dsimp only; split <;> exact leaves_seq fun _ => leaves_seq fun _ => rfl
end Leaves
variable {H C d}
theorem mem_seated {p : Deep Γ (α × Bench Γ)} {P : α × Bench Γ → Prop} (h : Leaves P p) {x} (hx : x ∈ (seated H d p).support) : P (x.1, x.2.1) := by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  exact lawWith_leaves h _ r hr
theorem made_mem {r B d'} (hB : 0 < B) (hK : 0 < Γ.ρ.K) (h : d' ∈ (madeLaw H d r B).support) :
    ∃ m, d'.1.faked = update d.1.faked (r.1, r.2.1) (some m) ∧ m.tree.top = r.2.2 ∧ ∀ b < B, m.block b ≠ none := by
  refine lawWith_leaves (P := fun g : Bench Γ => ∃ m, g.faked = update d.1.faked (r.1, r.2.1) (some m) ∧ m.tree.top = r.2.2 ∧
    ∀ b < B, m.block b ≠ none) ?_ _ d' h
  refine leaves_seq fun _ => leaves_seq fun _ => leaves_then (leaves_via (leaves_plant ?_) _) fun y e => ⟨_, rfl, e, fun b hb => by simp [hb]⟩
  exact Nat.clog_pos one_lt_two (by nlinarith)
theorem look_mem {r B x} (h : x ∈ (lookLaw H C d r B).support) : x.2.1.faked = d.1.faked := by
  refine mem_seated (P := fun y => y.2.faked = d.1.faked) ?_ h
  unfold Bench.look; cases d.1.found r
  · exact leaves_seq fun _ => rfl
  · rfl
theorem open_mem {id i c m x} (e : d.1.faked (id, i) = some m) (hb : m.block (c.1 / Γ.ρ.K) ≠ none)
    (h : x ∈ (openLaw H d id i c).support) : x.1.isSome ∧ x.2.1.faked = d.1.faked := by
  refine mem_seated (P := fun y => y.1.isSome ∧ y.2.faked = d.1.faked) ?_ h
  rw [Bench.opening, e]
  refine leaves_pen (P := fun o : Option Opening => o.isSome) ?_ _ _
  obtain ⟨⟨leaves, f⟩, e⟩ := Option.ne_none_iff_exists'.1 hb
  simp only [Faked.prove, e, Option.elim_some]
  repeat refine leaves_seq fun _ => ?_
  rfl

/-! ## The board -/
variable (H C d) (n : Noted Γ) (b : Ideal Γ)
def useLaw (x : Use Γ) (e : Seat Γ τ × Ideal Γ) : PMF (x.Ans × Seat Γ τ × Ideal Γ) :=
  (lawWith H (benching C n x (e.1.1, e.2)) e.1.2).map fun r => (r.1.1, (r.1.2.1, r.2), r.1.2.2)
theorem use_commit (id i B e) : useLaw H C n (.commit id i B e) (d, b) = (Common.unif Dig).bind fun root =>
    (madeLaw H d (id, i, root) B).map fun d' =>
      (root, d', bindAs b (id, i, root) (some (some i, fun m => if m < B * Γ.ρ.K then some (e m) else none))) := by
  simp only [useLaw, benching, lawWith_seq, lawWith_sample, ideal₂, Option.elim_some, PMF.bind_map, PMF.map_bind, lawWith_pure, PMF.pure_map,
    Function.comp_def]; rfl
theorem use_accept (r B) : useLaw H C n (.accept r B) (d, b) =
    (lookLaw H C d r B).map fun x => ((), x.2, bindAs b r (some (none, x.1))) := by
  simp only [useLaw, benching, lawWith_seq, lawWith_sample, ideal₂, lookLaw, seated, PMF.map_comp, PMF.map_bind, pure_map', lawWith_pure]
  congr 1; funext x; exact (PMF.pure_bind ..).trans (PMF.pure_map ..)
theorem use_prove (id i s r) : useLaw H C n (.prove id i s r) (d, b) =
    let y := proveAs C (some i) (id, i, (d.1.faked (id, i)).elim 0 (·.tree.top)) s r b
    (if y.1 then openLaw H d id i s.shown else .pure (none, d)).map fun x => (x.1, x.2, y.2) := by
  simp only [useLaw, benching, lawWith_seq, lawWith_sample, ideal_prove, PMF.pure_map, PMF.pure_bind]
  split
  · simp only [lawWith_seq, openLaw, seated, PMF.map_comp, PMF.map_bind, lawWith_pure, PMF.pure_map]; rfl
  · simp only [pure_bind, lawWith_pure, PMF.pure_map]
theorem use_verify (r s o) : useLaw H C n (.verify r s o) (d, b) =
    (checkLaw H d o r ((n.size r.1).getD 0) s.shown).map fun x =>
      let b' := (proveAs C none r s (radiusFor ((d.1.found r).getD fun _ => none) s) b).2
      if x.1 then (decide (b'.proved (r, s.shown) ≠ none), (d.1, x.2), b') else (false, (d.1, x.2), b) := by
  simp only [useLaw, benching, lawWith_seq, PMF.map_bind, checkLaw]
  congr 1; funext x
  by_cases h : x.1
  · simp only [h, if_true, lawWith_seq, lawWith_sample, ideal_prove, PMF.pure_bind, PMF.pure_map, lawWith_map, Function.comp]
    exact (congrArg (PMF.map _) (PMF.map_comp ..)).trans ((PMF.map_comp ..).trans (PMF.pure_map ..))
  · simp only [h, if_false, Function.comp, lawWith_pure, PMF.pure_map]

/-! ## The environment beside the board -/
variable (cap : ℕ)
def useHost := under H (serving C cap (fun z (s : Bench Γ × Ideal Γ) => (·, s) <$> s.1.read z) (benching C))
theorem law_use {C cap} {x : Use Γ} {n g b u} (h : Noted.Allows n C cap x) : lawWith (useHost H C cap) (use x) ((n, g, b), u) =
    (useLaw H C n x ((g, u), b)).map fun r => (r.1, (n.after x, r.2.1.1, r.2.2), r.2.1.2) := by
  simp only [use, lawWith_call, useHost, under, serving, if_pos h, lawWith_map, useLaw, PMF.map_comp]; rfl
variable (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening)
/-- Coins, opening, simulator and board. -/
abbrev Side (Γ : Setting) (τ : Type) := (Ideal Γ × Option Opening) × Seat Γ τ × Ideal Γ
/-- The calls of a step, where no use is refused. -/
def unbarred : (x : Ask₂ Γ) → Side Γ τ → PMF (x.Ans × Side Γ τ)
  | .take id S B, u => (ideal₂ (· ∈ C) (some i) (.take id S B) u.1.1).map fun r => (r.1, (r.2, u.1.2), u.2)
  | .commit id e, u => (useLaw H C {} (.commit id i (blocks u.1.1 id) (filled e)) u.2).map fun r => (r.1, u.1, r.2)
  | .accept r, u => (useLaw H C {} (.accept r (blocks u.1.1 r.1)) u.2).map fun r => (r.1, u.1, r.2)
  | .prove r c radius, u => (useLaw H C {} (.prove r.1 i c radius) u.2).map fun r => (Option.isSome r.1, (u.1.1, r.1), r.2)
  | .verify r c, u => (os r.2.1).elim (.pure (false, u)) fun o =>
      (useLaw H C { size := fun id => some (blocks u.1.1 id) } (.verify r c o) u.2).map fun r => (r.1, u.1, r.2)
  | .make .., u | .bind .., u => .pure ((), u)
theorem unbarred_call (x : Ask₂ Γ) (G v u) (ready : Host.Ready C cap i x G) (rel : G = (v.1.1, v.2.1.1) ∧ u = (v.1, (v.2.1.2.1, v.2.2), v.2.1.2.2)) :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', Host.Goes C i x G r.1 G' ∧ G' = (r.2.1.1, r.2.2.1.1) ∧
        r'.2 = (r.2.1, (r.2.2.1.2.1, r.2.2.2), r.2.2.1.2.2))
      (under (useHost H C cap) (using' C i os) x v) (unbarred H C i os x u) := by
  obtain ⟨⟨z, o⟩, ⟨n, g, b⟩, t⟩ := v
  obtain ⟨rfl, rfl⟩ := rel
  cases x with
  | make | bind => simp only [under, using', unbarred, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, _, rfl, rfl, rfl⟩
  | take id S B =>
    simp only [under, using', unbarred, lawWith_map, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r hr => ⟨rfl, (r.2, n), ⟨hr, rfl⟩, rfl, rfl⟩
  | commit id f =>
    simp only [under, using', unbarred, lawWith_map, law_use H ready.2, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | accept r =>
    simp only [under, using', unbarred, lawWith_map, law_use H (x := .accept r _) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨trivial, _, rfl, rfl, rfl⟩
  | prove r c radius =>
    simp only [under, using', unbarred, lawWith_map, law_use H (x := .prove r.1 i c radius) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | verify r c =>
    simp only [under, using', unbarred]
    rcases os r.2.1 with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, rfl, rfl⟩
    · have : useLaw H C n (.verify r c y) ((g, t), b) = useLaw H C { size := fun id => some (blocks z id) } (.verify r c y) ((g, t), b) := by
        simp only [use_verify, show n.size r.1 = _ from ready.2.1]
      simp only [Option.elim_some, lawWith_map, law_use H (x := .verify r c y) ready.2.2, this, PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩

/-! ## The game over the board, below the reduction -/
variable {Z : Type} {V : Z → Type} (g : Host.Fixed Γ) (gz : (z : Z) → V z) (Qa Qs Qr : ℕ)
/-- The game at fixed oracles. It passes the private calls on. -/
def ground : (x : Move (scheme₂ Γ) ⊕ Z ⊕ Apart Γ) → Config (scheme₂ Γ) → Prog (Apart Γ) Apart.Ans (Under₂ V x × Config (scheme₂ Γ))
  | .inl x, c => ((model₂ Γ Qa Qs Qr).answer x c).via fun y => pure (g y)
  | .inr (.inl z), c => pure (gz z, c)
  | .inr (.inr z), c => (·, c) <$> call z
theorem bench_ground (p : Deep Γ α) (c) : (bench p).serve (besides (ground g gz Qa Qs Qr)) c = (·, c) <$> p := by
  rw [bench, serve_via]
  refine Eq.trans (congrArg (p.serve · c) ?_) ((serve_still call p c).trans (by rw [via_self]))
  funext y s; cases y <;> rfl
def groundHost := under H (besides (ground g gz Qa Qs Qr))
theorem law_bench (p : Deep Γ α) (c u) : lawWith (groundHost H g gz Qa Qs Qr) (bench p) (c, u) = (lawWith H p u).map fun r => (r.1, c, r.2) := by
  rw [bench, lawWith_via, ← lawWith_abs (h := H) (fun u => (c, u))]
  intro y t
  cases y <;> simp only [lawWith_call, groundHost, under, besides, ground, lift, via_map, via_call, lawWith_map, PMF.map_comp, lawWith,
    PMF.map_bind, PMF.pure_map] <;> rfl
theorem law_boarded (p : OnBoard Γ α) (c u) :
    lawWith (groundHost H g gz Qa Qs Qr) (boarded p) (c, u) = (lawWith (game₂ g Qa Qs Qr) p c).map fun r => (r.1, r.2, u) := by
  rw [boarded, lawWith_via, ← lawWith_abs (h := game₂ g Qa Qs Qr) (fun c => (c, u))]
  intro y t
  simp only [lawWith_call, groundHost, under, besides, ground, lift, via_via, via_pure, law_fixed, PMF.map_comp, game₂]; rfl

end Glaze.Game.At228.Quantum.Argument.Reduce
