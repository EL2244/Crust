import MoulinUnaided.Proof.Whole.Crs.ChainBook
import MoulinUnaided.Proof.Whole.Crs.ChainLaw
import MoulinUnaided.Proof.Whole.Crs.Fill
open Common MoulinUnaided.Whole.CrsLayer.Chain MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Function MoulinUnaided.Whole.CrsLayer.Chain
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Shared.Gauss.Tool.Hyb (avg_comm avg_map val_ret val_draw val_bind')
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Reply comKeys)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (numbers Source Store Row upTo store plant_of val_only retrap_keys bare_keyed mean_store mean_rows)
open MoulinUnaided.Whole.KeyStore.Chain (Below avg_congr)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ}

theorem aged {ρ N} {k : Supply D G} {u : Book G (ComKeys G)} {w T} (h : Chain.Inv ρ N k u w T) : Aged u := fun c r y hr hy => by
  cases e : r.source with
  | fixed _ => trivial
  | string s n =>
    have := (h.rings c r hr).1 s n e
    rwa [List.idxOf_eq_length_iff.2 ((h.kept c 1 y hy).1 rfl)] at this

variable (K : Taking F α) (ρ : Moulin.Engine.Rules G)
abbrev Supply.retrap (k : Supply D G) (n : Fin G.R) (s : Trap (numbers univ)) : Supply D G := (k.1.retrap n s, k.2)
abbrev Supply.bare (k : Supply D G) : Supply D G := (k.1.bare, k.2)
theorem retrap_host (k : Supply D G) (n : Fin G.R) (s) (x : Tell F (ComKeys G) Unit) (z) (h : Older x) :
    host K ρ (keeper (fun _ => False) (n + 1) (k.retrap n s)) x z = host K ρ (keeper (fun _ => False) (n + 1) k) x z := by
  rcases x with y | ⟨j, t, _ | _⟩ | p | _ | _ | x | (b | x) | m
  iterate 9 simp only [host, keeper]
  simp only [host, keeper, if_false, PMF.pure_bind]
  split_ifs with q hm
  rotate_left
  · rfl
  · rfl
  replace h : Below m.n m.source := h q
  have e : (k.1.retrap n s).ring m.source.slot = k.1.ring m.source.slot := by
    cases hs : m.source with
    | fixed b => rfl
    | string y i =>
      rw [hs] at h
      simp only [Source.slot]
      split_ifs with hi
      · have : (⟨i, hi⟩ : Fin G.R) ≠ n := fun e => by have := congrArg Fin.val e; simp only [Below] at h this; omega
        simp only [Store.ring, Store.retrap, update_of_ne this]
      · rfl
  have e1 : (k.retrap n s).total m = k.total m := by unfold Supply.total; rw [e]
  have e2 : (k.retrap n s).block m = k.block m := by funext b; unfold Supply.block; rw [retrap_keys]; rfl
  have e3 : (k.retrap n s).write m z.2.1 = k.write m z.2.1 := by unfold Supply.write; rw [e1, e2]
  exact congrArg (fun q : PMF Written => (q.map fun T => (m.y, T, z.2.2)).map fun r => (r.1, z.1, r.2)) e3
theorem bare_hosts (N : ℕ) (k : Supply D G) : Hosts ρ 0 k.bare (host K ρ (keeper (fun _ => False) N k)) (·.1.1) (·.2.1) := by
  have H := hosting G F α D K ρ (fun _ => False) 0 N k (Nat.zero_le _)
  refine ⟨H.move, H.start, H.still, H.same, fun s t P hs r hr j hj => ?_, H.grows, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨b, hb, h⟩ := hs
  rcases s with _ | _ <;> obtain ⟨_, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr <;>
    exact ((read_keeps k h').2 b hb).symm ▸ (h j hj).1
theorem worth_retrap (hG : G.Ok) {k : Supply D G} (hk : Chain.Keyed 0 k.bare) (n : Fin G.R) (s) (μ) (B : Prog (Moulin.Engine.Act (upper F)) Reply α)
    (u z) (i : Chain.Inv ρ 0 k.bare u z.1.1 z.2.1) :
    Chain.worth D name gate K ρ (keeper (fun _ => False) (n + 1) (k.retrap n s)) μ B u z =
      Chain.worth D name gate K ρ (keeper (fun _ => False) (n + 1) k) μ B u z := by
  unfold Chain.worth
  induction B generalizing u z with
  | ret a => exact (val_ret ..).trans (Eq.symm ((val_ret ..).trans (by unfold ending keeper; rfl)))
  | draw q f ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b u z i)).trans (val_draw ..).symm)
  | ask x f ih =>
    refine (val_bind' ..).trans (Eq.trans ?_ (val_bind' ..).symm)
    rw [val_only (retrap_host K ρ k n s) (only_layer (aged i) μ x)]
    exact avg_congr fun r hr => ih _ _ _ (Inv.step (bare_hosts K ρ _ k) hk hG μ x i r hr)
variable (A : F.I → Prog (Moulin.Engine.Act (upper F)) Reply α)
theorem at_retrap (hG : G.Ok) (hρ : ρ.Ok) {k : Supply D G} (hk : Chain.Keyed 0 k.bare) (n : Fin G.R) (s) :
    atStore D name gate K ρ (n + 1) A pledges (some (k.retrap n s)) = atStore D name gate K ρ (n + 1) A pledges (some k) := by
  have i₀ := Chain.inv_empty (ι := ComKeys G) (N := 0) (k := k.bare) hρ
  rw [show k.bare.first = k.first by unfold Supply.first Supply.wide; rfl] at i₀
  rw [Chain.laws, Chain.laws]
  unfold kept played
  rw [show (k.retrap n s).first = k.first by unfold Supply.first Supply.wide; rfl]
  exact congrArg (start K) (funext fun i => funext fun w => funext fun T => worth_retrap K ρ hG hk n s pledges (A i) .empty
    ((⟨[], [], [], []⟩, (w, T), fun _ => none), k.first, fun _ => none) i₀)

attribute [local irreducible] atStore
def atRow (n : Fin G.R) (y : ComKeys (numbers univ)) : ℝ≥0∞ := avg (Moulin.Engine.distM 0 (supply D (upTo D n (pure (y, 0)))))
  fun s => atStore D name gate K ρ (n + 1) A pledges (some s)
theorem at_row (hG : G.Ok) (hρ : ρ.Ok) (n : Fin G.R) (x : Moulin.Engine.M Row) :
    avg (Moulin.Engine.distM 0 (supply D (upTo D n x))) (fun s => atStore D name gate K ρ (n + 1) A pledges (some s)) =
      avg (Moulin.Engine.distM 0 x) fun y => atRow (D := D) (name := name) (gate := gate) K ρ A n y.1 := by
  let f (s : Store D G) := avg (Moulin.Engine.distM 0 Moulin.Engine.crs) fun t => atStore D name gate K ρ (n + 1) A pledges (some (s, t))
  let P (x : Moulin.Engine.M Row) (i : Fin G.R) := Moulin.Engine.distM 0 (rows (if i.val < n then comKeys 256 else if i.val = n then x else comKeys 0))
  have split (x : Moulin.Engine.M Row) : avg (Moulin.Engine.distM 0 (upTo D n x)) f = avg (Moulin.Engine.distM 0 x) fun y => avg (Moulin.Engine.distM 0 (comKeys (G := numbers D) 256)) fun a =>
      avg (Moulin.Engine.distM 0 (comKeys (G := numbers univ) 0)) fun u => avg (each G.R (P (comKeys 0))) fun v =>
        avg (Moulin.Engine.distM 0 (rows (comKeys 256))) fun z => f ⟨a, update v n (u, y), z⟩ := by
    refine (mean_store ..).trans (Eq.trans (congrArg _ (funext fun a => ?_)) (avg_comm _ _ _))
    refine (LatticeCommit.mean_each_apart (P x) (P (comKeys 0)) n (fun j hj => ?_) _).trans ?_
    · simp only [P, if_neg fun e : j.val = n => hj (Fin.ext e)]
    · simp only [P, lt_irrefl, if_false, if_true]
      exact (mean_rows _ _).trans (avg_comm _ _ _)
  have lay (x : Moulin.Engine.M Row) : avg (Moulin.Engine.distM 0 (supply D (upTo D n x))) (fun s => atStore D name gate K ρ (n + 1) A pledges (some s)) =
      avg (Moulin.Engine.distM 0 (upTo D n x)) f := mean_supply D _ _
  unfold atRow
  simp only [lay]
  refine (split x).trans (congrArg _ (funext fun y => Eq.symm ((split _).trans ?_)))
  rw [Moulin.Engine.lawM_pure, avg_pure]
  refine avg_congr fun a ha => congrArg _ (funext fun u => congrArg _ (funext fun v => avg_congr fun z hz => ?_))
  refine Eq.trans (congrArg f ?_) (show f (Store.retrap ⟨a, update v n (u, y), z⟩ n 0) = f _ from congrArg (avg _)
    (funext fun t => at_retrap K ρ A hG hρ (k := (⟨a, update v n (u, y), z⟩, t)) (bare_keyed ha hz) n 0))
  simp only [Store.retrap, update_self, update_idem]
theorem fills : Fills := fun G F α D name gate K ρ o A v M hG hρ _ _ _ _ _ n hn => by
  have e : upTo (G := G) D (n + 1) (comKeys 0) = upTo D n (comKeys 256) := by
    refine congrArg (store D _) (funext fun i => ?_)
    by_cases h1 : i.val < n
    · rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]
    by_cases h2 : i.val = n
    · rw [if_neg h1, if_pos h2, if_pos (h2 ▸ Nat.lt_succ_self _)]
    · rw [if_neg h1, if_neg h2, if_neg (by omega), ite_self]
  rw [stage_eq, stage_eq, e, at_row K ρ A hG hρ ⟨n, hn⟩, at_row K ρ A hG hρ ⟨n, hn⟩]
  refine plant_of (numbers univ) (atRow K ρ A ⟨n, hn⟩)
    (fun κ k => (text D name gate K ρ (n + 1) fun x => some <$> supply D (upTo D n (k x))).run A) fun κ k i => ?_
  rw [text_eq, Moulin.Engine.lawM_map, avg_map]
  exact at_row K ρ A hG hρ ⟨n, hn⟩ _
end MoulinUnaided.Whole.CrsLayer
