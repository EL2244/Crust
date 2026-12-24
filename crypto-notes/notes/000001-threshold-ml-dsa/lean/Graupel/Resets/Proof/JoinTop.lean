import Graupel.Resets.Proof.JoinFrame
import Graupel.Resets.Proof.Natural
/-! # The join under copies, from its requests -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law fixed_leaves onSupport forgesV forgesV_mono run_forges seen Joint Joint.law
  fixed_raise start_table lowT low_eq)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low)
open Graupel.Falls.Sums (Tries)
open scoped ENNReal
variable {E : Evaluator} {α β : Type}

namespace Scene
variable (G : Scene E)
set_option maxRecDepth 4000 in
theorem lost_follows : Follows (onSupport G.left) G.codeL G.codeL (fun _ _ w _ _ => w.seals.clash = true) .zero := by
  have still {α : Type} {w : Left E} {c} {p p' : Above α} :
      (onSupport G.left).Still (fun _ _ => w.seals.clash = true) c p p' := fun _ _ h a _ => ⟨a, rfl, h⟩
  have moves {α : Type} {v n} {p : Left E → Above (α × Left E)} {p'}
      (h : ∀ w, w.seals.clash → Leaves (fun r => r.2.seals.clash) (p w)) :
      Moves (onSupport G.left) (fun _ _ w _ _ => w.seals.clash = true) v n p p' := fun _ w _ _ l a u => ⟨a, rfl, fixed_leaves (h w l) a u⟩
  have goes {v n} {p : Left E → Above (Left E)} (h : ∀ w, w.seals.clash → Leaves (fun r => r.seals.clash) (p w)) :
      Goes (onSupport G.left) (fun _ _ w _ _ => w.seals.clash = true) v n p p := fun _ w _ _ l a u => ⟨a, fixed_leaves (h w l) a u⟩
  have any {α β : Type} {p : Above α} {f : α → Above β} {q : β → Prop}
      (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) := leaves_bind (leaves_true _) fun a _ => h a
  exact ⟨fun _ _ _ _ _ _ _ => id, le_rfl, le_rfl, le_rfl, fun _ _ _ _ => still, fun _ _ _ _ _ => still,
    fun _ _ _ _ => moves fun w l => any fun
      | none => leaves_map _ fun _ => l
      | some (.inl _) => l
      | some (.inr _) => leaves_map _ fun _ => l,
    fun _ _ _ _ _ _ _ => still,
    fun _ _ _ _ => moves fun w l => Commit.leaves_then (Commit.lot_keeps ..) fun _ k => k.clash l,
    fun _ _ _ => moves fun w l => Commit.leaves_then (Commit.lot_keeps ..) fun _ k => k.clash l,
    fun _ _ _ _ => moves fun w l _ _ => Commit.leaves_then (Commit.opens_keeps ..) fun _ k => k.clash l,
    fun _ _ _ => moves fun w l => Commit.leaves_then (Commit.opens_keeps ..) fun _ k => k.clash l,
    fun _ _ _ _ => moves fun w l => Commit.leaves_then (Commit.test_keeps ..) fun _ k => k.clash l,
    fun _ _ _ => goes fun _ l => any fun _ => any fun _ => l, fun _ _ _ _ _ => goes fun _ l => leaves_map _ fun _ => l,
    fun _ _ _ _ => moves fun _ l => leaves_map _ fun _ => l, fun _ _ => moves fun _ l => any fun _ => leaves_map _ fun _ => l,
    fun _ _ _ _ => moves fun _ l => any fun _ => any fun _ => any fun _ => any fun _ => l, fun _ _ _ _ _ _ => id, rfl⟩
theorem dead_stays (x : Call E) {m w} (d : w.seals.clash) :
    ∀ r ∈ (fixed G.left (G.codeL.serve G.P x (m, w))).support, r.2.2.seals.clash := fun r u =>
  (G.lost_follows.serve x m 0 w w () d r u).choose_spec.2.2
/-- The states at the start, once the corrupt parties have fallen. -/
abbrev store : Store E := ⟨.start _, 0, fun _ => none, .start, 0, fun _ => none, 0⟩
abbrev fell (C : Finset Party) : Low := ({ (Tries.start : Tries (Vec 5 Fq)) with fallen := C }, [])
theorem inv_start : G.Inv .start (.start (.start, fun _ => none, 0) (.start _)) store (fell G.C) :=
  ⟨good_start, fun _ j l all => (Bool.false_ne_true (all j l)).elim, sealing_start,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => absurd h (notMem_empty _)⟩,
    ⟨rfl, nofun, nofun, ⟨[], .nil, nofun, by simp, rfl⟩, nofun⟩, ⟨nofun, nofun, nofun⟩,
    ⟨rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ c => (nomatch c.1), nofun, nofun, nofun, rfl⟩⟩
theorem run_first (hC : #G.C < G.n) (i : Public engine) :
    lawWith G.right ((imitate G.F G.n G.N G.C).first i) (.start, []) = (unif (Party × Party → Key)).bind fun K => .pure
      ((((i, fun k => if k ∈ G.C then some (G.κ.2 k) else none, K) : Handed),
        (Table.above ⟨i, G.top (.inr (.a i.rho)), G.top (.inr (.main i.seed)), G.top (.inr (.sub i.seed))⟩, K),
        (Memory.start : Memory E), store), fell G.C) := by
  have skip {α β : Type} {p : Below α} {f : α → Below β} {a t t'} (h : lawWith G.right p t = .pure (a, t')) :
      lawWith G.right (p >>= f) t = lawWith G.right (f a) t' := by rw [lawWith_seq, h, PMF.pure_bind]
  have falls := G.run_falls hC id .start injective_id (empty_subset _) fun _ => notMem_empty _
  rw [show (Tries.start : Tries (Vec 5 Fq)).fallen ∪ univ.image id ∩ G.C = G.C by simp [Tries.start]] at falls
  exact (skip (G.right_top ..)).trans ((skip (G.right_top ..)).trans ((skip (G.right_top ..)).trans ((skip falls).trans rfl)))
end Scene

/-! ## One table for both games -/
variable (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
def leftTables : Up.Part (idealPads F n N C rel) Joint.law :=
  let p := Falls.Wide.leftTables F n N rel; ⟨p.e, p.m, p.inj, p.law⟩
def rightTables : Up.Part ((imitate F n N C).comp (Sums.sums E n rel)) Joint.law where
  e | .inl (.seal z) => .inl (.own z) | .inl (.gate z) => .inl (.gate z) | .inl (.coin z) => .inl (.coin z)
    | .inr (.inl z) => .inl (.top z) | .inr (.inr z) => .inl (.place z)
  m | .inl (.seal _) | .inl (.gate _) | .inl (.coin _) | .inr (.inl _) | .inr (.inr _) => id
  inj := by rintro ((_ | _ | _) | _ | _) ((_ | _ | _) | _ | _) h <;> cases h <;> rfl
  law := by rintro ((_ | _ | _) | _ | _) <;> exact PMF.map_id _
def ownT (g : (z : Table') → z.Ans) : (z : Cell) → z.Ans | .seal z => g (.own z) | .gate z => g (.gate z) | .coin z => g (.coin z)
theorem own_eq (G : Scene E) : ownT G.g = G.own := funext fun z => by cases z <;> rfl
theorem fixed_dealing (G : Falls.Wide.Scene E) (f : Dealt → β) : fixed G.left (f <$> dealing n fun z => table (.top z)) =
    (fixed G.top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a => (unif _).bind fun K =>
      .pure (f ⟨κ, shares n (ringElement κ.x') a, K⟩) := by
  rw [dealing, _root_.map_bind, fixed_bind]; rfl
theorem worth_joined (goal : ∀ (G : Scene E) x, G.Goal x) (hC : #C < n) (g junk) (B) :
    (Game.fix (idealPads F n N C rel) (seen g junk)).worth B ≤
      (((Sums.sums E n rel).fix (lowT g)).under (imitate F n N C) (ownT g)).worth B := by
  let G (κ : Dealt) : Scene E := ⟨⟨F, n, N, (κ.keys, κ.share), g, junk⟩, C, κ.K⟩
  let M := (Sums.sums E n rel).fix (lowT g)
  have host (κ x t) : M.host x ((κ.keys, κ.share), t) = ((G κ).sums x t).map fun r => (r.1, (κ.keys, κ.share), r.2) := by
    rw [Falls.Wide.Scene.sums, ← low_eq, ← fixed_map]; exact Up.host_on ..
  have lift (κ) {α : Type} (p : Below α) (t) : lawWith (Up.beside (ownT g) M.host) p ((κ.keys, κ.share), t) =
      (lawWith (G κ).right p t).map fun r => (r.1, (κ.keys, κ.share), r.2) := by
    refine (lawWith_abs ((κ.keys, κ.share), ·) (fun y t => ?_) p t).symm
    rcases y with x | z
    · exact (host ..).symm
    · exact (PMF.pure_map ..).trans (by rw [← own_eq]; rfl)
  have fin (o κ m w) : ∃ d : Bool, (d → ¬ w.seals.clash) ∧ (Game.fix (idealPads F n N C rel) (seen g junk)).fin o (κ, m, w) =
      PMF.pure (forgesV (G κ).top κ.keys.table o (if rel then m.freed else m.mus) && d) true :=
    ⟨_, fun c => (@of_decide_eq_true _ (_) c).2.1,
      congrArg (· true) ((fixed_raise (G κ).toScene _).trans ((G κ).L.map _ (run_forges (G κ).left_top ..)))⟩
  refine worth_le _ _ (fun (s : Dealt × Memory E × Scene.Left E)
      (t : ((Table × (Party × Party → Key)) × Memory E × Store E) × Falls.Wide.Dealt × Low) =>
    ∃ l u v, t = (((.above s.1.keys.table, s.1.K), { s.2.1 with freed := l }, u), (s.1.keys, s.1.share), v) ∧ (G s.1).Inv s.2.1 s.2.2 u v)
    (fun s : Dealt × Memory E × Scene.Left E => s.2.2.seals.clash) ?_ ?_ ?_ ?_ ?_ B
  · intro x ⟨κ, m, w⟩ d r u
    have e : (Game.fix (idealPads F n N C rel) (seen g junk)).host x (κ, m, w) = _ := (fixed_raise (G κ).toScene _).trans (fixed_map ..)
    obtain ⟨r', u', rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ u)
    exact (G κ).dead_stays x d r' u'
  · intro o ⟨κ, m, w⟩ d
    obtain ⟨b, c, e⟩ := fin o κ m w
    rw [e, Bool.eq_false_iff.2 fun h => c h d, Bool.and_false]
    exact PMF.pure_apply_of_ne false true nofun
  · let top (z : Top) := g (.top z)
    have e (κ) : (Game.fix (idealPads F n N C rel) (seen g junk)).first = _ :=
      (fixed_raise (G κ).toScene _).trans (fixed_dealing n (G κ).toScene _)
    have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, []) := (Up.first_on ..).trans ((fixed_bind ..).trans rfl)
    rw [e .some]
    show Sim _ _ (M.first.bind _)
    rw [e']
    refine Sim.congr (Sim.draw _ fun κ u => Sim.congr (Sim.draw _ fun a _ => ?_) rfl (PMF.bind_bind ..)) rfl (PMF.bind_bind ..)
    let κ' (K) : Dealt := ⟨κ, shares n (ringElement κ.x') a, K⟩
    refine Sim.congr ?_ rfl ((PMF.pure_bind ..).trans (congrArg (PMF.map _) ((lift (κ' 0) _ _).trans
      (congrArg (PMF.map _) ((G (κ' 0)).run_first hC _)))))
    refine Sim.congr (Sim.draw _ fun K _ => Sim.congr (Sim.pure ?_) rfl ((congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)))
      rfl ((congrArg (PMF.map _) (PMF.map_bind ..)).trans (PMF.map_bind ..))
    exact .inr ⟨rfl, [], _, _, congrArg (fun T => (((Table.above T, K), _), _)) (start_table u), (G (κ' K)).inv_start⟩
  · rintro x ⟨κ, m, w⟩ _ ⟨l, s, t, rfl, z⟩ -
    refine Sim.congr (Sim.map (f := fun r => (r.1, κ, r.2))
      (f' := fun r => (r.1.1, ((.above κ.keys.table, κ.K), r.1.2), (κ.keys, κ.share), r.2)) (Sim.mono (goal (G κ) x m w s t l z) ?_))
      ((fixed_raise (G κ).toScene _).trans (fixed_map ..)) ?_
    · rintro a ⟨⟨r, m', s'⟩, t'⟩ (h | ⟨h, ⟨f, rfl⟩, z⟩)
      exacts [.inl h, .inr ⟨h, f, s', t', rfl, z⟩]
    refine (congrArg (PMF.map _) ((lift κ _ t).trans (congrArg (PMF.map _) (lawWith_map ..)))).trans ?_
    exact (congrArg (PMF.map _) (PMF.map_comp ..)).trans (PMF.map_comp ..)
  · rintro o ⟨κ, m, w⟩ _ ⟨l, s, t, rfl, z⟩ -
    obtain ⟨b, -, e⟩ := fin o κ m w
    have e' : fixed (G κ).low _ = _ := run_forges (G κ).low_top κ.keys.table o (if rel then t.2 else t.1.mus)
    rw [← low_eq] at e'
    refine e.trans_le (le_of_le_of_eq ?_
      ((val_ret ..).trans ((Up.fin_on ..).trans (congrArg (· true) e'))).symm)
    by_cases c : forgesV (G κ).top κ.keys.table o (if rel then m.freed else m.mus)
    · rw [forgesV_mono (l' := if rel then t.2 else t.1.mus) (by cases rel; exacts [z.flags.mus, z.flags.freed]) c, PMF.pure_apply_self]
      exact PMF.coe_le_one ..
    · rw [Bool.eq_false_iff.2 c, Bool.false_and, PMF.pure_apply_of_ne false true nofun]; exact zero_le
theorem joins_of (goal : ∀ E (G : Scene E) x, G.Goal x) : Joins := fun E F n N C rel B hC _ _ => by
  beta_reduce
  rw [← chance_comp]
  refine Up.compare' (leftTables F n N C rel) (rightTables F n N C rel) B B fun g => ?_
  convert worth_joined F n N C rel (goal E) hC (fun z => g (.inl z)) (fun x => g (.inr x)) B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((Sums.sums E n rel).fix a).under (imitate F n N C) b)
      (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Resets.Wide
