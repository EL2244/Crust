import LargeTables.Witness.Plan
import LargeTables.Proof.Supply.Pool

/-! # A dealing from pools that lie side by side in the drafts -/
noncomputable section
namespace LargeTables.Witness
open Finset Function Classical LargeTables.Setting LargeTables.Proof
variable {G : Setting}

variable (G) in
/-- Pools, each with its part of the drafts, a number for each column, the values that dealers choose, and the row in use. -/
structure Side where
  I : Type
  [fin : Fintype I]
  pool : I → Pool G.H
  emb : (i : I) → (pool i).W →+ G.Drafts
  prj : (i : I) → G.Drafts →+ (pool i).W
  same : ∀ i w, prj i (emb i w) = w
  apart : ∀ i i' w, i' ≠ i → prj i (emb i' w) = 0
  idx : (i : I) → (pool i).Col → Fin 256
  once : ∀ i c c', idx i c' = idx i c → (pool i).dealer c' = (pool i).dealer c → c' = c
  value : (i : I) → (pool i).Col → G.Priv →+ (pool i).Val
  row : (i : I) → (pool i).Row
attribute [instance] Side.fin

namespace Side
variable (S : Side G)
abbrev Cols := (i : S.I) → (S.pool i).Col → G.H → (S.pool i).W
abbrev Room (G : Setting) := Fin 256 → G.H → G.H → G.Drafts
def spread : S.Cols →+ Room G := .mk' (fun s t p j => ∑ i, ∑ c with S.idx i c = t ∧ (S.pool i).dealer c = p, S.emb i (s i c j)) fun a b => by
  funext t p j; simp only [Pi.add_apply, map_add, sum_add_distrib]
def gather : Room G →+ S.Cols := .mk' (fun T i c j => S.prj i (T (S.idx i c) ((S.pool i).dealer c) j)) fun a b => by
  funext i c j; simp only [Pi.add_apply, map_add]
theorem gather_spread (s : S.Cols) : S.gather (S.spread s) = s := by
  funext i c j
  simp only [gather, spread, AddMonoidHom.mk'_apply, map_sum]
  rw [sum_eq_single i (fun i' _ h => sum_eq_zero fun c' _ => S.apart i i' _ h) (by simp),
    sum_eq_single c (fun c' h ne => absurd (S.once i c c' (mem_filter.1 h).2.1 (mem_filter.1 h).2.2) ne) (by simp), S.same]
def place : ((i : S.I) → (S.pool i).Row → (S.pool i).W) →+ G.Drafts := .mk' (fun y => ∑ i, S.emb i (y i (S.row i))) fun a b => by
  simp only [Pi.add_apply, map_add, sum_add_distrib]

variable (key : G.H → G.H → G.Key) (read : G.St →+ Room G) (pack : Room G →+ G.Listed) (unpack : G.Listed →+ Room G)
/-- The dealing. -/
@[reducible] def dealing : G.Dealing where
  I := S.I
  pool := S.pool
  key := key
  read i c j := .mk' (fun a => S.gather (read a) i c j) fun a b => by simp only [map_add, Pi.add_apply]
  value := S.value
  place := S.place
  pack := pack.comp S.spread
theorem streams_add (u u' : G.Streams) (i) : (S.dealing key read pack).streams (u + u') i =
    (S.dealing key read pack).streams u i + (S.dealing key read pack).streams u' i := by
  funext c j; simp only [Dealing.streams, Pi.add_apply, map_add]
theorem draft_add {H : Type} (p : Pool H) (j : H) (s s' : p.Col → H → p.W) (v v' : p.Col → p.Val) :
    p.draft j (s + s') (v + v') = p.draft j s v + p.draft j s' v' := by
  funext r
  simp only [Pool.draft, Pi.add_apply, ← sum_add_distrib, ← smul_add]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [← Pi.add_apply (p.meet c _), ← map_add]; rfl
  · rfl
theorem list_add {H : Type} (p : Pool H) (j : H) (s s' : p.Col → H → p.W) (v v' : p.Col → p.Val) :
    p.list j (s + s') (v + v') = p.list j s v + p.list j s' v' := by
  have := list_sub p j (s + s') s' (v + v') v'
  simp only [add_sub_cancel_right] at this
  rw [this, sub_add_cancel]
def draft (j : G.H) : G.Streams × G.Priv →+ G.Drafts := S.place.comp <| .mk'
  (fun z i => (S.pool i).draft j ((S.dealing key read pack).streams z.1 i) (S.value i · z.2)) fun a b => by
    funext i
    rw [Pi.add_apply, ← draft_add, ← streams_add]
    congr 1; funext c; simp
def list (j : G.H) : G.Streams × G.Priv →+ G.Listed := (pack.comp S.spread).comp <| .mk'
  (fun z i => (S.pool i).list j ((S.dealing key read pack).streams z.1 i) (S.value i · z.2)) fun a b => by
    funext i
    rw [Pi.add_apply, ← list_add, ← streams_add]
    congr 1; funext c; simp
/-- The corrections, from all lists. -/
def fix : (G.H → G.Listed) →+ G.H → G.Drafts := .mk'
  (fun l j => S.place fun i r => (S.pool i).correction (fun c => S.gather (unpack (l ((S.pool i).dealer c))) i c) r j) fun a b => by
    funext j
    rw [Pi.add_apply, ← map_add]
    congr 1; funext i r
    simp only [Pool.correction, Pi.add_apply, map_add, smul_add, sum_add_distrib]

variable (P : G.Program)
abbrev supplied : G.Program := resupplied P (S.draft key read pack) (S.list key read pack)
theorem serves (g) : (S.dealing key read pack).Serves (S.supplied key read pack P) g := fun _ _ _ => ⟨rfl, rfl⟩
theorem apart' (hk : ∀ j l, G.members (key j l) = {j, l}) (onto : Surjective read) : (S.dealing key read pack).Apart := by
  refine ⟨hk, fun _ s => ?_⟩
  obtain ⟨a, ha⟩ := onto (S.spread s)
  exact ⟨a, fun i c j _ => by simp only [AddMonoidHom.mk'_apply, ha, gather_spread]⟩
theorem corrects (back : LeftInverse unpack pack) (codes : (S.dealing key read pack).Codes (S.supplied key read pack P)) (meets : ∀ i, (S.pool i).Meets) :
    (S.supplied key read pack P).Corrects fun _ => S.fix unpack := by
  intro _ u x
  let D := S.dealing key read pack
  let v (i) (c : (S.pool i).Col) := S.value i c (x ((S.pool i).dealer c))
  have all (i r) := (poolShifts _ (S.pool i) ∅ (meets i)).2 (D.streams u i) (v i) r
  convert codes.2 _ x all using 2 with j
  have same (i) (l) (c : (S.pool i).Col) (e : (S.pool i).dealer c = l) : S.value i c (x l) = v i c := by rw [← e]
  refine (S.place.map_sub (fun i => (S.pool i).draft j (D.streams u i) (S.value i · (x j))) (fun i r => (S.pool i).correction (fun c => S.gather (unpack (pack
    (S.spread fun i' => (S.pool i').list ((S.pool i).dealer c) (D.streams u i') (S.value i' · (x ((S.pool i).dealer c)))))) i c) r j)).symm.trans ?_
  refine congrArg S.place (funext fun i => funext fun r => ?_)
  simp only [Pi.sub_apply]
  rw [draft_congr _ j _ (same i j)]
  congr 2
  funext c
  rw [back, gather_spread]
  exact congrFun (list_congr _ _ _ (same i _)) c
end Side

end LargeTables.Witness
