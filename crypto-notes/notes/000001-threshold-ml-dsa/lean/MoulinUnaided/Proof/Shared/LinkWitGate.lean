import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Shared.LinkWitAct
import MoulinUnaided.Proof.Whole.Crs.Key
import MoulinUnaided.Proof.Whole.Crs.Read
import MoulinUnaided.Whole.Parts.Rules
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer
noncomputable section

namespace MoulinUnaided.Whole.Parts.Link.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew echoAt Deaf Keeps together_round)
open Moulin.Proof.Late.Wit (E W T top task seatsOf began old_new mem_all ρ)
open MoulinUnaided.Engine.Shared.Carry (Reads)
variable {G : Box.Setup} {k : Kit G}

theorem member_reads {E : Setup} (ρ : Rules E) (s : Crs E) (t : Moulin.Engine.Task E) (V) (h : ∀ i ∈ t.old, V i = s.W i) (j) :
    (scene ρ { s with W := V } t).party j = (scene ρ s t).party j := by
  rw [← member_trim, ← member_trim (scene ρ s t)]
  refine congrArg (Scene.party · j) (congrArg (fun W' => (⟨{ s with W := W' }, t, ρ.lay t, 0, 0, 0, 0⟩ : Scene E)) (funext fun i => ?_))
  show (if i ∈ t.old then V i else 0) = if i ∈ t.old then s.W i else 0
  split_ifs with hi
  exacts [h i hi, rfl]
theorem steps_reads {E : Setup} (ρ : Rules E) (s : Crs E) (t : Moulin.Engine.Task E) (V) (h : ∀ i ∈ t.old, V i = s.W i) (j) :
    Carry.steps (scene ρ.numbered { s with W := V } (t.at 0)) j = Carry.steps (scene ρ s t) j := by
  have e : scene ρ.numbered { s with W := V } (t.at 0) = Carry.mark 0 (scene ρ { s with W := V } t) := by
    simp only [scene, Carry.mark, Rules.numbered, Carry.at_back]
  funext x
  rw [e, Carry.steps, Carry.steps, Carry.old_mark, Carry.to_mark, Carry.member_mark, member_reads ρ s t V h]
  rfl
attribute [local irreducible] raised in
theorem exists_block (hG : (eng G).Ok) {s : Crs (E G)} (hs : s ∈ (distM 0 (crs : M (Crs (E G)))).support) (r : ℕ) :
    ∃ b₀ : Block, b₀.1 = 0 ∧ ∀ nb (t : Moulin.Engine.Task (E G)), t.old ⊆ G.on r → Carry.Reads (Layouts.rules G nb) b₀ s t := by
  rw [string_law] at hs
  obtain ⟨y, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  let V (x : Fin 128) : Wide := if h : ∃ j ∈ G.on r, rank (G := E G) j = x then w h.choose else 0
  refine ⟨(0, V, y), rfl, fun nb t sub j => ?_⟩
  have at' (i) (hi : i ∈ t.old) : V (rank (G := E G) i) = w i := by
    have h : ∃ j ∈ G.on r, rank (G := E G) j = rank (G := E G) i := ⟨i, sub hi, rfl⟩
    have e : ((eng G).point h.choose - 1) % 128 = ((eng G).point i - 1) % 128 := congrArg Fin.val h.choose_spec.2
    have := hG.1 i; have := hG.1 h.choose
    exact (dif_pos h).trans (congrArg w ((hG.2 r).1.injOn h.choose_spec.1 (sub hi) (by omega)))
  exact steps_reads _ (strOf y w) t (fun i g e => raised (V (rank i) g e)) (fun i hi => by
    rw [at' i hi]; rfl) j
theorem fit_make {r} (h : KeyStore.Covered (G := eng G) k.D false r) (gate) (v : Carry.Ledger (E G)) :
    Carry.Fit k.D gate v (task r) := ⟨.fixed false, if_pos h, rfl⟩
end MoulinUnaided.Whole.Parts.Link.Wit
