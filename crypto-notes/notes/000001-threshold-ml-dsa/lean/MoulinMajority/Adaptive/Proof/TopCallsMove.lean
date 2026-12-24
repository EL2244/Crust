import MoulinMajority.Adaptive.Proof.TopCallsState
import MoulinMajority.Adaptive.Static.Proof.EndHom
import MoulinMajority.Adaptive.Static.Proof.TopCallsWorld
/-! # The calls of one move of the game with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Calls
open Classical Shared.Games Moulin.Proof Common
open Common.Hop.Pass (spends_up)
variable {G : Setup} {Q σ ν α β : Type} {R : Q → Type} {c : Q → Bool}

/-- Two layers of state as one. -/
def flat : Hom (StateT σ (StateT ν (Prog Q R))) (StateT (σ × ν) (Prog Q R)) where
  f p z := (fun r => (r.1.1, r.1.2, r.2)) <$> p z.1 z.2
  pure' _ := rfl
  bind' p k := by
    funext z
    refine (_root_.map_bind (x := p z.1 z.2) ..).trans (Eq.trans ?_ (bind_map_left (x := p z.1 z.2) ..).symm)
    rfl
  map' k p := by
    funext z
    refine (_root_.map_bind (x := p z.1 z.2) ..).trans (Eq.trans ?_ (bind_map_left (x := p z.1 z.2) ..).symm)
    rfl
def flatMode (μ : Mode G (StateT σ (StateT ν (Prog Q R)))) : Mode G (StateT (σ × ν) (Prog Q R)) :=
  ⟨fun w => flat.f (μ.table w), fun w a => flat.f (μ.dither w a), fun t j => flat.f (μ.takes t j),
    fun w a κ => flat.f (μ.firstCommit w a κ), fun e => flat.f (μ.enter e), fun x => flat.f (μ.online x)⟩
theorem flat_carries (μ : Mode G (StateT σ (StateT ν (Prog Q R)))) : flat.Carries μ (flatMode μ) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem spends_flat {p : StateT σ (StateT ν (Prog Q R)) α} {z : σ × ν} {n : ℕ} {P : α × σ → Prop} :
    (Law.Spends c ((flat.f p).run z) n fun y _ => P (y.1, y.2.1)) ↔ Law.Spends c ((p z.1).run z.2) n fun y _ => P y.1 := Law.spends_map

structure ModeCounts (μ : Mode G (StateT (State G) (StateT ν (Prog Q R)))) (c : Q → Bool) (F N : ℕ) : Prop where
  table : ∀ w s, Calm s → Pays c (μ.table w s) 0 fun y => Calm y.2
  dith : ∀ w a s, Calm s → Pays c (μ.dither w a s) 0 fun y => Calm y.2
  takes : ∀ t j s, Calm s → Pays c (μ.takes t j s) 0 fun y => Calm y.2
  first : ∀ w a κ s, a.transcript.task.Ok → Calm s → Pays c (μ.firstCommit w a κ s) F fun y => Calm y.2
  enter : ∀ e s, Calm s → Pays c (μ.enter e s) 0 fun y => Calm y.2
  after : ∀ x s, Calm s → Pays c (μ.online x s) N fun y => Calm y.2
variable {μ : Mode G (StateT (State G) (StateT ν (Prog Q R)))} {F N : ℕ}
theorem ModeCounts.flat (h : ModeCounts μ c F N) : (flatMode μ).Counts c (fun z => Calm z.1) F N where
  table w z hz := (spends_flat (P := fun y => Calm y.2)).2 (h.table w z.1 hz z.2)
  dith w a z hz := (spends_flat (P := fun y => Calm y.2)).2 (h.dith w a z.1 hz z.2)
  takes t j z hz := (spends_flat (P := fun y => Calm y.2)).2 (h.takes t j z.1 hz z.2)
  first w a κ z ha hz := (spends_flat (P := fun y => Calm y.2)).2 (h.first w a κ z.1 ha hz z.2)
  enter e z hz := (spends_flat (P := fun y => Calm y.2)).2 (h.enter e z.1 hz z.2)
  after x z hz := (spends_flat (P := fun y => Calm y.2)).2 (h.after x z.1 hz z.2)

section
variable [Bad] (hμ : ModeCounts μ c F N) (hF : F ≤ N)
include hμ hF
theorem pays_host (x : Move G) (z : GameState G) (hw : z.1.Oks) (hs : Calm z.2) :
    Pays c (host μ x z) N fun y => y.2.1.Oks ∧ Calm y.2.2 := by
  refine Pays.map fun n => (spends_flat (p := answer Task.plan μ x z.1) (z := (z.2, n)) (P := fun y => y.1.2.Oks ∧ Calm y.2)).1 ?_
  rw [← (flat_carries μ).answer]
  exact spends_answerW hμ.flat Task.plan x z.1 (z.2, n) hw hs hF
theorem pays_wsettle (w : World G) (i : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : State G) (hw : w.Oks)
    (ha : a.transcript.task.Ok) (hs : Calm s) : Pays c ((World.settle w μ i a p).run s) N fun y => y.1.2.Oks ∧ Calm y.2 := by
  refine fun n => (spends_flat (p := World.settle w μ i a p) (z := (s, n)) (P := fun y => y.1.2.Oks ∧ Calm y.2)).1 ?_
  rw [← (flat_carries μ).settle]
  exact spends_up (spends_wsettle hμ.flat w i a p (s, n) hw ha hs) hF fun _ _ _ h _ => h
theorem pays_begin (j : Party G) (t : Task G) (w : World G) (s : State G) (hw : w.Oks) (hs : Calm s) :
    Pays c ((begin μ j t w).run s) N fun y => y.1.2.Oks ∧ Calm y.2 := by
  unfold begin
  rw [StateT.run_bind]
  refine (hμ.takes t j s hs).bind (m := N) (fun y hy => ?_) (by omega)
  split
  · rename_i hc
    refine pays_wsettle hμ hF _ _ _ _ _ (fun b hb => ?_) hc.1 hy
    rcases List.mem_append.1 hb with hb | hb
    · exact hw b hb
    · rw [List.mem_singleton.1 hb]; exact hc.1
  · exact pays_pure ⟨hw, hy⟩
end

/-- The tasks of all runs pass their tests, and the steps that wait keep to the counts. -/
def Quiet (z : Stand G) : Prop := z.w.Oks ∧ Calm z.s
theorem pays_move {η : Hooks G (StateT ν (Prog Q R))} {a b : ℕ} (hη : Counts η c a b) (hμ : ModeCounts μ c F (a * 1024 + b))
    (hF : F ≤ a * 1024 + b) (x : Move G) (z : Stand G) (hz : Quiet z) : Pays c (z.move η μ x) (a * 1024 + b) fun y => Quiet y.2 := by
  let _ := Bad.of z.fallen
  have go (x : Move G) := pays_host hμ hF x (z.w, z.s) hz.1 hz.2
  rcases x with ⟨j, t⟩ | ⟨i, r, p⟩ | i | _ | (y | ⟨i, r, p⟩ | ⟨i, ts, msg⟩ | _)
  · exact Pays.map (pays_begin hμ hF j t z.w z.s hz.1 hz.2)
  · exact Pays.map (go (.reply i r (z.names i p)))
  · exact Pays.map (go (.abort i))
  · exact Pays.map (go .look)
  · exact Pays.map (go (.online (.ora y)))
  · exact Pays.map (go (.online (.next i r p)))
  · exact Pays.map ((pays_open hη i ts msg z.s hz.2).up le_rfl fun y hy => ⟨hz.1, hy⟩)
  · exact Pays.map (go (.online .look))
theorem quiet_without {z : Stand G} (hz : Quiet z) (j : Party G) : Quiet (z.without j) := by
  refine ⟨fun a ha => ?_, calm_runs hz.2 _ rfl fun b => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hz.1 b hb
  · split
    exacts [.inr rfl, .inl rfl]
theorem quiet_init : Quiet (Stand.init : Stand G) := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
end MoulinMajority.Adaptive.Calls
