import MoulinHelped.Adaptive.Proof.TopCallsRound
import MoulinHelped.Adaptive.Static.Proof.EndHom
import MoulinHelped.Adaptive.Static.Proof.TopCallsWorld
/-! # The calls of one move of the game with falls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Calls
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

structure ModeCounts (K : List (Party G × Transcript G)) (μ : Mode G (StateT (State G) (StateT ν (Prog Q R)))) (c : Q → Bool) (F N : ℕ) : Prop where
  table : ∀ w s, Calm K s → Pays c (μ.table w s) 0 fun y => Calm K y.2
  dith : ∀ w a s, Calm K s → Pays c (μ.dither w a s) 0 fun y => Calm K y.2
  takes : ∀ t j s, Calm K s → Pays c (μ.takes t j s) 0 fun y => Calm K y.2
  first : ∀ w a κ s, a.transcript.task.Ok → Calm K s → Pays c (μ.firstCommit w a κ s) F fun y => Calm K y.2
  enter : ∀ e s, Calm K s → Pays c (μ.enter e s) 0 fun y => Calm K y.2
  after : ∀ x s, Calm K s → Pays c (μ.online x s) N fun y => Calm K y.2
variable {μ : Mode G (StateT (State G) (StateT ν (Prog Q R)))} {F N : ℕ} {K : List (Party G × Transcript G)}
theorem ModeCounts.flat (h : ModeCounts K μ c F N) : (flatMode μ).Counts c (fun z => Calm K z.1) F N where
  table w z hz := (spends_flat (P := fun y => Calm K y.2)).2 (h.table w z.1 hz z.2)
  dith w a z hz := (spends_flat (P := fun y => Calm K y.2)).2 (h.dith w a z.1 hz z.2)
  takes t j z hz := (spends_flat (P := fun y => Calm K y.2)).2 (h.takes t j z.1 hz z.2)
  first w a κ z ha hz := (spends_flat (P := fun y => Calm K y.2)).2 (h.first w a κ z.1 ha hz z.2)
  enter e z hz := (spends_flat (P := fun y => Calm K y.2)).2 (h.enter e z.1 hz z.2)
  after x z hz := (spends_flat (P := fun y => Calm K y.2)).2 (h.after x z.1 hz z.2)

section
variable [Bad] (hμ : ModeCounts K μ c F N) (hF : F ≤ N)
include hμ hF
theorem pays_host (x : Move G) (z : GameState G) (hw : z.1.Oks) (hs : Calm K z.2) :
    Pays c (host μ x z) N fun y => y.2.1.Oks ∧ Calm K y.2.2 := by
  refine Pays.map fun n => (spends_flat (p := answer Task.plan μ x z.1) (z := (z.2, n)) (P := fun y => y.1.2.Oks ∧ Calm K y.2)).1 ?_
  rw [← (flat_carries μ).answer]
  exact spends_answerW hμ.flat Task.plan x z.1 (z.2, n) hw hs hF
theorem pays_wsettle (w : World G) (i : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : State G) (hw : w.Oks)
    (ha : a.transcript.task.Ok) (hs : Calm K s) : Pays c ((World.settle w μ i a p).run s) N fun y => y.1.2.Oks ∧ Calm K y.2 := by
  refine fun n => (spends_flat (p := World.settle w μ i a p) (z := (s, n)) (P := fun y => y.1.2.Oks ∧ Calm K y.2)).1 ?_
  rw [← (flat_carries μ).settle]
  exact spends_up (spends_wsettle hμ.flat w i a p (s, n) hw ha hs) hF fun _ _ _ h _ => h
theorem pays_begin (j : Party G) (t : Task G) (w : World G) (s : State G) (hw : w.Oks) (hs : Calm K s) :
    Pays c ((begin μ j t w).run s) N fun y => y.1.2.Oks ∧ Calm K y.2 := by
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
def Quiet (z : Stand G) : Prop := z.w.Oks ∧ Calm [] z.s
/-- The rounds that may still close. -/
def Stand.owed (D : Finset (Party G)) (z : Stand G) : ℕ := Calls.owed D (keys z.s) (z.links.map (·.1))
theorem Calm.none {s : State G} (h : Calm K s) : Calm [] s := ⟨h.runs, h.waits, nofun⟩
theorem Calm.all {s : State G} (h : Calm K s) : Calm (keys s) s := ⟨h.runs, h.waits, fun _ h => h⟩
theorem holds_move {η : Hooks G (StateT ν (Prog Q R))} {ρ : Rounds G (StateT ν (Prog Q R))} {D : Finset (Party G)} {a b L : ℕ}
    (hη : Counts η c a b) (hμ : ∀ K, ModeCounts K μ c F (a * 1024 + b)) (hρ : RoundCounts ρ c D L) (hF : F ≤ a * 1024 + b) (hL : b ≤ L)
    (x : Move G) (z : Stand G) (hz : Quiet z) :
    Holds c (z.move η μ ρ x) (a * 1024 + L + L * Stand.owed D z) fun y m => Quiet y.2 ∧ L * Stand.owed D y.2 ≤ m := by
  let _ := Bad.of z.fallen
  have hs := hz.2.all
  have keep {β : Type} {p : StateT ν (Prog Q R) β} {f : β → x.Reply × Stand G}
      (h : Pays c p (a * 1024 + b) fun y => (f y).2.w.Oks ∧ Calm (keys z.s) (f y).2.s) (e : ∀ y, (f y).2.links = z.links) :
      Holds c (f <$> p) (a * 1024 + L + L * Stand.owed D z) fun y m => Quiet y.2 ∧ L * Stand.owed D y.2 ≤ m :=
    Holds.map (h.holds (by omega) fun y m hy hm => ⟨⟨hy.1, hy.2.none⟩, by
      have := Nat.mul_le_mul_left L (owed_mono (D := D) hy.2.marks (z.links.map (·.1)))
      unfold Stand.owed at *
      rw [e]
      exact this.trans (by omega)⟩)
  have go (x : Move G) := pays_host (hμ _) hF x (z.w, z.s) hz.1 hs
  rcases x with ⟨j, t⟩ | ⟨i, r, p⟩ | i | _ | (y | ⟨i, r, p⟩ | ⟨i, ts, msg⟩ | _ | ⟨i, ts, msg, v⟩ | ⟨i, r, v⟩ | ⟨i, r⟩)
  · exact keep (pays_begin (hμ _) hF j t z.w z.s hz.1 hs) fun _ => rfl
  · exact keep (go (.reply i r (z.names i p))) fun _ => rfl
  · exact keep (go (.abort i)) fun _ => rfl
  · exact keep (go .look) fun _ => rfl
  · exact keep (go (.online (.ora y))) fun _ => rfl
  · exact keep (go (.online (.next i r p))) fun _ => rfl
  · exact keep ((pays_open hη i ts msg z.s hs).up le_rfl fun y hy => ⟨hz.1, hy⟩) fun _ => rfl
  · exact keep (go (.online .look)) fun _ => rfl
  · exact Holds.map ((holds_open hη hρ i ts msg v z.s z.links hs).up le_rfl fun y m m' h u => ⟨⟨hz.1, h.1.none⟩, h.2.trans u⟩)
  · exact Holds.map ((holds_reply hη hρ i r v z.s z.links hs).up le_rfl fun y m m' h u => ⟨⟨hz.1, h.1.none⟩, h.2.trans u⟩)
  · exact keep (go (.online (.peek i r))) fun _ => rfl
theorem quiet_without {z : Stand G} (hz : Quiet z) (j : Party G) : Quiet (z.without j) := by
  refine ⟨fun a ha => ?_, calm_runs hz.2 _ rfl (fun b => ?_) (fun y hy => List.mem_of_mem_filter hy) rfl⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hz.1 b hb
  · split
    exacts [.inr rfl, .inl rfl]
theorem quiet_init : Quiet (Stand.init : Stand G) := ⟨nofun, nofun, nofun, nofun⟩
end MoulinHelped.Adaptive.Calls
