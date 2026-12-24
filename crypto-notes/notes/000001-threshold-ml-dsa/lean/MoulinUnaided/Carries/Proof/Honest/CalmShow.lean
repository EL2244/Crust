import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Proof.EngineWitness.CalmShow
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} {α β : Type}

variable {D : Scene G} {t : Moulin.Engine.Task G} {L : Layout G} {g : Coin} {σ : Party G → Var → Fq}
  {given : Party G → Dealt} {val : Var → Fq} {ok : Form → Prop} {n : ℕ} {K : Party G → Option α}
  {f : Party G → β × Heard G × List (Form × Fq) → Steps G α}
variable (ht : D.t = t) (hS : t.old.Nonempty) (hσ : ∀ x, ok x → x.on (∑ j ∈ t.old, σ j) = x.on val)
include ht hS hσ
theorem Ends.showC {toss say : Bool} {v : List Form} {k : Heard G → Rounds G β} {h : Heard G} {seen : List (Form × Fq)}
    (hv : ∀ x ∈ v, ok x) (hg : say = true → h.g = g) {mB : Party G → Sent G} {kB : Party G → Got G → Steps G α}
    (hB : say = true → ∀ i ∈ t.new, i ∉ t.old → (mB i).body.y = Pi.single i (said g (given i)))
    (H : let h' := next val g (saidBy t g given) toss say v h
      ∀ R : Party G → Got G, (∀ j ∈ t.new, j ∉ t.old → (R j).body.vals = h'.v ∧ (say = true → (R j).body.y = h'.y) ∧
        ((mB j).echo = some .four → (R j).g = g)) → Ends t (relayC t L g) n
        (fun j => D.shows j (σ j) (given j) (k h') h' (seen ++ v.zip h'.v) >>= f j) (fun j => kB j (R j)) K) :
    Ends t (relayC t L g) (n + 1) (fun j => D.shows j (σ j) (given j) (.step toss say v k) h seen >>= f j)
      (fun j => OptionT.lift (call (Port.send (mB j)) : PartyProg G (Got G)) >>= kB j) K := by
  subst ht
  let mA (j : Party G) : Sent G := ⟨{ vals := v.map (D.share j (σ j)), y := Pi.single j (if say ∧ j ∈ D.t.new then said h.g (given j) else 0) },
    if toss then some .four else none, 0, none⟩
  let h' := next val g (saidBy D.t g given) toss say v h
  let R := relayC D.t L g (merge D.t mA mB)
  have hvals (j) : (R j).body.vals = h'.v := by
    show sums _ _ = _
    rw [sums_map hS v (fun j => D.share j (σ j)) fun j hj => by
      show (merge D.t mA mB j).body.vals = _
      rw [merge_old _ _ _ hj]]
    exact List.map_congr_left fun x hx => by rw [sum_share D hS, hσ x (hv x hx)]
  have hy (hs : say = true) (j) : (R j).body.y = saidBy D.t g given := by
    show ∑ i ∈ D.t.new, (merge D.t mA mB i).body.y = _
    rw [sum_congr rfl (g := fun i => Pi.single i (said g (given i))) fun i hi => ?_, sum_single]
    by_cases ho : i ∈ D.t.old
    · rw [merge_old _ _ _ ho]
      simp only [mA, hs, hi, and_self, if_true, hg hs]
    · rw [merge_new _ _ _ hi ho, hB hs i hi ho]
  refine Ends.fly mA mB _ kB (fun j _ => run_shows ..) (fun j _ _ => run_lift_bind ..)
    ((H R fun j hj ho => ⟨hvals j, fun hs => ?_, fun he => ?_⟩).congr (fun j hj => ?_) fun _ _ _ => rfl)
  · simp only [hy hs j, next, hs, if_true]
  · simp only [R, relayC, merge_new _ _ _ hj ho, he, if_true]
  · have e : (⟨if toss then (R j).g else h.g, if say then (R j).body.y else h.y, (R j).body.vals⟩ : Heard G) = h' := by
      rw [hvals]
      congr 1
      · cases toss
        · rfl
        · simp only [R, relayC, merge_old _ _ _ hj, mA, if_true]
      · cases say
        · rfl
        · simp only [if_true, hy rfl j]
    have hp : v.length ≤ (R j).body.vals.length ∧ (say ∧ j ∈ D.t.new → (R j).body.y j =
        if say ∧ j ∈ D.t.new then said h.g (given j) else 0) := by
      refine ⟨by rw [hvals]; simp [h', next], fun hs => ?_⟩
      rw [hy hs.1, if_pos hs, hg hs.1]
      exact if_pos hs.2
    show OptionT.run (guard _ >>= _) = _
    rw [run_guard_pos hp]
    show OptionT.run (D.shows j _ _ (k ⟨_, _, (R j).body.vals⟩) ⟨_, _, (R j).body.vals⟩ (seen ++ v.zip (R j).body.vals) >>= _) = _
    rw [e, hvals]
theorem Ends.showsC (hN : t.new ⊆ t.old) {B B' : Party G → Steps G α} (F : Rounds G β) :
    ∀ (h : Heard G) (seen : List (Form × Fq)) (m : ℕ), All ok F → Tossed val g (saidBy t g given) F h → Depth F m →
    (let r := truly val g (saidBy t g given) F h
      ∀ i, Ends t (relayC t L g) (n + i) (fun j => f j (r.1, r.2.1, seen ++ r.2.2)) B' K) →
    Ends t (relayC t L g) (n + m) (fun j => D.shows j (σ j) (given j) F h seen >>= f j) B K := by
  induction F generalizing B with
  | done b =>
    intro h seen m _ _ _ H
    refine (H m).congr (fun j _ => ?_) fun j hj ho => (ho (hN hj)).elim
    simp only [Scene.shows, pure_bind, truly, List.append_nil]
  | step toss say v k ih =>
    intro h seen m hF hT hm H
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; omega⟩
    refine (Ends.showC ht hS hσ (mB := fun _ => {}) (kB := fun j _ => B j) hF.1 hT.1
      (fun _ i hi ho => (ho (hN hi)).elim) fun R _ => ih _ _ _ m (hF.2 _) hT.2 (hm.2 _) fun i => ?_).congr
      (fun _ _ => rfl) fun j hj ho => (ho (hN hj)).elim
    simpa only [truly_step, List.append_assoc] using H i
end MoulinUnaided.Engine.Witness.Calm
