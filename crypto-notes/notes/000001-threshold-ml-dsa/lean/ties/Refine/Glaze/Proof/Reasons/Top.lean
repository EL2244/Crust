import Refine.Glaze.Proof.Reasons.Count
import Refine.Glaze.Proof.Carried.Top
/-! # Reasons give nothing -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Threshold.Witness (drawn)
variable {Y : Setup} {α : Type} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}

theorem heeded_all (h : Handles fun _ => True) (s : Sees fun x => ¬ (x matches .start _)) (hg : Y.Drawn g) (hk : Keys dealt)
    (y : Y.Point ⊕ Move Y) : Heeded K g pub dealt y := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact heeded_oracle z
  swap; · exact heeded_coins c x
  by_cases hi : HasSigner i S
  swap
  · exact fun s w m ws => couple_one (none, w, s) (by rw [hostTold, if_pos hi]) (by unfold listen; dsimp only; rw [if_pos hi]; rfl) ⟨m, ws⟩
  have c := h Y K g pub dealt hg hk i S x trivial hi
  by_cases hx : ∃ m, x = .start m
  · obtain ⟨m, rfl⟩ := hx
    exact heeded_start hg hk hi m c
  · exact heeded_later s hg hk hi (by cases x <;> first | exact (hx ⟨_, rfl⟩).elim | exact Bool.false_ne_true) c
theorem run_eq (hf : ∀ y, Heeded K g pub dealt y) (p : Prog (Y.Point ⊕ Move Y) (Tells Y) α) : ∀ s w, Mirrored g pub dealt s → Watches w s →
    lawWith (hostTold K g dealt) p s = lawWith (host K g dealt) (Prod.fst <$> p.serve (listen K.φ pub.1) w) s := by
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw l k ih => exact fun s w m ws => congrArg l.bind (funext fun b => ih b s w m ws)
  | ask x k ih =>
    intro s w m ws
    obtain ⟨p, e1, e2, hp⟩ := hf x s w m ws
    rw [lawWith, show (Prog.ask x k).serve (listen K.φ pub.1) w = listen K.φ pub.1 x w >>= fun r => (k r.1).serve (listen K.φ pub.1) r.2 from rfl,
      map_bind, law_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_same fun a ha => ih _ _ _ (hp a ha).1 (hp a ha).2
theorem wins_eq (h : Handles fun _ => True) (s : Sees fun x => ¬ (x matches .start _)) (K : Calls Y) (A : Listener Y) {R} (hr : Y.ρ ∈ rows)
    (hs : Y.Δ.Sound R) (g : Y.Tables) (hg : Y.Drawn g) : winsTold K g A = wins K g (mute K A) := by
  unfold winsTold wins
  refine congrFun (congrArg _ (bind_same fun x hx => ?_)) _
  rw [setup_law] at hx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
  refine congrArg _ (run_eq (pub := ((a, Common.image a.2 d.secret), d.estimate ∅)) (heeded_all h s hg ⟨hr, fun i S ⟨_, hi, hS, hl⟩ => ?_⟩) _ _ _
    ⟨{}, ⟨⟨((a, Common.image a.2 d.secret), d.estimate ∅), Y.C.toList.map .corrupt⟩, fun i => (((Glaze.Game.dealt (Γ := Y.G) (a, Common.image a.2 d.secret) d P i, fun _ => none), 0,
      fun _ => none), {}), {}⟩, ?_⟩ ⟨fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩)
  · have : Y.Δ.rest (d.heldBy i) S i = Y.Δ.rest d S i := by unfold Dealer.rest; rw [held_twice]
    show Short (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i)) ∧
      (Y.ρ.checked (Y.Δ.rest (d.heldBy i) S i) (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i))).Passes 49 44.76 0.0159925
    rw [this]
    exact hs.check d (passes hs hd) S hS hl i hi
  · refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun, ?_, nofun, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · simp [joinsOf, List.filterMap_map]
    · simp [answersOf, List.filterMap_map]
    · rintro i run x ⟨o, n, m⟩; simp at m
    · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩)
      exacts [(n rfl).elim, n.elim, n.elim, nomatch n]
theorem chance_told (K : Calls Y) (A : Listener Y) (h : ∀ g, Y.Drawn g → winsTold K g A = wins K g (mute K A)) :
    chanceTold K A ≤ chance K (mute K A) := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (le_iInf fun u => le_iInf fun mu => le_iInf fun le => ?_)
  · exact (iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ fun g => PMF.coe_le_one _ _).trans (by simp)))
  refine (iInf_le _ fun g => if Y.Drawn g then u g else 1).trans ((iInf_le _ (Measurable.ite measurable_drawn mu measurable_const)).trans
    ((iInf_le _ fun g => ?_).trans (lintegral_congr_ae (drawn_ae.mono fun g hg => if_pos hg)).le))
  dsimp only
  split
  · exact (h g ‹_›).le.trans (le g)
  · exact PMF.coe_le_one _ _

theorem muted_of (h : Handles fun _ => True) (s : Sees fun x => ¬ (x matches .start _)) : Muted := fun _ K A _ hr hs =>
  ⟨wins_eq h s K A hr hs, chance_told K A (wins_eq h s K A hr hs), fun q M c x =>
    have := serve_counts hr K.φ x.1.1 (A x) q M {} nofun (c x).1 (c x).2
    ⟨Common.Hop.calls_add (m := 0) this.1 fun _ => trivial, Common.Hop.calls_add (m := 0) this.2 fun _ => trivial⟩⟩

end Refine.Glaze.Play
