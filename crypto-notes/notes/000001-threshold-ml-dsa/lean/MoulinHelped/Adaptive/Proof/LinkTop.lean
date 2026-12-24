import MoulinHelped.Adaptive.Proof.HeldBase
import MoulinHelped.Adaptive.Proof.LinkTopLate
import MoulinHelped.Adaptive.Proof.LinkVoid
import MoulinHelped.Adaptive.Proof.LinkWorld
/-! # The step LinksHeld from its parts -/
open Common Common.Hop Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags (Elt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w w₁ : World G} {h h' : Held G} {ds : List (Due G)} {Φ : Fam G} {t : Noise G → Far G} {q : Passed' G}
  {z : Held G × Notes G × List KeyState} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem Tied.goes [Side] (T : Tied g w ds q h z) (W : Well w₁ g h.s ds) (go : w.Goes h.s.takes w₁) : Tied g w₁ ds q h z :=
  let ⟨p, γ, _, J, N, e, B⟩ := T; ⟨p, γ, W, J.goes go, N.goes go, e, B.goes go⟩
/-- The entry of a run that passes joins both buffers. -/
theorem Tied.queue [Side] (hG : G.Ok) {ds' q₀ h₀} (T : Tied g w₁ (ds ++ ds') q h z) (B₀ : Buffered g w ds q₀ h h₀)
    (run : a ∈ w₁.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) (fresh : ¬ w.Entered a.transcript a.party) :
    Tied g w₁ (ds ++ ds') q { h with buf := h.buf ++ [(w₁.entryAt I a κ).trim] }
      ({ z.1 with buf := z.1.buf ++ [(World.entryAt { w₁ with committed := q } I a κ).trim] }, z.2) := by
  obtain ⟨p, γ, W, J, N, e, B⟩ := T
  refine ⟨p, γ, W, J, N, e, B.add (waits_entry hG W N.rids run) fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
  have lt := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  exact waits_new hG W (B₀.waits.get lt (B₀.waits.length_eq ▸ lt)) run fresh
theorem Members.queue (M : Members g w ds Φ h) (e : Entry G) : Members g w ds Φ { h with buf := h.buf ++ [e] } :=
  ⟨M.well, M.base, M.zero, M.shut, M.bumps, M.ghosts⟩

section
variable {β : Type} {F : β × World G × Held G → ℝ≥0∞} {F' : β × World G × Held G × Notes G × List KeyState → ℝ≥0∞} (hG : G.Ok) (queues : Queues)
  (rel : ∀ r z z', Linked g z z' → avg (unif (Noise G)) (fun u => F (r, z u)) ≤ avg (unif (Noise G)) fun δ => F' (r, z' δ)) (f : Response G → β)
/-- The mean after the entry of a in the game. -/
def leftEnter (F : β × World G × Held G → ℝ≥0∞) (g : Oracles) (I : SessionId G) (a : PrepRun G) (κ : PrepResult G) (z : World G × Held G) : ℝ≥0∞ :=
  avg ((heldOn G g midWide State.ideal).enter (z.1.entryAt I a κ) z.2) fun r => F (f r.1, z.1, r.2)
/-- The same at the simulator. -/
def rightEnter (F' : β × World G × Held G × Notes G × List KeyState → ℝ≥0∞) (g : Oracles) (I : SessionId G) (a : PrepRun G) (κ : PrepResult G)
    (z : World G × Held G × Notes G × List KeyState) : ℝ≥0∞ := avg ((freeOn G g).enter (z.1.entryAt I a κ) z.2) fun r => F' (f r.1, z.1, r.2)
theorem leftEnter_eq (z : World G × Held G) : leftEnter f F g I a κ z = F (f .quiet, z.1, { z.2 with buf := z.2.buf ++ [(z.1.entryAt I a κ).trim] }) :=
  Up.mean_pure ..
theorem rightEnter_eq (z : World G × Held G × Notes G × List KeyState) : rightEnter f F' g I a κ z =
    F' (f .quiet, z.1, { z.2.1 with buf := z.2.1.buf ++ [(z.1.entryAt I a κ).trim] }, z.2.2) := Up.mean_pure ..
include hG queues rel in
theorem enter_le {ds' q₀ h₀} (K : Akin g w₁ (ds ++ ds') Φ h t) (B₀ : Buffered g w ds q₀ h h₀)
    (run : a ∈ w₁.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) (fresh : ¬ w.Entered a.transcript a.party) :
    avg (unif (Noise G)) (fun u => leftEnter f F g I a κ (Φ.member u (w₁, h))) ≤
      avg (unif (Noise G)) fun δ => rightEnter f F' g I a κ ({ w₁ with committed := (t δ).1 }, (t δ).2.2) := by
  refine le_of_eq_of_le (congrArg _ (funext fun u => ?_)) ((rel (f .quiet) _ _ ⟨w₁, _, _, Φ, fun δ => ((t δ).1, (t δ).2.1, _),
    ⟨K.mem.queue _, fun δ => letI := Φ.side δ (t δ).2.1; (K.tied δ).queue hG B₀ run fresh⟩, rfl, rfl⟩).trans_eq
      (congrArg _ (funext fun δ => by rw [rightEnter_eq])))
  rw [leftEnter_eq]
  show F (_, _, { Fam.held w₁ Φ u h with buf := _ ++ [((Fam.world w₁ Φ u).entryAt I a κ).trim] }) = _
  rw [queues G g w₁ _ h Φ a κ I hG K.well K.mem run u]
  simp only [Fam.member, Fam.held, List.map_append, List.map_cons, List.map_nil]
include hG queues rel in
theorem first_le (grows : Grows) (make : FirstMake) (batch : FirstBatch) (hand : FirstHand) (K : Akin g w ds Φ h t) (live : ¬ h.s.Torn)
    (ps : w.Passing h.s.takes w₁ a κ I) (none : w.committed.lookup I = none) (sd : w₁.Sound Task.plan a.transcript) :
    avg (unif (Noise G)) (fun u => midMean w₁ a κ fun v => leftEnter f F g I a κ ((Fam.world w₁ Φ u).with I v, Fam.held w₁ Φ u h)) ≤
      avg (unif (Noise G)) fun δ => avg (freeFirst g 0 { w₁ with committed := (t δ).1 } a κ (t δ).2.2) fun r =>
        rightEnter f F' g I a κ (World.with { w₁ with committed := (t δ).1 } I r.1, r.2) := by
  have W := K.well
  have R := ((kept_holds G g hG).2 w h.s ds W).2.1 w₁ a κ I ps
  rw [none, if_neg (by simp)] at R
  obtain ⟨-, -, ix, -⟩ := first_facts firsts_holds hG W ps none
  let no := w₁.committed.length
  let Ok (v : Party G → OutputShares) (ε : Elt × Elt → Party G → OutputShares) : Prop := let Φ' : Fam G := ⟨Φ.shut, update Φ.Γ no ε⟩
    Members g (w₁.with I v) (ds ++ [w₁.due a κ h.s]) Φ' h ∧
      ∀ u, Φ'.member u (w₁.with I v, h) = ((Fam.world w₁ Φ u).with I (v + ε (nth u no)), Fam.held w₁ Φ u h)
  let H (v : Party G → OutputShares) : ℝ≥0∞ := ⨆ ε : {ε // Ok v ε}, avg (unif (Noise G)) fun u =>
    leftEnter f F g I a κ ((Fam.world w₁ Φ u).with I (v + ε.1 (nth u no)), Fam.held w₁ Φ u h)
  have low : ∀ e ∈ h.buf, e.runNo < ds.length := fun e he => by
    obtain ⟨_, _, -, -, -, -, B⟩ := K.tied 0
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem he
    obtain ⟨_, _, _, _, _, _, hD, -, -, e, -⟩ := B.waits.get lt (B.waits.length_eq ▸ lt)
    exact (congrArg Entry.runNo e).trans_lt (List.getElem?_eq_some_iff.1 hD).1
  refine (grows G g w w₁ ds h Φ a κ I hG W K.mem low ps none sd _ H fun v ε M e => le_iSup_of_le ⟨ε, M, e⟩ le_rfl).trans ?_
  rw [← left_first (g := g) sd ix h]
  refine avg_family _ (fun δ => freeFirst g 0 { w₁ with committed := (t δ).1 } a κ (t δ).2.2) (fun δ v r => ∃ y ω τ,
    y.k = (t δ).2.2.2.1.coins.length ∧ (letI := (Φ.side δ (t δ).2.1).set (t δ).2.2.2.2.length τ; Drawn g w₁ h.s (t δ).2.2.2.2 a κ r.2.2.2 v.1 r.1 y ω) ∧
      r.2.1 = (t δ).2.2.1 ∧ r.2.2.1 = { (t δ).2.2.2.1 with coins := (t δ).2.2.2.1.coins ++ [ω], moved := (t δ).2.2.2.1.moved ++ [y] })
    (fun δ E E' e => ?_) _ _ fun v y hy => iSup_le fun ⟨ε, M, eq⟩ => ?_
  · let _ := Φ.side δ (t δ).2.1
    obtain ⟨p, γ, -, J, N, -, -⟩ := K.tied δ
    have first : FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 h5 => by
      rcases ht : a'.transcript.task with _ | _ | _
      exacts [make G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
        batch G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
        hand G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht])]
    refine (Up.mean_congr _ fun r hr => ?_).trans_le (((left_first sd ix h fun v => E (v, h)).trans_le (first w w₁ h.s ds p _ γ _ _ a κ I W J live ps
      none sd rfl (by simpa [ps.grows.passed] using congrArg List.length N.rids) (fun c => ?_) (R sd) _ _
      fun v x y ω l' τ hk dr => e _ _ ⟨y, ω, τ, hk, dr, rfl, rfl⟩)).trans_eq (free_first (w := { w₁ with committed := (t δ).1 }) sd _).symm)
    · obtain ⟨v, z⟩ := r
      obtain rfl : z = h := (left_first_state w₁ a κ _ _ hr).trans (if_pos sd)
      rfl
    · have := K.mem.shut.1 _ ((side_none _).1 c)
      rw [ps.grows.passed, ← W.owes.length] at this
      exact lt_irrefl _ this
  · choose y' ω τ hk dr e1 e2 using hy
    obtain ⟨aim, π, u, ev⟩ := (dr 0).1.1
    have W' := (ev ▸ R sd aim π u :).well
    obtain ⟨_, _, -, -, -, -, B₀⟩ := K.tied 0
    simp only [← eq]
    refine enter_le hG queues rel f (t := fun δ => ((t δ).1 ++ [(I, (y δ).1)], update (t δ).2.1 (t δ).2.2.2.2.length (τ δ), (y δ).2))
      ⟨M, fun δ => ?_⟩ B₀ ps.run ps.fresh.1
    let _ := Φ.side δ (t δ).2.1
    obtain ⟨p, γ, -, J, N, e, B⟩ := K.tied δ
    obtain ⟨p', γ', J', N', e'⟩ := tied_first hG W J N ps.grows ps.run.2.2 live W' (hk δ) (dr δ)
    refine ⟨p', γ', W', J', (e2 δ).symm ▸ N', (congrArg Held.s (e1 δ)).trans (e.trans e'.symm), ?_⟩
    show Buffered _ _ _ _ _ (y δ).2.1
    rw [e1 δ]
    exact (B.goes ps.grows).first (ps.grows.passed ▸ W.owes.length)
end

theorem linksHeld_of (afters : Afters) (make : FirstMake) (batch : FirstBatch) (hand : FirstHand) (lifts : Lifts) (fronts : Fronts) (queues : Queues)
    (sees : Sees) (grows : Grows) (matching : Matches) : LinksHeld := by
  intro G g A hG
  have start : Akin g (World.empty : World G) [] ⟨∅, 0⟩ Held.init fun _ => ([], 0, Held.init, { coins := [], moved := [] }, []) :=
    ⟨⟨fun _ => (kept_holds G g hG).1, fun _ => rfl, fun _ _ => rfl, ⟨nofun, Nat.zero_le _⟩, nofun, nofun⟩, fun δ => letI := Fam.side (G := G) ⟨∅, 0⟩ δ 0
      ⟨[], ⟨0, 0, [], []⟩, (kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩,
        ⟨rfl, rfl, nofun, ⟨⟨rfl, fun _ _ => rfl⟩, nofun, nofun⟩, fun _ => rfl, fun _ => rfl, rfl⟩, rfl, .nil, rfl, .nil, nofun, ⟨rfl, nofun⟩, rfl⟩⟩
  refine (Up.mean_const (unif (Noise G)) _).symm.trans_le ((val_le_family (h := step Task.plan (leftMode g)) (h' := step Task.plan (freeMode g 0))
    (fin := fun o z => heldPay g o z.2) (fin' := fun o z => freePay g o z.2) (Linked g) Void (fun o z d => ?_) (voids G g) ?_ ?_ A _ _
      ⟨_, _, _, _, _, start, rfl, rfl⟩).trans_eq (Up.mean_const ..))
  · rcases d with d | d | d
    exacts [le_zero_iff.1 ((heldPay_le g o _).trans_eq (if_pos (.inl d))), le_zero_iff.1 ((heldPay_le g o _).trans_eq (if_pos (.inr d))), if_pos d]
  · rintro o _ _ ⟨w, h, ds, Φ, t, K, rfl, rfl⟩
    refine (Up.mean_le (c := fixed g (adversaryWins true o h.s) true) _ fun u _ => ?_).trans
      ((Up.mean_const (unif (Noise G)) _).symm.trans_le (Up.mean_mono _ fun δ _ => ?_))
    · rw [← (sees G g w ds h Φ u hG K.well K.mem).2.2 o]
      refine (heldPay_le g o _).trans ?_
      unfold lined; split; exacts [zero_le, le_rfl]
    · let _ := Φ.side δ (t δ).2.1
      obtain ⟨p, γ, W, J, N, e, B⟩ := K.tied δ
      refine (wins hG W J o).trans_eq (Eq.trans ?_ (if_neg (B.lost ▸ Bool.false_ne_true)).symm)
      show _ = simPay g o ((t δ).2.2.1.s, (t δ).2.2.2.2)
      rw [e]
      cases o <;> rfl
  rintro x _ _ F F' ⟨w, h, ds, Φ, t, K, rfl, rfl⟩ dead rel
  have W := K.well
  obtain ⟨k1, k2, -⟩ := (kept_holds G g hG).2 w h.s ds W
  have left (u) : avg (step Task.plan (leftMode g) x (Φ.member u (w, h))) F = avg (w.ahead h.s.takes x) fun y =>
      avg (MoveOutcome.rest (Fam.world w Φ u) (leftMode g) (Fam.held w Φ u h) (y.put (Fam.world w Φ u).committed)) F := by
    refine (congrArg (avg · F) ((parts G).1 _ (leftMode g) x _ _ left_plain)).trans ((Up.mean_bind ..).trans ?_)
    rw [show (fun t j => (heldOn G g midWide State.ideal).takes t j (Fam.held w Φ u h)) = h.s.takes from Fam.takes]
    exact (congrArg (avg · _) ((parts G).2 w _ x _)).trans (Up.mean_map ..)
  have right (δ) : avg (step Task.plan (freeMode g 0) x ({ w with committed := (t δ).1 }, (t δ).2.2)) F' = avg (w.ahead h.s.takes x) fun y =>
      avg (MoveOutcome.rest { w with committed := (t δ).1 } (freeMode g 0) (t δ).2.2 (y.put (t δ).1)) F' := by
    let _ := Φ.side δ (t δ).2.1
    obtain ⟨p, γ, -, -, -, e, -⟩ := K.tied δ
    refine (congrArg (avg · F') ((parts G).1 _ (freeMode g 0) x _ _ free_plain)).trans ((Up.mean_bind ..).trans ?_)
    rw [show (fun t' j => (freeOn G g).takes t' j (t δ).2.2) = h.s.takes from (congrArg State.takes e).trans (less_takes (γ := γ))]
    exact (congrArg (avg · _) ((parts G).2 w _ x _)).trans (Up.mean_map ..)
  refine ((congrArg _ (funext left)).trans (Up.mean_comm ..)).trans_le
    (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((congrArg _ (funext right)).trans (Up.mean_comm ..)).symm)
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  have goes {w₁ : World G} (go : w.Goes h.s.takes w₁) (W₁ : Well w₁ g h.s ds) : Akin g w₁ ds Φ h t :=
    ⟨fronts G g w w₁ ds h Φ hG W K.mem go W₁.sane, fun δ => letI := Φ.side δ (t δ).2.1; (K.tied δ).goes W₁ go⟩
  cases y with
  | said r w₁ =>
    simp only [MoveOutcome.put, MoveOutcome.rest, Up.mean_pure']
    refine le_of_eq_of_le (congrArg _ (funext fun u => ?_)) (rel r _ _ ⟨w₁, h, ds, Φ, t, goes fr.2.1 (k1 w₁ fr.1 fr.2.1), rfl, rfl⟩)
    rw [Fam.member, Fam.held_congr fr.2.1.passed, Fam.world_congr fr.2.1.passed]; rfl
  | late y f =>
    simp only [MoveOutcome.put, MoveOutcome.rest, Up.mean_map]
    refine (late_le (x := y) (F := fun r => F (f r.1, r.2)) (F' := fun r => F' (f r.1, r.2)) hG afters lifts (fun r => rel (f r)) matching
      (fun r => dead (f r)) K).trans_eq (congrArg _ (funext fun δ => Eq.symm (Up.mean_map ..)))
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have look (δ) : ((t δ).1.lookup I).isSome = (w.committed.lookup I).isSome :=
      let ⟨_, _, _, _, N, _⟩ := K.tied δ; lookup_isSome_fst I N.rids
    obtain ⟨_, _, -, -, -, -, B₀⟩ := K.tied 0
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, Fam.lookup, Up.mean_bind, ← Fam.world_congr ps.grows.passed,
      ← Fam.held_congr (h := h) ps.grows.passed, ps.grows.passed]
    split_ifs at R ⊢ with c
    · simp only [Up.mean_pure', Up.mean_map]
      exact enter_le (ds' := []) hG queues rel f (by rw [List.append_nil]; exact goes ps.grows R.well) B₀ ps.run ps.fresh.1
    · simp only [Up.mean_map]
      by_cases sd : w₁.Sound Task.plan a.transcript ∧ ¬ h.s.Torn
      · have none := Option.not_isSome_iff_eq_none.1 c
        obtain ⟨-, -, ix, -⟩ := first_facts firsts_holds hG W ps none
        refine le_of_eq_of_le (congrArg _ (funext fun u => ?_)) (first_le hG queues rel f grows make batch hand K sd.2 ps none sd.1)
        refine Eq.trans (Up.mean_congr _ fun r hr => ?_) (left_first (g := g) (w := Fam.world w₁ Φ u) (κ := κ) sd.1 ix (Fam.held w₁ Φ u h)
          fun v => leftEnter f F g I a κ ((Fam.world w₁ Φ u).with I v, Fam.held w₁ Φ u h))
        obtain ⟨v, z⟩ := r
        obtain rfl : z = _ := (left_first_state _ a κ _ _ hr).trans (if_pos sd.1)
        rfl
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun u _ => Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        have e := left_first_state _ a κ _ _ hr
        refine (Up.mean_pure ..).trans_le (dead _ _ ?_).le
        split_ifs at e with s
        · refine .inr (.inl ?_)
          rw [show z = _ from e, Fam.held_congr ps.grows.passed]
          exact (sees G g w ds h Φ u hG W K.mem).2.1 (not_not.1 fun c => sd ⟨s, c⟩)
        · exact .inl (congrArg Held.lost e)
end MoulinHelped.Adaptive.Link
