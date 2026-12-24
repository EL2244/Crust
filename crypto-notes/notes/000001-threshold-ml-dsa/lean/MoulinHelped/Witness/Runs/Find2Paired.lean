import MoulinHelped.Witness.Runs.MisfitWalk
open Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

def pairAct (key : KeyInfo) : CorruptReply quad := ⟨fun _ => .complaint ⟨1, by decide⟩, fun _ => ∅, ∅, 0, key, 4, none, false, textSearch, ∅, false, 0, 0⟩

def pairLiars (xs : List (Move quad)) (key : KeyInfo) : Cheaters quad where
  σ := Bool
  first := false
  act x s := if s = false ∧ x.1.prep = [] ∧ x.1.online = [] then moves xs >>= fun _ => pure (pairAct key, true)
    else pure (pairAct key, true)
  apart x s := by
    split
    · rename_i h
      have ho : ∀ z, decide (x.1.Holds z) = false := by
        intro z; rw [decide_eq_false_iff_not]; intro hz
        unfold CoordRuns.Holds at hz; split at hz <;> simp_all
      exact (Law.calls_bind.2 (Law.calls_iff.1 (calls_moves_zero _ ho xs) |>.imp fun _ _ _ => trivial))
    · trivial

def PairedWalk : Prop := ∃ (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (a : RunSummary quad) (z' : GameState quad),
  (∀ z, g z ∈ (Ora.law z).support) ∧
  Walk g ((((pairLiars xs key).withCoordinator 1) ()).serve (host (mode realHooks fun _ _ _ => pure 0)) GameState.init) (a, z') ∧
  (∃ x ∈ a.2.2.1, ∃ e ∈ x.2.disputes, ¬ Disjoint e quad.corrupt) ∧
  ∃ j, (j, a.1) ∈ z'.2.reports

theorem paired_of_walk (h : PairedWalk) : Paired := by
  obtain ⟨g, xs, key, a, z', hg, hW, hbad, hrep⟩ := h
  refine ⟨quad, pairLiars xs key, 1, quad_ok, ?_⟩
  unfold odds
  refine chance_pos_walk _ _ g hg hW ?_
  convert Walk.pure (O := g) true using 2
  simp only [decide_eq_true_eq]
  exact ⟨hbad, hrep⟩

theorem under_hear0P (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (hm : m.prep = [] ∧ m.online = [])
    (z z' : GameState quad) (h : Walk g ((moves xs).serve (host (μR (G := quad))) z) ((), z')) :
    Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      (call (Sum.inr (m, v) : Move quad ⊕ CoordRuns quad × View quad)) (false, z) (pairAct key) (true, z') := by
  apply Four.Wit.Walk.Under.call
  have hb : Walk g (((pairLiars xs key).act (m, v) false).serve (host (μR (G := quad))) z) ((pairAct key, true), z') := by
    simp only [pairLiars, hm, and_self, if_true]
    rw [show (moves xs >>= fun _ => (pure (pairAct key, true) : Prog (Move quad) Move.Reply _)) =
      (moves xs).bind (fun _ => pure (pairAct key, true)) from rfl, Law.serve_bind]
    exact h.bind (.ret _)
  exact Walk.map (fun q : (CorruptReply quad × Bool) × GameState quad => (q.1.1, q.1.2, q.2)) hb

theorem under_hear1P (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (z : GameState quad) :
    Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      (call (Sum.inr (m, v) : Move quad ⊕ CoordRuns quad × View quad)) (true, z) (pairAct key) (true, z) := by
  apply Four.Wit.Walk.Under.call
  have hb : Walk g (((pairLiars xs key).act (m, v) true).serve (host (μR (G := quad))) z) ((pairAct key, true), z) := by
    simp only [pairLiars, Bool.true_eq_false, false_and, if_false]
    exact .ret _
  exact Walk.map (fun q : (CorruptReply quad × Bool) × GameState quad => (q.1.1, q.1.2, q.2)) hb

theorem hub_hear0P (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (hm : m.prep = [] ∧ m.online = [])
    (z z' : GameState quad) (h : Walk g ((moves xs).serve (host (μR (G := quad))) z) ((), z')) :
    Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((askCorrupt v : Coordinator quad (CorruptReply quad)).run m) (false, z) (pairAct key, m) (true, z') :=
  (under_hear0P g xs key m v hm z z' h).map (·, m)

theorem hub_hear1P (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (z : GameState quad) :
    Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((askCorrupt v : Coordinator quad (CorruptReply quad)).run m) (true, z) (pairAct key, m) (true, z) :=
  (under_hear1P g xs key m v z).map (·, m)

theorem gather_walkP (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) (v : View quad)
    (x : Party quad → Coordinator quad (Response quad)) (hx : ∀ j, x j = move (.start j (tq key))) :
    ∃ r m' z', Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((gather (tq key) v true x).run {}) (true, (w, s)) (r, m') (true, z') ∧
      r.2.1 ⟨0, by decide⟩ = .complaint ⟨1, by decide⟩ ∧ r.2.1 ⟨1, by decide⟩ = .sent {} ∧ r.2.1 ⟨2, by decide⟩ = .sent {} ∧ z'.2 = s := by
  obtain ⟨k1, hk1⟩ := member_first (tq key) (⟨1, by decide⟩ : Party quad)
  obtain ⟨k2, hk2⟩ := member_first (tq key) (⟨2, by decide⟩ : Party quad)
  have hC : quad.corrupt = {⟨0, by decide⟩} := rfl
  have hnew : (tq key).receivers = ∅ := rfl
  have hj1 : (⟨1, by decide⟩ : Party quad) ∈ ((tq key).parties ∪ (tq key).receivers) \ quad.corrupt := by
    rw [tq_old, hnew, hC]; decide
  have hj2 : (⟨2, by decide⟩ : Party quad) ∈ ((tq key).parties ∪ (tq key).receivers) \ quad.corrupt := by
    rw [tq_old, hnew, hC]; decide
  have hL1 : (tq key).IsLeader ⟨1, by decide⟩ := by
    unfold Task.IsLeader; rw [Task.holders_plain (t := tq key) rfl, tq_old, hC]; rfl
  have hL2 : ¬ (tq key).IsLeader ⟨2, by decide⟩ := fun h => absurd (Leads_unique _ hL1 h) (by decide)
  have wS1 := walk_start hP (T := T) hδ w s ⟨1, by decide⟩ (tq key) hok hj1 (by rw [hlen]; decide) hs1
    (fun _ => by rw [hcap]; show 0 < quad.maxBatches; decide) hk1
  have wS2 := walk_start hP (T := T) hδ { w with runs := w.runs ++ [fresh (tq key) ⟨1, by decide⟩ k1] } s ⟨2, by decide⟩ (tq key) hok hj2
    (by simp [hlen]; decide) hs2 (fun h => absurd h hL2) hk2
  have i0 : ¬ ((⟨0, by decide⟩ : Party quad) ∈ (tq key).parties \ quad.corrupt) := by rw [tq_old, hC]; decide
  have i1 : (⟨1, by decide⟩ : Party quad) ∈ (tq key).parties \ quad.corrupt := by rw [tq_old, hC]; decide
  have i2 : (⟨2, by decide⟩ : Party quad) ∈ (tq key).parties \ quad.corrupt := by rw [tq_old, hC]; decide
  have i3 : ¬ ((⟨3, by decide⟩ : Party quad) ∈ (tq key).parties \ quad.corrupt) := by rw [tq_old, hC]; decide
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?hU, ?h0, ?h1, ?h2, ?h3⟩
  case hU =>
    simp only [gather, hx]
    exact hub_bind (hub_each_succ (n := 3) _ (by
        split
        · rename_i h; exact absurd h i0
        · exact hub_pure _ _ _)
      (hub_each_succ _ (by
        split
        · exact hub_bind (hub_move _ _ _ _ _ _ (walk_look g _)) (hub_bind (hub_move _ _ _ _ _ _ (walk_after_look g _))
            (hub_bind (hub_move _ _ _ _ _ _ wS1) (hub_bind (hub_move _ _ _ _ _ _ (walk_look g _))
            (hub_bind (hub_move _ _ _ _ _ _ (walk_after_look g _)) (hub_bind (hub_modify _ _ _) (hub_pure _ _ _))))))
        · rename_i h; exact absurd i1 h)
      (hub_each_succ _ (by
        split
        · exact hub_bind (hub_move _ _ _ _ _ _ (walk_look g _)) (hub_bind (hub_move _ _ _ _ _ _ (walk_after_look g _))
            (hub_bind (hub_move _ _ _ _ _ _ wS2) (hub_bind (hub_move _ _ _ _ _ _ (walk_look g _))
            (hub_bind (hub_move _ _ _ _ _ _ (walk_after_look g _)) (hub_bind (hub_modify _ _ _) (hub_pure _ _ _))))))
        · rename_i h; exact absurd i2 h)
      (hub_each_succ _ (by
        split
        · rename_i h; exact absurd h i3
        · exact hub_pure _ _ _) (hub_each_zero _ _ _)))))
      (hub_bind (hub_hear1P g xs key _ _ _) (hub_bind (hub_modify _ _ _) (hub_pure _ _ _)))
  all_goals rfl

theorem early_walkP (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) (i : Party quad)
    {k : Broadcast quad → (Party quad → MoulinMajority.Vals) → PreCommit quad (PrepResult quad)} (hk : (tq key).plan.party (tq key) i = .send {} k) :
    ∃ y m' z', Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((coordBeforeCommit (tq key) key ((tq key).plan.party (tq key) i) {} {} 0).run {}) (true, (w, s)) (.inl y, m') (true, z') ∧
      (∃ e ∈ y.disputes, ¬ Disjoint e quad.corrupt) ∧ z'.2 = s := by
  obtain ⟨⟨a, wf, at'⟩, m', z', hU, h0, h1, h2, hz⟩ := gather_walkP hP (T := T) hδ xs key w s hlen hcap hok hs1 hs2 {}
    (fun j => move (.start j (tq key))) (fun _ => rfl)
  simp only at h0 h1 h2
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?hU, ?p1, ?p5⟩
  case hU =>
    rw [hk]
    simp only [coordBeforeCommit, List.length_nil, decide_true, ↓reduceIte]
    apply hub_bind hU
    dsimp only
    split
    · exact .ret _
    · rename_i hn; exfalso; apply hn
      simp [Finding.Nonempty, sortMessages, tq_list', h0, h1, h2, tq_old]
  case p1 =>
    refine ⟨{⟨0, by decide⟩, ⟨1, by decide⟩}, by simp [sortMessages, tq_list', tq_old, h0, h1, h2], ?_⟩
    rw [Finset.not_disjoint_iff]
    exact ⟨⟨0, by decide⟩, by simp, by rw [show quad.corrupt = {⟨0, by decide⟩} from rfl]; exact Finset.mem_singleton_self _⟩
  case p5 => exact hz

theorem batch_walkP (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) (n : ℕ) :
    ∃ y m' z', Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((batch [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ⟨0, by decide⟩ key 4 n).run {}) (true, (w, s)) ((some y, false), m')
        (true, z') ∧
      (∃ e ∈ y.disputes, ¬ Disjoint e quad.corrupt) ∧ z'.2 = s := by
  obtain ⟨k, hk⟩ := member_first (tq key) ⟨0, by decide⟩
  obtain ⟨y, m', z', hU, p1, p5⟩ := early_walkP hP (T := T) hδ xs key w s hlen hcap hok hs1 hs2 ⟨0, by decide⟩ hk
  refine ⟨y, m', z', ?_, p1, p5⟩
  simp only [batch]
  rw [← tq_eq]
  apply hub_bind hU
  exact .ret _

theorem life_walkP (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (hkey : key.committee = 0) (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) :
    ∃ p' y m' z', Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((lifetime key 4 1 {}).run {}) (true, (w, s)) ((p', [([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], y)]), m') (true, z') ∧
      (∃ e ∈ y.disputes, ¬ Disjoint e quad.corrupt) ∧ z'.2 = s := by
  obtain ⟨y, m', z', hU, p1, p5⟩ := batch_walkP hP (T := T) hδ xs key w s hlen hcap hok hs1 hs2 0
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?hW, p1, p5⟩
  case hW =>
    simp only [lifetime]
    apply hub_bind (hub_hear1P g xs key _ _ _)
    simp only [pairAct, hkey]
    rw [pick_eq]
    dsimp only
    apply hub_bind hU
    have hw : ∀ p : Selector quad, (p.widen 0 [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]).1 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := fun p => by simp [Selector.widen, quad]
    simp only [hw, ite_self]
    exact .ret _

theorem paired_walk_from (hP : Pins) {g : Oracles} (hg : ∀ z, g z ∈ (Ora.law z).support) {T : Table quad}
    {δ : Row → ℕ → Pair} (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) {key : KeyInfo}
    (hkey : key.committee = 0) {xs : List (Move quad)} {w' : World quad} {sM : State quad}
    (hp : Path Task.plan g Play.init xs (w', (sM, false))) (hlen : w'.runs.length = 3)
    (hcap : w'.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0)
    (hst : Stored (w', (sM, false)) 0 key) (hrep : ∃ j, (j, key) ∈ sM.reports) : PairedWalk := by
  have hC : quad.corrupt = {⟨0, by decide⟩} := rfl
  have hok : (tq key).Ok := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (tq key).parties ⊆ quad.members key.committee; rw [hkey, quad_on0]; exact subset_univ _
    · rw [tq_old]; exact ⟨_, mem_insert_self _ _⟩
    · refine ⟨?_, ?_, ?_⟩
      · show quad.minBatch key.committee ≤ #(tq key).parties; rw [tq_old, hkey]; rfl
      · show #({1, 2, 3} : Finset ℕ) = quad.threshold key.committee; rfl
      · show ({1, 2, 3} : Finset ℕ) ⊆ (tq key).parties.image quad.point; rw [tq_old]; decide
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have htk : ∀ j : Party quad, j ∈ (tq key).parties → j ∉ quad.corrupt → (later quad g).takes (tq key) j (sM, false) = true := by
    intro j hj hjC
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [quad_on0]; exact mem_univ _, hjC⟩)
    simp only [later]
    show ((sM.share (tq key) j).isSome = true)
    unfold State.share
    simp only [if_pos hj, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hs1 := htk ⟨1, by decide⟩ (by rw [tq_old]; simp [Fin.ext_iff]) (by rw [hC]; simp [Fin.ext_iff])
  have hs2 := htk ⟨2, by decide⟩ (by rw [tq_old]; simp [Fin.ext_iff]) (by rw [hC]; simp [Fin.ext_iff])
  obtain ⟨-, hwalk⟩ := path_walk g hp rfl
  obtain ⟨p', y, m', z', hL, p1, p5⟩ := life_walkP hP (T := T) hδ xs key hkey w' sM hlen hcap hok hs1 hs2
  have hU : Four.Wit.Walk.Under g (Law.nest (hubH (pairLiars xs key)) (host (μR (G := quad))))
      ((do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {}) :
        Coordinator quad _).run {})
      ((false : (pairLiars xs key).σ), GameState.init) ((key, (p', [([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], y)])), m')
      ((true : (pairLiars xs key).σ), z') := by
    apply hub_bind (hub_hear0P g xs key {} {} ⟨rfl, rfl⟩ GameState.init (w', sM) hwalk)
    simp only [pairAct]
    apply hub_bind hL
    exact .ret _
  refine ⟨g, xs, key, (key, p', [([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], y)], m'.missed), z', hg, ?_,
    ⟨_, List.mem_singleton_self _, p1⟩, by rw [p5]; exact hrep⟩
  have ha := walk_nest (pairLiars xs key) g _ _ _ _ _ _ hU
  unfold Cheaters.withCoordinator
  exact Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha

end MoulinHelped.Witness
