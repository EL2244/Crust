import Moulin.Proof.Signer.Engine.LinkWitStoredPath
import MoulinHelped.Witness.Runs.MisfitLiars
import MoulinHelped.Witness.Runs.MisfitPick
open Moulin.Base Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

def hubH (B : Cheaters G) : (x : Move G ⊕ CoordRuns G × View G) → B.σ → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × B.σ)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => B.act x s

theorem walk_look (g : Oracles) (z : GameState G) :
    Walk g (host (μR (G := G)) .look z) ((z.1.tags, z.1.runs.length), z) := .ret _

theorem walk_after_look (g : Oracles) (z : GameState G) :
    Walk g (host (μR (G := G)) (.online .look) z) ((z.2.tags, z.2.runs.map (·.log.head?.elim .other (·.1.step)),
      z.2.stored.map fun y => (y.1, y.2.1)), z) := by
  obtain ⟨w, s⟩ := z
  exact .ret _

theorem under_move (B : Cheaters G) (g : Oracles) (x : Move G) (σ : B.σ) (z z' : GameState G) (r : x.Reply)
    (h : Walk g (host (μR (G := G)) x z) (r, z')) :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G))))
      (call (Sum.inl x : Move G ⊕ CoordRuns G × View G)) (σ, z) r (σ, z') := by
  apply Four.Wit.Walk.Under.call
  have hu : Four.Wit.Walk.Under g (host (μR (G := G)))
      ((fun y => (y, σ)) <$> call x : Prog (Move G) Move.Reply (x.Reply × B.σ)) z (r, σ) z' :=
    (Four.Wit.Walk.Under.call h).map (fun y => (y, σ))
  exact Walk.map (fun q : (x.Reply × B.σ) × GameState G => (q.1.1, q.1.2, q.2)) hu

theorem under_hear0 (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (hm : m.prep = [] ∧ m.online = [])
    (z z' : GameState quad) (h : Walk g ((moves xs).serve (host (μR (G := quad))) z) ((), z')) :
    Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      (call (Sum.inr (m, v) : Move quad ⊕ CoordRuns quad × View quad)) (false, z) (misAct key) (true, z') := by
  apply Four.Wit.Walk.Under.call
  have hb : Walk g (((misLiars xs key).act (m, v) false).serve (host (μR (G := quad))) z) ((misAct key, true), z') := by
    simp only [misLiars, hm, and_self, if_true]
    rw [show (moves xs >>= fun _ => (pure (misAct key, true) : Prog (Move quad) Move.Reply _)) =
      (moves xs).bind (fun _ => pure (misAct key, true)) from rfl, Law.serve_bind]
    exact h.bind (.ret _)
  exact Walk.map (fun q : (CorruptReply quad × Bool) × GameState quad => (q.1.1, q.1.2, q.2)) hb

theorem under_hear1 (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (z : GameState quad) :
    Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      (call (Sum.inr (m, v) : Move quad ⊕ CoordRuns quad × View quad)) (true, z) (misAct key) (true, z) := by
  apply Four.Wit.Walk.Under.call
  have hb : Walk g (((misLiars xs key).act (m, v) true).serve (host (μR (G := quad))) z) ((misAct key, true), z) := by
    simp only [misLiars, Bool.true_eq_false, false_and, if_false]
    exact .ret _
  exact Walk.map (fun q : (CorruptReply quad × Bool) × GameState quad => (q.1.1, q.1.2, q.2)) hb

section hub
variable {B : Cheaters G} {g : Oracles}

theorem hub_bind {β γ : Type} {p : Coordinator G β} {f : β → Coordinator G γ} {m m' m'' : CoordRuns G} {s s' s'' : B.σ × GameState G} {a : β} {b : γ}
    (h : Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) (p.run m) s (a, m') s')
    (h' : Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) ((f a).run m') s' (b, m'') s'') :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) ((p >>= f).run m) s (b, m'') s'' := by
  rw [StateT.run_bind]
  exact Four.Wit.Walk.Under.bind h h'

theorem hub_pure {β : Type} (a : β) (m : CoordRuns G) (s : B.σ × GameState G) :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) ((pure a : Coordinator G β).run m) s (a, m) s := .ret _

theorem hub_move (x : Move G) (m : CoordRuns G) (σ : B.σ) (z z' : GameState G) (r : x.Reply)
    (h : Walk g (host (μR (G := G)) x z) (r, z')) :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) ((move x : Coordinator G x.Reply).run m) (σ, z) (r, m) (σ, z') :=
  (under_move B g x σ z z' r h).map (·, m)

theorem hub_modify (f : CoordRuns G → CoordRuns G) (m : CoordRuns G) (s : B.σ × GameState G) :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) ((modify f : Coordinator G Unit).run m) s ((), f m) s := .ret _
end hub

theorem hub_hear0 (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (hm : m.prep = [] ∧ m.online = [])
    (z z' : GameState quad) (h : Walk g ((moves xs).serve (host (μR (G := quad))) z) ((), z')) :
    Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((askCorrupt v : Coordinator quad (CorruptReply quad)).run m) (false, z) (misAct key, m) (true, z') :=
  (under_hear0 g xs key m v hm z z' h).map (·, m)

theorem hub_hear1 (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (m : CoordRuns quad) (v : View quad) (z : GameState quad) :
    Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((askCorrupt v : Coordinator quad (CorruptReply quad)).run m) (true, z) (misAct key, m) (true, z) :=
  (under_hear1 g xs key m v z).map (·, m)

theorem walk_of_pinned (hP : Pins) {g : Oracles} {T : Table G} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) {x : Move G} {w w' : World G} {s s' : State G}
    {r : x.Reply} (h : step Task.plan (pin g T δ) x (w, (s, false)) = PMF.pure (r, (w', (s', false)))) :
    Walk g (host (μR (G := G)) x (w, s)) (r, (w', s')) := by
  have hm : (r, (w', (s', false))) ∈ (step Task.plan (at' Task.plan g) x (w, (s, false))).support :=
    hP G Task.plan (later G g) false World.ideal 0 T δ x (w, (s, false)) hδ (by
      change (r, (w', (s', false))) ∈ (step Task.plan (pin g T δ) x (w, (s, false))).support
      rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  exact (step_walk g hm rfl).2

theorem walk_start (hP : Pins) {g : Oracles} {T : Table G} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (w : World G) (s : State G) (j : Party G)
    (t : Task G) (ht : t.Ok) (hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt) (hn : w.runs.length < G.maxRuns)
    (hs : (later G g).takes t j (s, false) = true)
    (hc : t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hk : t.plan.party t j = .send {} k) :
    Walk g (host (μR (G := G)) (.start j t) (w, s)) (.sent {}, ({ w with runs := w.runs ++ [fresh t j k] }, s)) :=
  walk_of_pinned hP hδ (start_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w (s, false) j t ht hj hn hs hc hk)

abbrev tq (key : KeyInfo) : Task quad := .batch ((((univ : Finset (Party quad)) \ ∅).sort (· ≤ ·)).take (quad.threshold 0)).toFinset key 4

theorem tq_old (key : KeyInfo) : (tq key).parties = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  show ((((univ : Finset (Fin 4)) \ ∅).sort (· ≤ ·)).take 3).toFinset = _
  rw [sdiff_empty, first3]; rfl

theorem hub_each_zero {β : Type} {B : Cheaters G} {g : Oracles} (F : Fin 0 → Coordinator G β) (m : CoordRuns G) (s : B.σ × GameState G) :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G))))
      ((each 0 F : Coordinator G (Fin 0 → β)).run m) s (Fin.elim0, m) s := .ret _

theorem hub_each_succ {β : Type} {B : Cheaters G} {g : Oracles} {n : ℕ} (F : Fin (n + 1) → Coordinator G β) {m m₁ m₂ : CoordRuns G}
    {s s₁ s₂ : B.σ × GameState G} {a : β} {v : Fin n → β}
    (h0 : Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) ((F 0).run m) s (a, m₁) s₁)
    (h1 : Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G))))
      ((each n fun i => F i.succ : Coordinator G (Fin n → β)).run m₁) s₁ (v, m₂) s₂) :
    Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G))))
      ((each (n + 1) F : Coordinator G (Fin (n + 1) → β)).run m) s ((Fin.cons a v : Fin (n + 1) → β), m₂) s₂ := by
  show Four.Wit.Walk.Under _ _ ((F 0 >>= fun a => each n (fun i => F i.succ) >>= fun v =>
    pure (Fin.cons a v : Fin (n + 1) → β)).run m) _ _ _
  exact hub_bind h0 (hub_bind h1 (hub_pure _ _ _))

theorem gather_walk (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) (v : View quad)
    (x : Party quad → Coordinator quad (Response quad)) (hx : ∀ j, x j = move (.start j (tq key))) :
    ∃ r m' z', Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((gather (tq key) v true x).run {}) (true, (w, s)) (r, m') (true, z') ∧
      r.2.1 ⟨0, by decide⟩ = .disclosed 0 0 ∧ r.2.1 ⟨1, by decide⟩ = .sent {} ∧ r.2.1 ⟨2, by decide⟩ = .sent {} ∧ z'.2 = s := by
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
      (hub_bind (hub_hear1 g xs key _ _ _) (hub_bind (hub_modify _ _ _) (hub_pure _ _ _)))
  all_goals rfl

theorem tq_list (key : KeyInfo) : (tq key).sortedParties = ((((univ : Finset (Party quad)) \ ∅).sort (· ≤ ·)).take (quad.threshold 0)) := by
  unfold Task.sortedParties
  show ((((((univ : Finset (Party quad)) \ ∅).sort (· ≤ ·)).take (quad.threshold 0))).toFinset).sort (· ≤ ·) = _
  rw [List.toFinset_sort]
  · exact (Finset.pairwise_sort _ _).sublist (List.take_sublist _ _)
  · exact (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

theorem tq_list' (key : KeyInfo) : (tq key).sortedParties = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
  rw [tq_list]
  show ((((univ : Finset (Fin 4)) \ ∅).sort (· ≤ ·)).take 3) = _
  rw [sdiff_empty, first3]; rfl

theorem early_walk (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) (i : Party quad)
    {k : Broadcast quad → (Party quad → Vals) → PreCommit quad (PrepResult quad)} (hk : (tq key).plan.party (tq key) i = .send {} k) :
    ∃ y m' z', Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((coordBeforeCommit (tq key) key ((tq key).plan.party (tq key) i) {} {} 0).run {}) (true, (w, s)) (.inl y, m') (true, z') ∧
      y.blamed ≠ [] ∧ y.silent = [] ∧ y.disputes = [] ∧ (∀ j ∈ y.blamed, j ∈ quad.corrupt) ∧ z'.2 = s := by
  obtain ⟨⟨a, wf, at'⟩, m', z', hU, h0, h1, h2, hz⟩ := gather_walk hP (T := T) hδ xs key w s hlen hcap hok hs1 hs2 {}
    (fun j => move (.start j (tq key))) (fun _ => rfl)
  simp only at h0 h1 h2
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?hU, ?p1, ?p2, ?p3, ?p4, ?p5⟩
  case hU =>
    rw [hk]
    simp only [coordBeforeCommit, List.length_nil, decide_true, ↓reduceIte]
    apply hub_bind hU
    dsimp only
    split
    · exact .ret _
    · rename_i hn; exfalso; apply hn
      simp [Finding.Nonempty, sortMessages, tq_list', h0, h1, h2]
  case p1 => simp [sortMessages, tq_list', h0, h1, h2]
  case p2 => simp [sortMessages, tq_list', h0, h1, h2]
  case p3 => simp [sortMessages, tq_list', h0, h1, h2]
  case p4 =>
    intro j hj
    simp [sortMessages, tq_list', h0, h1, h2] at hj
    subst hj; rw [show quad.corrupt = {⟨0, by decide⟩} from rfl]; exact Finset.mem_singleton_self _
  case p5 => exact hz

theorem pick_list : ((((univ : Finset (Party quad)) \ ∅).sort (· ≤ ·)).take (quad.threshold 0)) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
  show ((((univ : Finset (Fin 4)) \ ∅).sort (· ≤ ·)).take 3) = _
  rw [sdiff_empty, first3]; rfl

theorem tq_eq (key : KeyInfo) : tq key = .batch ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Party quad)).toFinset key 4 := by
  unfold tq; rw [pick_list]

theorem batch_walk (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) (n : ℕ) :
    ∃ y m' z', Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((batch [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ⟨0, by decide⟩ key 4 n).run {}) (true, (w, s)) ((some y, false), m')
        (true, z') ∧
      y.blamed ≠ [] ∧ y.silent = [] ∧ y.disputes = [] ∧ (∀ j ∈ y.blamed, j ∈ quad.corrupt) ∧ z'.2 = s := by
  obtain ⟨k, hk⟩ := member_first (tq key) ⟨0, by decide⟩
  obtain ⟨y, m', z', hU, p1, p2, p3, p4, p5⟩ := early_walk hP (T := T) hδ xs key w s hlen hcap hok hs1 hs2 ⟨0, by decide⟩ hk
  refine ⟨y, m', z', ?_, p1, p2, p3, p4, p5⟩
  simp only [batch]
  rw [← tq_eq]
  apply hub_bind hU
  exact .ret _

theorem pick_eq (z : Search quad) : ({} : Selector quad).pick 0 z =
    ((({} : Selector quad).pick 0 z).1, some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) :=
  Prod.ext rfl ((pick_fresh z).trans (congrArg some pick_list))

theorem life_walk (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (xs : List (Move quad)) (key : KeyInfo)
    (hkey : key.committee = 0) (w : World quad) (s : State quad) (hlen : w.runs.length = 3)
    (hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0) (hok : (tq key).Ok)
    (hs1 : (later quad g).takes (tq key) ⟨1, by decide⟩ (s, false) = true)
    (hs2 : (later quad g).takes (tq key) ⟨2, by decide⟩ (s, false) = true) :
    ∃ p' y m' z', Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((lifetime key 4 1 {}).run {}) (true, (w, s)) ((p', [([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], y)]), m') (true, z') ∧
      y.blamed ≠ [] ∧ y.silent = [] ∧ y.disputes = [] ∧ (∀ j ∈ y.blamed, j ∈ quad.corrupt) ∧ z'.2 = s := by
  obtain ⟨y, m', z', hU, p1, p2, p3, p4, p5⟩ := batch_walk hP (T := T) hδ xs key w s hlen hcap hok hs1 hs2 0
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?hW, p1, p2, p3, p4, p5⟩
  case hW =>
    simp only [lifetime]
    apply hub_bind (hub_hear1 g xs key _ _ _)
    simp only [misAct, hkey]
    rw [pick_eq]
    dsimp only
    apply hub_bind hU
    have hw : ∀ p : Selector quad, (p.widen 0 [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]).1 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := fun p => by simp [Selector.widen, quad]
    simp only [hw, ite_self]
    exact .ret _

theorem walk_map_inv {Z β γ : Type} {V : Z → Type} {O : (z : Z) → V z} {f : β → γ} {q : Prog Z V β} {c : γ}
    (h : Walk O (f <$> q) c) : ∃ a, Walk O q a ∧ f a = c := by
  obtain ⟨a, ha, hb⟩ := Four.Wit.Walk.Walk.split (f := fun a => (pure (f a) : Prog Z V γ)) h
  cases hb; exact ⟨a, ha, rfl⟩

theorem walk_nest {β : Type} (B : Cheaters G) (g : Oracles) (p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) β)
    (s : B.σ) (t : GameState G) (a : β) (s' : B.σ) (t' : GameState G)
    (h : Walk g (p.serve (Law.nest (hubH B) (host (μR (G := G)))) (s, t)) (a, (s', t'))) :
    Walk g ((p.serve (hubH B) s).serve (host (μR (G := G))) t) ((a, s'), t') := by
  rw [Law.serve_serve] at h
  obtain ⟨⟨⟨a0, s0⟩, t0⟩, ha, hae⟩ := walk_map_inv h
  simp only [Prod.mk.injEq] at hae
  obtain ⟨rfl, rfl, rfl⟩ := hae
  exact ha

theorem misfit_walk_from (hP : Pins) {g : Oracles} (hg : ∀ z, g z ∈ (Ora.law z).support) {T : Table quad}
    {δ : Row → ℕ → Pair} (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) {key : KeyInfo}
    (hkey : key.committee = 0) {xs : List (Move quad)} {w' : World quad} {sM : State quad}
    (hp : Path Task.plan g Play.init xs (w', (sM, false))) (hlen : w'.runs.length = 3)
    (hcap : w'.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0)
    (hst : Stored (w', (sM, false)) 0 key) (hrep : ∃ j, (j, key) ∈ sM.reports) : MisfitWalk := by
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
  obtain ⟨p', y, m', z', hL, p1, p2, p3, p4, p5⟩ := life_walk hP (T := T) hδ xs key hkey w' sM hlen hcap hok hs1 hs2
  have hU : Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {}) :
        Coordinator quad _).run {})
      ((false : (misLiars xs key).σ), GameState.init) ((key, (p', [([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], y)])), m')
      ((true : (misLiars xs key).σ), z') := by
    apply hub_bind (hub_hear0 g xs key {} {} ⟨rfl, rfl⟩ GameState.init (w', sM) hwalk)
    simp only [misAct]
    apply hub_bind hL
    exact .ret _
  refine ⟨g, xs, key, (key, p', [([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], y)], m'.missed), z', hg, ?_,
    ⟨_, List.mem_singleton_self _, p1, p2, p3, p4⟩, by rw [p5]; exact hrep⟩
  have ha := walk_nest (misLiars xs key) g _ _ _ _ _ _ hU
  unfold Cheaters.withCoordinator
  exact Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha

end MoulinHelped.Witness
