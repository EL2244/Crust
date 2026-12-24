import MoulinHelped.Adaptive.Proof.TopPlan
import MoulinHelped.Adaptive.Static.Proof.TopClashAll
/-! # Two messages with one μ, in the game with falls -/
open Common.Hop
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Share (leaves_logger calls_lower)
open Common.Hop.Pass (spends_up)
variable {G : Setup}

/-- The forgery is on a new message whose μ is not new. -/
def Stand.clash (o : Win) (z : Stand G) : X Bool := letI := Bad.of z.fallen; MoulinHelped.Adaptive.clash o z.s
theorem wins_le (O : Oracles) (o : Win) (z : Stand G) :
    fixed O (z.wins false o) true ≤ fixed O (z.wins true o) true + fixed O (z.clash o) true := by
  let _ := Bad.of z.fallen
  unfold Stand.wins Stand.clash
  by_cases c : z.Counts o
  · simp only [c, if_true]; exact verdict_le O o z.s
  · simp only [c, if_false]; exact le_self_add
open Shared.Gauss in
theorem splitFalls (A : Attacker G Win) :
    (gameFalls (Stand.wins false)).chance A ≤ (gameFalls (Stand.wins true)).chance A + (gameFalls Stand.clash).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have F (last : Win → Stand G → Box.X Bool) := tools.fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), Stand.init)) Stand.answer last A
  have e (last : Win → Stand G → Box.X Bool) : (gameFalls last).chance A =
      (lazy Box.Ora.law (play (pure ((), Stand.init)) Stand.answer last A) (fun _ => none) true).toReal := (F last).2.1
  have := (F (Stand.wins false)).2.2
    (play (pure ((), Stand.init)) Stand.answer (Stand.wins false) A)
    (play (pure ((), Stand.init)) Stand.answer (Stand.wins true) A)
    (play (pure ((), Stand.init)) Stand.answer Stand.clash A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun O => by
      simp only [play, pure_bind, one_mul, add_zero, Up.fixed_bind, bind_true]
      rw [← Core.avg_add]
      exact Core.avg_mono fun r => wins_le O r.1 r.2
  rw [e, e, e]
  simpa only [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this

section
variable [Bad]
theorem good_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Good s (State.open realHooks c ts msg s) := by
  dsimp only [State.open]
  split
  · split
    · split_ifs
      · rw [map_eq_pure_bind]
        exact good_bind ((good_settle _ _ _).of_same rfl) fun r => good_pure _ rfl
      · exact good_pure _ rfl
    · exact good_pure _ rfl
  · exact good_pure _ rfl
/-- The hooks of the game in rounds of four. -/
abbrev clashHooks : Hooks G (StateT (List (Transcript G × Table G)) X) :=
  Rounds.hooks ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩ realHooks
theorem pad_form (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (l) :
    ∃ (β : Type) (q : X β) (k : β → (Vals × State G) × List (Transcript G × Table G)), (clashHooks.pad a f x s).run l = k <$> q ∧
      (∀ c, Law.Calls c q 0) ∧ ∀ b, (k b).1.2.runs = s.runs ∧ (k b).1.2.fast.waits = s.fast.waits ∧ (k b).1.2.sessions = s.sessions := by
  simp only [clashHooks, Rounds.hooks, StateT.run]
  by_cases c : f.holds (s.last a) <;> simp only [c, if_true, if_false] <;> cases l.lookup a.transcript
  · exact ⟨_, sample (unif (Table G)), fun π => (s.roundOn π a f x, l ++ [(a.transcript, π)]), rfl, fun _ => calls_sample _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · next π => exact ⟨_, pure (), fun _ => (s.roundOn π a f x, l), rfl, fun _ => trivial, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, sample (unif (Table G)), fun π => ((0, s), l ++ [(a.transcript, π)]), rfl, fun _ => calls_sample _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, pure (), fun _ => ((0, s), l), rfl, fun _ => trivial, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem logged_three (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) (l L) (h : Logged s L) :
    Leaves (fun r => Logged r.1.1.2 r.2) (((State.fastSettle clashHooks c x p s).run l).serve (logger Up.watched) L) := by
  induction p generalizing s L with
  | done b => exact h
  | fail => exact h
  | send f k =>
    unfold State.fastSettle
    cases s.runs[c]? with
    | none => exact h
    | some a =>
      obtain ⟨β, q, u, e, -, same⟩ := pad_form a f x s l
      rw [Option.elim_some, StateT.run_map, e, Functor.map_map, map_eq_pure_bind, Up.serve_bind]
      exact leaves_bind (leaves_logger Up.watched (leaves_true q) L) fun r hr => (h.same (same r.1).2.2).mono hr.2
  | ask z k ih =>
    unfold State.fastSettle
    cases s.runs[c]? with
    | none => exact h
    | some a =>
      rw [Option.elim_some, StateT.run_bind, show (clashHooks.lift (s.serve a z)).run l = (·, l) <$> s.serve a z from rfl, bind_map_left,
        Up.serve_bind]
      exact leaves_bind (good_serve s a z L h) fun r hr => ih r.1.1 r.1.2 r.2 hr
theorem logged_openFour (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) (s : State G) (l L) (h : Logged s L) :
    Leaves (fun r => Logged r.1.1.2 r.2) ((State.openFour clashHooks c ts msg x s l).serve (logger Up.watched) L) := by
  simp only [State.openFour]
  cases s.runs[c]? with
  | none => exact h
  | some run =>
    dsimp only
    rcases run.result with _ | _ | pool
    · exact h
    · exact h
    dsimp only
    split_ifs
    · refine (congrArg (fun p : X _ => Leaves _ (p.serve _ L)) (StateT.run_map ..)).mpr ?_
      rw [map_eq_pure_bind, Up.serve_bind]
      exact leaves_bind (logged_three _ _ _ _ l L (h.same rfl)) fun r hr => hr
    · exact h
theorem logged_replyThree (c : ℕ) (r : Broadcast G) (x : Vals) (s : State G) (l L) (h : Logged s L) :
    Leaves (fun r => Logged r.1.1.2 r.2) ((State.answer clashHooks (.fastNext c r x) s l).serve (logger Up.watched) L) := by
  simp only [State.answer]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c
  exacts [h, h, h, logged_three _ _ _ _ l L (h.same rfl)]
theorem spends_three (c : Ora → Bool) (i : ℕ) (x : Vals) (p : PostCommit G Unit) (l) : ∀ (s : State G) (n : ℕ), s.Tame → Fine p n (fun _ _ => True) →
    Law.Spends c ((State.fastSettle clashHooks i x p s).run l) n fun y _ => y.1.2.Tame := by
  induction p with
  | done _ => intro s n hs _; exact hs
  | fail => intro s n hs _; exact hs
  | send f k _ =>
    intro s n hs hp
    unfold State.fastSettle
    cases hr : s.runs[i]? with
    | none => exact hs
    | some a =>
      have hrun := hs.runs a (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      obtain ⟨β, q, u, e, free, same⟩ := pad_form a f x s l
      rw [Option.elim_some, StateT.run_map, e, Functor.map_map]
      refine Law.spends_map.2 (Law.spends_of_calls (free c) (Nat.zero_le _) fun b _ _ => ⟨calm_set ((same b).1 ▸ hs.runs) i _ hrun, fun z hz r' l' => ?_⟩)
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hp r' l'
      · exact hs.waits z ((same b).2.1 ▸ hz) r' l'
  | ask z k ih =>
    intro s n hs hp
    unfold State.fastSettle
    cases hr : s.runs[i]? with
    | none => exact hs
    | some a =>
      rw [Option.elim_some, StateT.run_bind, show (clashHooks.lift (s.serve a z)).run l = (·, l) <$> s.serve a z from rfl, bind_map_left]
      refine Law.spends_bind.2 (spends_of_both (calls_true (calls_serve s a z)) (leaves_serve s a z) hp.1 fun y m hy hm => ?_)
      exact spends_up (ih y.1 y.2 (n - z.cost) (Fast.Top.tame_served hs hy) (hp.2 y.1)) hm fun _ _ _ h _ => h
theorem spends_openFour (c : Ora → Bool) (i : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) (s : State G) (l) (hs : s.Tame) :
    Law.Spends c (State.openFour clashHooks i ts msg x s l) 1024 fun y _ => y.1.2.Tame := by
  simp only [State.openFour]
  cases hr : s.runs[i]? with
  | none => exact hs
  | some run =>
    dsimp only
    have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
    cases hk : run.result with
    | none => exact hs
    | some o =>
      cases o with
      | none => exact hs
      | some pool =>
        dsimp only
        split_ifs
        · refine (congrArg (fun p : X _ => Law.Spends c p 1024 _) (StateT.run_map ..)).mpr ?_
          exact Law.spends_map.2 (spends_three c _ x _ l _ 1024 ⟨calm_append (calm_set hs.runs i
            { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
            ⟨run.party, ⟨run.transcript.task, { request := (ts, msg), fast := true } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl,
            hs.waits⟩ (Fast.Top.calm_short ..))
        · exact hs
theorem spends_replyThree (c : Ora → Bool) (i : ℕ) (r : Broadcast G) (x : Vals) (s : State G) (l) (hs : s.Tame) :
    Law.Spends c (State.answer clashHooks (.fastNext i r x) s l) 1024 fun y _ => y.1.2.Tame := by
  simp only [State.answer]
  cases hr : s.runs[i]? with
  | none => exact hs
  | some run =>
    cases hk : s.fast.waits.lookup i with
    | none => exact hs
    | some k =>
      obtain ⟨y, hy, rfl⟩ := Fast.Top.mem_of_lookup hk
      exact spends_three c _ x _ l _ 1024 ⟨calm_set hs.runs i _ (hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)),
        fun z hz => hs.waits z (List.mem_of_mem_filter hz)⟩ (hs.waits y hy r 0)
theorem goodT_begin {μ : Mode G (StateT (State G) X)} (hμ : ModeGood μ) (j : Party G) (t : Task G) (w : World G) : GoodT (begin μ j t w) := by
  dsimp only [begin]
  refine goodT_bind (hμ.takes t j) fun b => ?_
  split_ifs
  · exact goodT_settleW hμ _ _ _ _
  · exact goodT_pure _
variable {Q : Type} {R : Q → Type} {c : Q → Bool}
theorem spends_open {η : Hooks G (Prog Q R)} {a b : ℕ} (hη : η.Counts c a b) (i : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) (hs : s.Tame) :
    Law.Spends c (State.open η i ts msg s) (a * 1024 + b) fun y _ => y.2.Tame := by
  simp only [State.open]
  cases hr : s.runs[i]? with
  | none => exact hs
  | some run =>
    dsimp only
    have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
    cases hk : run.result with
    | none => exact hs
    | some o =>
      cases o with
      | none => exact hs
      | some pool =>
        dsimp only
        split_ifs
        · exact Law.spends_map.2 (spends_settle hη _ _ _ 1024 ⟨calm_append (calm_set hs.runs i
            { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
            ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl, hs.waits⟩
            (calm_map (calm_signing ..) _))
        · exact hs
theorem spends_begin {σ : Type} {μ : Mode G (StateT σ (Prog Q R))} {I : σ → Prop} {F N : ℕ} (hμ : μ.Counts c I F N) (j : Party G) (t : Task G)
    (w : World G) (s : σ) (hw : w.Oks) (hs : I s) : Law.Spends c ((begin μ j t w).run s) F fun y _ => y.1.2.Oks ∧ I y.2 := by
  simp only [begin]
  refine spends_free (hμ.takes t j s hs) fun y h => ?_
  split
  · rename_i hc
    refine spends_wsettle hμ _ _ _ _ _ (fun b hb => ?_) hc.1 h
    rcases List.mem_append.1 hb with hb | hb
    · exact hw b hb
    · rw [List.mem_singleton.1 hb]; exact hc.1
  · exact ⟨hw, h⟩
end

theorem answer_logged (x : Act G) (z : Stand G) (L) (h : Logged z.s L) :
    Leaves (fun r => Logged r.1.2.s r.2) ((Stand.answer x z).serve (logger Up.watched) L) := by
  let _ := Bad.of z.fallen
  have up {α β : Type} {p : X α} {f : α → β × Stand G} {P : α → State G} (hp : Leaves (fun r => Logged (P r.1) r.2) (p.serve (logger Up.watched) L))
      (e : ∀ a, (f a).2.s = P a) : Leaves (fun r => Logged r.1.2.s r.2) ((f <$> p).serve (logger Up.watched) L) := by
    rw [map_eq_pure_bind, Up.serve_bind]
    exact leaves_bind hp fun r hr => hr.same (congrArg State.sessions (e r.1))
  cases x with
  | fall j =>
    simp only [Stand.answer]
    split_ifs
    · exact h.same rfl
    · exact h
  | move x =>
    cases x with
    | start j t => exact up (goodT_begin modeGood_real j t z.w z.s L h) fun _ => rfl
    | reply c r p => exact up (host_logged (.reply c r (z.names c p)) (z.w, z.s) L h) fun _ => rfl
    | abort c => exact up (host_logged (.abort c) (z.w, z.s) L h) fun _ => rfl
    | look => exact up (host_logged .look (z.w, z.s) L h) fun _ => rfl
    | online y =>
      cases y with
      | sign c ts msg => exact up (good_open c ts msg z.s L h) fun _ => rfl
      | ora y => exact up (host_logged (.online (.ora y)) (z.w, z.s) L h) fun _ => rfl
      | next c r p => exact up (host_logged (.online (.next c r p)) (z.w, z.s) L h) fun _ => rfl
      | look => exact up (host_logged (.online .look) (z.w, z.s) L h) fun _ => rfl
      | peek c r => exact up (host_logged (.online (.peek c r)) (z.w, z.s) L h) fun _ => rfl
      | fastSign c ts msg x => exact up (logged_openFour c ts msg x z.s z.links L h) fun _ => rfl
      | fastNext c r x => exact up (logged_replyThree c r x z.s z.links L h) fun _ => rfl
theorem without_calm {z : Stand G} (h : z.w.Oks ∧ z.s.Tame) (j : Party G) : (z.without j).w.Oks ∧ (z.without j).s.Tame := by
  refine ⟨fun a ha => ?_, fun a ha k hk => ?_, fun y hy => h.2.waits y (List.mem_of_mem_filter hy)⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h.1 b hb
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    split_ifs at hk
    · cases hk
    · exact h.2.runs b hb k hk
theorem answer_spends (c : Ora → Bool) (x : Act G) (z : Stand G) (h : z.w.Oks ∧ z.s.Tame) :
    Law.Spends c (Stand.answer x z) 1024 fun y _ => y.2.w.Oks ∧ y.2.s.Tame := by
  let _ := Bad.of z.fallen
  have old (x : Move G) : Law.Spends c (host (mode realHooks fun _ _ _ => pure 0) x (z.w, z.s)) 1024 fun y _ => y.2.1.Oks ∧ y.2.2.Tame :=
    spends_host (counts_real c) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x (z.w, z.s) h
  cases x with
  | fall j =>
    simp only [Stand.answer]
    split_ifs
    · exact without_calm h j
    · exact h
  | move x =>
    cases x with
    | start j t =>
      exact Law.spends_map.2 (spends_up (spends_begin (mode_counts (counts_real c) (fun _ _ _ => pure 0) (F := 0) fun _ _ _ _ => trivial)
        j t z.w z.s h.1 h.2) (Nat.zero_le _) fun _ _ _ h _ => h)
    | reply i r p => exact Law.spends_map.2 (old (.reply i r (z.names i p)))
    | abort i => exact Law.spends_map.2 (old (.abort i))
    | look => exact Law.spends_map.2 (old .look)
    | online y =>
      cases y with
      | sign i ts msg => exact Law.spends_map.2 ((spends_open (counts_real c) i ts msg z.s h.2).imp fun _ _ t => ⟨h.1, t⟩)
      | ora y => exact Law.spends_map.2 (old (.online (.ora y)))
      | next i r p => exact Law.spends_map.2 (old (.online (.next i r p)))
      | look => exact Law.spends_map.2 (old (.online .look))
      | peek i r => exact Law.spends_map.2 (old (.online (.peek i r)))
      | fastSign i ts msg x => exact Law.spends_map.2 ((spends_openFour c i ts msg x z.s z.links h.2).imp fun _ _ t => ⟨h.1, t⟩)
      | fastNext i r x => exact Law.spends_map.2 ((spends_replyThree c i r x z.s z.links h.2).imp fun _ _ t => ⟨h.1, t⟩)
theorem clash_leFalls (A : Attacker G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Act.isOra A) (hM : Sends Act.isOra A M) :
    (gameFalls Stand.clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  let _ := Bad.of (G := G) ∅
  show (Game.on Ora.law (pure ((), Stand.init)) Stand.answer Stand.clash).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), Stand.init)) Stand.answer A Up.watched tools Act.isOra Stand.clash
    Up.mark (fun z L => Logged z.s L) (fun _ h => nomatch h) ?_ (fun x s L _ h => answer_logged x s L h)
    (fun o z L h => @last_logged (Bad.of z.fallen) G o (z.w, z.s) L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · intro x s L hx h
    rcases x with (_ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _)) | _ <;> first | exact fun _ => h | cases hx
  · intro x s hx
    rcases x with (_ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _)) | _ <;>
      first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases hx
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun z : Stand G => z.w.Oks ∧ z.s.Tame) 1024 ⟨?_, ?_, ?_⟩
    · intro _
      exact calm_init
    · intro x s _ hs
      exact spends_lower (answer_spends _ x s hs)
    · intro o s _
      exact calls_lower _ (@calls_clash (Bad.of s.fallen) G _ o s.s)
theorem clashesFalls : ClashesFalls := fun _ A v M hv hM => (splitFalls A).trans (add_le_add le_rfl (clash_leFalls A v M hv hM))
end MoulinHelped.Adaptive
