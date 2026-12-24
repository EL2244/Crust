import MoulinHelped.Threshold.Relay
import MoulinHelped.Threshold.Proof.RelayFull
import MoulinHelped.Threshold.Proof.Claims
import Common.Threshold.Coordinated.Main
/-! # The network answers each move as the game of Model/Game does -/
open Common.Threshold MoulinHelped.Approvals MoulinHelped.ByteMove.Tie MoulinHelped.Lineage
open MoulinMajority
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (Does pubs Flew)
open Common.Hop (fixed_bind fixed_map fixed_pure avg_le_avg avg_map avg_const bind_true)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type} {o : Oracles} {z z' : GameState G} {s : Relay G} {c : Config (scheme G)}

/-- The network's copies are true, and the labels from the next one on are new. -/
structure Link (z : GameState G) (s : Relay G) (c : Config (scheme G)) : Prop where
  (shared : c.shared = z) (log : s.log = c.log) (records : s.records = c.state)
  (inv : Inv c.log c.state z) (full : Full c.log c.state z) (held : Held c.log z)
  labels : ∀ i n x y l, .step i n x y l ∈ c.log.events → n < s.next
  places : ∀ i n u, (n, u) ∈ c.state i → n < s.next
  clean : ∀ i u, u ∈ c.state i → i ∉ G.corrupt
theorem answer_look (c : Config (scheme G)) : (see (G := G)).serve (model G).answer c = pure (viewOf c.shared, c) := by
  rw [see, serve_map', serve_call, Model.answer, if_pos nofun]; rfl
/-- The step reads the view, acts once and reads the view again. -/
def Shaped (j : Party G) (m : Machine G) (n : ℕ) (x : Command (types G) ⊕ In G) (a : Act G) (ψ : View G → Response G → View G → Result G) : Prop :=
  (∀ z, (step j m n x).serve (res (some j)) z = res (some j) (.act a) z >>= fun r => pure (ψ (viewOf z) r.1 (viewOf r.2), r.2)) ∧
  (∀ v y v', (step j m n x).serve (replay v y v') false = pure (ψ v y v', true)) ∧ (∀ v y v', (ψ v y v').1.1.1 = y) ∧
  (∀ v y v' k u, (k, u) ∈ (ψ v y v').2 → k = n ∨ (k, u) ∈ m) ∧ (∀ v y v', ¬ x.isLeft → ∀ c d, (ψ v y v').2 ≠ (n, .late c d false) :: m) ∧
  ∀ v y v' e, (ψ v y v').2 = (n, .short e) :: m → e = v.steps.length
theorem give_eq (L : Link z s c) {j n x a ψ} (S : Shaped j (c.state j) n x a ψ) (hon : ¬ c.log.Corrupt j)
    (fresh : x.isLeft → ∀ t, ¬ c.log.Started j n t) : fixed o ((s.give j n x).serve (model G).answer c) =
      (fixed o (res (some j) (.act a) z)).map fun r => let y := ψ (viewOf z) r.1 (viewOf r.2)
        ((r.1, ⟨c.log.add (.step j n x y.1.1 y.1.2), update c.state j y.2, s.next + 1⟩), ⟨c.log.add (.step j n x y.1.1 y.1.2), update c.state j y.2, r.2⟩) := by
  obtain ⟨rfl, e₁, e₂, -⟩ := L
  rw [Relay.give, serve_seq, answer_look, pure_bind, serve_seq, serve_call, fixed_bind, answer_eq, front, if_pos ⟨hon, fresh⟩, serve_map',
    via_serve', fixed_map, show (step j (c.state j) n x).serve (fun x s => (Ask.serve (some j) x).serve core s) c.shared = _ from S.1 c.shared,
    fixed_bind, PMF.map_comp, PMF.bind_map, PMF.bind_bind, PMF.map]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_pure, PMF.pure_bind]
  simp only [comp, joined, serve_seq, answer_look, pure_bind, e₁, e₂, S.2.1, S.2.2.1, serve_pure]
  rfl
theorem give_still (L : Link z s c) {j n x m'} (e : step j (c.state j) n x = pure (((.quiet, none), []), m')) (hon : ¬ c.log.Corrupt j)
    (fresh : x.isLeft → ∀ t, ¬ c.log.Started j n t) : fixed o ((s.give j n x).serve (model G).answer c) =
      .pure ((.quiet, ⟨c.log.add (.step j n x (.quiet, none) []), update c.state j m', s.next + 1⟩),
        ⟨c.log.add (.step j n x (.quiet, none) []), update c.state j m', z⟩) := by
  obtain ⟨rfl, e₁, e₂, -⟩ := L
  rw [Relay.give, serve_seq, answer_look, pure_bind, serve_seq, serve_call, fixed_bind, answer_eq, front, if_pos ⟨hon, fresh⟩, e]
  simp only [via_pure, map_pure, serve_pure, fixed_pure, PMF.pure_map, PMF.pure_bind, joined, serve_seq, answer_look, pure_bind, e₁, e₂, e]
theorem Link.trans (hG : G.Ok) (L : Link z s c) {j n x r} (T : Trans o j n (c.state j) z x r z') (hon : j ∉ G.corrupt) (old : n ≤ s.next)
    (new : x.isLeft → n = s.next) (fair : ∀ h c aux, x = .inl (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty)
    (sub : ∀ k u, (k, u) ∈ r.2 → k = n ∨ (k, u) ∈ c.state j) (right : ¬ x.isLeft → ∀ e d, r.2 ≠ (n, .late e d false) :: c.state j)
    (short : ∀ e, r.2 = (n, .short e) :: c.state j → e = (late z).length) :
    Link z' ⟨c.log.add (.step j n x r.1.1 r.1.2), update c.state j r.2, s.next + 1⟩ ⟨c.log.add (.step j n x r.1.1 r.1.2), update c.state j r.2, z'⟩ := by
  refine ⟨rfl, rfl, rfl, L.inv.trans hG (fun u t ⟨_, _, v⟩ => (L.labels _ _ _ _ _ v).ne (new u)) T,
    L.full.trans hG L.inv (fun u _ v => (L.places _ _ _ v).ne (new u)) fair right short T, L.held.trans hG L.inv T, fun i k x' y' l v => ?_,
    fun i k u v => ?_, fun i u v => ?_⟩
  · rcases List.mem_cons.1 v with e | v
    exacts [by cases e; exact Nat.lt_succ_of_le old, (L.labels _ _ _ _ _ v).trans (Nat.lt_succ_self _)]
  · by_cases e : i = j
    · subst e; dsimp only at v; rw [update_self] at v
      exact (sub _ _ v).elim (fun e => Nat.lt_succ_of_le (e.trans_le old)) fun v => (L.places _ _ _ v).trans (Nat.lt_succ_self _)
    · dsimp only at v; rw [update_of_ne e] at v; exact (L.places _ _ _ v).trans (Nat.lt_succ_self _)
  · by_cases e : i = j
    · exact e ▸ hon
    · dsimp only at v; rw [update_of_ne e] at v; exact L.clean _ _ v
theorem Link.next (hG : G.Ok) (L : Link z s c) {j n x a ψ y} (S : Shaped j (c.state j) n x a ψ) (hon : j ∉ G.corrupt) (old : n ≤ s.next)
    (new : x.isLeft → n = s.next) (fair : ∀ h c aux, x = .inl (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty)
    (m : (y, z') ∈ (fixed o (res (some j) (.act a) z)).support) : let r := ψ (viewOf z) y (viewOf z')
    Link z' ⟨c.log.add (.step j n x r.1.1 r.1.2), update c.state j r.2, s.next + 1⟩ ⟨c.log.add (.step j n x r.1.1 r.1.2), update c.state j r.2, z'⟩ :=
  L.trans hG (at_step o j n (c.state j) z x (_, z') (by
    rw [S.1, fixed_bind, PMF.mem_support_bind_iff]; exact ⟨_, m, (PMF.mem_support_pure_iff ..).2 rfl⟩)) hon old new fair (S.2.2.2.1 _ _ _)
    (S.2.2.2.2.1 _ _ _) fun e u => (S.2.2.2.2.2 _ _ _ e u).trans (steps_length z)

theorem cons_or {m : Machine G} {n k : ℕ} {a u} (h : (k, u) ∈ (n, a) :: m) : k = n ∨ (k, u) ∈ m :=
  (List.mem_cons.1 h).imp_left fun e => congrArg Prod.fst e
theorem ne_cons {m : Machine G} {a} : m ≠ a :: m := fun e => absurd (congrArg List.length e) (by simp)
theorem shaped_start (j) (m : Machine G) (n t) : Shaped j m n (.inl (commandOf t)) (.start t)
    fun v y _ => (((y, none), []), if sent y then (n, .early v.runs ⟨t, []⟩) :: m else m) := by
  have e : step j m n (.inl (commandOf t)) = begin m n t := by cases t <;> exact if_pos rfl
  refine ⟨fun _ => e ▸ rfl, fun _ _ _ => e ▸ rfl, fun _ _ _ => rfl, fun _ _ _ _ _ u => ?_, fun _ _ _ u => (u rfl).elim, fun _ _ _ _ u => ?_⟩
  · dsimp only at u; split_ifs at u; exacts [cons_or u, .inr u]
  · dsimp only at u; split_ifs at u; exacts [(nomatch u), (ne_cons u).elim]
theorem shaped_reply {j} {m : Machine G} {n e d r} (p) (lk : m.lookup n = some (.early e d)) (q : r.request.1 = []) :
    Shaped j m n (.inr (.reply r p)) (.reply e r p)
    fun v y v' => (((y, none), []), (n, if v.steps.length < v'.steps.length then .late v.steps.length (⟨d.task, r :: d.past⟩ : Transcript G).afterCommit true
      else if sent y then .early e ⟨d.task, r :: d.past⟩ else .over) :: m) := by
  have e : step j m n (.inr (.reply r p)) = hear m n r p := if_pos q
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => cons_or, fun _ _ _ _ _ _ u => ?_, fun _ _ _ _ u => ?_⟩
  iterate 2 rw [e, hear, lk]; rfl
  all_goals dsimp only at u; split_ifs at u <;> cases u
theorem shaped_next {j} {m : Machine G} {n e d b r} (p) (lk : m.lookup n = some (.late e d b)) (q : r.request.1 = []) :
    Shaped j m n (.inr (.reply r p)) (.next e r p)
    fun v y v' => let key := if v.keys.length < v'.keys.length then v'.keys.head?.map (·.2) else none
      (((y, key), key.toList.map fun k => .key (holding G k).key), m) := by
  have e : step j m n (.inr (.reply r p)) = hear m n r p := if_pos q
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => .inr, fun _ _ _ _ _ _ => ne_cons, fun _ _ _ _ u => (ne_cons u).elim⟩ <;>
    rw [e, hear, lk] <;> rfl
theorem shaped_stop {j} {m : Machine G} {n e d} (lk : m.lookup n = some (.early e d)) : Shaped j m n (.inr .stop) (.stop e)
    fun _ y _ => (((y, none), []), (n, .over) :: m) := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => cons_or, fun _ _ _ _ _ _ => nofun, fun _ _ _ _ => nofun⟩ <;>
    simp only [step, lk] <;> rfl
theorem shaped_wave {j} {m : Machine G} {n e d ts msg x} (ex : step j m n (.inl x) = wave m n e d ts msg) : Shaped j m n (.inl x) (.sign e ts msg)
    fun v y _ => (((y, none), []), if sent y then (n, .late v.steps.length d false) :: m else m) := by
  refine ⟨fun _ => ex ▸ rfl, fun _ _ _ => ex ▸ rfl, fun _ _ _ => rfl, fun _ _ _ _ _ u => ?_, fun _ _ _ u => (u rfl).elim, fun _ _ _ _ u => ?_⟩
  · dsimp only at u; split_ifs at u; exacts [cons_or u, .inr u]
  · dsimp only at u; split_ifs at u; exacts [(nomatch u), (ne_cons u).elim]
theorem shaped_pad {j} {m : Machine G} {n e d ts msg} (x) (lk : m.lookup n = some (.opening e d ts msg)) : Shaped j m n (.inr (.pad x)) (.brief e ts msg x)
    fun v y _ => (((y, none), []), (n, if sent y then .short v.steps.length else .over) :: m) := by
  have e : step j m n (.inr (.pad x)) = padded m n x := rfl
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => cons_or, fun _ _ _ _ _ _ u => ?_, fun _ _ _ _ u => ?_⟩
  iterate 2 rw [e, padded, lk]; rfl
  all_goals dsimp only at u; split_ifs at u <;> cases u
  rfl
theorem shaped_onward {j} {m : Machine G} {n e r} (x) (lk : m.lookup n = some (.short e)) (q : r.request.1 = []) :
    Shaped j m n (.inr (.onward r x)) (.onward e r x) fun _ y _ => (((y, none), []), m) := by
  have e : step j m n (.inr (.onward r x)) = onward m n r x := if_pos q
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => .inr, fun _ _ _ _ _ _ => ne_cons, fun _ _ _ _ u => (ne_cons u).elim⟩ <;>
    rw [e, onward, lk] <;> rfl

/-- What one answer must meet: each mean over the game's answer is at most the mean over the network's. -/
def Follows (o : Oracles) {β : Type} (p : X (β × GameState G)) (q : X ((β × Relay G) × Config (scheme G))) : Prop :=
  ∀ (F : β × GameState G → ℝ≥0∞) (F' : (β × Relay G) × Config (scheme G) → ℝ≥0∞),
    (∀ y z s c, Link z s c → F (y, z) ≤ F' ((y, s), c)) → avg (fixed o p) F ≤ avg (fixed o q) F'
theorem follows_give (hG : G.Ok) (L : Link z s c) {j n x a ψ} (S : Shaped j (c.state j) n x a ψ) (hon : j ∉ G.corrupt) (old : n ≤ s.next)
    (new : x.isLeft → n = s.next) (fair : ∀ h c aux, x = .inl (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty) :
    Follows o (res (some j) (.act a) z) ((s.give j n x).serve (model G).answer c) := fun F F' h => by
  rw [give_eq L S (fun v => hon ((L.inv.bad j).1 v)) fun u t ⟨_, _, v⟩ => (L.labels _ _ _ _ _ v).ne (new u), avg_map]
  exact avg_le_avg fun r m => h _ _ _ _ (L.next hG S hon old new fair m)
theorem follows_quiet (L : Link z s c) {p : X (Response G × GameState G)} (h : At o (· = (.quiet, z)) p) :
    Follows o p ((pure (.quiet, s) : Net G _).serve (model G).answer c) := fun F F' k =>
  (avg_le_avg (F' := fun _ => F' ((.quiet, s), c)) fun r m => h r m ▸ k _ _ _ _ L).trans_eq ((avg_const ..).trans (avg_pure ..).symm)
theorem follows_send (L : Link z s c) {x} {p : X (Response G × GameState G)}
    (yes : ∀ j n y, s.Carries x (j, n, y) → Follows o p ((s.give j n y).serve (model G).answer c))
    (no : (¬ ∃ a, s.Carries x a) → At o (· = (.quiet, z)) p) : Follows o p ((s.send x).serve (model G).answer c) := by
  unfold Relay.send; split_ifs with h
  exacts [yes _ _ _ h.choose_spec, follows_quiet L (no h)]
theorem settle_word (k : ℕ) (p : PostCommit G (Option ReadyBatch)) (t : State G) :
    At o (fun r => Flew r.1 ∨ r.1 = .quiet) (State.settle realHooks k p t) := by
  induction p generalizing t with
  | done b =>
    refine at_pure ?_
    rcases t.runs[k]? with _ | a
    · exact .inr rfl
    show Flew (a.deposit b) ∨ a.deposit b = _
    unfold OnlineRun.deposit; split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr rfl]
  | fail => exact at_pure (.inr rfl)
  | send f k' _ => rw [State.settle]; rcases t.runs[k]? with _ | a; exacts [at_pure (.inr rfl), at_pure (.inl ⟨_, rfl⟩)]
  | ask x k' ih =>
    rw [State.settle]; rcases t.runs[k]? with _ | a
    exacts [at_pure (.inr rfl), at_bind (at_any (P := fun _ => True) fun _ => trivial) fun r _ => ih r.1 r.2]
theorem wave_word {e ts m y} (d : Does o (.online (.sign e ts m)) z y z') : Flew y ∨ y = .quiet := by
  refine (Core.does_after (x := .sign e ts m) (U := fun r => Flew r.1 ∨ r.1 = Response.quiet) d ?_).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inr rfl)
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact at_pure (.inr rfl)
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  exacts [settle_word _ _ _, at_pure (.inr rfl)]
theorem fast_word (k : ℕ) (x) (p : PostCommit G Unit) (t : State G) :
    At o (fun r => Flew r.1 ∨ r.1 = .quiet) (State.fastSettle realHooks k x p t) := by
  induction p generalizing t with
  | done b => exact at_pure (.inr rfl)
  | fail => exact at_pure (.inr rfl)
  | send f k' _ => rw [State.fastSettle]; rcases t.runs[k]? with _ | a; exacts [at_pure (.inr rfl), at_map (at_any fun _ => .inl ⟨_, rfl⟩)]
  | ask x k' ih =>
    rw [State.fastSettle]; rcases t.runs[k]? with _ | a
    exacts [at_pure (.inr rfl), at_bind (at_any (P := fun _ => True) fun _ => trivial) fun r _ => ih r.1 r.2]
theorem brief_word {e ts m x y} (d : Does o (.online (.fastSign e ts m x)) z y z') : Flew y ∨ y = .quiet := by
  refine (Core.does_after (x := .fastSign e ts m x) (U := fun r => Flew r.1 ∨ r.1 = Response.quiet) d ?_).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inr rfl)
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact at_pure (.inr rfl)
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  exacts [fast_word _ _ _ _, at_pure (.inr rfl)]
/-- A session opens only on the record of a batch. -/
theorem Link.batch (L : Link z s c) {e a pool d₀} (ha : z.2.runs[e]? = some a) (hp : a.result = some (some pool))
    (a₀ : (late z)[e]? = some (a.party, d₀)) (bt : d₀.task matches .batch ..) : ∃ n₀ d S key K sid, (n₀, .late e d true) ∈ s.records a.party ∧
      d.sid = some sid ∧ d.task = .batch S key K ∧ d.task = a.transcript.task := by
  obtain rfl : a.transcript = d₀ := by simpa [late, ha] using a₀
  obtain ⟨n₀, d₁, mem⟩ := (L.full.placed e _ _ a₀).2 ((L.full.wet a (List.mem_of_getElem? ha)).resolve_right fun v => v.1 pool hp)
  obtain ⟨⟨d₂, a₂, t₂, r₂⟩, -⟩ := L.inv.second _ _ _ _ _ mem
  cases a₀.symm.trans a₂
  obtain ⟨sid, hs⟩ := late_rid L.inv.core a₀
  rcases ht : a.transcript.task with _ | ⟨S, key, K⟩ | _ <;> simp only [ht] at bt
  · cases bt
  · exact ⟨n₀, d₁, S, key, K, sid, L.records ▸ mem, r₂ ▸ hs, t₂ ▸ ht, t₂.symm.trans ht⟩
  · cases bt
theorem found_serves {w st} (F : Full w st z) {i n e d sid S key K msg ts b} (mem : (n, .late e d true) ∈ st i) (hs : d.sid = some sid)
    (ht : d.task = .batch S key K) : ∃ n' d', (st i).find? (fun x => decide (Serves ⟨holding G key, d.task.signers, msg, .attempts sid ts b⟩ sid x.2)) =
      some (n', .late e d' true) :=
  found F mem hs ⟨hs, S, key, K, ht, rfl, rfl⟩ fun u v => by
    rcases u with _ | ⟨_, _, _ | _⟩ | _ | _ | _
    exacts [v.elim, v.elim, ⟨_, _, rfl, v.1⟩, v.elim, v.elim, v.elim]

theorem follows_wave (hG : G.Ok) (L : Link z s c) (e ts msg) :
    Follows o (core (.online (.sign e ts msg)) z) ((carry (.online (.sign e ts msg)) s).serve (model G).answer c) := by
  have J := L.inv; have F := L.full
  refine follows_send L (fun j n y ⟨e₁, n₀, d, S, key, K, sid, mem, hs, ht, e₂⟩ => ?_) fun no ⟨y, z'⟩ d => ?_
  · subst e₁ e₂
    rw [L.records] at mem
    split_ifs with kp
    · obtain ⟨n₁, d₃, fd⟩ := found_serves (msg := msg) (ts := ts) (b := false) F mem hs ht
      have ex : step j (c.state j) s.next (.inl (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts false⟩)) =
          wave (c.state j) s.next e d₃ ts msg := (if_pos kp).trans (by rw [sign, fd]; rfl)
      exact (serve_call core (.online (.sign e ts msg)) z).symm ▸ follows_give hG L (shaped_wave ex) (L.clean _ _ mem) le_rfl (fun _ => rfl) nofun
    · obtain ⟨n₁, d₃, fd⟩ := found F (p := Helps j sid) mem hs ⟨hs, kp⟩ fun u v => by
        rcases u with _ | ⟨_, _, _ | _⟩ | _ | _ | _
        exacts [v.elim, v.elim, ⟨_, _, rfl, v.1⟩, v.elim, v.elim, v.elim]
      have ex : step j (c.state j) s.next (.inl (.other (.assist sid ts msg))) = wave (c.state j) s.next e d₃ ts msg :=
        show assist _ _ _ _ _ _ = _ by rw [assist, fd]
      exact (serve_call core (.online (.sign e ts msg)) z).symm ▸ follows_give hG L (shaped_wave ex) (L.clean _ _ mem) le_rfl (fun _ => rfl) nofun
  · obtain u | ⟨f, j, d₀, a₀, bt, -⟩ := (Lineage.step hG o (.online (.sign e ts msg)) trivial J.core d).2.1.2.2
    · exact Prod.ext ((wave_word d).resolve_left u.1) u.2
    obtain ⟨ne, a, ha, pool, hp⟩ := wave_ready d f
    obtain rfl : a.party = j := (by simpa [late, Option.mem_def.1 ha] using a₀ : a.party = j ∧ a.transcript = d₀).1
    obtain ⟨n₀, d₁, S, key, K, sid, mem, hs, ht, -⟩ := L.batch ha hp a₀ bt
    exact (no ⟨(_, s.next, _), rfl, n₀, d₁, S, key, K, sid, mem, hs, ht, rfl⟩).elim
theorem follows_brief (hG : G.Ok) (L : Link z s c) (e ts msg v) :
    Follows o (core (.online (.fastSign e ts msg v)) z) ((carry (.online (.fastSign e ts msg v)) s).serve (model G).answer c) := by
  have J := L.inv; have F := L.full
  rw [carry, Relay.brief]; split_ifs with k
  swap
  · refine follows_quiet L fun ⟨y, z'⟩ d => ?_
    obtain u | ⟨f, j, d₀, a₀, bt, -⟩ := (Lineage.step hG o (.online (.fastSign e ts msg v)) trivial J.core d).2.1.2.2
    · exact Prod.ext ((brief_word d).resolve_left u.1) u.2
    obtain ⟨ne, a, ha, kp, pool, hp⟩ := brief_ready d f
    obtain rfl : a.party = j := (by simpa [late, Option.mem_def.1 ha] using a₀ : a.party = j ∧ a.transcript = d₀).1
    obtain ⟨n₀, d₁, S, key, K, sid, mem, hs, ht, et⟩ := L.batch ha hp a₀ bt
    exact (k ⟨(_, s.next, _), rfl, n₀, d₁, S, key, K, sid, mem, hs, ht, et ▸ kp, rfl⟩).elim
  have := k.choose_spec
  generalize k.choose = a at this ⊢
  obtain ⟨j, n, y⟩ := a
  obtain ⟨rfl, n₀, d, S, key, K, sid, mem, hs, ht, kp, rfl⟩ := this
  rw [L.records] at mem
  obtain ⟨n₁, d₃, fd⟩ := found_serves (msg := msg) (ts := ts) (b := true) F mem hs ht
  have hon := L.clean _ _ mem
  have ex : step j (c.state j) s.next (.inl (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts true⟩)) =
      pure (((.quiet, none), []), (s.next, .opening e d₃ ts msg) :: c.state j) := (if_pos kp).trans (by rw [sign, fd]; rfl)
  have T : Trans o j s.next (c.state j) z (.inl (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts true⟩))
      (((.quiet, none), []), (s.next, .opening e d₃ ts msg) :: c.state j) z :=
    at_step o j s.next (c.state j) z _ (_, z) (by rw [ex]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  have L₁ := L.trans hG T hon le_rfl (fun _ => rfl) nofun (fun _ _ => cons_or) (fun u => (u rfl).elim) nofun
  dsimp only
  intro P P' h
  rw [serve_seq, fixed_bind, give_still L ex (fun v => hon ((J.bad j).1 v)) fun _ t ⟨_, _, v⟩ => (L.labels _ _ _ _ _ v).ne rfl, PMF.pure_bind,
    ← serve_call core (.online (.fastSign e ts msg v)) z]
  exact follows_give hG L₁ (shaped_pad (e := e) (d := d₃) (ts := ts) (msg := msg) v (by
    show List.lookup _ (update c.state j _ j) = _; rw [update_self]; simp)) hon (Nat.le_succ _) nofun nofun P P' h
theorem follows_onward (hG : G.Ok) (L : Link z s c) (e r v) (q : r.request.1 = []) :
    Follows o (core (.online (.fastNext e r v)) z) ((carry (.online (.fastNext e r v)) s).serve (model G).answer c) := by
  have J := L.inv; have F := L.full
  refine follows_send L (fun j n y ⟨e₁, lk⟩ => ?_) fun no ⟨y, z'⟩ d => ?_
  · subst e₁
    rw [L.records] at lk
    exact (serve_call core (.online (.fastNext e r v)) z).symm ▸ follows_give hG L (shaped_onward v lk q) (L.clean _ _ (lookup_mem lk))
      (L.places _ _ _ (lookup_mem lk)).le nofun nofun
  · have hk : z.2.fast.waits.lookup e = none := by
      by_contra u
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 u
      obtain ⟨l₁, l₂, ek, -⟩ := List.lookup_eq_some_iff.1 hk
      obtain ⟨j, d', n, -, lk⟩ := F.shorts e (by simp [ek])
      exact no ⟨(j, n, _), rfl, L.records ▸ lk⟩
    obtain ⟨u, v⟩ := Core.does_after (x := .fastNext e r v) (U := (· = (Response.quiet, z.2))) d (by
      rcases ha : z.2.runs[e]? with _ | a <;> simp only [State.answer, ha, hk] <;> exact at_pure rfl)
    exact Prod.ext (Prod.mk.inj v).1 (Prod.ext u (Prod.mk.inj v).2)

theorem follows_carry (hG : G.Ok) (L : Link z s c) (x : Move G) (q : Carried x) :
    Follows o (core x z) ((carry x s).serve (model G).answer c) := by
  have J := L.inv; have F := L.full
  have first {j n e d} (lk : (s.records j).lookup n = some (.early e d)) : j ∉ G.corrupt ∧ n ≤ s.next ∧ (c.state j).lookup n = some (.early e d) := by
    rw [L.records] at lk
    obtain ⟨a, ma, ea⟩ := List.mem_map.1 (List.mem_of_getElem? (J.first _ _ _ _ lk).1)
    exact ⟨(show a.party = j from congrArg Prod.fst ea) ▸ (mem_sdiff.1 (J.core.sane.early a ma).2.2).2, (L.places _ _ _ (lookup_mem lk)).le, lk⟩
  have idle {e} (h : ∀ j n d, (s.records j).lookup n ≠ some (.early e d)) : ∀ a ∈ z.1.runs[e]?, a.wait = none := fun a ha => by
    by_contra u
    obtain ⟨n, lk⟩ := F.waits e a ha (Option.isSome_iff_ne_none.2 u)
    exact h _ n _ (L.records ▸ lk)
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | e | _ | (y | ⟨e, r, p⟩ | ⟨e, ts, msg⟩ | _ | ⟨e, ts, msg, v⟩ | ⟨e, r, v⟩ | _)
  on_goal 11 => exact q.elim
  · refine follows_send L (fun j' n y ⟨ok, hon, e₁, e₂, e₃⟩ => ?_) fun no ⟨y, z'⟩ d => ?_
    · subst e₁ e₂ e₃
      refine (serve_call core (.start j' t) z).symm ▸ follows_give hG L (shaped_start _ _ _ t) hon le_rfl (fun _ => rfl) fun h c' aux u => ?_
      cases t <;> cases u
      exact ⟨_, rfl, ok.2.2.2.2.2⟩
    · have nf : ¬ Flew y := fun f => by
        obtain ⟨-, -, ok, hj⟩ := (Lineage.step hG o (.start j t) trivial J.core d).2.1.2.resolve_left fun u => u.1 f
        exact no ⟨(j, s.next, _), ok, (mem_sdiff.1 hj).2, rfl, rfl, rfl⟩
      refine Prod.ext (Or.resolve_left (Core.does_at (x := .start j t) (U := fun r => Flew r.1.1 ∨ r.1.1 = Response.quiet) d ?_) nf) (start_idle d nf)
      rw [answer_start]
      refine Core.at_then o (at_any (P := fun _ => True) fun _ => trivial) fun b s' _ => ?_
      split_ifs
      exacts [at_pure (.inl ⟨_, rfl⟩), at_pure (.inr rfl)]
  · refine follows_send L (fun j n y ⟨e₁, d, lk⟩ => ?_) fun no ⟨y, z'⟩ d => ?_
    · subst e₁
      obtain ⟨hon, old, lk⟩ := first lk
      exact (serve_call core (.reply e r p) z).symm ▸ follows_give hG L (shaped_reply p lk q) hon old nofun nofun
    · have := idle fun j n d u => no ⟨(j, n, _), rfl, d, u⟩
      exact Prod.ext (reply_quiet d this) (reply_idle d this)
  · refine follows_send L (fun j n y ⟨e₁, d, lk⟩ => ?_) fun no ⟨y, z'⟩ d => ?_
    · subst e₁
      obtain ⟨hon, old, lk⟩ := first lk
      exact (serve_call core (.abort e) z).symm ▸ follows_give hG L (shaped_stop lk) hon old nofun nofun
    · have := idle fun j n d u => no ⟨(j, n, _), rfl, d, u⟩
      refine Core.does_at (x := .abort e) (U := fun r => (r.1.1, r.1.2, r.2) = (Response.quiet, z)) d ?_
      rw [answer_stop]
      rcases ha : z.1.runs[e]? with _ | a
      · exact at_pure rfl
      · have wt := this a ha
        refine at_pure ?_
        simp only [wt, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
        rw [← wt, Lineage.set_same ha]
  · intro F F' h
    rw [carry, serve_map', answer_look, L.shared]
    exact (avg_pure ..).trans_le ((h _ _ _ _ L).trans_eq (avg_pure ..).symm)
  · intro F F' h
    exact (avg_pure ..).trans_le ((h (o y) _ _ _ L).trans_eq (avg_pure ..).symm)
  · refine follows_send L (fun j n y ⟨e₁, d, b, lk⟩ => ?_) fun no ⟨y, z'⟩ d => ?_
    · subst e₁
      rw [L.records] at lk
      exact (serve_call core (.online (.next e r p)) z).symm ▸ follows_give hG L (shaped_next p lk q) (L.clean _ _ (lookup_mem lk))
        (L.places _ _ _ (lookup_mem lk)).le nofun nofun
    · rcases ha : z.2.runs[e]? with _ | a
      · obtain ⟨u, v⟩ := Core.does_after (x := .next e r p) (U := (· = (Response.quiet, z.2))) d (by simp only [State.answer, ha]; exact at_pure rfl)
        exact Prod.ext (Prod.mk.inj v).1 (Prod.ext u (Prod.mk.inj v).2)
      · obtain ⟨⟨n, d', b, lk⟩ | wt, -⟩ := F.placed e a.party a.transcript (by simp [late, ha])
        · exact (no ⟨(_, n, _), rfl, d', b, L.records ▸ lk⟩).elim
        obtain ⟨u, v⟩ := Core.does_after (x := .next e r p) (U := (· = (Response.quiet, z.2))) d (by
          simp only [State.answer, ha, Run.take, wt a ha]; exact at_pure rfl)
        exact Prod.ext (Prod.mk.inj v).1 (Prod.ext u (Prod.mk.inj v).2)
  · exact follows_wave hG L e ts msg
  · intro F F' h
    rw [carry, serve_map', answer_look, L.shared]
    exact (avg_pure ..).trans_le ((h _ _ _ _ L).trans_eq (avg_pure ..).symm)
  · exact follows_brief hG L e ts msg v
  · exact follows_onward hG L _ _ _ q

theorem link_first : Link (G := G) .init ⟨⟨(), G.corrupt.toList.map .corrupt⟩, fun _ => [], 0⟩ (start G) :=
  have no {i n x y l} : Event.step i n x y l ∉ G.corrupt.toList.map (Event.corrupt (S := scheme G)) := fun m => by simp at m
  ⟨rfl, rfl, rfl, inv_first, ⟨nofun, nofun, nofun, nofun, nofun, fun _ _ _ _ _ ⟨_, _, m⟩ => (no m).elim⟩,
    ⟨nofun, fun _ _ _ ⟨_, _, _, m, _⟩ => (no m).elim⟩, fun _ _ _ _ _ m => (no m).elim, nofun, nofun⟩
theorem follows_run (hG : G.Ok) (p : Moves G α) (q : Law.Calls (fun x => decide ¬ Carried x) p 0) (L : Link z s c) :
    Follows o (p.serve core z) ((p.serve carry s).serve (model G).answer c) := by
  induction p generalizing z s c with
  | ret a => exact fun F F' h => (avg_pure ..).trans_le ((h a _ _ _ L).trans_eq (avg_pure ..).symm)
  | draw d k ih =>
    exact fun F F' h => (avg_bind ..).trans_le ((avg_le_avg fun b m => ih b (q b m) L F F' h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro F F' h
    have u : Carried x := by by_contra v; simpa [v] using q.1
    show avg (fixed o (core x z >>= fun r => (k r.1).serve core r.2)) F ≤
      avg (fixed o ((carry x s >>= fun r => (k r.1).serve carry r.2).serve (model G).answer c)) F'
    rw [serve_seq, fixed_bind, fixed_bind, avg_bind, avg_bind]
    exact follows_carry hG L x u _ _ fun y z s c L => ih y (Law.calls_mono (q.2 y) (Nat.sub_le ..)) L F F' h

theorem born_com {w st} (J : Inv (G := G) w st z) {h} (b : w.Born h) : ∃ ρ, h.com = committee G ρ := by
  obtain ⟨_, -, i, -, n, aux, s, nt⟩ := b.resolve_left id
  obtain ⟨key, wr, -⟩ := J.noted _ _ _ nt
  obtain ⟨-, t, s', -⟩ := J.wrote _ _ _ wr
  have e := J.once _ _ _ _ s s'
  cases t with
  | keygen ρ => exact ⟨ρ, (Command.keygen.inj e).1⟩
  | _ => cases e
/-- At the end, a signed phase is a live session. -/
theorem live_of (hG : G.Ok) (L : Link z s c) (i) (p : Opened G) (ok : p.transcript.task.Ok) (ne : p.attempts ≠ [])
    (hs : p.transcript.sid = some p.sid) (sg : z.2.Signed p.transcript) : let a := s.session i p
    (∀ y o l, .step a.i a.run y o l ∉ c.log.events) ∧
      (model G).Live (c.log.add (.step a.i a.run (.inl (.coordinate p.request)) (forming G).quiet [])) true a p.request := by
  intro a
  have J := L.inv
  have asked (j) (m : j ∈ p.signers) (u : j ∉ G.corrupt) : (j, p.key) ∈ pubs z ∧ c.log.Approved j p.request := by
    have sj := sg j (mem_sdiff.2 ⟨m, u⟩)
    have held : (j, p.key) ∈ pubs z := sj.elim (fun ⟨τ, mτ, e₁, e₂⟩ => e₁ ▸ J.core.duty.held τ mτ _ _ _ (by rw [e₂]; rfl)) fun v => by
      obtain ⟨x, mx, e⟩ := List.mem_map.1 v
      have := J.core.duty.marked x mx _ _ _ (by rw [e]; rfl)
      rwa [e] at this
    have fm : (j, p.transcript) ∈ formed z := sj.elim (fun ⟨τ, mτ, e₁, e₂⟩ => List.mem_append_left _ (List.mem_map.2 ⟨τ, mτ, Prod.ext e₁ e₂⟩))
      (List.mem_append_right _)
    obtain ⟨sid, b, n, st⟩ := J.signed _ fm _ _ _ _ _ rfl ne m
    cases (Option.mem_def.1 b).symm.trans hs
    exact ⟨held, j, rfl, n, st⟩
  have sub : p.signers ⊆ G.members p.key.committee := (filter_subset _ _).trans ok.1
  have big : G.threshold p.key.committee ≤ #p.signers := (ok.keepers_card hG).ge
  obtain ⟨j, mj, hj⟩ := exists_honest hG sub (ok.2.1.mono ok.1) big
  obtain ⟨k, hk⟩ := min_of_mem (mem_sdiff.2 ⟨mj, hj⟩ : j ∈ p.signers \ G.corrupt)
  have ai : a.i = k := by show (p.signers \ G.corrupt).min.getD i = k; rw [hk]; rfl
  have hon : a.i ∉ G.corrupt := ai ▸ (mem_sdiff.1 (mem_of_min hk)).2
  obtain ⟨born, line⟩ : c.log.Born a.origin ∧ (model G).Line c.log true a.origin p.request.share := by
    obtain ⟨key, -, -, line, born⟩ := J.line _ (asked j mj hj).1
    have : Nonempty (Holding (types G)) := ⟨p.request.share⟩
    have := epsilon_spec (p := fun h => s.log.Born h ∧ (model G).Line s.log true h p.request.share) ⟨_, L.log ▸ born, L.log ▸ line⟩
    exact L.log ▸ this
  have new {y o l} : Event.step a.i a.run y o l ∉ c.log.events := fun m => (L.labels _ _ _ _ _ m).ne rfl
  set w := c.log.add (.step a.i a.run (.inl (.coordinate p.request)) (forming G).quiet [])
  have T : Trans (fun x => (Ora.law x).support_nonempty.choose) a.i a.run (c.state a.i) z (.inl (.coordinate p.request))
    (((.quiet, none), []), c.state a.i) z := .idle _
  have J' := J.trans hG (fun _ t ⟨_, _, m⟩ => new m) T
  have F' := L.full.trans hG J (fun _ u m => (L.places _ _ _ m).ne rfl) (fun _ _ _ u => by cases u) (fun u => (u rfl).elim) (fun _ u => (ne_cons u).elim) T
  have H' := L.held.trans hG J T
  have g : Grown c.log w := grown_add ..
  have clean {x} : w.Clean x ↔ x ∉ G.corrupt :=
    ⟨fun u v => u.2 ⟨x, rfl, (J'.bad x).2 v⟩, fun u => ⟨⟨x, rfl, trivial⟩, fun ⟨_, e, v⟩ => u (e ▸ (J'.bad _).1 v)⟩⟩
  refine ⟨fun _ _ _ => new, fun v => hon ((J'.bad _).1 v), ⟨_, _, List.mem_cons_self⟩, ⟨sub, big, fun x m u => ?_, .inl rfl⟩, ?_,
    ⟨g.born born, fun h u => ?_⟩, g.line line⟩
  · obtain ⟨held, y, e, n, st⟩ := asked x m (clean.1 u)
    exact ⟨H'.holds _ held, fun ⟨_, _, n, v⟩ => H'.kept _ _ _ v, ⟨y, e, n, g.started st⟩, nofun⟩
  · have := fit_of hG J' (h := p.request.share) rfl ⟨j, sub mj⟩
    simp only [Model.Fit, honest_iff, J'.bad] at this
    simp only [Model.Fitting, clean]; exact this
  · induction u with
    | first => obtain ⟨j, m, -⟩ := born.resolve_left id; obtain ⟨ρ, e⟩ := born_com J born; exact fit_of hG J' e ⟨j, by rwa [e] at m⟩
    | next _ b ih =>
      obtain ⟨aux, x, -, _, -, n, st⟩ := b
      obtain ⟨ρ, e, ne⟩ := F'.fair _ _ _ _ _ st
      exact fit_of hG J' e ne
theorem last_opens (hG : G.Ok) (L : Link z s c) (i) (p : Opened G) : fixed o (opens p z.2) true ≤
    fixed o ((fun b => decide b) <$> (model G).servable (forming G) ⟨s.session i p, p.request, p.values⟩ c) true := by
  simp only [opens, Model.servable, _root_.map_bind, fixed_bind, bind_true]
  refine avg_le_avg fun y _ => ?_
  cases y with
  | signature σ =>
    simp only [_root_.map_bind, fixed_bind, bind_true, map_pure, fixed_pure]
    refine avg_le_avg fun v _ => ?_
    by_cases u : v ∧ p.transcript.task.Ok ∧ p.attempts ≠ [] ∧ p.transcript.sid = some p.sid ∧ z.2.Signed p.transcript
    swap; · simp [u]
    have := live_of hG L i p u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
    rw [decide_eq_true u, (@decide_eq_true_iff _ (propDecidable _)).2 ⟨u.1, this.1, trivial, this.2⟩]
  | _ => exact (show (PMF.pure false : PMF Bool) true = 0 by simp).trans_le zero_le
theorem idles (i n r c m) : (scheme G).step i n (.inl (.coordinate r)) c m = pure (((forming G).quiet, []), m) := rfl
theorem lazy_mono {p p' : X Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
    lazy Ora.law p (fun _ => none) true ≤ lazy Ora.law p' (fun _ => none) true := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have := Hop.lazy_le Ora.law p p' (pure false) 1 0 fun g => by rw [one_mul]; exact (h g).trans (le_self_add.trans le_self_add)
  rwa [one_mul, add_zero, show lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 from (PMF.pure_apply_of_ne _ _ (by simp)), add_zero] at this
theorem run_le {β : Type} (hG : G.Ok) (p : Moves G α) (q : Law.Calls (fun x => decide ¬ Carried x) p 0) (last : α → State G → X Bool)
    (fin : α × Relay G → β) (goal : Goal (scheme G) β)
    (h : ∀ y z s c, Link z s c → fixed o (last y z.2) true ≤ fixed o ((fun b => decide b) <$> goal (fin (y, s)) c) true) :
    fixed o (Hop.play (pure ((), GameState.init)) core (fun a z => last a z.2) fun _ => p) true ≤ fixed o ((fun b => decide b) <$>
      (model G).game G.corrupt goal fun _ => fin <$> p.serve carry ⟨⟨(), G.corrupt.toList.map .corrupt⟩, fun _ => [], 0⟩) true := by
  rw [Hop.play, Model.game, Model.play, show (scheme G).setup = pure ((), fun _ => [], .init) from rfl, pure_bind, pure_bind]
  dsimp only
  rw [serve_map', bind_map_left, _root_.map_bind, fixed_bind, fixed_bind, bind_true, bind_true]
  exact follows_run hG p q link_first _ _ h
theorem relayReaches : RelayReaches := fun G i B ε hG q h => by
  refine h.trans (le_trans ?_ (coordinator_delivers _ _ _ _ _ (forming G) (model G) _ _ _ idles))
  rw [Model.adv, pr_lazy, game, Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  exact lazy_mono fun g => run_le hG (B ()) q opens (fun r => ⟨r.2.session i r.1, r.1.request, r.1.values⟩) ((model G).servable (forming G))
    fun y z s c L => by with_reducible exact last_opens hG L i y

theorem few_notes (l k x) : Law.Calls (fun _ => true) ((forming G).notes l k x) 40 := by
  have one {β : Type} (y) (f : Common.Out → β) : Law.Calls (fun _ => true) (f <$> hash y : X β) 1 := Law.calls_map.2 (Hop.calls_one _)
  have dig (k m) : Law.Calls (fun _ => true) (digest hash k m : X _) 2 :=
    Hop.calls_add (n := 1) (Hop.calls_one _) fun _ => Hop.calls_add (n := 1) (m := 0) (Hop.calls_one _) fun _ => by exact trivial
  unfold Scheme.Forming.notes
  rcases l.2.lookup k with _ | r
  · trivial
  refine Law.calls_map.2 (Hop.calls_add (n := 35) (m := 5) ?_ fun σ => ?_)
  · refine Hop.calls_add (n := 1) (Hop.calls_one _) fun _ => Hop.calls_add (n := 2) (dig _ _) fun _ => Hop.calls_add (n := 32) (m := 0) ?_ fun _ => by exact trivial
    exact Hop.calls_add (n := 16 * 1) (Hop.calls_each fun _ => one _ _) fun _ =>
      Hop.calls_add (n := 16 * 1) (m := 0) (Hop.calls_each fun _ => one _ _) fun _ => by exact trivial
  rcases σ with _ | σ
  · trivial
  refine Hop.calls_add (n := 5) (m := 0) (Hop.calls_add (n := 1) (Hop.calls_one _) fun _ => Hop.calls_add (n := 4) (m := 0) ?_ fun _ => by exact trivial) fun _ => by exact trivial
  unfold verify recompute
  refine Hop.calls_add (n := 3) (m := 1) (Hop.calls_add (n := 2) (dig _ _) fun _ => Hop.calls_add (n := 1) (m := 0) (Hop.calls_one _) fun _ => by exact trivial) fun _ => ?_
  exact Hop.calls_add (n := 1) (m := 0) (Hop.calls_one _) fun _ => by exact trivial
theorem unforgeableCoordinated : UnforgeableCoordinated := fun G M n level A ok s c a m =>
  have k := strip_counts _ _ _ _ _ _ (forming G) G.corrupt A 40 n M few_notes a m
  (coordinator_adds_nothing _ _ _ _ _ (forming G) (model G) _ _ level A).trans
    (Forms.unforgeable G M (n + 40 * M) level _ ok s c (fun i => (k i).1) fun i => (k i).2)
end MoulinHelped.Threshold
