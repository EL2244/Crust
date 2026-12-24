import MoulinMajority.Sealed.Identify.Proof.SureLateReply
import MoulinMajority.Proof.Packed.UpAfter
/-! # The next reply, and the start of an online phase -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open MoulinMajority.Sessions (Out Memory replyAfter proceed)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {γ : Type}
variable {o : Party G → OutputShares} {rid v : Dig} {pool : ReadyBatch} {s : Outgoing G OutputShares} {s' : Party G → Outgoing G OutputShares}
  {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
theorem hub_entry (like : Like t o s s') {b y} (sent : Sent w t o s' v b y) {e j} (he : e ∈ t.signers \ G.corrupt) (hj : j ∈ t.signers) :
    hub t.afterCommit s b j e = ((s' e).body (o e)).entry j := by
  rw [(like.2.2 e he).1.2.2 j (by rwa [Task.after_old]), hub, (sent e he).1, (sent e he).2.1]
/-- The run b of party j takes the reply. It complains about a corrupt signer or goes on with its steps. -/
theorem after_at (like : Like t o s s') {b y} (sent : Sent w t o s' v b y) {j} (hj : j ∈ t.signers \ G.corrupt) {a : Phase G} {κ} (pj : a.party = j)
    (hw : a.wait = some κ) (hl : a.log.head? = some (s' j, (s' j).body (o j))) {r : Broadcast G} {handed l} (el : l = if s.spread then handed false else r.list)
    (ent : ∀ e ∈ t.signers \ G.corrupt, l e = ((s' e).body (o e)).entry j) (t₀ rid new mem n) :
    let a' : Phase G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
    let x := eval (needsAt w.o j (w.st j) rid v new) (replyAfter t₀ mem n a r handed fun e => y e j)
    (∃ i ∈ t.signers.erase j ∩ G.corrupt, x = ((.complaint i, 0), { mem with phases := update mem.phases n (some a') })) ∨
      x = ((eval (needsAt w.o j (w.st j) rid v new) (proceed t₀ a' (κ r l))).1,
        { mem with phases := update mem.phases n (some (eval (needsAt w.o j (w.st j) rid v new) (proceed t₀ a' (κ r l))).2) }) := by
  intro a' x
  have sh := (like.2.2 j hj).1
  have ec : (s' j).echo = t.signers := sh.1.trans like.1
  rcases hear_cases (needsAt w.o j (w.st j) rid v new) t₀ true a (tags := fun e => y e j) hw hl l (by rw [sh.2.1]; exact el) (fun _ => by rw [pj]; exact ent j hj)
    (fun i hi hc => by
      rw [ec, pj] at hi
      have hi' : i ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨(mem_erase.1 hi).2, hc⟩
      rw [needs_check, ent i hi', (sent i hi').2.2 j (mem_erase.2 ⟨(mem_erase.1 hi).1.symm, (mem_sdiff.1 hj).1⟩), tagsOf,
        if_pos (by rw [((like.2.2 i hi').1.1).trans like.1]; exact (mem_erase.1 hi).2)]
      exact decide_eq_true rfl) with e | ⟨i, hi, e⟩
  · refine .inr ?_
    simp only [x, replyAfter, eval_bind, e, Sum.elim_inr, eval_pure]; rfl
  · refine .inl ⟨i, by rwa [ec, pj] at hi, ?_⟩
    simp only [x, replyAfter, eval_bind, e, Sum.elim_inl, eval_pure]; rfl
theorem lock_le (t : Task G) : 16 ≤ lock t := by unfold lock; split_ifs <;> omega
theorem taggers_late {n} (h : lock t + 1 ≤ n) : taggers t n = t.signers := by
  unfold taggers; split_ifs with c
  · rfl
  · exact (signers_plain (by by_contra u; rw [lock, if_neg u] at h; omega)).symm
theorem Blames.of {j i} (h : i ∈ t.signers.erase j ∩ G.corrupt) : Blames t.parties j (.complaint i) :=
  ⟨i, mem_inter.2 ⟨erase_subset_erase _ signers_sub (mem_inter.1 h).1, (mem_inter.1 h).2⟩, rfl⟩
/-- A reply of the load. -/
theorem door_load (hb : t.Batch) (two : h.log.rounds ≠ []) (like : Like t o s s') {f : Party G → Inner G × Option Mark}
    (sent : Sent w t o s' h.th (fun j => (f j).1.1) fun j => (f j).1.2.2) (sums : ∀ j ∈ t.signers \ G.corrupt, (f j).2 = some (dueAt w.o w.K .view h.th t.signers j))
    (at' : ∀ j ∈ t.signers \ G.corrupt, (j, c j) ∈ m.procs ∧ ∃ a y, proc z j (c j) = some a ∧ Settled w t o rid h h.th pool j (.send (s' j) (k' j)) y a none) :
    let u := replyTo t.afterCommit s.spread (fun j => (f j).1.1) {}
    ∃ h' x', Reading w.o (h.wrap (D := D) t.signers f u) (h', x') ∧ h'.log.rounds ≠ [] ∧ h'.past = u.broadcast :: h.past ∧
      Door w t o rid c none false h' h'.th pool (fun j => k' j u.broadcast (if s.spread then (u.priv j).received false else u.broadcast.list)) x' m z := by
  intro u
  set list : Party G → Dig := fun j => if j ∈ t.signers then w.o (.inr (.hash (.part (u.priv j).received (fun i => (f i).1.2.2 j) (f j).2))) else 0 with hlist
  set th' : Dig := w.o (.inr (.hash (.view h.th u.broadcast list)))
  have past : ({ h with th := th', log.rounds := h.log.rounds ++ [(fun j => (f j).1.1, u)] } : Record G).past = u.broadcast :: h.past := by
    simp [Record.past, List.tail_append_of_ne_nil two]
  refine ⟨{ h with th := th', log.rounds := h.log.rounds ++ [(fun j => (f j).1.1, u)] },
    fun j => .reply u.broadcast (u.priv j).received (fun i => (f i).1.2.2 j) (f j).2 list,
    (Reading.each (v := list) fun j => ?_).bind ((Reading.point _).bind (.pure _)), by simp, past, fun j hj => ?_⟩
  · rw [hlist]; dsimp only; split_ifs
    exacts [.point _, .pure _]
  obtain ⟨held, a, _, ha, b, sd, ⟨live, task, hrid, th, len, ⟨y, hy⟩, load, pj, own, kind⟩, pa, hw, res, hl, -⟩ := at' j hj
  have js := (mem_sdiff.1 hj).1
  have dp : a.depth = a.past.length + 1 := by simp [Proc.depth, hy]
  have := lock_le t
  have tg : taggers a.t a.depth = t.signers := by rw [task]; exact taggers_late (by omega)
  refine ⟨held, a, ha, by simp [Before, ready, load, res], fun armed => .inr ?_⟩
  have ent (e) (he : e ∈ t.signers \ G.corrupt) : (if s.spread then (u.priv j).received false else u.broadcast.list) e = ((s' e).body (o e)).entry j := by
    rw [← hub_entry like sent he js, hub]
    by_cases c : s.spread <;> simp [c, u, replyTo, (mem_sdiff.1 he).1]
  have tk := took_reply (w := w) (armed := armed) (j := j) (a := a) (r := u.broadcast) (handed := (u.priv j).received) (tags := fun i => (f i).1.2.2 j) (sum := (f j).2)
    (list := list) live (by simp [Proc.waits, load, hw]) (if_pos js) (by rw [if_neg (by omega), tg, th]; exact sums j hj) rfl (th' := th')
    (by rw [tg, th]; exact congrArg (fun x => w.o (.inr (.hash (.view h.th u.broadcast x)))) (funext fun e => by
      by_cases c : e ∈ t.signers <;> simp [only, c, hlist])) rfl
  have st (c) : Sessions.step (V := V) D.level j (w.st j).1 c a.memory 0 (.inr (.reply u.broadcast (u.priv j).received fun i => (f i).1.2.2 j)) =
      replyAfter y.transcript.task a.memory 0 b u.broadcast (u.priv j).received fun i => (f i).1.2.2 j := by
    simp only [Sessions.step, hy, load]; exact if_neg (not_not.2 rfl)
  rw [st, th] at tk
  rcases after_at like sent hj pj hw hl rfl ent y.transcript.task a.rid th' a.memory 0 with ⟨i, hi, e⟩ | e
  · rw [e] at tk
    exact ⟨_, _, tk, .inl ⟨.of hi, by simp [Kept]⟩⟩
  rw [e, proceed_at] at tk
  dsimp only
  generalize (k' j u.broadcast (if s.spread then (u.priv j).received false else u.broadcast.list)).run (ora w) = p at tk ⊢
  have nl (mm : Memory G) : ¬ (j ∉ a.t.signers ∧ commits mm = true) := fun x => x.1 (task ▸ js)
  have pst (x : Bool) (hx : x) (b' : Phase G) (e₁ : b'.party = j) (e₂ : b'.own = o j) (e₃ : b'.transcript.task = t.afterCommit) : Past t o rid th' j
      { a with th := th', past := u.broadcast :: a.past, memory := { a.memory with phases := update a.memory.phases 0 (some b') }, live := x } b' :=
    ⟨hx, task, hrid, rfl, by simp; omega, ⟨y, hy⟩, by simp, e₁, e₂, e₃⟩
  rcases p with (_ | y') | _ | ⟨s₂, k₂⟩ | _
  · exact ⟨_, _, tk, .inr rfl⟩
  · refine ⟨_, _, tk, .inr ⟨rfl, ?_⟩⟩
    rw [if_pos (by simp [ready])]
    exact ⟨_, pst _ live _ (by exact pj) (by exact own) (by exact kind), rfl⟩
  · exact ⟨_, _, tk, .inr rfl⟩
  · refine ⟨_, _, tk, .inr ⟨_, seeds w j a.source a.first, pst _ (decide_eq_true (nl _)) _ (by exact pj) (by exact own) (by exact kind),
      by rw [past, ← pa], rfl, res, by rw [← own]; rfl, ?_⟩⟩
    rw [past, ← pa, decide_eq_false (nl _), ← task, show taggers a.t _ = a.t.signers from taggers_late (by simp [Proc.depth, hy, task]; omega), ← own, tagsOf, ← own, ← pj]
    rfl
  · exact ⟨_, _, tk, .inr rfl⟩
/-- A reply of online phase n. -/
theorem door_online (hb : t.Batch) (like : Like t o s s') {n} {b : Party G → Message G} {y : Party G → Party G → Mac} (sent : Sent w t o s' v b y)
    (at' : ∀ j ∈ t.signers \ G.corrupt, (j, c j) ∈ m.procs ∧ ∃ a x, proc z j (c j) = some a ∧ Settled w t o rid h v pool j (.send (s' j) (k' j)) x a (some n)) :
    let u := replyTo t.afterCommit s.spread b {}; let l (j : Party G) := if s.spread then (u.priv j).received false else u.broadcast.list
    ∃ (v' : Dig) (r' : Party G → Broadcast G) (l' : Party G → Party G → Vals), (s.lists → ∀ j ∈ t.signers \ G.corrupt, ∀ e ∈ t.signers, l' j e = hub t.afterCommit s b j e) ∧
      Door w t o rid c (some n) false h v' pool (fun j => k' j (r' j) (l' j)) (fun j => .online n (l j) fun e => y e j) m z := by
  intro u l
  let r' : Broadcast G := if s.spread then {} else if s.lists then { list := only t.signers u.broadcast.list } else {}
  let l' (j : Party G) : Party G → Vals := if s.lists then only t.signers (l j) else 0
  refine ⟨w.o (.inr (.hash (.next v r'))), fun _ => r', l', fun c j hj e he => ?_, fun j hj => ?_⟩
  · by_cases c' : s.spread <;> simp [l', l, c, c', only, he, hub, u, replyTo]
  set v' : Dig := w.o (.inr (.hash (.next v r')))
  obtain ⟨held, a, _, ha, idle, b', hb', pj, own, hw, hl, hv, -⟩ := at' j hj
  obtain ⟨b₀, ⟨live, task, hrid, th, len, ⟨y₀, hy⟩, load, pj₀, own₀, kind⟩, res⟩ := id idle
  have js := (mem_sdiff.1 hj).1
  have sh := like.2.2 j hj
  refine ⟨held, a, ha, .inr idle, fun armed => .inr ?_⟩
  let handed : Bool → Party G → Vals := if s.spread then fun c => if c then 0 else only t.signers (l j) else 0
  have fm : formed (s' j) (only t.signers (l j)) = (r', handed) := by
    rw [formed, sh.1.2.1, sh.2.1]
    by_cases c' : s.spread <;> by_cases c : s.lists <;> simp [r', handed, l, c, c']
  have el : l' j = if s.spread then handed false else r'.list := by
    by_cases c' : s.spread
    · simp [l', handed, c', like.2.1 c']
    · by_cases c : s.lists <;> simp [l', r', l, c, c']
  have ent (e) (he : e ∈ t.signers \ G.corrupt) : l' j e = ((s' e).body (o e)).entry j := by
    by_cases c : s.lists
    · rw [← hub_entry like sent he js]
      by_cases c' : s.spread <;> simp [l', l, c, c', only, (mem_sdiff.1 he).1, hub, u, replyTo]
    · simp [l', c, (like.2.2 e he).2.2 c]
  have rq : r'.request.1 = [] := by simp only [r']; split_ifs <;> rfl
  have tk : took w armed j a (.online n (l j) fun e => y e j) = (fun x : Out G × Memory G => some (spoken x.1, { a with memory := x.2, phase := update a.phase n ((a.phase n).1, v') }))
      (eval (needsAt w.o j (w.st j) a.rid v v') (replyAfter y₀.transcript.task a.memory (n + 1) b' r' handed fun e => y e j)) := by
    rw [took, Proc.take, if_neg (not_not.2 live)]
    simp only [Proc.online, hb', hw, hl, task, fm, eval_bind, ev_hash, wants_hash, eval_pure, eval_inner, hv, Sessions.step, hy, rq, ne_eq, not_true, if_false]
    rw [hv, task, fm]
  have keep (mm : Option (Phase G)) (ph) : Idle t o rid h.th pool j { a with memory := { a.memory with phases := update a.memory.phases (n + 1) mm }, phase := ph } :=
    ⟨b₀, ⟨live, task, hrid, th, len, ⟨y₀, hy⟩, (update_of_ne (Nat.succ_ne_zero n).symm mm a.memory.phases).trans load, pj₀, own₀, kind⟩, res⟩
  rcases after_at like sent hj pj hw hl el ent y₀.transcript.task a.rid v' a.memory (n + 1) with ⟨i, hi, e⟩ | e
  · rw [e] at tk
    exact ⟨_, _, tk, .inl ⟨.of hi, keep _ _⟩⟩
  rw [e, proceed_at] at tk
  dsimp only
  generalize (k' j r' (l' j)).run (ora w) = p at tk ⊢
  rcases p with _ | _ | ⟨s₂, k₂⟩ | _
  · exact ⟨_, _, tk, .inr ⟨keep _ _, rfl⟩⟩
  · exact ⟨_, _, tk, .inr ⟨keep _ _, rfl⟩⟩
  · exact ⟨_, _, tk, .inr ⟨keep _ _, _, update_self .., by exact pj, by exact own, rfl, by rw [← own]; rfl, by simp, by rw [tagsOf, ← own, ← pj]; rfl⟩⟩
  · exact ⟨_, _, tk, .inr ⟨keep _ _, rfl⟩⟩
/-- The start of online phase n. A process that refuses counts as late. -/
theorem door_sign (hb : t.Batch) (rests : Rests t o rid c h.th pool m z) (n : ℕ) (ts : List ℕ) (msg : Bytes) (hold) :
    ∃ v', Door w t o rid c (some n) true h v' { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
      (fun j => (fun _ => none) <$> signing t.afterCommit j pool ts msg) (fun _ => .sign n ⟨hold, t.signers, msg, .attempts ts⟩) m z := by
  refine ⟨w.o (.inr (.hash (.opening h.th ts msg))), fun j hj => ?_⟩
  set v' : Dig := w.o (.inr (.hash (.opening h.th ts msg)))
  obtain ⟨held, a, ha, rest, -⟩ := rests j hj
  refine ⟨held, a, ha, .inl rfl, fun armed => ?_⟩
  by_cases live : a.live
  swap
  · exact .inl ⟨rfl, by rw [took, Proc.take, if_pos live]; rfl⟩
  by_cases rd : ready a.memory ∧ (⟨hold, t.signers, msg, .attempts ts⟩ : Request (types G V)) ∈ armed
  swap
  · exact .inl ⟨rfl, by rw [took, Proc.take, if_neg (not_not.2 live), if_neg rd]; rfl⟩
  obtain ⟨b₀, ⟨-, task, hrid, th, len, ⟨y₀, hy⟩, load, pj₀, own₀, kind⟩, res⟩ := (rest.resolve_left (not_not.2 live)).resolve_left (not_not.2 rd.1)
  obtain ⟨-, S, key, K, ht⟩ := hb
  obtain ⟨K', hk, -⟩ := Task.after_batch ht
  have tk : took w armed j a (.sign n ⟨hold, t.signers, msg, .attempts ts⟩) = (fun x : Out G × Memory G => if x.1.1 matches .sent _ then
      some (spoken x.1, { a with memory := x.2, phase := update a.phase n (v', v') }) else none) (eval (needsAt w.o j (w.st j) a.rid v' v')
      (Sessions.sign y₀.transcript.task D.level j (w.st j).1 a.memory (n + 1) b₀ (⟨hold, t.signers, msg, .attempts ts⟩ : Request (types G V)) ts)) := by
    rw [took, Proc.take, if_neg (not_not.2 live), if_pos rd]
    simp only [Proc.sign, eval_bind, ev_hash, wants_hash, eval_pure, eval_inner, th, Sessions.step, hy, load, Option.elim_some]
    rw [th]; rfl
  unfold Sessions.sign at tk
  rw [kind, res] at tk
  rw [hk] at tk
  dsimp only at tk
  split_ifs at tk with c u u
  rotate_left
  · exact .inl ⟨rfl, tk⟩
  · cases u
  · exact .inl ⟨rfl, tk⟩
  rw [eval_bind, proceed_at] at tk
  refine .inr ?_
  dsimp only
  rw [hk]
  obtain ⟨s₂, k₂, e⟩ : ∃ s₂ k₂, PartySteps.run (ora w) ((fun _ => (none : Option ReadyBatch)) <$> signing (.batch t.signers key K') j pool ts msg) = .send s₂ k₂ := ⟨_, _, rfl⟩
  rw [e] at tk ⊢
  refine ⟨_, _, tk, .inr ⟨⟨{ b₀ with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) },
    ⟨live, task, hrid, th, len, ⟨y₀, hy⟩, ?_, pj₀, own₀, kind⟩, rfl⟩,
    ⟨j, ⟨.batch t.signers key K', { request := (ts, msg) } :: b₀.transcript.past⟩, b₀.own, [(s₂, s₂.body b₀.own)], some k₂, none⟩,
    by simp [eval_pure], rfl, own₀, rfl, by rw [← own₀]; rfl, by simp, by rw [tagsOf, ← own₀]; rfl⟩⟩
  simp [eval_pure]
end MoulinMajority.Sealed.Identify.Sure
