import MoulinMajority.Sealed.Identify.Proof.ValuesSteps
import MoulinMajority.Proof.Packed.CallFlow
/-! # Refusals with cause, and two frames -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
theorem Gn.both {o : Table G} {p : Coordinator D α} {Q Q' : α → Held G → St D → Prop} {I : St D → Prop} (hI : Steady o I) (hz : I z) (h : Gn o j p m z Q)
    (u : ∀ a m' z', I z' → Q a m' z' → Q' a m' z') : Gn o j p m z Q' :=
  h.mix ((show Gives o p m z fun _ _ _ => True from Wp.trivial).both (Q' := fun _ _ z' => I z') hI hz fun _ _ _ a _ => a) fun _ _ _ a b => u _ _ _ b a
theorem Gives.any {o : Table G} {p : Coordinator D α} {f : α → Coordinator D β} {Q : β → Held G → St D → Prop} (u : ∀ a m z, Gives o (f a) m z Q) :
    Gives o (p >>= f) m z Q := Gives.bind ((show Gives o p m z fun _ _ _ => True from Wp.trivial).mono fun a m z _ => u a m z)
/-- So far party j was counted late only with cause. -/
def Fair (w : World D) (j : Party G) (m : Held G) (z : St D) : Prop := Base w z ∧ Logged j z ∧ (j ∈ m.missed → Excused j (w.st j).1 z.1.log) ∧
  (j ∉ m.missed → ∀ x, Opening x → .step j 0 (.inr x) (.nothing, none) [] ∉ z.1.log.events)
theorem kept_steady (P : Prop) : Steady w.o fun z : St D => Base w z ∧ Logged j z ∧ (P → Excused j (w.st j).1 z.1.log) :=
  ⟨fun x z b => ⟨base_steady.1 x z b.1, logged_steady.1 x z b.2.1, fun u => let ⟨y, l, a, e⟩ := b.2.2 u; ⟨y, l, (grows_steady _).1 x z a, e⟩⟩,
    fun x z b => ⟨base_steady.2 x z b.1, b.2.1, b.2.2⟩⟩
theorem Fair.free (b : Fair w j m z) (f : Free w.o m z z') (k : Calm j z z') : Fair w j m z' :=
  let u := (kept_steady _).free f ⟨b.1, b.2.1, b.2.2.1⟩; ⟨u.1, u.2.1, u.2.2, fun n x o c => b.2.2.2 n x o (k _ _ _ c)⟩
theorem gather_fair {s : Finset (Party G)} {v : Seen G V} {opens : Bool} {x : Party G → Order G V} (hj : j ∉ G.corrupt) (b : Fair w j m z)
    (mild : j ∈ s → Opening (x j) → opens)
    (u : opens → j ∈ s → j ∉ m.missed → ∀ z₁ : St D, Base w z₁ → Logged j z₁ → (∀ p a, (j, p) ∈ m.procs → proc z j p = some a → proc z₁ j p = some a) →
      (stepAt w.o z₁.1 j (.inr (x j))).1.1 = .nothing → (stepAt w.o z₁.1 j (.inr (x j))).1 = (.nothing, none) ∧ Cause j (w.st j).1 z₁.1.log.events (x j)) :
    Gn w.o j (gather s v opens x) m z fun _ => Fair w j :=
  (gather_named hj b.1 b.2.1).both (kept_steady (j ∈ m.missed)) ⟨b.1, b.2.1, b.2.2.1⟩ fun _ m' z' f ⟨g, up, new⟩ => ⟨f.1, f.2.1, fun late => by
    by_cases old : j ∈ m.missed
    · exact f.2.2 old
    obtain ⟨op, js, z₁, cm, ⟨b₁, l₁, sfx⟩, said, keep⟩ := (g late).resolve_left old
    obtain ⟨e, cause⟩ := u op js old z₁ b₁ l₁ keep said
    exact ⟨_, _, e ▸ sfx, cause, fun y o c => b.2.2.2 old y o (cm _ _ _ c)⟩,
  fun n y o c => (new y c).elim (b.2.2.2 (mt up n) y o) fun ⟨e, js, op⟩ => n (op (mild js (e ▸ o)))⟩
/-- The input is no request. -/
def Plain : Input G V → Prop | .sign .. => False | _ => True
theorem Plain.not {p} {x : Input G V} (u : Plain x) : ¬ Opening (.give p x) := by cases x <;> first | exact id | exact u.elim
theorem frame_fair (hj : j ∉ G.corrupt) : Frame w.o j c (Fair w j) Plain where
  ghost _ _ _ _ e b := ⟨b.1, b.2.1, e ▸ b.2.2⟩
  ask m _ _ v b f k := let u := b.free f k; ⟨base_steady.2 (m, v) _ u.1, u.2⟩
  give _ _ u _ _ b := gather_fair hj b (fun _ o => ((u j).not o).elim) nofun
  reply _ _ _ _ _ := trivial
  handed _ := trivial
  stop := trivial
/-- The process of party j has used no number of an online phase below n. -/
def Unused (t : Task G) (c : Party G → ℕ) (j : Party G) (n : ℕ) (m : Held G) (z : St D) : Prop :=
  j ∈ t.signers → (j, c j) ∈ m.procs ∧ ∃ a, proc z j (c j) = some a ∧ ∀ k, 0 < k → k ≤ n → a.memory.phases k = none
theorem Unused.down {n} (u : Unused t c j (n + 1) m z) : Unused t c j n m z := fun js =>
  ⟨(u js).1, (u js).2.imp fun _ a => ⟨a.1, fun k k0 kn => a.2 k k0 (Nat.le_succ_of_le kn)⟩⟩
theorem give_unused {n T opens} {x : Party G → Input G V} (hj : j ∉ G.corrupt) (b : Base w z) (u : Unused t c j n m z) (above : j ∈ t.signers → Above n (x j)) :
    Gives w.o (give T opens c x) m z fun _ m' z' => Unused t c j n m' z' :=
  (gather_rule rfl b).mono fun _ m' z' ⟨z₀, lost, b₀, f, _, le, _, _, _, _, h₇⟩ js => by
    obtain ⟨held, a, ha, free⟩ := u js
    have at' := free_proc b f held hj ha
    refine ⟨le.1 held, ?_⟩
    by_cases c' : j ∈ T \ lost
    · refine ⟨_, h₇ j _ _ held hj (by rw [if_pos c']; exact (stepAt_give b₀ at' (x j)).2), fun k k0 kn => ?_⟩
      rcases e : took w (z₀.1.state j).2.armed j a (x j) with _ | ⟨y, b'⟩
      · exact free k k0 kn
      · exact (took_above (above js) e k k0 kn).trans (free k k0 kn)
    · exact ⟨a, h₇ j _ _ held hj (by rw [if_neg c']; exact at'), free⟩
theorem frame_unused (hj : j ∉ G.corrupt) (n : ℕ) : Frame w.o j c (fun m z => Fair w j m z ∧ Unused t c j n m z) fun x => Plain x ∧ Above n x where
  ghost m m' z e e' b := ⟨(frame_fair (c := c) hj).ghost m m' z e e' b.1, fun js => e ▸ b.2 js⟩
  ask m z z' v b f k := ⟨(frame_fair (c := c) hj).ask m z z' v b.1 f k, fun js =>
    ⟨(b.2 js).1, (b.2 js).2.imp fun _ a => ⟨free_proc (z' := z') b.1.1 f (b.2 js).1 hj a.1, a.2⟩⟩⟩
  give T x u m z b := ((frame_fair (c := c) hj).give T x (fun i => (u i).1) m z b.1).mix (give_unused hj b.1.1 b.2 fun _ => (u j).2) fun _ _ _ a b => ⟨a, b⟩
  reply _ _ _ _ _ := ⟨trivial, trivial⟩
  handed _ := ⟨trivial, trivial⟩
  stop := ⟨trivial, trivial⟩
/-- A party that says nothing to a start has cause. -/
theorem start_cause (b : Base w z) (lg : Logged j z) (hb : t.Batch) (js : j ∈ t.parties) {p s} (said : (stepAt w.o z.1 j (.inr (.start p t s))).1.1 = .nothing) :
    (stepAt w.o z.1 j (.inr (.start p t s))).1 = (.nothing, none) ∧ Cause (D := D) j (w.st j).1 z.1.log.events (.start p t s) := by
  by_cases k : (z.1.state j).2.procs p = none ∧ Admits j (w.st j).1 t
  · simp only [stepAt, Desk.step, b.st] at said; rw [if_pos k] at said; cases said
  refine ⟨by simp only [stepAt, Desk.step, b.st]; rw [if_neg k]; rfl, ?_⟩
  by_cases ad : Admits j (w.st j).1 t
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 fun e => k ⟨e, ad⟩
    exact .inr (lg.1 p a ha)
  · exact .inl (Option.not_isSome_iff_eq_none.1 fun e => ad ⟨hb.1, batched hb, js, e⟩)
/-- A ready process takes an approved request on at most 32 unspent attempts under a new number. -/
theorem took_sign (b : Base w z) {S key K} (ht : t = .batch S key K) {o rid th pool a n armed ts msg} (idle : Idle t o rid th pool j a) (pk : pool.key = key)
    (free : a.memory.phases (n + 1) = none) (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none) (len : ts.length ≤ 32)
    (arm : (⟨holding G V D.level w.pub.1 pool.key, t.signers, msg, .attempts ts⟩ : Request (types G V)) ∈ armed) :
    took w armed j a (.sign n ⟨holding G V D.level w.pub.1 pool.key, t.signers, msg, .attempts ts⟩) ≠ none := by
  obtain ⟨b₀, ⟨live, -, -, eth, -, ⟨y₀, hy⟩, load, -, -, kind⟩, res⟩ := idle
  obtain ⟨K', hk, -⟩ := Task.after_batch ht
  set v' : Dig := w.o (.inr (.hash (.opening th ts msg)))
  have share : holding G V D.level w.pub.1 pool.key = holding G V D.level ((w.st j).1.map (·.2.1)) key := by
    rw [pk, b.kept]
    refine congrArg (holding G V D.level · key) ?_
    simp only [World.st, mine, List.map_map]
    exact List.map_congr_left fun y _ => by dsimp only [comp]; split <;> rfl
  generalize holding G V D.level w.pub.1 pool.key = hold at arm share ⊢
  have tk : took w armed j a (.sign n ⟨hold, t.signers, msg, .attempts ts⟩) = (fun x : Out G × Memory G => if x.1.1 matches .sent _ then
      some (spoken x.1, { a with memory := x.2, phase := update a.phase n (v', v') }) else none) (eval (needsAt w.o j (w.st j) a.rid v' v')
      (Sessions.sign y₀.transcript.task D.level j (w.st j).1 a.memory (n + 1) b₀ (⟨hold, t.signers, msg, .attempts ts⟩ : Request (types G V)) ts)) := by
    rw [took, Proc.take, if_neg (not_not.2 live), if_pos ⟨by simp [ready, load, res], arm⟩]
    simp only [Proc.sign, eval_bind, ev_hash, wants_hash, eval_pure, eval_inner, eth, Sessions.step, hy, load, Option.elim_some]
    rw [eth]; rfl
  unfold Sessions.sign at tk
  rw [kind, res] at tk
  rw [hk] at tk
  dsimp only at tk
  have c : a.memory.phases (n + 1) = none ∧ hold = holding G V D.level ((w.st j).1.map (·.2.1)) key ∧ t.signers = t.signers ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧
      ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none := ⟨free, share, rfl, ok.1, len, ok.2.1, ok.2.2⟩
  rw [if_pos c, eval_bind, proceed_at] at tk
  obtain ⟨s₂, k₂, e⟩ : ∃ s₂ k₂, PartySteps.run (ora w) ((fun _ => (none : Option ReadyBatch)) <$> signing (.batch t.signers key K') j pool ts msg) = .send s₂ k₂ := ⟨_, _, rfl⟩
  rw [e] at tk
  rw [tk]; exact nofun
/-- A ready party that says nothing to such a request has cause. -/
theorem sign_cause (b : Base w z) (lg : Logged j z) {S key K} (ht : t = .batch S key K) {o rid th pool a n p ts msg} (idle : Idle t o rid th pool j a) (pk : pool.key = key)
    (free : a.memory.phases (n + 1) = none) (ha : proc z j p = some a) (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none)
    (few : ∀ τ, pool.image τ ≠ none → τ < 32) :
    let x : Order G V := .give p (.sign n ⟨holding G V D.level w.pub.1 pool.key, t.signers, msg, .attempts ts⟩)
    (stepAt w.o z.1 j (.inr x)).1.1 = .nothing → (stepAt w.o z.1 j (.inr x)).1 = (.nothing, none) ∧ Cause (D := D) j (w.st j).1 z.1.log.events x := by
  intro x said
  have no : took w (z.1.state j).2.armed j a (.sign n ⟨holding G V D.level w.pub.1 pool.key, t.signers, msg, .attempts ts⟩) = none := by
    rw [(stepAt_give b ha _).1] at said
    rcases e : took w (z.1.state j).2.armed j a (.sign n ⟨holding G V D.level w.pub.1 pool.key, t.signers, msg, .attempts ts⟩) with _ | ⟨y, b'⟩
    · rfl
    rw [e] at said
    unfold took Proc.take at e
    split at e
    · cases e
    dsimp only at e
    split at e
    swap; · cases e
    simp only [Proc.sign, eval_bind, eval_pure] at e
    split at e
    swap; · cases e
    rename_i u
    cases e
    revert said u
    unfold spoken
    dsimp only [Option.elim]
    split <;> simp_all
  refine ⟨?_, ?_⟩
  · unfold proc at ha; unfold took at no
    simp only [x, stepAt, Desk.step, ha, eval_bind, b.st, no]; rfl
  have len : ts.length ≤ (List.range 32).length :=
    (List.subperm_of_subset (ok.2.1.imp ne_of_lt) fun τ u => List.mem_range.2 (few τ (ok.2.2 τ u))).length_le
  exact fun run y k u => took_sign b ht idle pk free ok (by simpa using len) (lg.2 _ run y k u) no

/-! ## The key of a ready batch -/
/-- Each end of the steps meets P. -/
def Lands (P : β → Prop) : PostCommit G β → Prop
  | .done b => P b
  | .fail => True
  | .send _ k => ∀ r l, Lands P (k r l)
  | .ask _ k => ∀ y, Lands P (k y)
theorem Lands.bind {P : β → Prop} {p : PostCommit G α} {f : α → PostCommit G β} (u : ∀ a, Lands P (f a)) : Lands P (p >>= f) := by
  induction p with
  | done a => exact u a
  | fail => trivial
  | send s k ih => exact fun r l => ih r l
  | ask x k ih => exact fun y => ih y
theorem lands_load {u : Task G} {i key word told} (few : ∀ τ, told τ ≠ none → τ < 32) :
    Lands (fun p => p.key = key ∧ ∀ τ, p.image τ ≠ none → τ < 32) (openMaskedKey u i key word told) :=
  Lands.bind fun _ => Lands.bind fun _ => ⟨rfl, fun τ e => few τ fun c => e (Option.map_eq_none_iff.2 c)⟩
/-- A batch reveals values for attempts below 32 alone. -/
theorem told_few (hG : G.Ok) (hb : t.Batch) {i κ} (hi : i ∈ t.signers) (done : (t.plan.party t i).after h.log.gots = .done κ)
    (len : h.log.rounds.length = lock t + 1) (τ) (u : κ.revealed τ ≠ none) : τ < 32 := by
  obtain ⟨l, y, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simp [u] at len
  rw [gots_heard, el, List.map_append, List.map_singleton] at done
  have ll : (l.map (·.2.broadcast)).length = lock t := by simpa [el] using len
  obtain ⟨E, k, ej, -, -, dj⟩ := lock_step hG hb ll hi done (signers_sub hi)
  obtain ⟨κ', a⟩ := (ByteBlame.Road.staged G t hG ⟨hb.1, batched hb⟩).lock _ ll
  obtain ⟨-, few, e⟩ := a i _ _ ej
  cases (dj hi).symm.trans (e hi _)
  obtain ⟨ok, S, key, K, rfl⟩ := hb
  exact (few τ u).trans_le ok.2.2.2.2.1
theorem late_lands {o : Table G} {P : β → Prop} {i phase} (p : PostCommit G β) : ∀ (h : Record G) x opens due m (z : St D), Lands P p →
    Gives o (late (D := D) dec t i c phase p h x opens due) m z fun y _ _ => ∀ b h', y = .inr (some b, h') → P b := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ u => Gives.any fun _ _ _ => Gives.pure fun _ _ e => by split_ifs at e; cases e; exact u
  | fail => exact fun _ _ _ _ _ _ _ => Gives.any fun _ _ _ => Gives.pure fun _ _ e => by split_ifs at e; cases e
  | ask y k ih => intro h x opens due m z u; rw [late]; exact Gives.any fun a m z => ih a _ _ _ _ m z (u a)
  | send s k ih =>
    intro h x opens due m z u
    rw [late_send]
    refine Gives.any fun y m z => Gives.any fun r m z => ?_
    rcases r with f | f
    · exact Gives.pure nofun
    dsimp only [Sum.elim]
    split
    · exact Gives.pure nofun
    cases tested t.afterCommit s fun j => (f j).1.1
    · exact Gives.pure nofun
    dsimp only [Option.elim]
    split
    · exact Gives.pure nofun
    · exact Gives.any fun y m z => ih _ _ _ _ _ _ m z (u _ _)
end MoulinMajority.Sealed.Identify.Sure
