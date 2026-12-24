import MoulinMajority.Sealed.Identify.Proof.OpensCross
import MoulinMajority.Sealed.Identify.Proof.SureLateCommit
/-! # The key, the matrix and the public parts of a ready batch follow from the common parts -/
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H : Hist G} {o : Oracles}

/-- At the oracles o, the steps end with a value that meets P, if they end. -/
def Yields (o : Oracles) (P : β → Prop) : PostCommit G β → Prop
  | .done b => P b | .fail => True | .send _ k => ∀ r l, Yields o P (k r l) | .ask y k => Yields o P (k (y.at o))
theorem Yields.run {P : β → Prop} {p : PostCommit G β} (h : Yields o P p) : Yields o P (p.run o) := by
  induction p with
  | ask y k ih => exact ih _ h
  | _ => exact h
theorem Yields.any (p : PostCommit G β) : Yields o (fun _ => True) p := by
  induction p with
  | send s k ih => exact ih
  | ask y k ih => exact ih _
  | _ => trivial
theorem Yields.bind {P : α → Prop} {Q : β → Prop} {p : PostCommit G α} {f : α → PostCommit G β} (h : Yields o P p) (h' : ∀ a, P a → Yields o Q (f a)) :
    Yields o Q (p.bind f) := by
  induction p with
  | done a => exact h' _ h
  | fail => trivial
  | send s k ih => exact fun r l => ih r l (h r l)
  | ask y k ih => exact ih _ h
/-- The pool has the key, its matrix, and the public parts that the transcript d and the outputs give. -/
def PoolOf (o : Oracles) (d : Transcript G) (key : KeyInfo) (told : ℕ → Option (ℕ → Moulin.Fp)) (p : ReadyBatch) : Prop := p.key = key ∧ p.A = o (.a key.rho) ∧
  p.image = fun τ => (told τ).map fun y (k : Fin (6 * 256)) => ((d.reply 4).word (1536 * τ + k)).2 + Common.image (o (.a key.rho)) (rounded d.task y 0) k
theorem yields_load (d : Transcript G) (i key told) :
    Yields o (fun b => ∀ p ∈ b, PoolOf o d key told p) (some <$> openMaskedKey d.task i key (d.reply 4).word told) :=
  Yields.bind (P := PoolOf o d key told) (Yields.bind (Yields.any _) fun _ _ => ⟨rfl, rfl, rfl⟩) fun _ h _ e => by cases e; exact h
/-- The steps of party i follow the common parts. -/
def Came (o : Oracles) (t : Task G) (i : Party G) (H : Hist G) (m : Memory G) : Prop :=
  (m.phases 0 = none → ∀ a ∈ m.batch, ∀ k ∈ a.wait, ∀ y ∈ a.log.head?, (t.plan.party t i).after a.transcript.gots = .send y.1 k) ∧
  ∀ c ∈ m.phases 0, lockAt t ≤ H.length ∧ ∃ a ∈ m.batch, a.transcript = ⟨t, (H.map Prod.fst).drop (H.length - lockAt t) ++ [({} : Broadcast G)]⟩ ∧
    ∃ κ S key n, (t.plan.party t i).after a.transcript.gots = .done κ ∧ t.afterCommit = .batch S key n ∧
      (∀ k ∈ c.wait, ∀ r l, Yields o (fun b => ∀ p ∈ b, PoolOf o a.transcript.afterCommit key κ.revealed p) (k r l)) ∧
      ∀ b ∈ c.result, ∀ p ∈ b, PoolOf o a.transcript.afterCommit key κ.revealed p
theorem came (ad : Admits x.i (mine recs x.i) t) (H : Hist G) : Came (ora g) t x.i H (batchAt D g K recs t x H).2 := by
  obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
  induction H with
  | nil =>
    have e : batchAt D g K recs t x [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem, sh⟩)
    obtain ⟨K₀, h₀⟩ : ∃ K₀, t.plan.party t x.i = .send {} K₀ := ⟨_, rfl⟩
    have af : (t.plan.party t x.i).after (begun (streams g K x.i x.rid) t x.i).transcript.gots = second t x.i := by
      rw [second, h₀]; exact PartySteps.after_nil _
    rw [e]
    refine ⟨fun _ a ha k hk y hy => ?_, nofun⟩
    cases ha
    generalize second t x.i = p at af hk hy
    cases p with
    | send s k' => cases hk; cases hy; exact af
    | _ => cases hk
  | cons e H ih =>
    obtain ⟨r, h⟩ := e
    by_cases q : r.request.1 ≠ []
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_pos q]; exact ⟨fun _ => nofun, nofun⟩
    have st := (stage_at (D := D) (g := g) (K := K) ad H).2
    rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q]
    generalize batchAt D g K recs t x H = y at ih st
    have cut (u : lockAt t ≤ H.length) : (((r, h) :: H).map Prod.fst).drop (((r, h) :: H).length - lockAt t) = (H.map Prod.fst).drop (H.length - lockAt t) := by
      rw [List.length_cons, Nat.succ_sub u, List.map_cons, List.drop_succ_cons]
    rcases st with ⟨len, p₀, a, s, k, ba, tr, w, hd, -, al, -⟩ | ⟨len, sg, bs, c, s, k, p₀, tr, res, w, hd, -, al⟩ | st
    · simp only [calm, eval_reply, ba, if_neg q, p₀, if_true, eval_before]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · exact ⟨fun _ _ v => by cases v; nofun, fun _ v => by cases p₀.symm.trans v⟩
      have al' := al.2 r (if s.spread then h false else r.list)
      let a' := tookEarly x.i (coinsAt g t x H r) a r h
      have tr' : a'.transcript = ⟨t, ((r, h) :: H).map Prod.fst ++ [({} : Broadcast G)]⟩ := by simp only [a', tookEarly, tr]; rfl
      have af : (t.plan.party t x.i).after a'.transcript.gots = k r (if s.spread then h false else r.list) := by
        have : a'.transcript.gots = a.transcript.gots ++ [(r, r.list)] := by simp [a', tookEarly, Transcript.gots]
        rw [this, PartySteps.after_append, ih.1 p₀ a ba k w _ hd, al.1.1.1.2.2.1]; exact PartySteps.after_nil _
      generalize k r _ = p at al' af
      cases p with
      | ask z => exact z.elim
      | fail => exact ⟨fun _ _ v => by cases v; nofun, fun _ v => by cases p₀.symm.trans v⟩
      | send s' k' => exact ⟨fun _ _ v _ v' _ v'' => by cases v; cases v'; cases v''; exact af, fun _ v => by cases p₀.symm.trans v⟩
      | done z =>
        have len' : H.length + 1 = lockAt t := by have := al'.1; omega
        obtain ⟨S', n', ac⟩ : ∃ S' n', t.afterCommit = .batch S' key n' := by subst bt; rcases n with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
        have af' : a'.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t, tr', ac]
        have ld := (yields_load (o := ora g) a'.transcript.afterCommit x.i key z.revealed).run
        simp only [onEarly]
        rw [commit_batch af', loading, asked_run]
        refine ⟨fun v => by simp at v, fun c hc => ⟨len'.ge, a', rfl, by rw [tr', List.length_cons, len', Nat.sub_self, List.drop_zero], z, S', key, n', af, ac, ?_⟩⟩
        simp only [update_self, Option.mem_def, Option.some.injEq] at hc
        subst hc
        generalize PartySteps.run (ora g) _ = p at ld
        cases p with
        | send s' k' => exact ⟨fun _ v => by cases v; exact ld, nofun⟩
        | done b => exact ⟨nofun, fun _ v => by cases v; exact ld⟩
        | _ => exact ⟨nofun, nofun⟩
    · obtain ⟨-, a, ba, ta, κ, S', key', n', af, ac, yl, -⟩ := ih.2 c p₀
      simp only [calm, eval_reply, Option.mem_def.1 ba, if_neg q, p₀, eval_after]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      all_goals refine ⟨fun v => by simp at v, fun c' hc => ⟨len.trans (Nat.le_succ _), a, rfl, by rw [cut len]; exact ta, κ, S', key', n', af, ac, ?_⟩⟩
      all_goals simp only [update_self, Option.mem_def, Option.some.injEq] at hc
      all_goals subst hc
      · exact ⟨nofun, fun _ v => by cases res.symm.trans v⟩
      have ld := (yl k w r (if s.spread then h false else r.list)).run
      rw [asked_run]
      generalize PartySteps.run (ora g) _ = p at ld
      cases p with
      | send s' k' => exact ⟨fun _ v => by cases v; exact ld, fun _ v => by cases res.symm.trans v⟩
      | done b => exact ⟨nofun, fun _ v => by cases v; exact ld⟩
      | _ => exact ⟨nofun, fun _ v => by cases res.symm.trans v⟩
    · rw [calm, rests st]
      exact ⟨ih.1, fun c hc => let ⟨len, a, ba, ta, rest⟩ := ih.2 c hc; ⟨len.trans (Nat.le_succ _), a, ba, by rw [cut len]; exact ta, rest⟩⟩
/-- All signers end with the same outputs. -/
theorem same_outputs (hG : G.Ok) (ok : t.Ok) (bt : Batched t) {d : Transcript G} (len : d.past.length = lockAt t + 1) {i j κ κ'} (hi : i ∈ t.signers) (hj : j ∈ t.signers)
    (u : (t.plan.party t i).after d.gots = .done κ) (u' : (t.plan.party t j).after d.gots = .done κ') : κ' = κ := by
  obtain ⟨l, r, e⟩ := (List.eq_nil_or_concat' d.past.reverse).resolve_left fun z => by simp [List.reverse_eq_nil_iff.1 z] at len
  have ll : l.length = lock t := by
    have := congrArg List.length e
    rw [List.length_reverse, len, List.length_append] at this
    exact (Nat.succ.inj this).symm
  have ge : d.gots = Packed.heardOf (l ++ [r]) := by rw [← e]; rfl
  rw [ge] at u u'
  obtain ⟨E, k, ej, -, -, dj⟩ := Identify.Sure.lock_step hG ⟨ok, bt⟩ ll hi u (signers_sub hj)
  rw [show Packed.heardOf (l ++ [r]) = Packed.heardOf l ++ [(r, r.list)] by simp [Packed.heardOf], PartySteps.after_append, ej, PartySteps.after_fly_cons,
    PartySteps.after_nil, dj hj] at u'
  exact (PartySteps.done.inj u').symm
namespace Both
variable {w : Both D} {j : Party G} {v₀ th : Dig} {ts : List ℕ} {msg : Bytes} {b : Phase G}
/-- What a party that was ready holds. -/
theorem Began.pool (h : w.Began j v₀ t x th H b ts msg) : let d : Transcript G := ⟨t, (H.map Prod.fst).drop 2 ++ [({} : Broadcast G)]⟩
    d.past.length = lockAt t + 1 ∧ (∃ a ∈ (w.A t x H).2.batch, a.transcript = d) ∧ b.transcript = ⟨t.afterCommit, (H.map Prod.fst).take 2 ++ d.afterCommit.past⟩ ∧
    ∃ κ S key n, (t.plan.party t j).after d.gots = .done κ ∧ t.afterCommit = .batch S key n ∧ ∀ p ∈ b.result.join, PoolOf (ora w.g) d.afterCommit key κ.revealed p := by
  intro d
  obtain ⟨-, -, -, e, H₀, rfl, -, len⟩ := h.shape
  have ad := h.1.admit
  have len' : (e :: H₀).length = lockAt t + 2 := len
  obtain ⟨-, a, ba, ta, κ, S, key, n, af, ac, -, rs⟩ := (came (D := D) (g := w.g) (K := w.K) ad (e :: H₀)).2 b h.2.2.2.2.1
  rw [len', Nat.add_sub_cancel_left] at ta
  obtain ⟨-, -, -, c, pool, p₀, tr, -⟩ := ready_cases ad h.2.2.2.2.2.1
  cases p₀.symm.trans h.2.2.2.2.1
  rw [ta, h.1.1] at af; rw [ta] at rs
  refine ⟨by simp only [d, List.length_append, List.length_drop, List.length_map, len', List.length_singleton]; omega, ⟨a, ba, ta⟩, ?_, κ, S, key, n, af, ac,
    fun p hp => ?_⟩
  · rw [tr, len', Nat.sub_self, List.drop_zero, script, List.length_map, len', if_neg (by omega), Nat.add_sub_cancel_left]
    simp only [Transcript.after_t, d]
  · exact rs _ (Option.join_eq_some_iff.1 hp) p rfl
end Both
end MoulinMajority.Sealed.Core
