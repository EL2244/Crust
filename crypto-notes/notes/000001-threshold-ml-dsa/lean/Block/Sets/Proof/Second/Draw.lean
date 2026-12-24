import Block.Proof.Second.Draw
import Block.Sets.Statement
import Block.Sets.Proof.Second.Named
/-! # The draw of a session starts it at the core -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said}

/-- The share that the task reads is kept at the core, under the core's key. -/
def Joint.Reads (s : Said) (J : Joint) (t : Task) : Prop := ∀ old h, (∃ S c, t = .reshare old h S c) ∨ (∃ S k, t = .batch old h S k) →
  s.lined h ∧ J.p.key = some h.key ∧ J.p.Kept old

/-- The facts on sessions after a draw. -/
theorem Joint.Inv.drew (F : J.Inv g bad Q s) {sid t N i new f} {n' : Memo} {p' : Public} {u' : Secrets}
    (nm : J.b.named sid = some (t, N)) (e : Apart J ⟨J.b.give i sid new f, n', J.B, p', u'⟩ sid) (reads : J.Reads s t)
    (pub : ∀ i j, (f i).pub = (f j).pub) (made : p'.made → J.p.made ∨ t.gen) (began : J.p.made ∨ (p'.keying sid).isSome → p'.made)
    (count : p'.count = J.p.count + (if t.receivers.isSome ∧ ¬ t.gen then 1 else 0, if t.receivers = none then 1 else 0))
    (coins : p'.coins = J.p.coins) :
    (⟨J.b.give i sid new f, n', J.B, p', u'⟩ : Joint).Started bad Q s := by
  have now : (⟨J.b.give i sid new f, n', J.B, p', u'⟩ : Joint).Drawn sid t := ⟨⟨N, nm⟩, by
    simp only [Prep.give, update_self, Option.isSome_some]⟩
  refine ⟨F.started.fit, fun x h => ?_, fun x f' h => ?_, F.started.one, F.started.made, fun h => ?_, fun x h => began ?_, ?_,
    fun x t' d o h c => ?_, fun x h => ?_, fun m hm => ?_, by rw [e.p.2.1, e.p.2.2.1]; exact F.started.opened, F.started.cap,
    coins.trans F.started.coins, F.started.tossed, fun x h => by rw [e.p.1]; exact F.started.joined x h⟩
  · by_cases c : x = sid
    · exact ⟨t, N, c ▸ nm⟩
    · exact F.started.drawn x (e.drawn x c ▸ h)
  · by_cases c : x = sid
    · subst c; cases (update_self ..).symm.trans h; exact pub
    · exact F.started.pub x f' ((e.drawn x c).symm.trans h)
  · rcases made h with h | h
    · obtain ⟨x, c, d⟩ := F.started.gen h; exact ⟨x, c, e.keeps d⟩
    · cases t with
      | keygen c => exact ⟨sid, c, now⟩
      | _ => cases h
  · by_cases c : x = sid
    · exact .inr (c ▸ h)
    · exact .inl (F.started.began x ((e.p.2.2.2 x c).1 ▸ h))
  · obtain ⟨R, Z, a, b1, b2, b3⟩ := F.started.room
    have me := (a sid t ⟨N, nm⟩).resolve_left (by rw [e.was]; nofun)
    refine ⟨R.erase sid, Z.erase sid, fun x t' h => ?_, ?_, ?_, b3⟩
    · by_cases c : x = sid
      · exact .inl (c ▸ now.2)
      · exact (a x t' h).imp (fun q => (e.drawn x c).symm ▸ q) (And.imp (fun q r => (q r).imp_right fun m => mem_erase.2 ⟨c, m⟩)
          fun q r => mem_erase.2 ⟨c, q r⟩)
    · show p'.count.1 + _ ≤ J.b.count.2.1
      rw [count, Prod.fst_add]
      split_ifs with c
      all_goals first
        | (have := card_erase_add_one ((me.1 c.1).resolve_left c.2); simp only; omega)
        | (have := card_erase_le (s := R) (a := sid); simp only; omega)
    · show p'.count.2 + _ ≤ J.b.count.2.2
      rw [count, Prod.snd_add]
      by_cases c : t.receivers = none
      · have := card_erase_add_one (me.2 c); simp only [if_pos c]; omega
      · have := card_erase_le (s := Z) (a := sid); simp only [if_neg c]; omega
  · have : s.lined h ∧ J.p.key = some h.key ∧ J.p.Kept o := by
      by_cases q : x = sid
      · subst q; exact reads o h (now.1.unique d.1 ▸ c)
      · exact F.started.old x t' (e.back' q d) o h c
    exact ⟨this.1, e.p.1.trans this.2.1, e.kept F o this.2.2⟩
  · have c : x ≠ sid := fun c => by subst c; have := now.2; rw [h] at this; cases this
    obtain ⟨a, b, d⟩ := F.started.fresh x ((e.drawn x c).symm.trans h)
    exact ⟨(e.p.2.2.2 x c).1.trans a, (e.p.2.2.2 x c).2.trans b, e.n.2.2.1 ▸ d⟩
  · obtain ⟨x, o, h, S, z, k, d, a⟩ := F.started.signed m (e.p.2.1 ▸ hm); exact ⟨x, o, h, S, z, k, e.keeps d, a⟩

/-- The two draws are the two parts of one, after which the facts hold. -/
def Drew (g : Table) (bad : ℕ → Prop) (Q : Caps) (s : Said) (J : Joint) (sid : ℕ) (t : Task) (N : Named) : Prop :=
  ∃ μ : PMF ((ℕ → Fetched) × Memo × Public × Secrets),
    srv g Q (Zero.draw bad sid t N J.n) (J.p, J.u) = μ.map (fun x => ((x.1, x.2.1), x.2.2)) ∧
    fixed g (draw bad sid t N J.u) = μ.map (fun x => (x.1, x.2.2.2)) ∧ ∀ x ∈ μ.support, ∀ i new,
      (⟨J.b.give i sid new x.1, x.2.1, J.B, x.2.2.1, x.2.2.2⟩ : Joint).Inv g bad Q s ∧
      Apart J ⟨J.b.give i sid new x.1, x.2.1, J.B, x.2.2.1, x.2.2.2⟩ sid

theorem drew_keying (F : J.Inv g bad Q s) {sid t N} (nm : J.b.named sid = some (t, N)) (was : J.b.drawn sid = none) (reads : J.Reads s t)
    (r : t.receivers.isSome) : Drew g bad Q s J sid t N := by
  have fr := F.started.fresh sid was
  have gen : t.old.isNone = t.gen := by cases t <;> first | rfl | cases r
  have st : J.p.Starts Q sid t.old := ⟨fr.1, by
    cases t with
    | keygen c =>
      refine Bool.eq_false_iff.2 fun m => ?_
      obtain ⟨x, c', d⟩ := F.started.gen m
      have := d.2; rw [F.started.one _ _ _ _ d.1 ⟨N, nm⟩, was] at this; cases this
    | reshare o h S c =>
      obtain ⟨R, Z, a, b1, -, b3, -⟩ := F.started.room
      have := card_pos.2 ⟨_, ((((a sid _ ⟨N, nm⟩).resolve_left (by rw [was]; nofun)).1 rfl).resolve_left nofun)⟩
      exact ⟨(reads o h (.inl ⟨_, _, rfl⟩)).2.2, by omega⟩
    | batch => cases r⟩
  let law := Keying.law (if t.gen then authOf J.u.s <$> unif Moulin.F else unif Auth)
  let first (x : Keying) : Val := (x.total J.u.s).first t.gen x.wide (t.old.elim 0 fun o => (J.u.keying o).M) + (x.total J.u.s).seed
  refine ⟨(extraLaw sid).bind fun e => law.map fun x => (deliver bad t N ⟨0, 0, 0, 0⟩ e,
    { J.n with first := update J.n.first sid (first x) }, J.p.start sid t.old, { J.u with keying := update J.u.keying sid x }), ?_, ?_, ?_⟩
  · have run : srv g Q (call (Core.Call.keying sid t.old)) (J.p, J.u) =
        law.map fun x => (some (first x), J.p.start sid t.old, { J.u with keying := update J.u.keying sid x }) := by
      erw [srv_call]
      simp only [Core.answer, if_pos st, fix_bind, fix_sample, fix_pure, gen]; rfl
    cases t <;> first | (cases r; done) | skip
    all_goals
      simp only [Zero.draw, srv_bind, srv_sample, srv_map, srv_pure, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      refine congrArg _ (funext fun e => ?_)
      simp only [Function.comp]
      erw [run]
      simp only [PMF.bind_map, PMF.map_comp]; rfl
  · cases t <;> first | (cases r; done) | skip
    all_goals simp only [draw, fix_bind, fix_sample, fix_pure, PMF.map_bind, PMF.map_comp]; rfl
  · intro y hy i new
    obtain ⟨e, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have ap : Apart J ⟨J.b.give i sid new (deliver bad t N ⟨0, 0, 0, 0⟩ e), { J.n with first := update J.n.first sid (first x) }, J.B,
        J.p.start sid t.old, { J.u with keying := update J.u.keying sid x }⟩ sid :=
      ⟨was, fun _ _ => id, fun _ _ => rfl, fun _ n => update_of_ne n .., rfl, rfl, fun _ n => ⟨update_of_ne n .., rfl, rfl⟩,
        ⟨rfl, rfl, rfl, fun _ n => update_of_ne n ..⟩, ⟨rfl, rfl, rfl, fun _ n => ⟨update_of_ne n .., rfl⟩⟩⟩
    refine ⟨ap.inv F (F.drew nm ap reads (fun _ _ => by rw [deliver_pub, deliver_pub]) (fun _ => ?_) (fun _ => rfl) ?_ rfl)
      (fun t' d _ => ?_) (fun _ _ _ _ d => ?_), ap⟩
    · cases t with
      | keygen => exact .inr rfl
      | reshare o h S c => obtain ⟨_, k⟩ := (reads o h (.inl ⟨_, _, rfl⟩)).2.2; exact .inl (F.started.began o (by rw [k]; rfl))
      | batch => cases r
    · cases t <;> first | (cases r; done) | simp [Public.start, Task.receivers, Task.gen, Task.old]
    · obtain rfl := d.1.unique (⟨N, nm⟩ : Joint.Named _ sid t)
      refine ⟨?_, .inl ⟨fr.2.2 2, fr.2.2 5, (update_self ..).trans (by rw [gen])⟩⟩
      cases t' with
      | keygen => simp only [truth, update_self, first]; rfl
      | reshare o h S c =>
        obtain ⟨_, k⟩ := (reads o h (.inl ⟨_, _, rfl⟩)).2.2
        have ne : o ≠ sid := fun q => by rw [q, fr.1] at k; cases k
        simp only [truth, update_self, first, Task.old, Option.getD, update_of_ne ne]; rfl
      | batch => cases r
    · obtain rfl := d.1.unique (⟨N, nm⟩ : Joint.Named _ sid t); cases r

theorem drew_batch (F : J.Inv g bad Q s) {sid old h S k N} (nm : J.b.named sid = some (.batch old h S k, N)) (was : J.b.drawn sid = none)
    (reads : J.Reads s (.batch old h S k)) : Drew g bad Q s J sid (.batch old h S k) N := by
  have fr := F.started.fresh sid was
  obtain ⟨-, key, kept⟩ := reads old h (.inr ⟨_, _, rfl⟩)
  have st : J.p.Batches Q sid old k := ⟨fr.2.1, kept, by
    obtain ⟨R, Z, a, -, b2, -, b4⟩ := F.started.room
    have := card_pos.2 ⟨_, ((a sid _ ⟨N, nm⟩).resolve_left (by rw [was]; nofun)).2 rfl⟩
    omega, by rw [F.started.coins]; exact F.started.tossed sid _ ⟨N, nm⟩⟩
  let t := Task.batch old h S k; let i₀ := t.lead bad; let A := g (.expandA h.key.1)
  let f (e : Extra) := deliver bad t N ⟨0, 0, 0, 0⟩ e
  let y (e : Extra) (x : Batch) (j : Slot) := ((setOf sid).attempt (x.tries j).x 0 0 (-(f e i₀).nonce (t.first i₀) j) (x.tries j).e).y
  let sent (e : Extra) (x : Batch) : Val := (x.total (row sid)).first (J.u.keying old).M fun j => packed A (y e x j)
  let p' : Public := { J.p.setBatch sid (old, k, fun j => pubDigits sid A (N.pub j), .started) with count := J.p.count + (0, 1) }
  let u' (e : Extra) (x : Batch) : Secrets := { J.u with batch := update J.u.batch sid x, y := update J.u.y sid (y e x) }
  let n' (e : Extra) (x : Batch) : Memo :=
    { J.n with first := update J.n.first sid (sent e x - Field.dw.of fun j => packed A (Sets.lifted sid (f e i₀) (t.first i₀) j)) }
  refine ⟨(extraLaw sid).bind fun e => (batchLaw sid k).map fun x => (f e, n' e x, p', u' e x), ?_, ?_, ?_⟩
  · have run e : srv g Q (call (Core.Call.batch sid old k (fun j => -(f e i₀).nonce (t.first i₀) j) fun j => pubDigits sid A (N.pub j))) (J.p, J.u) =
        (batchLaw sid k).map fun x => (some (sent e x), p', u' e x) := by
      erw [srv_call]
      simp only [Core.answer, if_pos st, fix_bind, fix_sample, fix_pure]
      refine congrArg _ (funext fun x => ?_)
      erw [fix_call, PMF.pure_bind]
      simp only [sent, y, p', u', A, Function.comp]
      rw [show J.p.key.getD default = h.key by rw [key]; rfl]
    simp only [Zero.draw, srv_bind, srv_sample, srv_pure, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun e => ?_)
    simp only [Function.comp]
    erw [srv_oracle, PMF.pure_bind, run, PMF.bind_bind]
    simp only [PMF.bind_map, PMF.pure_bind, Function.comp_def]; rfl
  · simp only [draw, fix_bind, fix_sample, fix_pure, PMF.map_bind, PMF.map_comp]; rfl
  · intro w hw i new
    obtain ⟨e, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    have ap : Apart J ⟨J.b.give i sid new (f e), n' e x, J.B, p', u' e x⟩ sid :=
      ⟨was, fun _ _ => id, fun _ _ => rfl, fun _ n => update_of_ne n .., rfl, rfl,
        fun _ n => ⟨rfl, update_of_ne n .., update_of_ne n ..⟩, ⟨rfl, rfl, rfl, fun _ n => update_of_ne n ..⟩,
        ⟨rfl, rfl, rfl, fun _ n => ⟨rfl, update_of_ne n ..⟩⟩⟩
    refine ⟨ap.inv F (F.drew nm ap reads (fun _ _ => by simp only [f, deliver_pub]) .inl
      (fun q => q.elim id (F.started.began sid)) (by simp [p', Task.receivers]) rfl) (fun t' d r => ?_) (fun o' h' S' k' d => ?_), ap⟩
    · obtain rfl := d.1.unique (⟨N, nm⟩ : Joint.Named _ sid t); cases r
    · cases d.1.unique (⟨N, nm⟩ : Joint.Named _ sid (.batch old h S k))
      have ld (a : Place) (e1 : a.sid = sid) (e2 : a.task = t) : lead bad (J.b.give i sid new (f e)) a = f e i₀ := by
        simp only [lead, Prep.give, e1, e2, update_self, Option.elim, i₀]
      refine ⟨?_, .inl ⟨fr.2.2 1, (update_self ..).trans ?_⟩⟩
      · simp only [truth, ld ⟨sid, .batch old h S k, none, []⟩ rfl rfl, n', u', update_self, sent, t, i₀, A]
        simp only [Task.old, Task.key, Option.getD]
      · unfold Joint.pub
        simp only [ld ⟨sid, .batch old h S k, none, []⟩ rfl rfl, f, deliver_pub]; rfl
theorem Joint.Inv.draw (F : J.Inv g bad Q s) {sid t N} (nm : J.b.named sid = some (t, N)) (was : J.b.drawn sid = none) (reads : J.Reads s t) :
    Drew g bad Q s J sid t N := by
  cases t with
  | batch => exact drew_batch F nm was reads
  | _ => exact drew_keying F nm was reads rfl
end Block.Sets.Middle.OnCore
