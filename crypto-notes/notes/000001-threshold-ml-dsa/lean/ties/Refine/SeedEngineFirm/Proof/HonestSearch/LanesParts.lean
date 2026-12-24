import Refine.SeedEngineFirm.Proof.HonestSearch.Frozen
import Refine.SeedEngineFirm.Proof.Dispute.Cache
/-! # What stands once stays, and the parts of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Dispute (GivenOnce)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys} {m m' m'' : Mem} {A : ℕ → Prop}

theorem _root_.Refine.SeedEngineFirm.Dispute.GivenOnce.reached (h : GivenOnce aes x) : Member.Reached aes x := by
  induction h with
  | start k c s q held P coins x out a b c' d e => exact .start k c s q held P coins x out a b c' d e
  | take x k reply a _ e t ih => exact .take x k reply a ih e t
  | send x k a _ e t ih => exact .send x k a ih e t
  | settle x _ ih => exact .settle x ih
  | close x _ ih => exact .close x ih
  | openBatch x _ ih => exact .openBatch x ih
  | gift x y _ g _ _ _ ih => exact .gift x y ih g
/-- A wire that is no mask, and the wire and the reply of a mask. -/
theorem unmasked {w : ℕ} (n : ∀ p < P.steps.val.length, ∀ a ∈ moves (step P p), a.1.val ≠ w) : Dispute.maskOf P w = none := by
  rw [Dispute.maskOf, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  intro z hz e
  obtain ⟨q, hq, c, hc, _, -, rfl⟩ := mem_given.1 hz
  exact n q hq c hc (of_decide_eq_true e)
theorem mask_move {w a} (e : Dispute.maskOf P w = some a) : ∃ p < P.steps.val.length, ∃ c ∈ moves (step P p), ∃ u ∈ (step P p).public,
    w = c.1.val ∧ a = (c.2.val, u.val) := by
  obtain ⟨p, hp, c, hc, u, hu, t⟩ := mem_given.1 (Dispute.maskOf_mem e)
  exact ⟨p, hp, c, hc, u, hu, (Prod.mk.inj t).1, (Prod.mk.inj t).2⟩
theorem move_mask (h : FirmOk P) {p} (hp : p < P.steps.val.length) {c} (hc : c ∈ moves (step P p)) {u} (hu : u ∈ (step P p).public) :
    Dispute.maskOf P c.1.val = some (c.2.val, u.val) := by
  have F := flows h
  cases e : Dispute.maskOf P c.1.val with
  | none =>
    rw [Dispute.maskOf, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at e
    exact absurd (by simp) (e _ (mem_given.2 ⟨p, hp, c, hc, u, hu, rfl⟩))
  | some z =>
    obtain ⟨q, hq, c', hc', u', hu', e3, rfl⟩ := mask_move e
    obtain rfl := F.once p hp q hq c hc c' hc' e3
    obtain rfl : c = c' := List.inj_on_of_nodup_map (F.nodup p hp) hc hc' (UScalar.eq_of_val_eq e3)
    rw [Option.mem_unique hu hu']
theorem op_unmasked (h : FirmOk P) {w} (n : (node P w).op = .Shown ∨ (node P w).op = .Given) : Dispute.maskOf P w = none :=
  unmasked fun p hp a ha e => n.elim (fun t => ((flows h).mask_op hp ha).1 (e ▸ t)) fun t => ((flows h).mask_op hp ha).2 (e ▸ t)
theorem mask_kind (h : FirmOk P) (b : P.run = false) {p} (hp : p < P.steps.val.length) {a} (ha : a ∈ moves (step P p)) :
    Batch.Proof.Safe.IsDrawn P a.1.val ∨ ∃ c, (node P a.1.val).op = .Low c := by
  have F := (batch_of h b).flow
  rcases mem_moves.1 ha with t | t
  · exact (F.masks p hp _ t.1).1.imp drawn_of (·.1)
  · exact .inl (drawn_of (F.also.2 _ (step_mem hp) a t.2.2))
/-- What is there stays, or has moved into its wire with the reply. -/
def Lasts (P : Plan) (m m' : Mem) : Prop := (∀ w, (m.points w).There → m'.points w = m.points w ∨ ∃ a ∈ Dispute.maskOf P w,
  m'.points a.1 = (m.points w).add (m'.publics a.2) ∧ (m'.points a.1).There ∧ (m'.publics a.2).There) ∧
  ∀ u, (m.publics u).There → m'.publics u = m.publics u
theorem Lasts.refl : Lasts P m m := ⟨fun _ _ => .inl rfl, fun _ _ => rfl⟩
theorem Lasts.same (h : Lasts P m m') {w} (n : Dispute.maskOf P w = none) (t : (m.points w).There) : m'.points w = m.points w :=
  (h.1 w t).resolve_right fun ⟨_, e, _⟩ => by simp [n] at e
theorem Lasts.trans (f : FirmOk P) (h : Lasts P m m') (g : Lasts P m' m'') : Lasts P m m'' := by
  refine ⟨fun w t => ?_, fun u t => (g.2 u (h.2 u t ▸ t)).trans (h.2 u t)⟩
  rcases h.1 w t with e | ⟨a, ha, e1, e2, e3⟩
  · rw [← e]; exact g.1 w (e ▸ t)
  · obtain ⟨p, hp, c, hc, u, -, -, rfl⟩ := mask_move ha
    have s := g.same (op_unmasked f (.inl ((flows f).wires p hp c hc).2.2.1)) e2
    exact .inr ⟨_, ha, by rw [s, g.2 _ e3, e1], s ▸ e2, g.2 _ e3 ▸ e3⟩
theorem Writes.lasts (h : Writes A m m') (n : ∀ w, A w → ¬ (m.points w).There) : Lasts P m m' :=
  ⟨fun w t => .inl (h.1 w fun a => n w a t), fun _ _ => by rw [h.2]⟩
theorem Lasts.reply (h : Lasts P m m') {p} (t : (replyAt P m p).There) : replyAt P m' p = replyAt P m p := by
  unfold replyAt at *
  cases e : (step P p).public <;> rw [e] at t
  exacts [rfl, h.2 _ t]

/-! ## The parts of a round -/
theorem engine_parts {y z : Party} (C : Core y) (e : y.prepare = .ok (.ok (), z)) : ∃ a, y.form.linkStep = .ok (.ok (), a) ∧
    z.mem.points = a.mem.points ∧ z.mem.publics = a.mem.publics ∧ z.link = a.link ∧ z.waiting = y.form.waiting := by
  obtain ⟨-, p, -, cl, co⟩ := C
  unfold Party.prepare at e
  split at e
  · cases halts_pure.1 e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_pos (by exact p)] at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  have keep : a.2.waiting = y.form.waiting ∧ a.2.coins = none := by
    unfold Party.linkStep at e1
    split at e1
    · cases e1; exact ⟨rfl, co⟩
    split at e1
    · obtain rfl := halts_pure.1 (need_bind.1 e1).2; split <;> exact ⟨rfl, co⟩
    split at e1
    · obtain ⟨b, -, e1⟩ := draws_bind.1 (need_bind.1 e1).2; obtain rfl := halts_pure.1 e1; exact ⟨rfl, co⟩
    split at e1
    · obtain rfl := halts_pure.1 (need_bind.1 e1).2; exact ⟨rfl, co⟩
    · cases e1; exact ⟨rfl, co⟩
  split at e
  · next n => cases halts_pure.1 e; exact absurd rfl n
  rename_i n
  split at e
  · cases halts_pure.1 e
  rw [show a.2.weighRows = pure a.2 by simp only [Party.weighRows, keep.2], ite_self] at e
  obtain ⟨u, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e2
  cases halts_pure.1 (need_bind.1 e).2
  exact ⟨a.2, by rw [e1, ← not_not.1 n], rfl, rfl, rfl, keep.1⟩
theorem prepare_parts (C : Core x.toParty) (T : AllTyped x.plan x.works) (A : At x x.done x.done) {z} (e : x.prepare = .ok (.ok (), z)) :
    ∃ a, x.toParty.form.linkStep = .ok (.ok (), a) ∧ z.mem.points = a.mem.points ∧ z.mem.publics = a.mem.publics ∧ z.link = a.link ∧
      z.waiting = x.toParty.form.waiting := by
  unfold Member.prepare at e
  obtain ⟨⟨r, y⟩, e1, e⟩ := halts_bind.1 e
  obtain ⟨m, w, o, st, rfl, -⟩ := (engine_fine C fun _ => ⟨A.mems, A.waits, A.links⟩).2 _ e1
  dsimp only at e
  split at e
  · rename_i n; cases halts_pure.1 e; exact absurd rfl n
  rename_i n
  obtain rfl := not_not.1 n
  obtain ⟨a, q, g1, g2, g3⟩ := engine_parts C e1
  obtain ⟨y, e2, e⟩ := halts_bind.1 e
  obtain ⟨⟨l, rfl, -⟩, -⟩ := weighs_ok (x := { x with mem := m, waiting := w, link := o, stage := st }) T e2
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  have := ok_loop _ _ (fun _ c => c.points = m.points ∧ c.publics = m.publics) m ⟨rfl, rfl⟩
    (fun _ _ _ _ _ _ g e => ⟨(handIn_writes e).1.trans g.1, (handIn_writes e).2.trans g.2⟩) e3
  exact ⟨a, q, this.1.trans g1, this.2.trans g2, g3⟩
theorem round_link (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (T : AllTyped x.plan x.works) {out}
    (e : x.round aes k = .ok (.ok out, y)) : ∃ a, x.toParty.form.linkStep = .ok (.ok (), a) ∧ y.link = a.link ∧ y.waiting = x.toParty.form.waiting ∧
      Writes (fun w => (commitIn x.plan (x.done + 1)).isSome ∧ DrawnFrom x.plan w .Blind) a.mem y.mem := by
  obtain ⟨s, -⟩ := round_ok G n b T e
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have A := ((G.2 ns).2.2 ph).2.1 s
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_neg (by simp [s])] at e
  obtain ⟨⟨r, z⟩, e1, e⟩ := halts_bind.1 e
  cases r with
  | error _ => cases halts_pure.1 e
  | ok u =>
  obtain ⟨a, q, p1, p2, p3, p4⟩ := prepare_parts G.1 T A e1
  obtain ⟨m, w, o, st, l, rfl, -⟩ := prepare_ok G.1 A T e1
  obtain ⟨⟨r, z⟩, e2, e⟩ := halts_bind.1 e
  have g2 : z.mem.points = m.points ∧ z.mem.publics = m.publics := by
    unfold Member.vectors at e2
    replace e2 := (need_bind.1 e2).2
    dsimp only at e2
    split at e2 <;> cases halts_pure.1 e2 <;> exact ⟨rfl, rfl⟩
  obtain ⟨m2, ls, rfl, -⟩ := vectors_ok e2
  cases r with
  | error _ => cases halts_pure.1 e
  | ok v =>
  obtain ⟨⟨r, z⟩, e3, e⟩ := halts_bind.1 e
  have g3 := tail_writes (by exact b) e3
  obtain ⟨m3, l3, t, rfl, -⟩ := tail_ok e3
  cases r with
  | error _ => cases halts_pure.1 e
  | ok rest =>
  have e := halts_pure.1 e
  rw [if_neg fun c => (batch_of G.1.1 b).alone.1 c.2] at e
  cases e
  exact ⟨a, q, p3, p4, Writes.trans ⟨fun w _ => congrFun (g2.1.trans p1) w, g2.2.trans p2⟩ g3⟩
/-- The link after a reply, and what the reply has left. -/
theorem taken_parts (G : Good x) (n : x.now = .Working) {reply a} (e : x.taken reply = .ok a) (go : a.1 = .ok () ∨ a.2.phase ≠ x.phase) :
    (∃ c s, Mems x.plan x.me (x.afterPlaces reply) (x.done + 1) c s) ∧
    ({ x.toParty with mem := x.afterPlaces reply, g := a.2.g, done := x.done + 1, stage := .Ready } : Party).weigh = .ok a.2.link := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have h := G.1.1
  unfold Member.taken at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e; simp at go
  rename_i s
  obtain ⟨d, M, wa, L, -⟩ := ((G.2 ns).2.2 ph).2.2 (not_not.1 s)
  split at e
  · cases halts_pure.1 e; simp at go
  split at e
  · cases halts_pure.1 e; simp at go
  rename_i ok
  refine ⟨⟨_, _, M.read h (after_read h d ok M.shaped fun w => masks_there M wa h)⟩, ?_⟩
  generalize digest _ _ = g at e
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  obtain ⟨o, e1, e⟩ := halts_bind.1 e
  generalize hy : Member.takeTail _ _ _ = z at e
  obtain ⟨t, p, f, ez, -⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
  obtain ⟨res, y⟩ := z
  dsimp only at ez e
  subst ez
  split at e
  · cases halts_pure.1 e; exact e1
  obtain ⟨⟨b, l⟩, -, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  exact e1

end Refine.SeedEngineFirm.Proof.Bridge
