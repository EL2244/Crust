import Refine.SeedEngineFirm.Proof.HonestSearch.Tracks
/-! # The steps of one message of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys}
variable {u v : Member}

theorem rings_apart (h : FirmOk P) {c i j} (a : IsRing P (c, i)) (b : IsRing P (c, j)) (e : (testAt P c i).ring = (testAt P c j).ring) : i = j := by
  have nd : (ringsOf P c).Nodup := (tally_ok h a.1).rings.2.nodup (by simp)
  have at' {i} (r : IsRing P (c, i)) : (ringsOf P c)[i]'r.2 = (testAt P c i).ring := by
    rw [testAt, bang (by simpa [ringsOf] using r.2)]; exact List.getElem_map _
  exact (nd.getElem_inj_iff (hi := a.2) (hj := b.2)).1 (by rw [at' a, at' b, e])
theorem lasts_nodup {c t} (T : TestIn P c t) : (t.lasts.val.map (·.slot)).Nodup := by
  rcases T.rules with O | O | O | ⟨-, O⟩ <;> exact List.pairwise_map.2 ((List.pairwise_map.1 O.lasts.1).imp fun n e => by rw [e] at n; omega)
/-- After the steps before a message, the claims are tracked and have handed in their values. -/
theorem prepare_track (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (s : x.stage = .Ready) (q : Queued x.plan x.waiting)
    (T : Tracks x) (e : x.prepare = .ok (.ok (), u)) : Tracks u ∧ (∀ w ∈ u.works, ∀ p y, Hands u u.mem w p y → u.mem.handed p = y) ∧
      Works x.plan u.works x.done (Open x.plan (x.done + 1) x.done) ∧ u.link.map (·.weights) = x.link.map (·.weights) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have A := ((G.2 ns).2.2 ph).2.1 s
  have h := G.1.1
  have one := (batch_tally h b).1
  unfold Member.prepare at e
  obtain ⟨⟨r, y⟩, e1, e⟩ := halts_bind.1 e
  obtain ⟨m, w, o, st, rfl, fine⟩ := (engine_fine G.1 fun _ => ⟨A.mems, A.waits, A.links⟩).2 _ e1
  dsimp only at e fine
  split at e
  · rename_i n; cases halts_pure.1 e; exact absurd rfl n
  rename_i n
  obtain rfl := not_not.1 n
  obtain ⟨g, -⟩ := engine_writes G.1 e1
  have lk := engine_weights G.1 e1
  have T1 : Tracks { x with mem := m, waiting := w, link := o, stage := st } := fun a ha => by
    obtain ⟨r, op, -⟩ := A.works.has ha
    obtain ⟨l1, l2⟩ := Works.bounds h A.works ha op.le
    exact (chain_still h b r (still_later b (fun w n => g.1 w fun t => n (fresh_later h q le_rfl t)) fun _ _ _ _ => congrFun g.2 _) op l1 l2
      fun _ _ => rfl).symm.trans (T a ha)
  obtain ⟨y, e2, e⟩ := halts_bind.1 e
  obtain ⟨l, rfl, D⟩ := (weighs_fine (x := { x with mem := m, waiting := w, link := o, stage := st }) h (fine rfl).2.2.1 (fine rfl).2.2.2.1 A.works).2 _ e2
  obtain ⟨_, el, T2⟩ := weighs_track T1 e2
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  have := ok_loop _ _ (fun l' c => (c.points = m.points ∧ c.publics = m.publics) ∧ ∀ a ∈ l', ∀ p y,
      Hands { x with mem := m, waiting := w, link := o, stage := st, works := l } m a p y → c.handed p = y) m ⟨⟨rfl, rfl⟩, nofun⟩
    (fun l1 a l2 el c c' ⟨i1, i2⟩ e => ?_) e3
  · refine ⟨fun a ha => ?_, fun a ha p y k => this.2 a ha p y ?_, D, lk⟩
    · obtain ⟨r, op, -⟩ := D.has ha
      obtain ⟨l1, l2⟩ := Works.bounds h D ha (Nat.le_of_lt_succ op)
      exact (chain_still h b r (c := x.done + 1) ⟨fun w _ _ => congrFun this.1.1 w, fun _ _ _ _ _ => congrFun this.1.2 _⟩ op l1 l2
        fun _ _ => rfl).symm.trans (T2 a ha)
    · have v (σ : Spread) : (∀ t l j, σ.values x.plan t m' l j = σ.values x.plan t m l j) ∧ ∀ s, σ.left x.plan m' s = σ.left x.plan m s := by
        rcases σ with y | y | y | ⟨n, y⟩ <;> simp only [Spread.values, Slots.values, Spread.left, Slots.left, this.1.1, implies_true, and_self]
      simpa only [Hands, (v _).1, (v _).2] using k
  have ma : a ∈ l := by simp [show l = _ from el]
  have ra := (D.has ma).1
  obtain ⟨k1, k2, -⟩ := handIn_hands (ra.test h) (lasts_nodup (ra.test h)) i1.1 e
  refine ⟨⟨(handIn_writes e).1.trans i1.1, (handIn_writes e).2.trans i1.2⟩, fun z hz p y k => ?_⟩
  rcases List.mem_append.1 hz with hz | hz
  swap; · exact k2 p y (List.mem_singleton.1 hz ▸ k)
  have mz : z ∈ l := by simp [show l = _ from el, hz]
  have rz := (D.has mz).1
  refine (k1 p fun own => ?_).trans (i2 z hz p y k)
  have ring : (step x.plan p).ring = (testAt x.plan z.check z.ring).ring := by
    rcases k with ⟨lt, -, rfl, -⟩ | ⟨c, hc, -, -, rfl, -⟩
    exacts [((rz.test h).levels _ ((test_facts (rz.test h)).2.1 ▸ lt)).1.1.2.2.1, ((rz.test h).lasts c hc).1.1.2.2.1]
  have c0 : z.check = a.check := by have := rz.1; have := ra.1; simp only [key] at *; omega
  have nd := D.nodup
  rw [show l = _ from el, List.map_append, List.nodup_append] at nd
  refine nd.2.2 _ (List.mem_map_of_mem hz) (key a) (by simp) (Prod.ext c0 (rings_apart h (c := a.check) (c0 ▸ rz) ra ?_))
  exact (c0 ▸ ring).symm.trans own
/-- The three parts of a message. -/
theorem round_parts (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) {out} (e : x.round aes k = .ok (.ok out, y)) :
    x.stage = .Ready ∧ ∃ u v t body rest, x.prepare = .ok (.ok (), u) ∧ u.vectors (x.words aes k (x.done + 1)) = .ok (.ok body, v) ∧
      v.tail aes k (x.done + 1) (x.words aes k (x.done + 1)) = .ok (.ok rest, t) ∧ out = body ++ rest ∧
      y = { t with stage := .Sent, sent := t.sent ++ [out] } := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  rw [if_neg ((G.2 ns).2.2 ph).1] at e
  obtain ⟨⟨_ | _, u⟩, e1, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨eo, ez⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain rfl := Except.ok.inj eo
  rw [if_neg fun c => (batch_of G.1.1 b).alone.1 c.2] at ez
  refine ⟨by_contra fun c => ?_, u, v, t, body, rest, e1, e2, e3, rfl, ez.symm⟩
  unfold Member.prepare Party.prepare at e1
  rw [if_pos c] at e1
  cases halts_pure.1 e1
theorem vectors_keeps {w a} (e : x.vectors w = .ok a) : ∃ h st l, a.2 = { x with mem.handed := h, mem.stars := st, lists := l } := by
  unfold Member.vectors at e
  replace e := (need_bind.1 e).2
  dsimp only at e
  split at e <;> cases halts_pure.1 e <;> exact ⟨_, _, _, rfl⟩
theorem round_track (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (q : Queued x.plan x.waiting) (A : AllTyped x.plan x.works)
    (T : Tracks x) {out} (e : x.round aes k = .ok (.ok out, y)) : Tracks y ∧ y.link.map (·.weights) = x.link.map (·.weights) := by
  obtain ⟨s, u, v, t, body, rest, e1, e2, e3, -, rfl⟩ := round_parts G n b e
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨T1, -, D, lk⟩ := prepare_track G n b s q T e1
  obtain ⟨m, w, o, st, l, rfl, -⟩ := prepare_ok G.1 (((G.2 ns).2.2 ph).2.1 s) A e1
  obtain ⟨h, st', ls, rfl⟩ := vectors_keeps e2
  have g := tail_writes (by exact b) e3
  obtain ⟨m3, l3, t, rfl, -, sub, -⟩ := tail_ok e3
  refine ⟨fun a ha => ?_, lk⟩
  obtain ⟨r, op, -⟩ := D.has (sub a ha)
  obtain ⟨l1, l2⟩ := Works.bounds G.1.1 D (sub a ha) (Nat.le_of_lt_succ op)
  exact (chain_still (m := m) G.1.1 b r (c := x.done + 1) ⟨fun w f _ => g.1 w fun t => free_blind b f t.2, fun _ _ _ _ _ => congrFun g.2 _⟩
    op l1 l2 fun _ _ => rfl).symm.trans (T1 a (sub a ha))

end Refine.SeedEngineFirm.Proof.Bridge
