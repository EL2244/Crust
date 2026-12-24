import Refine.GlazeJoined.Proof.Rules.Once
import Refine.Glaze.Proof.Retry
/-! # The gates before a response -/
noncomputable section
namespace Refine.GlazeJoined.Rules
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest two pack)
open Glaze.Steering (challenge Admits)

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt this, Nat.zero_add, ih]
    congr 1; exact Fin.ext (by simp)
theorem unpackF_packF (x : List F) : unpackF x.length (packF x) = some x := by
  have lt (v : F) : v.val < Moulin.P := ZMod.val_lt v
  have := Glaze.unpack_pack 44 (x.map ZMod.val) fun v hv => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    exact (lt a).trans (by decide)
  rw [List.length_map] at this
  have all : ∀ v ∈ x.map ZMod.val, v < Moulin.P := fun v hv => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv; exact lt a
  simp only [unpackF, packF, this, Option.bind_eq_bind, Option.bind_some, guard, if_pos all, List.map_map]
  exact congrArg some (by simp [Function.comp_def])
theorem cut_flat {α : Type} (w : ℕ) (f : α × ℕ → Bytes) (l : List (α × ℕ)) (h : ∀ x ∈ l, (f x).length = w) (n k : ℕ) (hk : k < l.length) (hn : k < n) :
    (cut w n (l.flatMap f))[k]! = f l[k] := by
  rw [cut, getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_range]
  clear hn
  induction l generalizing k with
  | nil => cases hk
  | cons a l ih =>
    have e := h a List.mem_cons_self
    rw [List.flatMap_cons]
    cases k with
    | zero => rw [Nat.mul_zero, List.drop_zero, List.take_left' e]; rfl
    | succ k =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' e, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) k (by simpa using hk)]; rfl

/-- The request names block b of the pool r. -/
def Names (r : Ready) (b : ℕ) (m : Bytes) : Prop := m.take 12 = head (m.take 8) b ∧ m.take 8 = r.sid.take 8
theorem names {p : Pool} {r m b} (c : core p.ready = core r) (h : p.block m = .ok b) : Names r b m := by
  obtain ⟨l, e, s, -⟩ := block_ok h
  refine ⟨?_, s.trans (congrArg (·.sid.take 8) c)⟩
  have := le_number ((m.drop 8).take 4)
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega), ← e] at this
  rw [head, List.take_take, this, show 12 = 8 + 4 from rfl, List.take_add]; rfl

variable (Γ : Setting) (κ : Key) (r : Ready) (b : ℕ)
def content (M e : Bytes) : Bytes := digest cshake "glaze-joined/content" [r.last, r.toss, le 4 b, r.set.flatMap two, Γ.mu M, e]
/-- The reply to Commit holds the padded cells of the nonces whose first parts are y. -/
def Drew (y : List (List R)) (seed out : Bytes) : Prop := ∀ k < Γ.per, ∃ z f i, ∃ x ∈ κ.nonce z f i, y[k]! = x.1.y.take Γ.l ∧
  (cut Γ.cb Γ.per (out.drop 64))[k]! = padded cshake Γ (context r.sid κ.id b) seed k x.1.cells
/-- The first n calls of a trace. -/
def calls (t : Trace) (m u u' u'' π : Bytes) (n : ℕ) : List Event :=
  [(Call.commit m u, Except.ok t.committed), (.reveal t.reveal κ.group κ.set t.M, .ok t.seed), (.score t.score u', .ok t.scored),
    (.prove t.prove u'', .ok π)].take n
def Had (h : List Event) (t : Trace) (n : ℕ) : Prop := ∃ m u u' u'' π, (calls κ t m u u' u'' π n).Sublist h ∧
  ∀ x ∈ [m, t.reveal, t.score, t.prove].take n, Names r b x
def bd (t : Trace) : Bound := ⟨t.reveal.drop 12, content Γ r b t.M (t.reveal.drop 12), Γ.mu t.M⟩
/-- The gates of Prove. -/
def Called' (t : Trace) (c : Called) : Prop := ∃ sum path, Pool.readCall Γ t.prove = some (c.attempt, sum, path, c.seeds, c.scores) ∧ c.attempt < Γ.per ∧
  let each := cut Γ.secret r.set.length c.seeds; let place := r.set.idxOf κ.id
  c.ct = (cut Γ.hb Γ.per (t.score.drop 12))[c.attempt]! ++ zeros (64 - Γ.hb) ∧ c.content = content Γ r b t.M (t.reveal.drop 12) ∧
  bound cshake ((r.set.zip each).map fun (i, s) => padCommit cshake (context r.sid i b) s)
    (climb (sumNode cshake) (sumLeaf cshake r.sid b c.attempt sum) c.attempt path) = t.reveal.drop 12 ∧
  each[place]! = t.seed ∧ (∃ own ∈ unpackF Γ.per t.scored, c.scores[place]! = own[c.attempt]!) ∧ InWindow Γ c.scores ∧ Admits Γ.S (challenge Γ.S c.ct) ∧
  (∃ cells ∈ openSum cshake Γ.cells Γ.secret r.sid r.set b c.attempt sum c.seeds, ∃ y ∈ steer Γ.S Γ.file (Γ.mu t.M) cells Γ.signers, y.ct = c.ct) ∧
  ∃ z f i, ∃ x ∈ κ.nonce z f i, c.y = x.1.y.take Γ.l ∧
    (cut Γ.cb Γ.per (t.committed.drop 64))[c.attempt]! = padded cshake Γ (context r.sid κ.id b) t.seed c.attempt x.1.cells
/-- What the history holds for a block in each phase. -/
def Holds (h : List Event) : Phase → Prop
  | .committed x seed => ∃ t : Trace, Had κ r b h t 1 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed
  | .bound x seed d => ∃ t : Trace, Had κ r b h t 2 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed ∧ d = bd Γ r b t
  | .scored x seed d sc => ∃ t : Trace, Had κ r b h t 3 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed ∧ d = bd Γ r b t ∧
      sc.cts = hashes Γ t.score ∧ (sc.live = sc.cts.map fun ct => decide (Admits Γ.S (challenge Γ.S ct))) ∧ unpackF Γ.per t.scored = some sc.scores
  | .proved c => ∃ t : Trace, Had κ r b h t 4 ∧ Called' Γ κ r b t c
  | _ => True
variable {Γ κ r b}
theorem Had.more {h t n} (a : Had κ r b h t n) (e : Event) : Had κ r b (h ++ [e]) t n :=
  let ⟨m, u, u', u'', π, s, q⟩ := a; ⟨m, u, u', u'', π, s.trans (List.sublist_append_left ..), q⟩
theorem Holds.more {h x} (a : Holds Γ κ r b h x) (e : Event) : Holds Γ κ r b (h ++ [e]) x := by
  cases x <;> first | trivial | exact let ⟨t, a, q⟩ := a; ⟨t, a.more e, q⟩

/-- The pool r after the events h. -/
structure Kept (Γ : Setting) (κ : Key) (r : Ready) (h : List Event) (p : Pool) : Prop where
  (core : core p.ready = core r) (place : p.place = r.set.idxOf κ.id) (blocks : p.state.length = r.blocks)
  (phase : ∀ b, Holds Γ κ r b h p.state[b]!)
  (given : ∀ m z, (.answer m, .ok z) ∈ h →
    ∃ (t : Trace) (b : ℕ), t.answer = m ∧ t.response = z ∧ b < r.blocks ∧ m.take 8 = r.sid.take 8 ∧ t.In κ b h ∧ t.Gated Γ κ r b)
theorem Kept.next {h p e p'} (k : Kept Γ κ r h p) (s : Shape p e p')
    (new : ∀ b x, p'.state = p.state.set b x → b < p.state.length → e.reply = some (rank p.state[b]!, b) → Holds Γ κ r b (h ++ [e]) x)
    (last : ∀ m z, e = (.answer m, .ok z) → ∃ (t : Trace) (b : ℕ), t.answer = m ∧ t.response = z ∧ b < r.blocks ∧ m.take 8 = r.sid.take 8 ∧
      t.In κ b (h ++ [e]) ∧ t.Gated Γ κ r b) : Kept Γ κ r (h ++ [e]) p' := by
  obtain ⟨s1, s2, s3⟩ := s
  refine ⟨s1.trans k.core, s2.trans k.place, ?_, fun b => ?_, fun m z hm => (List.mem_append.1 hm).elim (fun hm => ?_) fun hm =>
    last m z (List.mem_singleton.1 hm).symm⟩
  · rcases s3 with ⟨u, -⟩ | ⟨d, u, -⟩ | ⟨d, -, x, u, -⟩ <;> rw [u] <;> simp [k.blocks]
  · rcases s3 with ⟨u, -⟩ | ⟨d, u, -⟩ | ⟨d, lt, x, u, v, -⟩ <;> rw [u]
    · exact (k.phase b).more e
    · rw [get_set]; split_ifs
      · trivial
      · exact (k.phase b).more e
    · rw [get_set]; split_ifs with q
      · exact q.1 ▸ new d x u lt v
      · exact (k.phase b).more e
  · obtain ⟨t, b, a1, a2, a3, a4, ⟨m, u, u', u'', π, a5, a6⟩, a7⟩ := k.given m z hm
    exact ⟨t, b, a1, a2, a3, a4, ⟨m, u, u', u'', π, a5.trans (List.sublist_append_left ..), a6⟩, a7⟩
/-- The phase that a reply on block b wrote. -/
theorem wrote {l : List Phase} {b d : ℕ} {x y} {i j : ℕ} (e : l.set d y = l.set b x) (lt : b < l.length) (q : some (i, d) = some (j, b)) : d = b ∧ y = x := by
  obtain rfl : d = b := (Prod.mk.inj (Option.some.inj q)).2
  have := congrArg (·[d]!) e
  simp only [get_set, lt, and_self, if_true] at this
  exact ⟨rfl, this⟩

theorem Kept.step (cells : ∀ z f i, ∀ x ∈ κ.nonce z f i, x.1.cells.length = Γ.cells) {h p c res p'} (k : Kept Γ κ r h p)
    (s : onPool Γ κ p c = some (res, p')) : Kept Γ κ r (h ++ [(c, res)]) p' := by
  have sh := shape s
  rcases res with e | out
  · exact k.next sh (fun b x _ _ q => by rw [error_reply rfl] at q; cases q) nofun
  obtain ⟨⟨sid, lst, toss, set, party, group, sn, blocks, per, e, mu, own, links, nodes, ties, seeds, caps, leaves, nu⟩, place, state⟩ := p
  obtain ⟨kc, kp, kb, ph, gv⟩ := id k
  obtain ⟨rsid, rlst, rtoss, rset, rparty, rgroup, rsn, rblocks, rper, re, rmu, rown, rlinks, rnodes, rties, rseeds, rcaps, rleaves, rnu⟩ := r
  simp only [Rules.core, Ready.mk.injEq, true_and] at kc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := kc
  obtain rfl : place = _ := kp
  cases c <;> simp only [onPool] at s
  · cases (Prod.mk.inj (Option.some.inj s)).1
  · exact k.next sh nofun nofun
  · rename_i m u
    obtain ⟨d, hd, -, x, seed, l, all, rfl, rfl⟩ := commit_ok s
    refine k.next sh (fun b y e lt q => ?_) nofun
    obtain ⟨rfl, rfl⟩ := wrote e lt (q.symm.trans (congrArg (fun z => some (0, z)) (block_ok hd).2.1.symm)).symm
    refine ⟨⟨_, seed, [], [], [], [], [], [], []⟩, ⟨m, u, [], [], [], List.sublist_append_right .., by simpa using names k.core hd⟩, rfl, fun j hj => ?_⟩
    obtain ⟨z, f, i, y, hy, e1, e2⟩ := all x[j] (List.getElem_mem (by omega))
    refine ⟨z, f, i, y, hy, by rw [getElem!_pos _ _ (by simp; omega)]; simpa using e1, ?_⟩
    rw [List.drop_left' (by simp [padCommit, digest, Mldsa.read]), cut_flat _ _ _ _ _ _ (by simp; omega) hj, List.getElem_zipIdx, ← e2, Nat.zero_add]; · rfl
    rintro ⟨w, n⟩ hw
    obtain ⟨z, f, i, y, hy, -, e2⟩ := all w (by obtain ⟨a, b⟩ := List.mem_zipIdx' hw; exact b ▸ List.getElem_mem a)
    simp only [padded, Glaze.pack_length, List.length_zipWith, e2, cells z f i y hy, cellPad, List.length_map, List.length_range, min_self]
    simp only [Setting.cells, Setting.cb]; omega
  · rename_i m g st M
    split_ifs at s with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain ⟨d, hd, x, e, rfl⟩ := reveal_ok s
      refine k.next sh (fun b y e' lt q => ?_) nofun
      obtain ⟨rfl, rfl⟩ := wrote e' lt (q.symm.trans (congrArg (fun z => some (1, z)) (block_ok hd).2.1.symm)).symm
      have := ph d
      rw [e] at this
      obtain ⟨t, ⟨m₀, u, u', u'', π, a1, a2⟩, rfl, a3⟩ := this
      exact ⟨{ t with reveal := m, M := M }, ⟨m₀, u, u', u'', π, a1.append (List.Sublist.refl _),
        List.forall_mem_append.2 ⟨a2, by simpa using names k.core hd⟩⟩, rfl, a3, rfl⟩
    · cases (Prod.mk.inj (Option.some.inj s)).1
  · rename_i m v
    rcases score_cases s with ⟨_, a, -⟩ | ⟨d, hd, x, seed, bd', e, ⟨_, a, -⟩ | ⟨sc, l, a, rfl⟩⟩ <;> cases a
    have hd := blockOn_ok hd
    refine k.next sh (fun b y e' lt q => ?_) nofun
    obtain ⟨rfl, rfl⟩ := wrote e' lt (q.symm.trans (congrArg (fun z => some (2, z)) (block_ok hd).2.1.symm)).symm
    have := ph d
    rw [e] at this
    obtain ⟨t, ⟨m₀, u, u', u'', π, a1, a2⟩, rfl, a3, rfl⟩ := this
    exact ⟨{ t with score := m, scored := packF sc }, ⟨m₀, u, v, u'', π, a1.append (List.Sublist.refl _),
      List.forall_mem_append.2 ⟨a2, by simpa using names k.core hd⟩⟩, rfl, by rw [List.map_map]; exact a3, rfl, rfl, rfl, l ▸ unpackF_packF sc⟩
  · rename_i m v
    rcases prove_cases s with ⟨_, a, -⟩ | ⟨d, hd, j, sum, path, sds, scores, hc, lt', x, seed, bd', sc, e, ⟨_, a, -⟩ | ⟨_, a, g1, g2, rfl⟩⟩ <;> cases a
    have hd := blockOn_ok hd
    refine k.next sh (fun b y e' lt q => ?_) nofun
    obtain ⟨rfl, rfl⟩ := wrote ((List.set_set ..).symm.trans e') lt (q.symm.trans (congrArg (fun z => some (3, z)) (block_ok hd).2.1.symm)).symm
    have := ph d
    rw [e] at this
    obtain ⟨t, ⟨m₀, u, u', u'', π, a1, a2⟩, rfl, a3, rfl, a4, a5, a6⟩ := this
    have len : j < sc.cts.length := by rw [a4]; simpa [hashes, cut] using lt'
    have ct : sc.cts[j]! = (cut Γ.hb Γ.per (t.score.drop 12))[j]! ++ zeros (64 - Γ.hb) := by
      rw [a4, hashes, getElem!_pos _ _ (by simpa [cut] using lt'), List.getElem_map, getElem!_pos _ _ (by simpa [cut] using lt')]
    obtain ⟨b1, b2, b3, b4, b5⟩ := g1
    rw [a5, getElem!_pos _ _ (by simpa using len), List.getElem_map, ← getElem!_pos sc.cts j len] at b3
    obtain ⟨z, f, i, w, hw, c1, c2⟩ := a3 j lt'
    refine ⟨{ t with prove := m }, ⟨m₀, u, u', v, out, a1.append (List.Sublist.refl _), List.forall_mem_append.2 ⟨a2, by simpa using names k.core hd⟩⟩,
      sum, path, hc, lt', ct, rfl, b1, b2, ⟨_, a6, b4⟩, b5, of_decide_eq_true b3, g2, z, f, i, w, hw, Eq.trans ?_ c1, c2⟩
    show x[j]!.y = _
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases x[j]? <;> rfl
  · rename_i m
    rcases answer_cases s with ⟨_, a, -⟩ | ⟨d, hd, c, e, rfl, g⟩
    · cases a
    refine k.next sh (fun b y e' lt q => ?_) fun m' z q => ?_
    · obtain ⟨rfl, rfl⟩ := wrote e' lt (q.symm.trans (congrArg (fun z => some (4, z)) (block_ok hd).2.1.symm)).symm
      trivial
    obtain ⟨⟨⟩, ⟨⟩⟩ := Prod.mk.inj q
    have := ph d
    rw [e] at this
    obtain ⟨t, ⟨m₀, u, u', u'', π, a1, a2⟩, sum, path, hc, lt, c1, c2, c3, c4, c5, c6, c7, c8, z, f, i, w, hw, c9, c10⟩ := this
    obtain ⟨ls, g1, rs, g2, g3, g4, g5, g6⟩ := g out rfl
    have nm := names k.core hd
    obtain ⟨y, cn, j, ct, scores, sds⟩ := c
    dsimp only at c1 c2 c9
    obtain rfl : ct = _ := c1
    obtain rfl : cn = _ := c2
    obtain rfl : y = _ := c9
    exact ⟨{ t with answer := m, response := out }, d, rfl, rfl, kb ▸ (block_ok hd).2.2.2, nm.2, ⟨m₀, u, u', u'', π, a1.append (List.Sublist.refl _),
      fun x hx => (List.forall_mem_append.2 ⟨a2, by simpa using nm⟩ x hx).1⟩,
      j, sum, path, sds, scores, hc, lt, c3, c4, c5, c6, c7, c8, ls, g1, rs, g2, g3, g4, z, f, i, w, hw, g5, c10, g6⟩

theorem gates_of (signs : Signs) : Gates := by
  intro _ g A Φ K P Γ κ h₀ r x h s hs t
  obtain ⟨_, -, a⟩ := (plays_after signs P hs).split _ _ rfl
  obtain ⟨_, a₁, a₂⟩ := a.split [_] h rfl
  have cells : ∀ z f i, ∀ x ∈ κ.nonce z f i, x.1.cells.length = Γ.cells := fun z f i x hx => by
    have hx : Glaze.Nonce.build (Glaze.Nonce.restOf K.tested) A 4092 z f i = some x := hx
    unfold Glaze.Nonce.build at hx
    obtain ⟨-, j, e⟩ := Glaze.retry_mem hx
    simp only [Glaze.Nonce.attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, y, -, rfl⟩ := e
    simp only [Glaze.Nonce.image, List.length_map, List.length_flatMap, Vector.length_toList, List.map_const', List.sum_replicate, smul_eq_mul]
    rfl
  obtain ⟨_, -, k⟩ := invariant a₂ t (step_take a₁.one) (Kept Γ κ r) ⟨rfl, rfl, List.length_replicate, fun b => by
    by_cases lt : b < r.blocks
    · simp [lt, Holds]
    · rw [getElem!_neg _ b (by simpa using lt)]; trivial, nofun⟩ fun _ _ _ _ _ k s => k.step cells s
  exact k.given

end Refine.GlazeJoined.Rules
