import Refine.Glaze.Proof.Prove.Public
/-! # The check of one reply -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace Ans
open Rules

/-- What check_reply reads of a pool. -/
structure Ready (g : session.Group) (p : session.Pool) : Prop where
  blocks : p.blocks.val < 2 ^ 16
  roots : p.roots.length = p.set.length

theorem check_reply_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (p : session.Pool) (h : Ready g p) (t : session.Checked)
    (ht : Canons t.lambda.val) (b k : Usize) (hb : b.val < p.blocks.val) (hk : k.val < (setting g).perBlock) (content) (c : steer.Pick)
    (hc : Small 1 (ip c.c)) (l : Usize) (hl : l.val < p.set.length) (sent : Fp) (hs : Canon sent) (reply : Slice U8)
    (hr : reply.length < 2 ^ 32) :
    Runs (p.check_reply g t b k content c l sent reply)
      ((poolOf p).checkReply O (setting g) (tossOf t.seed t.lambda t.links) b.val k.val (bytes content.val) (pickOf c) l.val (fp sent)
        (bytes reply.val)).run (Res fun a y => Canons a.val ∧ fourOf a = y) := by
  have hw := S.words
  have big := hw.max
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have hk' : k.val < g.per_block.val := hk
  have hB := h.blocks
  have m1 : p.blocks.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hB.le hp
  have m2 : b.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul (by omega) hp
  have hroots : l.val < p.roots.val.length := lt_of_lt_of_eq hl h.roots.symm
  unfold session.Pool.check_reply Pool.checkReply
  refine Runs.step ?_; step as ⟨party, e0⟩
  have ep : (poolOf p).set[l.val]! = party.val := by rw [e0]; exact Rules.map_get _ hl
  refine Runs.step ?_; step with head_of_spec O S.computes.H g content c as ⟨hd, eh⟩
  refine Runs.step ?_; step as ⟨view, ev, lv⟩
  rw [eh] at ev
  simp only [ep]
  split
  · rename_i c1
    rw [need_neg (fun x => by simp at x c1; omega), run_err]
    exact Runs.ok rfl
  rename_i c1
  have c1' : 72 ≤ reply.val.length := by simpa using c1
  refine Runs.step ?_; step as ⟨s, es⟩
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) view () = ok view.slice from rfl, bind_tc_ok,
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq s view.slice), bind_tc_ok]
  have same : s.val = view.slice.val ↔ (bytes reply.val).take 72 = Pool.view (Pool.head O (setting g) (bytes content.val) (pickOf c)) k.val (fp sent) := by
    rw [← ev, es, ← bytes_take, text, bytes_inj]; rfl
  split
  · rename_i c2
    rw [need_neg (fun x => by simp [same, x.2] at c2), run_err]
    exact Runs.ok rfl
  rename_i c2
  rw [need_pos ⟨by simpa using c1', same.1 (by simpa using c2)⟩, run_ok]
  refine Runs.step ?_; step as ⟨i1, e1⟩
  refine Runs.step ?_; step as ⟨i2, e2⟩
  refine Runs.step ?_; step as ⟨d, ed, ld⟩
  refine Runs.step (spec_mono (read_proved_spec hw g d (by omega) reply hr) fun r er => ?_)
  rw [show depth ((poolOf p).blocks + (poolOf p).blocks * (setting g).perBlock) = d.val by rw [ed, e2, e1]; rfl]
  generalize (Pool.readProved (setting g) d.val).all (bytes reply.val) = R at er
  rcases r with r | r <;> rcases R with R | R <;> try exact er.elim
  swap
  · exact Runs.ok rfl
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, a11⟩ := er
  rw [show orElse (Except.ok R : Except Abort _).toOption (Abort.party party.val) = .ok R from rfl, run_ok]
  refine Runs.step ?_; step as ⟨cx, ec, lc⟩
  refine Runs.step ?_; step as ⟨i3, e3⟩
  refine Runs.step (spec_mono (S.computes.leafDigest cx.deref i3 r.opened.deref r.salt (by simpa using lc) (by simpa using a3.1)
    (by simpa using a4) (a11 ▸ S.group.lengths.2)) fun leaf el => ?_)
  rw [deref_val, deref_val, a3.2, a5, e3, usize_cast_u64, show bytes cx.val = context (poolOf p).id party.val b.val from ec] at el
  have er : (poolOf p).roots[l.val]! = bytes (p.roots.val[l.val]).val := Rules.map_get _ hroots
  rw [← el, er, S.computes.H]
  refine Runs.step ?_; step as ⟨a, ea⟩
  refine Runs.step ?_; step as ⟨i4, e4⟩
  refine Runs.step ?_; step as ⟨i5, e5⟩
  refine Runs.step ?_; step as ⟨i6, e6⟩
  refine Runs.step ?_; step as ⟨b2, eb2⟩
  rw [deref_val, a6, ea, show i6.val = (poolOf p).blocks + b.val * (setting g).perBlock + k.val by rw [e6, e5, e4]; rfl] at eb2
  split
  swap
  · rename_i c3
    rw [need_neg (fun x => c3 (eb2.2 x)), run_err]
    exact Runs.ok rfl
  rename_i c3
  rw [need_pos (eb2.1 c3), run_ok]
  refine Runs.step ?_; step as ⟨a', ea'⟩
  refine Runs.step ?_; step as ⟨b3, eb3⟩
  rw [deref_val, a8, ea', a7] at eb3
  split
  swap
  · rename_i c4
    rw [need_neg (fun x => c4 (eb3.2 x)), run_err]
    exact Runs.ok rfl
  rename_i c4
  rw [need_pos (eb3.1 c4), run_ok, run_opt]
  refine on (public_runs S p.id t party b k c.c hc (by omega) (by omega)) (fun e => ?_) fun pub y hy hpub => ?_
  · simp only [Pool.statement, tossOf] at e ⊢
    rw [e]; rfl
  simp only [lift, bind_tc_ok]
  have hh := S.group.scale.2.2.2.2
  have hh' : |g.derived.half_b2_units.val| < 2 ^ 62 := lt_trans hh (by norm_num)
  refine Runs.step ?_; step as ⟨f, f1, f2⟩
  obtain ⟨ok1, st⟩ := statement_is S (poolOf p) t party.val b.val k.val (ip c.c) pub y ht hy hpub content r.block sent f r.links
    r.opened.deref hs f1 f2 a1 (by rw [deref_val]; exact a3.1) (by simpa using a4)
  rw [deref_val, a2, a7, a3.2] at st
  rw [show (pickOf c).c = ip c.c from rfl, st, Option.bind_eq_bind, Option.bind_some, run_opt, ← a9]
  refine Runs.bind (S.computes.verify _ r.proof ok1 a10) fun v y _ ev => ?_
  rcases v with v | v
  · rw [need_pos (ev.1 rfl), run_ok]
    exact Runs.ok ⟨a1, a2⟩
  · rw [need_neg (fun x => nomatch ev.2 x), run_err]
    exact Runs.ok rfl

/-- One turn of a fold that stops at the first refusal. -/
def turn {α : Type} (f : α → ℕ → Run α) (s : Except Abort α) (i : ℕ) : Option (Except Abort α) :=
  match s with
  | .ok x => (f x i).run
  | .error e => some (.error e)
theorem fold_error {α : Type} (f : α → ℕ → Run α) (L : List ℕ) (e : Abort) : L.foldlM (turn f) (.error e) = some (.error e) := by
  induction L with
  | nil => rfl
  | cons i L ih => exact ih
theorem fold_run {α : Type} (f : α → ℕ → Run α) (L : List ℕ) (a : α) : (L.foldlM f a).run = L.foldlM (turn f) (.ok a) := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldlM_cons, List.foldlM_cons, run_bind]
    show _ = (f a i).run >>= _
    congr 1
    funext r
    rcases r with e | x
    · exact (fold_error f L e).symm
    · exact ih x

theorem run_map {α β : Type} (f : α → β) (x : Run α) : (f <$> x).run = x.run.map (f <$> ·) := by
  rcases x with _ | _ | _ <;> rfl

theorem add_share_spec (a : Std.Array Fp 4#usize) (ha : Canons a.val) (x) (y : Except Abort Four)
    (h : Res (fun a y => Canons a.val ∧ fourOf a = y) x y) :
    session.add_share (.Ok a) x ⦃ r => Res (fun a y => Canons a.val ∧ fourOf a = y) r ((fourOf a + ·) <$> y) ⦄ := by
  rcases x with x | x <;> rcases y with y | y <;> try exact h.elim
  · obtain ⟨hx, rfl⟩ := h
    unfold session.add_share
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have ca : ∀ i (h : i < a.val.length), Canon a.val[i] := fun i h => ha _ (List.getElem_mem h)
    have cx : ∀ i (h : i < x.val.length), Canon x.val[i] := fun i h => hx _ (List.getElem_mem h)
    have ga : ∀ (b : Std.Array Fp 4#usize) (j : Fin 4), fourOf b j = fp (b.val[j.val]'(by simp)) := fun b j => Rules.map_get fp (by simp)
    step as ⟨f0, e0⟩
    step as ⟨g0, d0⟩
    step with add_spec f0 g0 (e0 ▸ ca _ _) (d0 ▸ cx _ _) as ⟨s0, c0, v0⟩
    step as ⟨f1, e1⟩
    step as ⟨g1, d1⟩
    step with add_spec f1 g1 (e1 ▸ ca _ _) (d1 ▸ cx _ _) as ⟨s1, c1, v1⟩
    step as ⟨f2, e2⟩
    step as ⟨g2, d2⟩
    step with add_spec f2 g2 (e2 ▸ ca _ _) (d2 ▸ cx _ _) as ⟨s2, c2, v2⟩
    step as ⟨f3, e3⟩
    step as ⟨g3, d3⟩
    step with add_spec f3 g3 (e3 ▸ ca _ _) (d3 ▸ cx _ _) as ⟨s3, c3, v3⟩
    refine ⟨fun w hw => ?_, funext fun j => ?_⟩
    · simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · show _ = fourOf a j + fourOf x j
      rw [ga, ga, ga]
      fin_cases j
      exacts [by rw [← e0, ← d0, ← v0]; rfl, by rw [← e1, ← d1, ← v1]; rfl, by rw [← e2, ← d2, ← v2]; rfl,
        by rw [← e3, ← d3, ← v3]; rfl]
  · unfold session.add_share
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 h

/-- The loop over the members. -/
theorem replies_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (p : session.Pool) (h : Ready g p) (t : session.Checked)
    (ht : Canons t.lambda.val) (b k : Usize) (hb : b.val < p.blocks.val) (hk : k.val < (setting g).perBlock) (content)
    (pick : steer.Pick) (hc : Small 1 (ip pick.c)) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (sent : Vec Fp) (hs : Canons sent.val)
    (ls : sent.length = p.set.length) (spans : Vec (Usize × Usize)) (rs : List Bytes) (n : Usize) (hn : n.val = p.set.length)
    (l1 : spans.length = n.val) (hr : ∀ l < n.val, (spans.val[l]!).1.val ≤ (spans.val[l]!).2.val ∧ (spans.val[l]!).2.val ≤ msg.length ∧
      rs[l]! = ((bytes msg.val).take (spans.val[l]!).2.val).drop (spans.val[l]!).1.val)
    (links : Std.Array Fp 4#usize) (hl : Canons links.val) :
    Runs (session.Pool.answer_loop ⟨0#usize, n⟩ p.id p.set p.place p.blocks p.coins p.fixed p.block_seeds p.block_digests p.salts
        p.tree p.toss_secret p.toss_commit p.check_secret p.check_commit p.roots p.toss_commits p.check_commits p.link p.toss p.state
        g.row g.derived g.public g.steering g.samplers g.proof g.per_block g.centre g.«name» msg b content k sent spans t pick (.Ok links))
      ((List.range (poolOf p).set.length).foldlM (fun sum l => if l = (poolOf p).place then pure sum else (sum + ·) <$>
        (poolOf p).checkReply O (setting g) (tossOf t.seed t.lambda t.links) b.val k.val (bytes content.val) (pickOf pick) l
          (sent.val.map fp)[l]! rs[l]!) (fourOf links) : Run Four).run
      (Res fun a y => Canons a.val ∧ fourOf a = y) := by
  rw [fold_run, show List.range (poolOf p).set.length = List.range' (0#usize : Usize).val (n.val - (0#usize : Usize).val) by
    rw [List.range_eq_range', hn]; simp [poolOf]]
  unfold session.Pool.answer_loop
  refine Runs.index_loop _ _ (fun _ s y => Res (fun a y => Canons a.val ∧ fourOf a = y) s y) _ _ _ _ _ (Nat.zero_le _) ⟨hl, rfl⟩ ?_ ?_
  · intro l it it' s y _ hi e hsy
    simp only [session.Pool.answer_loop.body, e, bind_tc_ok]
    rcases s with s | s <;> rcases y with y | y <;> try exact hsy.elim
    swap
    · simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok]
      rw [if_neg (by simp)]
      refine Runs.ok ?_
      exact ⟨_, rfl, hsy⟩
    obtain ⟨cs, rfl⟩ := hsy
    simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok, if_true, turn]
    split
    swap
    · rename_i c
      rw [if_pos (show l.val = (poolOf p).place by simpa [poolOf] using c)]
      exact Runs.ok ⟨_, rfl, cs, rfl⟩
    rename_i c
    rw [if_neg (show ¬ l.val = (poolOf p).place from fun x => by simp [UScalar.eq_of_val_eq (show l.val = p.place.val from x)] at c)]
    obtain ⟨r1, r2, r3⟩ := hr _ hi
    have sl : l.val < spans.val.length := lt_of_lt_of_eq hi l1.symm
    have tl : l.val < sent.val.length := lt_of_lt_of_eq hi (hn.trans ls.symm)
    rw [getElem!_pos spans.val _ sl] at r1 r2 r3
    refine Runs.step ?_; step as ⟨x, ex⟩
    obtain ⟨x1, x2⟩ := x
    rw [uncurry_apply_pair]
    refine Runs.step ?_; step as ⟨z, ez⟩
    rw [← ex] at r1 r2 r3 ez
    subst ez
    rw [uncurry_apply_pair]
    dsimp only at r1 r2 r3
    refine Runs.step ?_; step as ⟨reply, er, lr⟩
    refine Runs.step ?_; step as ⟨f, ef⟩
    have eb : rs[l.val]! = bytes reply.val := by
      rw [r3, er, List.slice, bytes_take, bytes_drop, List.drop_take]
    rw [eb, Rules.map_get fp tl, ← ef]
    have := check_reply_runs S p h t ht b k hb hk content pick hc l (hn ▸ hi) f (ef ▸ hs _ (List.getElem_mem _)) reply (by omega)
    rw [run_map]
    refine Runs.map this fun a y _ hay => ?_
    step with add_share_spec s cs a y hay as ⟨v, hv⟩
    exact ⟨_, rfl, hv⟩
  · intro it it' s y e hsy
    simp only [session.Pool.answer_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hsy⟩

end Ans
end Refine.Glaze
