import Graupel.Moves.Proof.MirrorBatchCoin
/-! # Across resharing: the steps B3 and B4, and all steps before signing joined -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle Slot Try handle Grows)
variable {E : Evaluator} {L : Line} {kem : Kem}
namespace World
variable {G : World E L kem} {z : Seed}

/-- The rest of the real step, once the batch B is known. -/
def commits (G : World E L kem) (w : Who L) (s : State E) (run : ℕ) (y : Seed) (B : Fixed E L) : Graupel.Code E (Output × State E) :=
  if (∀ b ∈ B.blocks, E.passes b) ∧ s.batch (B.rid G.P) = none then do
    let v ← forEach (fun a => B.blocks[a.val / 7]?) (commitW (G.sec w) B.t.signers y (B.rid G.P))
    pure (.commitments (B.rid G.P) fun a => (v a).map (·.2),
      (s.put run (.bound (B.rid G.P))).store (B.rid G.P) (.committed B.t.toTask fun a => (v a).map fun v => (v.1, v.2.1)))
  else pure (.dropped, s.put run .idle)
theorem real_toss {v : Vault L kem} {w : Who L} {s : State E} {run k y own l o} (sec : s.secrets = G.sec w)
    (e : s.run run = .coinOpened k y (G.P.tid (w.job k)) own l) (ok : On (· ∈ k.signers) o ∧ o w.i.2 = some own) (full : On (· ∈ k.signers) l) :
    let g := G.code v w.i; let q := stepWith s run (.coinOpeners o) z
    eval g q = (G.D.tossed G.P (w.job k) l o).elim (.dropped, s.put run .idle) (fun B => eval g (G.commits w s run y B)) ∧
    (∀ Q, (∀ B ∈ G.D.tossed G.P (w.job k) l o, Only' g Q (G.commits w s run y B)) → Only' g Q q) ∧
    ∀ B ∈ G.D.tossed G.P (w.job k) l o, .batch (G.P.tid B.t) B.l B.coin ∈ hashes g q ∧ (∀ b ∈ B.blocks, .block b ∈ hashes g q) ∧
      .blocks (G.P.F.hash (.batch (G.P.tid B.t) B.l B.coin)) (B.blocks.map fun b => G.P.F.hash (.block b)) ∈ hashes g q ∧
      ∀ x ∈ asked g (G.commits w s run y B), x ∈ asked g q := by
  have op := G.eval_openAll (v := v) w.i k.signers (.coin (G.P.tid (w.job k))) Prod.fst
    (commit := fun j o => oracle (.coinCommit (G.P.tid (w.job k)) j o)) (fun _ _ => rfl) (fun k u => (full k).2 u) o
  have op' (Q) : Only' (G.code v w.i) Q (openAll k.signers (fun j o => oracle (.coinCommit (G.P.tid (w.job k)) j o)) l o) :=
    only_openAll (fun _ _ => only_oracle _) l o
  simp only [stepWith, step, e, sec]
  erw [if_neg (not_not.2 ok)]
  simp only [Only'] at op' ⊢
  rw [eval_bind, hashes_bind, asked_bind, op]
  unfold Data.tossed
  dsimp only
  split_ifs with all
  swap; · exact ⟨rfl, fun Q _ => op' Q, nofun⟩
  have pieces : (k.signers.sort.map fun j => (if j ∈ k.signers then some ((G.D.passes (.coin (G.P.tid (w.job k)) j) ((l j).getD 0)
      ((o j).getD 0)).getD 0).1 else none).getD 0) = k.signers.sort.map fun j =>
      ((G.D.passes (.coin (G.P.tid (w.job k)) j) ((l j).getD 0) ((o j).getD 0)).getD 0).1 :=
    List.map_congr_left fun j u => by rw [if_pos ((mem_sort _).1 u)]; rfl
  dsimp only
  rw [pieces]
  generalize (k.signers.sort.map fun j => ((G.D.passes (.coin (G.P.tid (w.job k)) j) ((l j).getD 0) ((o j).getD 0)).getD 0).1) = p
  have coin : eval (G.code v w.i) (oracle (.coin (G.P.tid (w.job k)) l p)) = G.D.tab (.coin (G.P.tid (w.job k), l, p)) := rfl
  refine ⟨?_, fun Q h j x u => (List.mem_append.1 u).elim (fun u => ?_) (op' Q j x), ?_⟩
  · simp only [eval_bind, coin, eval_streams, eval_mapM, eval_hash, Option.elim_some]; rfl
  · refine (?_ : Only' _ Q _) j x u
    refine only_bind (only_oracle _) (only_bind (only_each fun _ => only_bind (only_oracle _) (only_oracle _)) (only_bind (only_hash _)
      (only_bind (only_mapM (fun _ => only_hash _) _) (only_bind (only_hash _) ?_))))
    simp only [coin, eval_streams, eval_mapM, eval_hash]
    exact h _ rfl
  · rintro _ ⟨⟩
    refine ⟨List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_hash _)))),
      fun b u => List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_mapM ?_ (hashed_hash _)))))),
      List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ ?_))))),
      fun x u => List.mem_append_left _ (called_later _ (called_later _ (called_later _ (called_later _ (called_later _ ?_)))))⟩
    · rw [coin, eval_streams]; exact u
    · rw [coin, eval_streams, eval_mapM]; exact hashed_hash _
    · simp only [coin, eval_streams, eval_mapM, eval_hash]
      exact u
/-- The commitments to w, attempt by attempt. -/
theorem fix_run (T : Tools) {Cov led l A v₀ v m b} {i : Seat L} (ek mark) (seat : Seated G Cov led l v₀ i) (mid : G.Mid Cov led l A v₀ v m b)
    {B : Fixed E L} (home : B.t.c = i.1) (free : m.Free i.1 i.2) {y} (bound : m.bound i.2 B = some y) (new : ∀ a, (m.tries i.2 B a).fixed = none)
    (used : ∀ a : Attempt, (B.blocks[a.val / 7]?).isSome → ∀ j ∈ B.t.signers.erase i.2,
      Used led v₀ i j (.pad (min i.2 j) (max i.2 j) .w ⟨B.rid G.P, a, 0⟩)) :
    let val (a : Attempt) := B.blocks[a.val / 7]?.map fun c => (c, G.D.fixes G.P (G.D.keyed v₀ i) (b.s.share i) ⟨i.2, y, B, a, c⟩)
    let r := go (G.chore i ek mark) (along (fun a => B.blocks[a.val / 7]?) fun a c => do
      pads i.2 B.t.signers .w ⟨B.rid G.P, a, 0⟩; Option.map (c, ·) <$> wide (.fix i.2 B a)) (v, m, b)
    r.1 = val ∧ G.Mid Cov led l A v₀ r.2.1 r.2.2.1 r.2.2.2 ∧ Grows m r.2.2.1 ∧ v.log ⊆ r.2.1.log ∧ (r.2.2.2.r = b.r ∧ r.2.2.2.s = b.s) ∧
      (∀ a : Attempt, (B.blocks[a.val / 7]?).isSome → ∀ j ∈ B.t.signers.erase i.2,
        Done v₀ r.2.1 i j (.pad (min i.2 j) (max i.2 j) .w ⟨B.rid G.P, a, 0⟩)) ∧
      ∃ t', r.2.2.1 = { m with tries := t' } ∧ ∀ j B' a, t' j B' a =
        if j = i.2 ∧ B' = B then { m.tries j B' a with fixed := (val a).map fun f => (f.1, f.2.1) } else m.tries j B' a := by
  intro val r
  obtain ⟨_, i⟩ := i
  cases home
  have := go_each (G.chore (B.t.c, i) ek mark) (f := fun a : Attempt => (B.blocks[a.val / 7]?).elim (pure none) fun c => do
      pads i B.t.signers .w ⟨B.rid G.P, a, 0⟩; Option.map (c, ·) <$> wide (.fix i B a))
    (v := val) (fun k u => G.Mid Cov led l A v₀ u.1 u.2.1 u.2.2 ∧ Grows m u.2.1 ∧ v.log ⊆ u.1.log ∧ (u.2.2.r = b.r ∧ u.2.2.s = b.s) ∧
      (∀ a : Attempt, a.val < k → (B.blocks[a.val / 7]?).isSome → ∀ j ∈ B.t.signers.erase i,
        Done v₀ u.1 (B.t.c, i) j (.pad (min i j) (max i j) .w ⟨B.rid G.P, a, 0⟩)) ∧
      ∃ t', u.2.1 = { m with tries := t' } ∧ ∀ j B' a, t' j B' a =
        if j = i ∧ B' = B ∧ a.val < k then { m.tries j B' a with fixed := (val a).map fun f => (f.1, f.2.1) } else m.tries j B' a)
    (s := (v, m, b)) ⟨mid, .refl m, List.Subset.refl _, ⟨rfl, rfl⟩, nofun, m.tries, rfl,
      fun _ _ _ => (if_neg fun c => Nat.not_lt_zero _ c.2.2).symm⟩
    fun a ⟨v₁, m₁, b₁⟩ ⟨h1, h2, h5, h6, h7, t', h3, h4⟩ => by
      dsimp only at h1 h2 h3 h5 h6 h7
      subst h3
      have here : t' i B a = m.tries i B a := (h4 ..).trans (if_neg fun c => lt_irrefl _ c.2.2)
      have before {a' : Attempt} (u : a'.val < a.val + 1) (n : a' ≠ a) : a'.val < a.val :=
        lt_of_le_of_ne (Nat.le_of_lt_succ u) fun e => n (Fin.ext e)
      cases q : B.blocks[a.val / 7]? with
      | none =>
        refine ⟨by simp only [val, q]; rfl, h1, h2, h5, h6, fun a' u n => h7 a' (before u fun e => by simp [e, q] at n) n, t', rfl,
          fun j B' a' => (h4 ..).trans ?_⟩
        by_cases c : j = i ∧ B' = B ∧ a' = a
        · obtain ⟨rfl, rfl, rfl⟩ := c
          rw [if_neg fun c => lt_irrefl _ c.2.2, if_pos ⟨rfl, rfl, Nat.lt_succ_self _⟩]
          simp only [val, q, Option.map_none, ← new a']
        · exact if_congr (and_congr_right fun a1 => and_congr_right fun a2 =>
            ⟨Nat.lt_succ_of_lt, fun l => before l fun e => c ⟨a1, a2, e⟩⟩) rfl rfl
      | some c =>
        obtain ⟨⟨y', a1, a2⟩, -⟩ := mid.good.slots.bound bound
        have len := (List.getElem?_eq_some_iff.1 q).1
        rw [(mid.good.slots.toss a1 a2).2.2] at len
        obtain ⟨k, hk⟩ := handle_some (k := some (Attempt.position a)) (n := y'.no + a / 7)
          (by have := (mid.good.slots.fit a1).2.2.1; have := mid.good.slots.cap; omega)
        have none' : (t' i B a).fixed = none := (congrArg Try.fixed here).trans (new a)
        obtain ⟨v₂, pd, p1, p2, p3, p4, p5, -⟩ := T.padded _ _ _ G Cov led l A v₀ v₁ _ b₁ (B.t.c, i) ek mark B.t.signers .w ⟨B.rid G.P, a, 0⟩
          seat h1 free.1 (by
            rintro ⟨B', a', u, e1, -, e2, -⟩
            obtain ⟨e3, rfl, -⟩ := Context.mk.inj (Prod.mk.inj e2).2
            obtain ⟨_, _, f, _, e4, -, e5, -⟩ := Memory.at'_eq.1 e1
            obtain rfl := h1.good.slots.rid (Option.isSome_of_mem bound) (Option.isSome_of_mem e4) e3
            exact nomatch none'.symm.trans e5) (used a (Option.isSome_of_mem q))
        have e := G.ans_fix { m with tries := t' } { b₁ with pads := pd } i B a bound a1 q hk free none' (mid.good.slots.signer bound).1 p4
        have lo := p2.ask T seat.apart (.fix i B a) trivial
        have gr := h1.good.grows (G.ask_step _ { b₁ with pads := pd } (.fix i B a))
        simp only [Option.elim_some, go_bind, go_map]
        erw [p1]
        rw [go_wide, e]
        rw [e] at lo gr
        refine ⟨by simp only [val, q, h6.2]; rfl, lo, grows_trans h2 gr, List.Subset.trans h5 p3, h6, fun a' u n => ?_, _, rfl,
          fun j B' a' => (Memory.put_tries ..).trans ?_⟩
        · by_cases d : a' = a
          exacts [d ▸ p5, fun j o => (h7 a' (before u d) n j o).mono p3]
        by_cases d : j = i ∧ B' = B ∧ a' = a
        · rw [if_pos d]
          obtain ⟨rfl, rfl, rfl⟩ := d
          rw [if_pos ⟨rfl, rfl, Nat.lt_succ_self _⟩]
          simp only [val, q, here, h6.2, Option.map_some]
        · rw [if_neg d]
          exact (h4 ..).trans (if_congr (and_congr_right fun a1 => and_congr_right fun a2 =>
            ⟨Nat.lt_succ_of_lt, fun l => before l fun e => d ⟨a1, a2, e⟩⟩) rfl rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, t', d, e⟩ := this
  exact ⟨a1, a2, a3, a4, a5, fun a => a6 a a.2, t', d,
    fun j B' x => (e ..).trans (if_congr (and_congr_right fun _ => and_iff_left x.2) rfl rfl)⟩
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x₀ : Input' L kem} {p : State E}
theorem toss_step {k y tid own l o} (S : G.Begins Γ s t i run x₀ z (.coinOpeners o) p) (e : p.run run = .coinOpened k y tid own l) :
    G.Ends Γ s t i run x₀ z := by
  obtain ⟨rfl, full, no, c, slot⟩ := S.link.listed _ _ _ _ _ _ e
  let job := (t.who i p).job k
  change t.m.slot i.2 y = some ⟨job, no, c, some l, none⟩ at slot
  have f : (G.fill (t.who i p) p).run run = .coinOpened k y (G.P.tid job) own l := by rw [fill_run, e]; rfl
  have mine : y ∈ runString (p.run run) := by rw [e]; rfl
  by_cases ok : On (· ∈ k.signers) o ∧ o i.2 = some own
  swap
  · have code : stepWith (G.fill (t.who i p) p) run (.coinOpeners o) z = pure (.dropped, (G.fill (t.who i p) p).put run .idle) := by
      simp only [stepWith, step, f]; exact if_pos ok
    refine S.stop ?_ (by rw [code]; rfl) S.mid (code ▸ only_pure _) (.refl ..) rfl rfl rfl rfl mine fun _ _ => rfl
    simp only [thin, e]; rw [S.id, if_pos ok]; rfl
  obtain ⟨real, reads, hashed⟩ := real_toss (z := z) (v := s.v) (fill_sec (t.who i p) p) f ok full
  have a := G.ans_toss t.m t.b i.2 y o slot S.free
  have good := S.rel.low.good
  have low := S.mid.ask S.tools S.apart (.toss i.2 y o) trivial
  have g := good.grows (G.ask_step t.m t.b (.toss i.2 y o))
  rw [a] at low g
  cases q : G.D.tossed G.P job l o with
  | none =>
    rw [q] at real a reads
    refine S.stop ?_ real S.mid (reads _ nofun) (.refl ..) rfl rfl rfl rfl mine fun _ _ => rfl
    simp only [thin, e]; rw [S.id, if_neg (not_not.2 ok), go_bind, go_wide, a]; rfl
  | some B =>
    obtain ⟨h1, h2, h3, calls⟩ := hashed B q
    have bt : B.t = job := by unfold Data.tossed at q; dsimp only at q; split_ifs at q; cases q; rfl
    have home : B.t.c = i.1 := congrArg (·.c) bt
    rw [q] at real a low g reads
    simp only [Option.elim_some] at real a low g
    have reads {Q} (h : Only' (G.code s.v i) Q (G.commits (t.who i p) (G.fill (t.who i p) p) run y B)) := reads Q fun _ u => Option.some.inj u ▸ h
    have slots := slots_set (m := t.m) (i := i) (z := y) (y := ⟨job, no, c, some l, some B⟩) rfl fun _ u => by cases slot.symm.trans u; rfl
    have only : Only i t.m { t.m with slot := update t.m.slot i.2 (update (t.m.slot i.2) y (some ⟨job, no, c, some l, some B⟩)) } :=
      ⟨g, fun _ => rfl, rfl, rfl, slots, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have none' : (G.fill (t.who i p) p).batch (B.rid G.P) = none ↔ p.batch (B.rid G.P) = none := by rw [fill_batch, Option.map_eq_none_iff]
    by_cases pass : (∀ b ∈ B.blocks, E.passes b) ∧ p.batch (B.rid G.P) = none
    swap
    · have code : G.commits (t.who i p) (G.fill (t.who i p) p) run y B = pure (.dropped, (G.fill (t.who i p) p).put run .idle) := by
        rw [commits, if_neg fun u => pass ⟨u.1, none'.1 u.2⟩]
      refine S.stop ?_ (real.trans (by rw [code]; rfl)) low (reads (code ▸ only_pure _)) only rfl rfl rfl rfl mine fun _ n => slot_ne n
      simp only [thin, e]; rw [S.id, if_neg (not_not.2 ok), go_bind, go_wide, a]; dsimp only; rw [if_neg pass]; rfl
    have batch : G.HasBatch (G.hashed' s i run x₀ z) B :=
      ⟨bt ▸ (S.low'.tasks job (good.slots.fit slot).2.2.2).1, S.hashed h1, fun b u => S.hashed (h2 b u), S.hashed h3⟩
    have apart (B') (u : (t.m.bound i.2 B').isSome) : B'.rid G.P ≠ B.rid G.P := fun v => by
      obtain rfl := batch_inj S.apart (S.low'.bound _ _ u) batch v
      exact S.link.bound B' home u pass.2
    have fresh (a) : (t.m.tries i.2 B a).fixed = none := by
      cases v : (t.m.tries i.2 B a).fixed with
      | none => rfl
      | some p => exact absurd rfl (apart B (good.chain.fixed v).1)
    have unasked (a) : (t.m.tries i.2 B a).asked = none := by
      cases v : (t.m.tries i.2 B a).asked with
      | none => rfl
      | some p => obtain ⟨-, -, -, ⟨u, w, -⟩, -⟩ := good.chain.asked v; simpa [fresh] using (Wide.at'_data w).2.2.2.2
    have code : G.commits (t.who i p) (G.fill (t.who i p) p) run y B = (do
        let v ← forEach (fun a => B.blocks[a.val / 7]?) (commitW (G.sec (t.who i p)) B.t.signers y (B.rid G.P))
        pure (.commitments (B.rid G.P) fun a => (v a).map (·.2), ((G.fill (t.who i p) p).put run (.bound (B.rid G.P))).store (B.rid G.P)
          (.committed B.t.toTask fun a => (v a).map fun v => (v.1, v.2.1)))) := if_pos ⟨pass.1, none'.2 pass.2⟩
    generalize hm : ({ t.m with slot := update t.m.slot i.2 (update (t.m.slot i.2) y (some ⟨job, no, c, some l, some B⟩)) } : Memory E L) = m₁
      at a low g only
    have slot₁ : m₁.slot i.2 y = some ⟨job, no, c, some l, some B⟩ := hm ▸ slot_self
    have free₁ : m₁.Free i.1 i.2 := hm ▸ S.free
    have b := G.ans_bind m₁ t.b i.2 y
    simp only [slot₁, Option.bind_some, Option.elim_some] at b
    rw [if_pos ⟨home ▸ free₁, pass.1, hm ▸ apart⟩] at b
    have low₂ := low.ask S.tools S.apart (.bind i.2 y) (by rintro _ u _ v; cases slot₁.symm.trans u; cases v; exact batch)
    have g₂ := low.good.grows (G.ask_step m₁ t.b (.bind i.2 y))
    rw [b] at low₂ g₂
    obtain ⟨r1, r2, r3, r6, r7, r8, t', r4, r5⟩ := fix_run (y := y) S.tools (rolled t.h.log t.h.roll x₀).1 (t.h.marks.holds i) S.seated low₂ home
      free₁ (by simp only [update_self]) (hm ▸ fresh) fun a u j v => S.used (calls _ (code ▸ called_first _
        (let ⟨d, u⟩ := Option.isSome_iff_exists.1 u; called_forEach.2 ⟨a, d, u, called_commitW (p := G.sec (t.who i p)) v⟩)))
    generalize hr : go (G.chore i _ _) (along (fun a => B.blocks[a.val / 7]?) fun a c => do
      pads i.2 B.t.signers .w ⟨B.rid G.P, a, 0⟩; Option.map (c, ·) <$> wide (.fix i.2 B a)) _ = r at r1 r2 r3 r4 r6 r7 r8
    obtain ⟨v, v₃, m₃, b₃⟩ := r
    dsimp only at r1 r2 r3 r4 r6 r7 r8
    have gr := grows_trans (grows_trans g g₂) r3
    subst hm r4
    dsimp only at r5
    have keep {j B' a} (n : ¬ (j = i.2 ∧ B' = B)) : t' j B' a = t.m.tries j B' a := (r5 ..).trans (if_neg n)
    have here (a) : t' i.2 B a = { t.m.tries i.2 B a with fixed := (v a).map fun f => (f.1, f.2.1) } := r1 ▸ (r5 ..).trans (if_pos ⟨rfl, rfl⟩)
    have cases (B' a) : (t' i.2 B' a).asked = (t.m.tries i.2 B' a).asked ∧ (t' i.2 B' a).closed = (t.m.tries i.2 B' a).closed := by
      by_cases n : B' = B
      · subst n; rw [here]; exact ⟨rfl, rfl⟩
      · rw [keep fun u => n u.2]; exact ⟨rfl, rfl⟩
    have took' (j B' a) : (t' j B' a).asked = (t.m.tries j B' a).asked := by
      by_cases n : j = i.2
      exacts [n ▸ (cases B' a).1, by rw [keep fun u => n u.1]]
    have other {j B'} (n : ¬ (j = i.2 ∧ B' = B)) : update t.m.bound i.2 (update (t.m.bound i.2) B (some y)) j B' = t.m.bound j B' := by
      by_cases d : j = i.2
      · subst d; rw [update_self, update_of_ne fun v => n ⟨rfl, v⟩]
      · rw [update_of_ne d]
    let s' := (p.put run (.bound (B.rid G.P))).store (B.rid G.P) (.committed k fun a => (v a).map fun v => (⟨y, v.1, 0, 0⟩, v.2.1))
    have now : s'.run run = .bound (B.rid G.P) := put_self ..
    have signers : k.signers = B.t.signers := by rw [bt]
    refine S.ends (out := .commitments (B.rid G.P) fun a => (v a).map (·.2)) (s' := s') (g' := { t.h.notes with
        fixed := update t.h.notes.fixed i (update (t.h.notes.fixed i) (B.rid G.P) (some B))
        tries := (List.finRange 56).map (i.2, B, ·) ++ t.h.notes.tries })
      (by simp only [thin, e]; rw [S.id, if_neg (not_not.2 ok), go_bind, go_wide, a]; dsimp only
          rw [if_pos pass, go_bind, go_wide, b, go_bind, signers]; dsimp only; erw [hr]; rfl)
      (real.trans ?_) rfl r2 r7 r6 (reads (code ▸ only_bind (only_forEach fun a d u => only_commitW
        (fun _ _ => (S.coins slot rfl _ _).mono r6) (r8 a (Option.isSome_of_mem u))) (only_pure _)))
      (S.rel.tidy.keep good gr (fun _ => rfl) rfl fun _ _ _ => by rw [took, took, took'])
      ⟨gr, fun _ => rfl, rfl, rfl, slots, fun j B' n => have n (u : j = i.2 ∧ B' = B) : False := n (Prod.ext (u.2 ▸ home) u.1)
        ⟨other n, funext fun _ => keep n⟩⟩
      (fun j n => update_of_ne n ..) ⟨List.subset_append_right .., fun B' a _ u => ?_⟩
      ⟨List.Subset.refl _, fun B' a _ W u => S.rel.signs.views _ B' a W (by rw [took, ← took']; exact u)⟩ (.inl rfl) (fun y' u => .inl ?_)
      (S.link.change (run := run) (G.added_sub ..) S.hashed_sub gr rfl (fun _ => put_ne _ _) (by rw [now]; trivial)
        (fun r n y' u => ⟨slot_ne (S.link.other mine n u), by rw [now]; nofun⟩) (by rw [now]; nofun) (by rw [now]; nofun)
        (fun B' _ u => ⟨funext fun a => keep fun w => apart B' u (w.2 ▸ rfl), ?_⟩) (fun B' d u => ?_) (fun d t' k w => ?_)
        fun d t' view x k w => .inl ?_)
      (fun B' a _ _ u => .inl ((cases B' a).1 ▸ u)) fun B' a _ _ u => .inl ((cases B' a).2 ▸ u)
    · have one (a d) := G.eval_commitW S.own y B home a d
      rw [code, ← fill_store, ← fill_put, eval_bind, eval_forEach, r1]
      simp only [one]
      simp only [eval_pure, fillBatch, Option.map_map, bt]; rfl
    · by_cases n : B' = B
      · exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_finRange a, n ▸ rfl⟩)
      · exact List.mem_append_right _ (S.rel.signs.tries _ B' a (keep (a := a) (fun u => n u.2) ▸ u))
    · by_cases n : y' = y
      exacts [n ▸ Option.isSome_of_mem slot, slot_ne (f := t.m.slot) n ▸ u]
    · simp only [update_self, update_of_ne (apart B' u)]
    · by_cases n : B'.rid G.P = B.rid G.P
      · rw [n, store_self]; nofun
      · rw [store_ne _ _ n]
        exact S.link.bound B' d (other (j := i.2) (B' := B') (fun v => n (by rw [v.2])) ▸ u)
    · by_cases n : d = B.rid G.P
      · subst n
        rw [store_self] at w; cases w
        refine .inr ⟨B, ?_, y, ?_, rfl, bt.symm, fun a => ⟨?_, (cases B a).1.trans (unasked a)⟩⟩
        · simp only [update_self]; rfl
        · exact (congrFun (update_self ..) B).trans (update_self ..)
        · show _ = (t' i.2 B a).fixed.map _; rw [here, Option.map_map]; rfl
      · rw [store_ne _ _ n] at w; exact .inl w
    · by_cases n : d = B.rid G.P
      · rw [n, store_self] at w; cases w
      · rwa [store_ne _ _ n] at w
end World
set_option maxHeartbeats 1600000 in
theorem batch_steps : Followed fun r x => ¬ Signing r x := fun E L kem G Γ s t i run x₀ z x p S n => by
  have f := World.fill_run (G := G) (t.who i p) p run
  cases e : p.run run <;> cases x <;> rw [e] at n f <;> first
    | exact (n trivial).elim
    | exact World.start_step S e
    | exact World.reveal_step S e
    | exact World.toss_step S e
    | exact World.bodies_step S e
    | exact S.refuse (by simp only [thin, e]) (by simp only [stepWith, step, f, World.fillRun])
end Graupel.Reshare.Moves.Mirror
