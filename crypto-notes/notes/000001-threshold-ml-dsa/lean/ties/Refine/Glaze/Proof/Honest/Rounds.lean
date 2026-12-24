import Refine.Glaze.Proof.Honest.Pool
/-! # The rounds of a block -/
noncomputable section
namespace Refine.Glaze.Honest
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable {O : Outside} {Γ : Setting} {ρ : Ranges} {S : Session}

section
variable (O Γ S) (p0 : ℕ → Pool) (drawn : ℕ → List (Latent × Nonce)) (scores : ℕ → List F)
def padSeed (i : ℕ) : Bytes := read (stream O.H "glaze/commit" [S.seed 7 i, S.id, two i, two S.b]) 0 32
def cm (i : ℕ) : Bytes := padCommit O.H S.id i S.b (padSeed O S i)
def cellsOut (d : List (Latent × Nonce)) (i : ℕ) : Bytes := (List.range Γ.perBlock).flatMap fun k =>
  pack Γ.bits (padded Γ (fun k => d[k]!.2.cells) (fun k => cellPad O.H S.id i S.b (padSeed O S i) k Γ.cells Γ.bits) k)
/-- The ready pool with the block in the state x. -/
def holds (x : Block) (i : ℕ) : Pool := (ready O Γ S p0 i).put S.b x
def mu : Bytes := read (O.shake (Γ.tr ++ [0, 0] ++ S.M)) 0 64
def bound : Bound := ⟨digest O.H "glaze/content" ([S.id, seedT O Γ S p0, two S.b] ++ S.set.map two ++ [mu O Γ S] ++
  S.set.map (cm O S) ++ [S.sums Γ]), mu O Γ S, S.sums Γ, S.set.map (cm O S), [], []⟩
def cells : List (List ℕ) := (List.range Γ.perBlock).map fun k => (List.range Γ.cells).map fun x =>
  (S.set.map fun i => (drawn i)[k]!.2.cells[x]!).sum % 2 ^ Γ.bits
def scored (s : List F) : Bound :=
  { bound O Γ S p0 with picks := (cells Γ S drawn).map fun x => O.steer (mu O Γ S) x S.set.length, scores := s }
def listed : List F := S.set.map fun i => (scores i)[S.k]!
def link (i : ℕ) : Four := (shares O Γ S p0 i)[S.b * Γ.perBlock + S.k]!
def proved (i : ℕ) : Pool := ((holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn (scores i))) i).wipe Γ S.b).put S.b
  (.proved (drawn i)[S.k]!.2.y (link O Γ S p0 i) (scored O Γ S p0 drawn (scores i)) S.k (listed S scores))
/-- What member i sent in Prove. -/
structure Sent (i : ℕ) (values : List F) (proof : Bytes) : Prop where
  lengths : values.length = 1035 ∧ proof.length < 2 ^ 30
  leaf : O.leaf (context S.id i S.b) (p0 i).seeds[S.b]! ((S.key i).before (p0 i).fixed[S.b * Γ.perBlock + S.k]!
    (p0 i).coins[S.b * Γ.perBlock + S.k]!) = some (some values)
  passes : ∀ pick, (scored O Γ S p0 drawn (scores i)).picks[S.k]! = some pick → ∃ st, (p0 i).statement O Γ (toss O Γ S p0) i S.b S.k
    pick.c (bound O Γ S p0).content (scores i)[S.k]! (link O Γ S p0 i) (p0 i).digests[S.b]! values = some st ∧
    O.verify st proof ≠ some false
end

variable (D : S.Dealt O Γ ρ) {p0 : ℕ → Pool} (F0 : ∀ i ∈ S.set, Fresh O Γ ρ S i (p0 i))
  {drawn : ℕ → List (Latent × Nonce)} {scores : ℕ → List F}
include D F0

theorem holds_at (x) {i} (hi : i ∈ S.set) : (holds O Γ S p0 x i).state[S.b]! = x := by
  have : S.b < (p0 i).state.length := by rw [(F0 i hi).state]; simpa using D.sizes.2.2.1
  simp [holds, Pool.put, ready, linked, getElem!_pos, this]
omit D F0 in
theorem holds_put (x y i) : (holds O Γ S p0 x i).put S.b y = holds O Γ S p0 y i := by simp [holds, Pool.put]

theorem round7 (a : ∀ i ∈ S.set, (S.state 7 i).pool = some (ready O Γ S p0 i)) (h : S.Played O Γ 7) {i} (hi : i ∈ S.set) :
    ∃ d : List (Latent × Nonce), (∀ k < Γ.perBlock, d[k]!.2.cells.length = Γ.cells) ∧
      S.result 7 i = .ok (cm O S i ++ cellsOut O Γ S d i) ∧
      (S.state 8 i).pool = some (holds O Γ S p0 (.committed d (padSeed O S i) (cm O S i)) i) := by
  obtain ⟨p', g, e⟩ := on_pool (a i hi) (h i hi)
  obtain ⟨s1, -, s3, s4, -⟩ := D.sizes
  have id : (ready O Γ S p0 i).id = S.id := (F0 i hi).id
  have sh := D.shaped i hi
  rw [Session.head, ← id] at g
  rcases keep_split g with ⟨_, -, g'⟩ | ⟨_, r, g'⟩
  · refine (commit_err (id ▸ s1) ((F0 i hi).blocks ▸ s3) (by omega) ?_ rfl g').elim
    simp [ready, linked, (F0 i hi).state, getElem!_pos, s3]
  · obtain ⟨b, t, d, j, h1, -, -, h2, h3, rfl, rfl⟩ := commit_ok g'
    have h0 := head_app (f := fun id b => pure (id, b)) (s := []) (b := S.b) (id ▸ s1 : (ready O Γ S p0 i).id.length = 32) (by omega) rfl
    rw [List.append_nil] at h0
    obtain rfl : S.b = b := (Prod.mk.inj (Except.ok.inj (h0.symm.trans h1))).2
    obtain ⟨-, f⟩ := History.drawFold_each (O := S.outside O i) (κ := S.key i) (t := t) h3
    rw [id, (D.keys i hi).1] at r e
    refine ⟨d, fun k hk => ?_, r, e⟩
    obtain ⟨_, _, f⟩ := f k hk
    obtain ⟨rot, f1, _, f2, f3⟩ := History.attempt_inv f
    exact (sh.nonce _ _ _ (sh.latent _ _ _ _ _ ((F0 i hi).fixed _ (by nlinarith)) (sh.expand _ _ _ _ f1) _ f2) _ f3).2.2.1

omit D F0 in
theorem sums_of {P} (a : Did S 7 (fun i => cm O S i ++ cellsOut O Γ S (drawn i) i) P)
    (hc : ∀ i ∈ S.set, ∀ k < Γ.perBlock, (drawn i)[k]!.2.cells.length = Γ.cells) :
    (S.all 7).map (·.take 64) = S.set.map (cm O S) ∧ (S.sums Γ).length = Γ.perBlock * (Γ.cells * Γ.bits / 8) ∧
      openSums O.H Γ S.id S.set S.b (S.sums Γ) (S.set.map (padSeed O S)) = some (cells Γ S drawn) := by
  obtain ⟨s, h1, h2, h3⟩ := sums_open (set := S.set) O.H S.id S.b (fun i k => (drawn i)[k]!.2.cells) (padSeed O S) hc
  have l i : (cm O S i).length = 64 := digest_length ..
  have : S.sums Γ = s := by
    rw [Session.sums, a.all, List.map_map, show ((·.drop 64) ∘ fun i => cm O S i ++ cellsOut O Γ S (drawn i) i) =
      fun i => cellsOut O Γ S (drawn i) i from funext fun i => List.drop_left' (l i)]
    exact congrArg (·.getD []) h1
  rw [this, a.all, List.map_map]
  exact ⟨List.map_congr_left fun i _ => List.take_left' (l i), h2, h3⟩
theorem round8 (a : Did S 7 (fun i => cm O S i ++ cellsOut O Γ S (drawn i) i)
      fun i => holds O Γ S p0 (.committed (drawn i) (padSeed O S i) (cm O S i)) i)
    (hc : ∀ i ∈ S.set, ∀ k < Γ.perBlock, (drawn i)[k]!.2.cells.length = Γ.cells) (h : S.Played O Γ 8) :
    Did S 8 (padSeed O S) fun i => holds O Γ S p0 (.bound (drawn i) (bound O Γ S p0)) i := fun i hi =>
  on_ok (f := fun p => p.reveal _ _ _ _) (a i hi).2 (h i hi) (by
    obtain ⟨s1, s2, s3, s4, -⟩ := D.sizes
    obtain ⟨e1, e2, -⟩ := sums_of a hc
    have id : (holds O Γ S p0 (.committed (drawn i) (padSeed O S i) (cm O S i)) i).id = S.id := (F0 i hi).id
    have := reveal_eq (O := S.outside O i) (p := holds O Γ S p0 (.committed (drawn i) (padSeed O S i) (cm O S i)) i) (cm O S) (id ▸ s1) ((F0 i hi).blocks ▸ s3) (by omega) s2 (F0 i hi).set hi (F0 i hi).place
      rfl (fun _ _ => digest_length ..) e2 (holds_at D F0 _ hi)
    simp only [id, holds_put] at this
    rw [e1]
    exact this)
theorem round9 (a : Did S 8 (padSeed O S) fun i => holds O Γ S p0 (.bound (drawn i) (bound O Γ S p0)) i)
    (ho : openSums O.H Γ S.id S.set S.b (S.sums Γ) (S.set.map (padSeed O S)) = some (cells Γ S drawn)) (h : S.Played O Γ 9)
    {i} (hi : i ∈ S.set) : S.Excused O Γ 9 i ∨ ∃ s : List F, s.length = Γ.perBlock ∧ S.result 9 i = .ok (putF s) ∧
      (S.state 10 i).pool = some (holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn s)) i) := by
  obtain ⟨p', g, e⟩ := on_pool (a i hi).2 (h i hi)
  obtain ⟨s1, -, s3, s4, -⟩ := D.sizes
  have id : (holds O Γ S p0 (.bound (drawn i) (bound O Γ S p0)) i).id = S.id := (F0 i hi).id
  have := score_run (O := S.outside O i) (κ := S.key i) (seed := S.seed 9 i)
    (p := holds O Γ S p0 (.bound (drawn i) (bound O Γ S p0)) i) (padSeed O S) (id ▸ s1) ((F0 i hi).blocks ▸ s3) (by omega)
    (F0 i hi).set (fun _ _ => read_length ..) (holds_at D F0 _ hi) rfl (by rw [id]; rfl) (by rw [id]; exact ho)
  rw [id] at this
  rw [a.all, Session.head, this] at g
  rcases keep_split g with ⟨_, r, g'⟩ | ⟨_, r, g'⟩
  · simp only [err_bind, err_pure, and_false, exists_false, or_false] at g'
    obtain ⟨rfl, k, hk, pick, e1, e2⟩ := scoreFold_err g'
    refine .inl ⟨r, .inr (.inl ⟨rfl, cells Γ S drawn, by rw [Session.opened, a.all]; exact ho, k, hk, pick, ?_, e2⟩)⟩
    have : k < (cells Γ S drawn).length := by simpa [cells] using hk
    rw [getElem!_pos _ k (by simpa using this), List.getElem_map] at e1
    rw [getElem!_pos _ k this]
    exact e1
  · obtain ⟨⟨s, j⟩, g1, z⟩ := run_bind.1 g'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 z)
    exact .inr ⟨s, (History.scoreFold_each g1).1, r, by rw [e, holds_put]; rfl⟩

omit F0 in
theorem sent_eq {P} (a : Did S 9 (fun i => putF (scores i)) P) (hs : ∀ i ∈ S.set, (scores i).length = Γ.perBlock) :
    S.set.flatMap S.sent = putF (listed S scores) ∧ (S.set.map fun i => (number (S.sent i) : F)) = listed S scores := by
  have e i (hi : i ∈ S.set) : S.sent i = le 6 (scores i)[S.k]!.val := by
    have : S.k < (scores i).length := by rw [hs i hi]; exact D.sizes.2.2.2.2.1
    rw [Session.sent, a.out hi, putF, List.flatMap, chunk _ _ (by simp) (by simpa using this)]
    simp [getElem!_pos, this]
  refine ⟨?_, List.map_congr_left fun i hi => by rw [e i hi, number_le, Nat.mod_eq_of_lt (val_lt _), ZMod.natCast_zmod_val]⟩
  rw [putF, listed, List.flatMap_map]
  exact List.flatMap_congr e
omit F0 in
theorem pick_of {P} (a : Did S 8 (padSeed O S) P)
    (ho : openSums O.H Γ S.id S.set S.b (S.sums Γ) (S.set.map (padSeed O S)) = some (cells Γ S drawn)) {pick} (h : S.Names O Γ pick) (s) :
    (scored O Γ S p0 drawn s).picks[S.k]! = some pick := by
  obtain ⟨⟨x, e, h⟩, -⟩ := h
  rw [Session.opened, a.all, ho] at e
  cases e
  have : S.k < (cells Γ S drawn).length := by simpa [cells] using D.sizes.2.2.2.2.1
  simpa [scored, mu, getElem!_pos, this] using h
theorem round10 (a : Did S 9 (fun i => putF (scores i)) fun i => holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn (scores i))) i)
    (hs : ∀ i ∈ S.set, (scores i).length = Γ.perBlock) {pick} (hp : ∀ s, (scored O Γ S p0 drawn s).picks[S.k]! = some pick)
    (hw : InWindow Γ (listed S scores)) (h : S.Played O Γ 10) {i} (hi : i ∈ S.set) :
    S.Excused O Γ 10 i ∨ ∃ x : List F × Bytes, Sent O Γ S p0 drawn scores i x.1 x.2 ∧ S.result 10 i =
      .ok (reply Γ (p0 i) S.b S.k (Pool.head O Γ (bound O Γ S p0).content pick) (scores i)[S.k]! (link O Γ S p0 i) x.1 x.2) ∧
      (S.state 11 i).pool = some (proved O Γ S p0 drawn scores i) := by
  obtain ⟨p', g, e⟩ := on_pool (a i hi).2 (h i hi)
  obtain ⟨s1, -, s3, s4, s5, s6, -⟩ := D.sizes
  have id : (holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn (scores i))) i).id = S.id := (F0 i hi).id
  have gk : S.b * Γ.perBlock + S.k < (p0 i).coins.length := by rw [(F0 i hi).count]; nlinarith
  have c := called_eq (Γ := Γ) (p := holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn (scores i))) i) (listed S scores) (id ▸ s1) ((F0 i hi).blocks ▸ s3) (by omega) s5 (by omega)
    (by rw [listed, List.length_map]; exact congrArg _ (F0 i hi).set.symm) (holds_at D F0 _ hi) (fun z => by simpa [z] using hp (scores i))
  obtain ⟨leaves, -, -, lf⟩ := (F0 i hi).made.leaves
  obtain ⟨values, lf, -⟩ := lf _ gk
  rw [show (S.b * Γ.perBlock + S.k) / Γ.perBlock = S.b by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt s5, Nat.zero_add]] at lf
  rw [id] at c
  rw [(sent_eq D a hs).1, Session.head, Pool.prove, c] at g
  rcases keep_split g with ⟨_, r, g'⟩ | ⟨_, r, g'⟩
  · simp only [err_bind, err_pure, and_false, exists_false, or_false] at g'
    obtain ⟨rfl, z⟩ := openLeaf_err (O := S.outside O i)
      (p := holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn (scores i))) i) (t := toss O Γ S p0) (hp _) ⟨by
      rw [show (holds O Γ S p0 _ i).place = _ from (F0 i hi).place, listed, map_place _ hi]; rfl, hw⟩ rfl lf g'
    rw [(D.keys i hi).1] at z
    rw [(F0 i hi).id, (D.keys i hi).1] at lf
    exact .inl ⟨r, .inr (.inr ⟨rfl, _, (a i hi).2, _, rfl, _, _, holds_at D F0 _ hi, pick, hp _, values,
      congrArg Option.join lf, z⟩)⟩
  · obtain ⟨⟨out, links⟩, g1, z⟩ := run_bind.1 g'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 z)
    obtain ⟨l, st, proof, y, s, s', t1, t2, rfl⟩ := openLeaf_gives (O := S.outside O i)
      (p := holds O Γ S p0 (.bound (drawn i) (scored O Γ S p0 drawn (scores i))) i) (t := toss O Γ S p0) (hp _) rfl lf g1
    have lk := statement_links (κ := S.key i) (p0 i).fixed[S.b * Γ.perBlock + S.k]! _ (l ▸ t1)
    obtain rfl : link O Γ S p0 i = links := by
      rw [l, link, shares, ← (F0 i hi).coins, getElem!_pos (List.map _ _) _ (by simpa using gk), List.getElem_map]
      exact congrArg (Coin.link · _) (getElem!_pos (p0 i).coins _ gk).symm
    rw [(F0 i hi).id, (D.keys i hi).1] at lf
    rw [(D.keys i hi).1] at t1
    refine .inr ⟨(values, proof), ⟨⟨(D.shaped i hi).leaf _ _ _ _ (by rw [show (S.outside O i).leaf _ _ _ = _ from lf]; rfl),
      (D.shaped i hi).prove _ _ _ _ _ _ (by rw [t2]; rfl)⟩, lf, fun q' e' => ?_⟩, r, e⟩
    obtain rfl : pick = q' := Option.some.inj ((hp _).symm.trans e')
    exact ⟨st, t1, D.complete _ _ _ _ _ lk _ (congrArg Option.join t2)⟩
theorem round11 {x : ℕ → List F × Bytes} (pick : Pick) (a : Did S 10 (fun i =>
      reply Γ (p0 i) S.b S.k (Pool.head O Γ (bound O Γ S p0).content pick) (scores i)[S.k]! (link O Γ S p0 i) (x i).1 (x i).2) (proved O Γ S p0 drawn scores))
    (hx : ∀ i ∈ S.set, Sent O Γ S p0 drawn scores i (x i).1 (x i).2) (hp : ∀ s, (scored O Γ S p0 drawn s).picks[S.k]! = some pick)
    (h : S.Played O Γ 11) {i} (hi : i ∈ S.set) : S.result 11 i = .ok ((proved O Γ S p0 drawn scores i).respond O Γ (S.key i)
      (bound O Γ S p0).content (S.b * Γ.perBlock + S.k) pick.c (drawn i)[S.k]!.2.y) := by
  obtain ⟨p', g, -⟩ := on_pool (a i hi).2 (h i hi)
  obtain ⟨s1, -, s3, s4, s5, s6, s7⟩ := D.sizes
  have hn : S.set.Nodup := D.set.2.2.1.imp ne_of_lt
  have gk : S.b * Γ.perBlock + S.k < S.blocks * Γ.perBlock := by nlinarith
  have tree j (hj : j ∈ S.set) : ∃ leaves : List Bytes, (p0 j).tree = levels O.H ((p0 j).digests ++ leaves) ∧
      leaves.length = S.blocks * Γ.perBlock ∧ (∀ y ∈ (p0 j).digests ++ leaves, y.length = 64) ∧ leaves[S.b * Γ.perBlock + S.k]! =
        O.leafDigest (context S.id j S.b) S.k (x j).1 (p0 j).salts[S.b * Γ.perBlock + S.k]! := by
    obtain ⟨leaves, l, t, lf⟩ := (F0 j hj).made.leaves
    refine ⟨leaves, t, l.trans (F0 j hj).count, (F0 j hj).wide leaves l fun k hk => let ⟨_, _, b⟩ := lf k hk; ⟨_, _, _, _, b⟩, ?_⟩
    obtain ⟨v, l1, l2⟩ := lf _ ((F0 j hj).count ▸ gk)
    rw [show (S.b * Γ.perBlock + S.k) / Γ.perBlock = S.b by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt s5, Nat.zero_add], (F0 j hj).id, (D.keys j hj).1] at l1 l2
    rw [l2, Nat.mul_add_mod_of_lt s5, Option.some.inj (Option.some.inj (l1.symm.trans (hx j hj).leaf))]
  set P := proved O Γ S p0 drawn scores i with hP
  have id : P.id = S.id := (F0 i hi).id
  have st : P.set = S.set := (F0 i hi).set
  have bl : P.blocks = S.blocks := (F0 i hi).blocks
  have rs := replies_eq (p := P) (S.out 10) st hn hi (F0 i hi).place fun j hj => by
    obtain ⟨leaves, t, l, w, -⟩ := tree j hj
    rw [a.out hj]
    exact reply_length (head_length (digest_length ..)) ((F0 j hj).blocks ▸ s3) s5 ((F0 j hj).blocks ▸ s4) s6 s7 t (F0 j hj).made.digests.1
      ((F0 j hj).blocks ▸ l) w ((F0 j hj).made.salts _ ((F0 j hj).count ▸ gk)) (hx j hj).lengths.1 (hx j hj).lengths.2
  have ok := release_ok (O := S.outside O i) (Γ := Γ) (κ := S.key i) (b := S.b) (k := S.k) (y := (drawn i)[S.k]!.2.y)
    (sent := listed S scores) (t := toss O Γ S p0) (link O Γ S p0) st hn hi (F0 i hi).place rs rfl (hp (scores i)) (fun l hl ne => by
      have hj := at_mem hl
      have ne' : S.set[l]! ≠ i := fun z => ne (((place_iff hn hi hl).2 z).trans (F0 i hi).place.symm)
      obtain ⟨leaves, t, n, w, lf⟩ := tree _ hj
      obtain ⟨s', t1, t2⟩ := (hx _ hj).passes pick (hp _)
      rw [map_at _ hl, if_neg ne', a.out hj, listed, map_at _ hl]
      refine checkReply_ok (O := S.outside O i) (p := P) (digest_length ..) ((F0 _ hj).id.trans id.symm)
        ((F0 _ hj).blocks.trans bl.symm) (bl ▸ s3) s5 t (by rw [(F0 _ hj).made.digests.1, (F0 _ hj).blocks, bl]) (bl ▸ n) w
        (map_at _ hl) ((F0 _ hj).made.salts _ ((F0 _ hj).count ▸ gk)) (hx _ hj).lengths.1 (hx _ hj).lengths.2 (by rw [id, st]; exact lf)
        ?_ t2
      rw [← t1, st]
      simp only [Pool.statement, id, (F0 _ hj).id]
      rfl) (by
      simp only [toss, getElem!_pos, List.length_map, List.length_range, gk, List.getElem_map, List.getElem_range]; rfl)
  have at' : P.state[S.b]! = .proved (drawn i)[S.k]!.2.y (link O Γ S p0 i) (scored O Γ S p0 drawn (scores i)) S.k (listed S scores) := by
    have : S.b < (p0 i).state.length := by rw [(F0 i hi).state]; simpa using s3
    simp [hP, proved, holds, Pool.put, Pool.wipe, ready, linked, getElem!_pos, this]
  have hd : S.head.length = 34 := by simp [Session.head, s1, two_length]
  have hb : number (((S.head ++ S.set.flatMap fun j => if j = i then [] else le 4 (S.out 10 j).length ++ S.out 10 j).drop 32).take 2) =
    S.b := blockIn_head s1 (by omega)
  simp only [Pool.answer] at g
  rw [if_neg (by simp [hd]), hb, if_pos ⟨by
    rw [Session.head, List.append_assoc, List.take_left' s1, id], bl ▸ s3⟩, at', List.drop_left' hd] at g
  obtain ⟨r, g', z⟩ := Option.map_eq_some_iff.1 g
  rw [← (Prod.mk.inj z).1]
  cases r with
  | error e => exact (ok.1 e g').elim
  | ok out => rw [ok.2 out g']; rfl

end Refine.Glaze.Honest
