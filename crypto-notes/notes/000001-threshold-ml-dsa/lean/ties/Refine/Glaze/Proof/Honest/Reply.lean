import Refine.Glaze.Proof.Honest.Block
/-! # Prove and Answer on well-made requests -/
noncomputable section
namespace Refine.Glaze.Honest
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

open Parse
variable {O O' : Outside} {Γ : Setting} {κ : Key} {p p' : Pool} {set : List ℕ}

theorem level_wide (H : Hash) (leaves : List Bytes) (h : ∀ x ∈ leaves, x.length = 64) {j i : ℕ} (hj : j ≤ depth leaves.length)
    (hi : i < 2 ^ (depth leaves.length - j)) : (((levels H leaves)[j]!)[i]!).length = 64 := by
  obtain ⟨l1, l2⟩ := levels_lengths H leaves
  have hl := l2 j (by omega)
  rw [getElem!_pos ((levels H leaves)[j]!) i (by omega)]
  refine (?_ : ∀ x ∈ (levels H leaves)[j]!, x.length = 64) _ (List.getElem_mem _)
  rw [getElem!_pos _ j (by omega)]
  simp only [levels, List.getElem_map, List.getElem_range]
  cases j with
  | zero =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · simp [(List.mem_replicate.1 hx).2]
  | succ j =>
    rw [Function.iterate_succ_apply']
    intro x hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    exact read_length _ _ _
theorem root_wide (H : Hash) (leaves : List Bytes) (h : ∀ x ∈ leaves, x.length = 64) : (root (levels H leaves)).length = 64 := by
  rw [root, (levels_lengths H leaves).1]
  exact level_wide H leaves h le_rfl (by simp)
theorem path_wide (H : Hash) (leaves : List Bytes) (h : ∀ x ∈ leaves, x.length = 64) {i : ℕ} (hi : i < leaves.length) :
    (path (levels H leaves) i).length = depth leaves.length ∧ ∀ x ∈ path (levels H leaves) i, x.length = 64 := by
  rw [path, (levels_lengths H leaves).1]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj : j < depth leaves.length := by simpa using hj
  refine level_wide H leaves h hj.le (Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega)))
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj.le]
  exact hi.trans_le (le_pow_depth _)

theorem openLeaf_err {b k rho bd sent seed pick t values e} (h1 : bd.picks[k]! = some pick)
    (h2 : sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent) (ht : p.toss = some t)
    (hl : O.leaf (context p.id κ.id b) p.seeds[b]! (κ.before p.fixed[b * Γ.perBlock + k]! p.coins[b * Γ.perBlock + k]!) =
      some (some values)) (h : Refuses (p.openLeaf O Γ κ b k rho bd sent seed) e) :
    e = .nobody ∧ ∃ st ∈ p.statement O Γ t κ.id b k pick.c bd.content bd.scores[k]! (p.coins[b * Γ.perBlock + k]!.link t.lambda)
      p.digests[b]! values, O.prove st (κ.before p.fixed[b * Γ.perBlock + k]! p.coins[b * Γ.perBlock + k]!)
        (((rho + 2 ^ 53) / 2 ^ 54) % 2 ^ 32).toNat p.seeds[b]! seed = some none := by
  unfold Pool.openLeaf at h
  simp only [h1, ht, orElse, Option.elim, lift_bind, need_true h2, err_bind, err_call, hl, err_option, err_pure, and_false,
    exists_false, or_false, false_or, Option.some.injEq, reduceCtorEq, false_and] at h
  obtain ⟨_, v, st, s, h, rfl⟩ := h
  simp only [run_call, hl, Option.some.injEq] at v
  subst v
  exact ⟨rfl, st, run_option.1 s, h⟩
/-- The reply to Prove. -/
def reply (Γ : Setting) (p : Pool) (b k : ℕ) (content : Bytes) (o : F) (links : Four) (values : List F) (proof : Bytes) : Bytes :=
  Pool.view content k o ++ putF (List.ofFn links) ++ putF values ++ p.salts[b * Γ.perBlock + k]! ++
    (path p.tree (p.blocks + (b * Γ.perBlock + k))).flatten ++ p.digests[b]! ++ (path p.tree b).flatten ++ le 4 proof.length ++ proof
theorem openLeaf_gives {b k rho bd sent seed pick t values out links} (h1 : bd.picks[k]! = some pick) (ht : p.toss = some t)
    (hl : O.leaf (context p.id κ.id b) p.seeds[b]! (κ.before p.fixed[b * Γ.perBlock + k]! p.coins[b * Γ.perBlock + k]!) =
      some (some values)) (h : (p.openLeaf O Γ κ b k rho bd sent seed).Gives (out, links)) :
    links = p.coins[b * Γ.perBlock + k]!.link t.lambda ∧ ∃ st proof r s s',
      p.statement O Γ t κ.id b k pick.c bd.content bd.scores[k]! links p.digests[b]! values = some st ∧
      O.prove st (κ.before p.fixed[b * Γ.perBlock + k]! p.coins[b * Γ.perBlock + k]!) r s s' = some (some proof) ∧ out = reply Γ p b k (Pool.head O Γ bd.content pick) bd.scores[k]! links values proof := by
  unfold Pool.openLeaf at h
  simp only [h1, ht, orElse, Option.elim, lift_bind, run_bind, run_call, hl, run_option, run_pure, Option.some.injEq] at h
  obtain ⟨_, -, _, rfl, st, h2, proof, h3, h⟩ := h
  cases h
  exact ⟨rfl, st, proof, _, _, _, h2, h3, rfl⟩
/-- The links of the statement are true on the values that the prover gets. -/
theorem statement_links {t party b k c content o block values st} (f : Fixed) (x : Coin)
    (h : p.statement O Γ t party b k c content o (x.link t.lambda) block values = some st) :
    ∀ j < 4, st.links[j]! = (κ.before f x).mu[j]! + st.lambda[j]! * (κ.before f x).e := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  intro j hj
  interval_cases j <;> simp [Key.before, Coin.link]
theorem view_length {content : Bytes} {k o} (h : content.length = 64) : (Pool.view content k o).length = 72 := by
  simp [Pool.view, h, two_length, putF_len]
theorem four_ofFn (x : Four) : four (List.ofFn x) = x := by
  funext j
  fin_cases j <;> simp [four]

theorem head_length {content : Bytes} {pick} (h : content.length = 64) : (Pool.head O Γ content pick).length = 64 := by
  unfold Pool.head
  split
  · exact h
  · simp [digest, Mldsa.read]
/-- A member p checks the reply of the honest member p' at place l. -/
theorem checkReply_ok {t b k l o links values proof st} {c : Pick} {content : Bytes} {leaves : List Bytes} (hc : content.length = 64)
    (hid : p'.id = p.id) (hB : p'.blocks = p.blocks) (hb : b < p.blocks) (hk : k < Γ.perBlock)
    (htree : p'.tree = levels O.H (p'.digests ++ leaves)) (hd : p'.digests.length = p.blocks)
    (hn : leaves.length = p.blocks * Γ.perBlock) (hw : ∀ x ∈ p'.digests ++ leaves, x.length = 64) (hr : p.roots[l]! = root p'.tree)
    (hs : (p'.salts[b * Γ.perBlock + k]!).length = Γ.salt) (hv : values.length = 1035) (hp : proof.length < 2 ^ 30)
    (hleaf : leaves[b * Γ.perBlock + k]! = O.leafDigest (context p.id p.set[l]! b) k values p'.salts[b * Γ.perBlock + k]!)
    (hst : p.statement O Γ t p.set[l]! b k c.c content o links p'.digests[b]! values = some st) (hver : O.verify st proof ≠ some false) :
    let x := p.checkReply O Γ t b k content c l o (reply Γ p' b k (Pool.head O Γ content c) o links values proof)
    (∀ e, ¬ Refuses x e) ∧ ∀ y, x.Gives y → y = links := by
  replace hc := head_length (O := O) (Γ := Γ) (pick := c) hc
  unfold Pool.checkReply
  generalize Pool.head O Γ content c = hd' at hc ⊢
  have gk : b * Γ.perBlock + k < p.blocks * Γ.perBlock := by nlinarith
  have len : (p'.digests ++ leaves).length = p.blocks + p.blocks * Γ.perBlock := by simp [hd, hn]
  have w1 := path_wide O.H _ hw (i := p.blocks + (b * Γ.perBlock + k)) (by omega)
  have w2 := path_wide O.H _ hw (i := b) (by omega)
  have a1 := leads_root O.H (p'.digests ++ leaves) (p.blocks + (b * Γ.perBlock + k)) (by omega)
  have a2 := leads_root O.H (p'.digests ++ leaves) b (by omega)
  have g1 : (p'.digests ++ leaves)[p.blocks + (b * Γ.perBlock + k)]! = leaves[b * Γ.perBlock + k]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, hd]
  have g2 : (p'.digests ++ leaves)[b]! = p'.digests[b]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left, hd, hb]
  have dw : (p'.digests[b]!).length = 64 := hw _ (List.mem_append_left _ (by simp [getElem!_pos, hd, hb]))
  rw [← htree, len] at w1 w2
  rw [← htree, ← hr] at a1 a2
  rw [g1, hleaf, ← Nat.add_assoc] at a1
  rw [g2] at a2
  have rd : (Pool.readProved Γ (depth (p.blocks + p.blocks * Γ.perBlock))).all (reply Γ p' b k hd' o links values proof) =
      .ok ⟨links, values, p'.salts[b * Γ.perBlock + k]!, path p'.tree (p.blocks + b * Γ.perBlock + k), p'.digests[b]!,
        path p'.tree b, proof⟩ := Parse.all_ok.2 (by
    simp only [Pool.readProved, reply, List.append_assoc, bind_some, pure_some, hB, Nat.add_assoc]
    exact ⟨_, _, take_app (view_length hc), _, _, elements_app (by simp), _, _, elements_app hv, _, _, take_app hs, _, _,
      many_app w1.1 w1.2, _, _, take_app dw, _, _, many_app w2.1 w2.2, _, _,
      by simpa using string_app (s := []) (x := proof) (by omega), by rw [four_ofFn], rfl⟩)
  have vw : 72 ≤ (reply Γ p' b k hd' o links values proof).length ∧
      (reply Γ p' b k hd' o links values proof).take 72 = Pool.view hd' k o := by
    simp only [reply, List.append_assoc]
    exact ⟨by simp [view_length hc], List.take_left' (view_length hc)⟩
  simp only [need_true vw, lift_bind, rd, Except.toOption, orElse, Option.elim, need_true a1, need_true a2, hst, err_bind, err_option,
    run_option, err_except, err_need, err_pure, run_bind, run_pure, and_false, exists_false, or_false, false_or, Option.some.injEq]
  refine ⟨?_, ?_⟩
  · rintro e ⟨_, rfl, a, h, h', -⟩
    exact hver (by rw [h]; simpa using h')
  · rintro y ⟨_, -, _, -, _, -, rfl⟩
    rfl
theorem reply_length {b k o links values} {content proof : Bytes} {leaves : List Bytes} (hc : content.length = 64)
    (hb : b < p.blocks) (hk : k < Γ.perBlock) (h16 : p.blocks < 2 ^ 16) (k16 : Γ.perBlock ≤ 2 ^ 16) (hsalt : Γ.salt < 2 ^ 10)
    (htree : p.tree = levels O.H (p.digests ++ leaves)) (hd : p.digests.length = p.blocks)
    (hn : leaves.length = p.blocks * Γ.perBlock) (hw : ∀ x ∈ p.digests ++ leaves, x.length = 64)
    (hs : (p.salts[b * Γ.perBlock + k]!).length = Γ.salt) (hv : values.length = 1035) (hp : proof.length < 2 ^ 30) :
    (reply Γ p b k content o links values proof).length < 2 ^ 32 := by
  have gk : b * Γ.perBlock + k < p.blocks * Γ.perBlock := by nlinarith
  have len : (p.digests ++ leaves).length = p.blocks + p.blocks * Γ.perBlock := by simp [hd, hn]
  have w1 := path_wide O.H _ hw (i := p.blocks + (b * Γ.perBlock + k)) (by omega)
  have w2 := path_wide O.H _ hw (i := b) (by omega)
  have dw : (p.digests[b]!).length = 64 := hw _ (List.mem_append_left _ (by simp [getElem!_pos, hd, hb]))
  have d : depth (p.digests ++ leaves).length ≤ 33 := by
    rw [len]
    exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by nlinarith)
  rw [← htree] at w1 w2
  simp only [reply, List.length_append, view_length hc, putF_len, List.length_ofFn, hv, hs, flatten_length _ w1.2,
    flatten_length _ w2.2, w1.1, w2.1, dw, le_length] at d ⊢
  omega

/-- Answer, if each other reply passes and gives the share a. -/
theorem release_ok {b k y bd sent t pick rs} {rest : Bytes} (a : ℕ → Four) (hs : p.set = set) (hn : set.Nodup) {i} (hi : i ∈ set)
    (hp : p.place = set.idxOf i) (hr : p.replies.all rest = .ok rs) (ht : p.toss = some t) (h1 : bd.picks[k]! = some pick)
    (hc : ∀ l < set.length, l ≠ p.place → let x := p.checkReply O Γ t b k bd.content pick l sent[l]! rs[l]!
      (∀ e, ¬ Refuses x e) ∧ ∀ y, x.Gives y → y = a set[l]!) (hl : t.links[b * Γ.perBlock + k]! = (set.map a).sum) :
    let x := p.release O Γ κ b k y (a i) bd sent rest
    (∀ e, ¬ Refuses x e) ∧ ∀ out, x.Gives out → out = p.respond O Γ κ bd.content (b * Γ.perBlock + k) pick.c y := by
  have sum {s} (h : ((List.range set.length).foldlM (fun sum l => if l = p.place then pure sum else
      (sum + ·) <$> p.checkReply O Γ t b k bd.content pick l sent[l]! rs[l]!) (a i)).Gives s) : s = (set.map a).sum := by
    have := foldlM_run (fun n s => s = a i + ∑ l ∈ Finset.range n, if l = p.place then 0 else a set[l]!) h (by simp)
      fun l hl s s' e g => by
        rw [Finset.sum_range_succ, ← add_assoc, ← e]
        split at g
        · rw [if_pos ‹_›, add_zero]; exact (run_pure.1 g).symm
        · obtain ⟨y, g', rfl⟩ := run_map.1 g
          rw [if_neg ‹_›, (hc l hl ‹_›).2 y g']
    rw [this, ← range_map (fun l => a set[l]!) a fun _ _ => rfl,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      ← Finset.add_sum_erase _ (fun l => a set[l]!) (Finset.mem_range.2 (at_place hi).1), (at_place hi).2,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (at_place hi).1), if_pos hp.symm, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun l hl => if_neg (hp ▸ Finset.ne_of_mem_erase hl))
  unfold Pool.release
  simp only [hr, ht, h1, orElse, Option.elim, lift_bind, hs, err_bind, err_except, err_need, err_pure, run_bind, run_pure, and_false,
    exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro e (h | ⟨s, h, h', -⟩)
    · obtain ⟨l, hl, s, h⟩ := err_foldlM h
      split at h
      · exact err_pure.1 h
      · rw [map_eq_pure_bind, err_bind] at h
        simp only [err_pure, and_false, exists_false, or_false] at h
        exact (hc l (List.mem_range.1 hl) ‹_›).1 e h
    · exact h' (hl ▸ sum h)
  · rintro out ⟨_, -, _, -, rfl⟩
    rfl

end Refine.Glaze.Honest
