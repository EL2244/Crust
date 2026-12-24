import Sylvanite.Proof.Leak.Code.Defs
import Sylvanite.Proof.Leak.Code.Uniform
import Sylvanite.Proof.Impl.NizkDecsStart
import Sylvanite.Proof.Impl.NizkDecsFinish
import Sylvanite.Proof.Impl.NizkChal
import Sylvanite.Proof.Math.Nizk.WireLink
import Sylvanite.Proof.Math.Leak.PlusCoins
import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Proof.Leak.Code.Grind
/-! What the shared part of the provers declassifies. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Nizk Hash Impl.Merkle Consts Classical
open Leak.Of.sylvanite_core
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

theorem reads_freshL (logN v t) : (Sampler.freshL logN v t).Reads t := by
  induction t with
  | zero => exact .pure _ _
  | succ t ih =>
    refine .word _ _ fun w => ?_
    split
    · exact ih.bind (m := 0) fun _ => .pure _ _
    · exact .pure _ _

theorem reads_positionsL (logN l v) : (Sampler.positionsL logN l v).Reads (l * Sampler.cap) := by
  induction l generalizing v with
  | zero => exact .pure _ _
  | succ l ih =>
    rw [Sampler.positionsL, Nat.succ_mul, Nat.add_comm]
    have := reads_freshL logN v Sampler.cap
    generalize Sampler.freshL logN v Sampler.cap = F at this
    refine this.bind ?_
    rintro ⟨s, _ | c⟩
    · exact .pure _ _
    · exact ((ih _).bind (m := 0) fun _ => .pure _ _).mono (Nat.add_zero _).le

section
variable {m n : Type → Type*} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n] {S : Sylvanite.Merkle.Sim m n} {St Wit Coins Msg Part Leaf X : Type}
  {O : Oracle m St Msg Leaf Digest X} {O' : Oracle n St Msg Leaf Digest X} (h : Oracle.Rel S O O')
  (I : Iop St Wit Coins Msg Part Leaf X) (shown : St → List Msg → List X → Words) (tried : X → Words)
include h

omit [LawfulMonad m] [LawfulMonad n] in
theorem rel_roundsL (st w c r h₀ ms xs) :
    S.rel (I.roundsL shown O st w c r h₀ ms xs) (I.roundsL shown O' st w c r h₀ ms xs) := by
  induction r generalizing h₀ ms xs with
  | zero => exact S.pure _
  | succ r ih =>
    refine S.bind (h.xof _) fun x => ?_
    dsimp only
    split
    · exact S.bind (h.hash _) fun _ => S.bind (ih ..) fun _ => S.pure _
    · exact S.pure _

omit [LawfulMonad m] [LawfulMonad n] in
theorem rel_findNonceL (h₀ r s) : S.rel (I.findNonceL O h₀ r s) (I.findNonceL O' h₀ r s) := by
  induction r generalizing s with
  | zero => exact S.pure _
  | succ r ih =>
    refine S.bind (h.xof _) fun x => ?_
    split
    · exact S.pure _
    · exact S.bind (ih _) fun _ => S.pure _

theorem rel_proveL (st w c) : S.rel (I.proveL shown tried O st w c) (I.proveL shown tried O' st w c) := by
  refine S.bind (h.hash _) fun _ => S.bind (h.hashLeaves I _) fun _ =>
    S.bind (S.build (fun _ _ _ => h.hash _) ..) fun _ => S.bind (h.hash _) fun _ =>
    S.bind (rel_roundsL h I shown ..) fun o => ?_
  rcases o with ⟨l, _ | ⟨h₁, ms, xs⟩⟩
  · exact S.pure _
  refine S.bind (rel_findNonceL h I ..) fun o => ?_
  rcases o with ⟨l', _ | ⟨nonce, x⟩⟩ <;> exact S.pure _
end

theorem uniform_chal_dec (h : Zq.WF z q) (t : U64) (s : Dg) (n : Usize) {dom i : ℕ} (ht : t.bv = tag (dom + 5) i)
    (hi : i < 2 ^ 32) (hB : n.val * 256 ≤ 17 * B) (hB' : B ≤ 2 ^ 64) :
    nizk_decs.uniform_vec.dec z t s n ⦃ d =>
      d = Sampler.rejects q z.bits.val n.val ((rawChal dom B i (digestV s)).stream 0) ⦄ := by
  apply WP.spec_mono (uniform_vec_dec h t s n)
  rintro _ rfl
  have := (⟨dom, fun _ => none, fun _ _ => none, fun _ => []⟩ : Wire Unit Unit Unit).run_chal hashFn
    (Sampler.reads_manyL (Sampler.reads_triesL (fun w => if Sampler.low z.bits.val w < q then
      some (Sampler.low z.bits.val w) else none) Sampler.cap) n.val) hB hB' hi (digestV s) 0
  rw [oracle_chal _ _ hi hB'] at this
  unfold Sampler.rejects Sampler.uniformL
  rw [this, ← ht]; rfl

theorem expand_r_dec (hp : Decs.WF q p B) (s : Dg) (sid : U64) (pr : nizk_proj.Proj) (hr : Proj.WF q pr B)
    (a : Fin 2) (ha : sid.val = a.val) :
    nizk_decs.expand_r.dec p s sid pr ⦃ d =>
      d = (rawChal (Decs.dom p) B 1 (digestV s)).binWords pr.rows.val pr.cols.val a ⦄ := by
  have same : Leak.Same (fun (r : VecU) => [r.val.map (·.val)]) (nizk_decs.expand_r p s sid pr)
      (nizk_decs.expand_r.dec p s sid pr) := by
    unfold nizk_decs.expand_r nizk_decs.expand_r.dec
    refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ =>
      .bind fun ⟨_, _⟩ => .bind fun ⟨_, _⟩ => ?_
    intro b e
    simp only [sylvanite_ct.public_slice, bind_tc_ok, uncurry_apply_pair] at e ⊢
    rw [← Result.ok_injective e, deref_val]; rfl
  apply WP.spec_mono (same.spec (expand_r_spec hp s sid pr hr a ha))
  rintro _ ⟨r, h, rfl⟩
  have := congrArg (List.map BitVec.toNat) h
  simp only [wordsV, List.map_map] at this
  exact congrArg (fun l => [l]) this

theorem gamma_rows_dec (h : Zq.WF z q) (hp : Decs.WF q p B) (s : Dg) :
    nizk_decs.gamma_rows.dec z p s ⦃ d => d = Sampler.rejects q z.bits.val (p.eta.val * p.nr.val)
      ((rawChal (Decs.dom p) B 0 (digestV s)).stream 0) ⦄ := by
  unfold nizk_decs.gamma_rows.dec
  have h5 : tags.N_CHAL.val = 5 := by unfold tags.N_CHAL; rfl
  have hb := usize_big
  have hm : p.eta.val * p.nr.val ≤ 2 ^ 8 * 2 ^ 12 := Nat.mul_le_mul hp.rows.2.2 hp.rows.2.1
  step with dtag_spec hp as ⟨t, ht⟩
  step as ⟨n, hn⟩
  rw [h5] at ht
  have e : n.val = p.eta.val * p.nr.val := hn
  exact e ▸ uniform_chal_dec (B := B) h t s n ht (by simp) (hn ▸ hp.blocks.1) hp.blocks.2.2

section
variable [Fact q.Prime]

theorem challenge_dec (hz : Zq.WF z q) (p : nizk_a.ParamsA) [NeZero p.e.val] (hp : ParamsA.WF q p B)
    (round : Usize) (hr : round.val < 2 ^ 32) (h : Array U64 num(digestWords)#usize) :
    nizk_a.challenge.dec z p round h ⦃ d =>
      let x := rawChal (Decs.dom p.decs) B round.val (digestV h)
      d = Sampler.rejects q z.bits.val p.e.val (x.stream 0) ++
        ((x.unif q z.bits.val p.e.val).map (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm).elim []
          fun r => Words.bit (r = 0 ∨ r = 1) ⦄ := by
  unfold nizk_a.challenge.dec
  have he := hp.ext.pos
  have hk : tags.N_CHAL.val = 5 := by unfold tags.N_CHAL; rfl
  step with dtag_spec hp.decs as ⟨t, ht⟩
  rw [hk] at ht
  step with uniform_chal_dec hz t h p.e ht hr hp.blocks.2 hp.decs.blocks.2.2 as ⟨w, hw⟩
  step with uniform_chal_spec hz t h p.e ht hr hp.blocks.2 hp.decs.blocks.2.2 as ⟨o, ho⟩
  generalize Raw.unif q z.bits.val p.e.val (rawChal (Decs.dom p.decs) B round.val (digestV h)) = d at ho
  cases ho with
  | none => simp [hw]
  | @some r f hf =>
    have hl := hf.len
    have hK : IsK r.val ((Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm f) :=
      hf.congr fun i _ => (kco_symm f i).symm
    generalize hc : (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm f = c at hK
    have key : (c = 0 ∨ c = 1) ↔ r.val[0]!.val ≤ 1 ∧ ∀ i, 1 ≤ i → i < p.e.val → r.val[i]!.val = 0 := by
      have h2 : 1 < q := (Fact.out : q.Prime).one_lt
      have val : ∀ i < p.e.val, ∀ a < q, kco c i = (a : ℕ) ↔ r.val[i]!.val = a := fun i hi a ha => by
        obtain ⟨b1, b2⟩ := IsVec.get hK hi
        rw [← b2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt ha]
      have alg : ∀ a < q, c = algebraMap (ZMod q) _ (a : ℕ) ↔
          r.val[0]!.val = a ∧ ∀ i, 1 ≤ i → i < p.e.val → r.val[i]!.val = 0 := fun a ha => by
        constructor
        · intro e
          refine ⟨(val 0 he a ha).1 (by rw [e, kco_algebraMap]; simp), fun i h1 hi =>
            (val i hi 0 (by omega)).1 (by rw [e, kco_algebraMap, if_neg (by omega)]; simp)⟩
        · rintro ⟨e0, e1⟩
          refine kco_ext fun i hi => ?_
          rw [kco_algebraMap]; split_ifs with h0
          · subst h0; exact (val 0 he a ha).2 e0
          · simpa using (val i hi 0 (by omega)).2 (e1 i (by omega) hi)
      have a0 := alg 0 (by omega)
      have a1 := alg 1 h2
      simp only [Nat.cast_zero, map_zero, Nat.cast_one, map_one] at a0 a1
      rw [a0, a1, ← or_and_right]
      exact and_congr_left' (by omega)
    dsimp only
    step with vidx_spec as ⟨x, ex⟩
    have hx : x ≤ 1#u64 ↔ r.val[0]!.val ≤ 1 := by
      rw [show r.val[0]! = x from ex.symm]; constructor <;> intro <;> scalar_tac
    step with vrange_spec as ⟨s, es⟩
    step with all_zero_spec as ⟨b, hb⟩
    have : b = true ↔ ∀ i, 1 ≤ i → i < p.e.val → r.val[i]!.val = 0 := by
      rw [hb, es, length_slice _ (by omega)]
      constructor
      · intro h i h1 h2
        have := h (i - 1) (by omega)
        rwa [get_slice _ (by omega), show 1 + (i - 1) = i by omega] at this
      · intro h i hi
        rw [get_slice _ hi]; exact h _ (by omega) (by omega)
    rw [← hw, Option.map_some, hc, Option.elim_some, Words.bit]
    by_cases k : c = 0 ∨ c = 1
    · rw [if_pos k, decide_eq_true (hx.2 (key.1 k).1), this.2 (key.1 k).2]; rfl
    · rw [if_neg k]
      have : (decide (x ≤ 1#u64) && b) = false := by
        rw [Bool.eq_false_iff]; intro e
        rw [Bool.and_eq_true, decide_eq_true_eq] at e
        exact k (key.2 ⟨hx.1 e.1, this.1 e.2⟩)
      rw [this]; rfl

theorem start_dec {ι St Msg : Type} [Fintype ι] {n η d : ℕ} (h : Zq.WF z q) (hp : Decs.WF q p B) (ix : ι ≃ Fin n) (hn : p.nr.val = n)
    (hη : p.eta.val = η) (hd : p.d1.val = d + 1) (w : Wire St Msg (Leaf (ZMod q) ι η)) (hw : w.dom = Decs.dom p)
    (hwl : w.leaf = encLeaf z.bits.val ix) (roots : Slice U64)
    (hr : IsVec q (2 ^ p.logn.val) roots.val fun k => (p.psi.val : ZMod q) ^ brv p.logn.val k) (h0 : Dg)
    (rows : Slice VecU) {P M} (hR : RowsRep ix rows.val P (M : Polys (ZMod q) η d)) {t h1}
    (ht : t = treeOf w B p.logn.val fun x => leafAt P M (nttPoint p.logn.val (p.psi.val : ZMod q) x))
    (hh : h1 = hRoot (Decs.dom p) (digestV h0) (t 1)) :
    nizk_decs.start.dec z p roots h0 rows ⦃ o =>
      o = Sampler.rejects q z.bits.val (η * n) ((rawChal (Decs.dom p) B 0 h1).stream 0) ⦄ := by
  unfold nizk_decs.start.dec
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have pn : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hp.logn
  have pp : 0 < 2 ^ p.logn.val := by positivity
  step with commit_spec h hp roots hr rows hR.mat (by omega) (hd ▸ hp.d1.2) as ⟨tree, l1, e1⟩
  have tr : TreeRep p.logn.val tree.val t := by
    refine ⟨l1, e1.unique ⟨fun x hx => ?_, fun i i1 i2 => ?_⟩⟩
    · rw [ht, treeOf, (Sylvanite.Merkle.build_isTree _ _ _).leaf x hx, List.getD_eq_getElem _ _ (by simpa using hx),
        List.getElem_map, List.getElem_range, oracle_leaf w _ (by omega), hw, hwl, encLeaf,
        leaf_values ix hR.deg]
    · rw [ht, treeOf, (Sylvanite.Merkle.build_isTree _ _ _).inner i i1 i2, oracle_node w _ _ (by omega), hw]
  step with vidx tree 1#usize (by rw [l1]; show 1 < _; omega) as ⟨a, ha⟩
  have e2 : digestV a = t 1 := by rw [ha]; exact tr.2 1 le_rfl (by omega)
  step as ⟨s, hs⟩
  step with to_vec_u64 as ⟨out, hout⟩
  have e3 : out.val = a.val := by rw [hout, hs]; simp
  have l3 : out.val.length = num(digestWords) := by rw [e3]; exact a.property
  have e4 : wordsV out.val = List.ofFn (t 1) := by rw [e3, ← ofFn_digestV, e2]
  step with absorb_root_spec hp h0 out.deref (by simp only [Slice.length, deref_val, l3]; rfl) as ⟨g1, hg1⟩
  have e5 : digestV g1 = h1 := by
    rw [hg1, hh, deref_val, e4]; congr 1; funext i
    rw [rootOf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact e5 ▸ hn ▸ hη ▸ gamma_rows_dec h hp g1
end

theorem finish_dec (hp : Decs.WF q p B) {St Wit Coins Msg Part Leaf : Type} (c : Codec St Msg Leaf Part)
    (I : Iop St Wit Coins Msg Part Leaf (Raw B)) (hc : c.dom = Decs.dom p) (hm : I.maxNonce = 2 ^ 32)
    (hg : I.grind = Raw.grind p.grind.val) (s : Dg) (rows tree head) :
    nizk_decs.finish.dec z p s rows tree head ⦃ o =>
      o = closeL c I (Raw.tried p.logn.val p.ell.val) (digestV s) ⦄ := by
  unfold nizk_decs.finish.dec closeL
  have hL := hp.logn
  have hB := hp.blocks.2.2
  have hB1 := hp.blocks.2.1
  step with dtag_query hp as ⟨t0, ht0⟩
  have hg' : ∀ k < 2 ^ 32, (I.grind ((c.oracle B hashFn).xof (.query (digestV s) k)) = true ↔
      grindOk hashFn t0.bv (digestV s) p.grind.val k) := fun k hk => by
    rw [hg, Raw.grind, decide_eq_true_iff, Wire.stream_query _ _ (by omega) hB hk, grindOk, ht0, hc]
  have sc : ∀ r k, k + r ≤ 2 ^ 32 → (I.findNonceL (m := Id) (c.oracle B hashFn) (digestV s) r k).run.1 =
      scan (grindOk hashFn t0.bv (digestV s) p.grind.val) r k := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro k hk
      rw [scan, ← ih (k + 1) (by omega), ← hg' k (by omega)]
      change (if I.grind _ = true then (_ : Words × _) else _).1 = _
      split <;> rfl
  have sn : (I.findNonceL (m := Id) (c.oracle B hashFn) (digestV s) I.maxNonce 0).run.2 =
      I.findNonce (m := Id) (c.oracle B hashFn) (digestV s) I.maxNonce 0 :=
    I.map_snd_findNonceL (m := Id) (c.oracle B hashFn) (digestV s) I.maxNonce 0
  have sc := sc I.maxNonce 0 (by omega)
  simp only [Id.run] at sc sn
  rw [sc, sn, hm]
  step with grind_dec t0 s p.grind hp.grind as ⟨w, hw⟩
  step with Challenge.grind_spec t0 s p.grind hp.grind as ⟨o, ho⟩
  rw [← hw]
  cases o with
  | none =>
    rw [findNonce_none I _ _ fun k hk => by
      have hk : k < 2 ^ 32 := by omega
      simpa using fun e => ho k hk ((hg' k hk).1 e)]
    simp
  | some nonce =>
    obtain ⟨n1, n2, n3⟩ := ho
    rw [findNonce_some I _ _ (Nat.zero_le nonce.val) (by omega) ((hg' _ n1).2 n2) fun k hk => by
      simpa using fun e => n3 k hk ((hg' k (by omega)).1 e)]
    step with dtag_query hp as ⟨t1, ht1⟩
    have e : t1.bv = t0.bv := ht1.trans ht0.symm
    step with queries_dec t1 s nonce p.grind p.logn p.ell hp.grind (by omega) n1
      (by rw [e, ← Challenge.bv_ofNat nonce]; exact n2) as ⟨d, hd⟩
    rw [hd, Option.elim_some, Raw.tried]
    congr 2
    refine (reads_positionsL _ _ _).run_congr fun i hi => ?_
    unfold Sampler.cap at hi
    rw [Wire.stream_query _ _ (by omega) hB n1, ht1, hc, Challenge.bv_ofNat]

section
variable {St Wit Coins Msg Leaf Part : Type} (c : Codec St Msg Leaf Part)
  (I : Iop St Wit Coins Msg Part Leaf (Raw B)) (shown : St → List Msg → List (Raw B) → Words)

/-- The words of `roundsL` under the hash function. -/
noncomputable def roundsW (st : St) (w : Wit) (k : Coins) (r : ℕ) (h : Digest) (ms : List Msg) (xs : List (Raw B)) :
    Words := (I.roundsL (m := Id) shown (c.oracle B hashFn) st w k r h ms xs).run.1

theorem roundsW_zero (st w k h ms xs) : roundsW c I shown st w k 0 h ms xs = [] := rfl

theorem roundsW_succ (st w k r h ms xs) {x mi} (hi : xs.length < 2 ^ 32) (hB : B ≤ 2 ^ 64)
    (hx : x = rawChal c.dom B xs.length h) (hm : mi = I.msg st w k (xs ++ [x])) :
    roundsW c I shown st w k (r + 1) h ms xs = shown st (ms ++ [mi]) (xs ++ [x]) ++
      if I.ok st (ms ++ [mi]) (xs ++ [x]) then
        roundsW c I shown st w k r ((c.oracle B hashFn).hash (.absorb xs.length h mi)) (ms ++ [mi]) (xs ++ [x])
      else [] := by
  subst hx hm; rw [← oracle_chal c.toWire h hi hB]
  change (if _ then (_ : Words × _) else _).1 = _
  split
  · rfl
  · exact (List.append_nil _).symm

theorem proveL_eq (tried : Raw B → Words) (st w k) :
    (I.proveL (m := Id) shown tried (c.oracle B hashFn) st w k).run.1 =
      let h1 := hRoot c.dom ((c.oracle B hashFn).hash (.init st)) (treeOf c.toWire B I.logN (I.leaf st w k) 1)
      roundsW c I shown st w k I.n h1 [] [] ++
        Option.elim (I.rounds (m := Id) (c.oracle B hashFn) st w k I.n h1 [] []) [] fun r => closeL c I tried r.1 := by
  have sn := fun h => I.map_snd_roundsL (m := Id) shown (c.oracle B hashFn) st w k I.n h [] []
  dsimp only
  rw [← sn]
  unfold Iop.proveL closeL roundsW treeOf Iop.hashLeaves
  simp only [Impl.mapM_id, Bind.bind, Pure.pure, oracle_root, Id.run, Functor.map]
  split
  · rename_i e; simp only [e]; exact (List.append_nil _).symm
  · rename_i e; simp only [e, Option.elim_some]
    split
    · rename_i e; simp only [e, Option.elim_none, List.append_nil]
    · rename_i e; simp only [e, Option.elim_some, List.append_assoc]
end

section
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (hF : C.Fits) (f : ProofFits c k)

theorem cl_wordsOf (st key w y r) :
    wordsOf ((proofBytes hF f).cl.typedFn hashFn) ((shows C.hashes c k).proveCl st key w y r) =
      (((c.tail C.hashes).iop.comap (·, key)).proveL (m := Id) c.shown (Raw.tried c.logN c.l)
        ((C.clCodec c).oracle c.B hashFn) st (c.tab w y) r).run.1 := by
  have := countable_of_st (fun _ => rfl) (stCl_inj hF)
  have : NeZero c.B := ⟨f.Bc⟩
  exact congrArg (Option.elim · [] (·.1)) (rel_proveL (Wire.rel_val (B := c.B) (clCodec_ok hF f).inj hashFn) ..)

theorem pk_wordsOf (pk A w y r) :
    wordsOf ((proofBytes hF f).pk.typedFn hashFn) ((shows C.hashes c k).provePk pk A w y r) =
      (((k.tail C.hashes).iop.comap (·, A)).proveL (m := Id) k.shown (Raw.tried k.logD k.l)
        ((C.pkCodec k).oracle k.B hashFn) pk (k.table w y) r).run.1 := by
  have := countable_of_st (fun _ => rfl) (stPk_inj hF)
  have : NeZero k.B := ⟨f.Bk⟩
  exact congrArg (Option.elim · [] (·.1)) (rel_proveL (Wire.rel_val (B := k.B) (pkCodec_ok hF f).inj hashFn) ..)
end

end Sylvanite.LeakCode
