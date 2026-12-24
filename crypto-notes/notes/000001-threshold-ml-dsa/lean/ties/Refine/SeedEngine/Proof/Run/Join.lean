import Refine.SeedEngine.Proof.Run.Base
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Lam
/-! # A run: the start -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
namespace Join

theorem label_join : Label "seed-engine/join" := by unfold Label; decide +kernel

theorem xor_spec (kept : alloc.vec.Vec U8) (mac : Array U8 32#usize) (hk : kept.val.length = 32) :
    run.Run.begin_loop2_loop0 ⟨0#usize, 32#usize⟩ kept mac ⦃ r => bytes r.val = xorBytes (bytes kept.val) (bytes mac.val) ⦄ := by
  have hm : mac.val.length = 32 := mac.property
  unfold run.Run.begin_loop2_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length = 32 ∧ ∀ j < 32,
    (v.val[j]!).val = if j < k then (kept.val[j]!).val ^^^ (mac.val[j]!).val else (kept.val[j]!).val) _ _ _ _ (by simp) ⟨hk, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨I0, I1⟩
    have hi : i.val < 32 := hi
    simp only [run.Run.begin_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, back, hb, hback⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, by simp [hback, I0], fun j hj => ?_⟩
    have := I1 j hj
    have := I1 i.val hi
    by_cases d : j = i.val
    · subst d; simp_all
    · have : (j < i.val + 1) = (j < i.val) := by simp; omega
      simp_all
  · rintro it it' v e ⟨I0, I1⟩
    simp only [run.Run.begin_loop2_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [xorBytes, I0, hk, hm]) fun j h1 h2 => ?_⟩
    have hj : j < 32 := by simpa [I0] using h1
    have := I1 j hj
    have lt : (kept.val[j]).val ^^^ (mac.val[j]).val < 256 := Nat.xor_lt_two_pow (n := 8) (kept.val[j]).bv.isLt (mac.val[j]).bv.isLt
    apply Fin.ext
    simp_all [xorBytes, bytes, Nat.mod_eq_of_lt]

theorem mac_spec (k : keys.Keys) (F : Paired k) (v : Usize) (hv : v.val < k.terms.n.val) (ne : v ≠ k.me) (id : Array U8 64#usize) (p : Slice U8)
    (a b : Usize) (hp : p.val = [UScalar.cast .U8 a, UScalar.cast .U8 b]) :
    keys.Keys.stream k v (Rust.toStr "seed-engine/join") (Array.make 2#usize [id.to_slice, p]).to_slice
      ⦃ s => Gives s (tape k v.val "seed-engine/join" (bytes id.val ++ le 1 a.val ++ le 1 b.val)) 0 ⦄ := by
  have := F.valid.2.2.1
  have := F.me
  step with stream_spec k v _ _ label_join (by omega) (by omega) (by rw [F.pairs]; exact hv) ne F.marks as ⟨s, hs⟩
  rw [Deal.joined_two, hp] at hs
  rw [← byte_low, ← byte_low, List.append_assoc]
  simpa using hs

theorem macs_spec (W : Words64) (k : keys.Keys) (F : Paired k) (id : Array U8 64#usize) (T : alloc.vec.Vec Usize) (u : U64)
    (hT : ∀ v ∈ T.val, v.val < k.terms.n.val) (len : T.val.length ≤ 31) (out kept : alloc.vec.Vec U8) (ho : out.val = [])
    (hk : bytes kept.val = List.replicate 32 0) :
    run.Run.begin_loop2 ⟨0#usize, T.len⟩ k.terms k.me k.«name» k.pairs k.sets k.seeds k.crews k.covers k.tag k.origin k.salt k.«seal» u id T out kept ⦃ o s =>
      let l := (nats T.val).filter (· != k.me.val)
      bytes o.val = l.flatMap (fun v => joinMac k (bytes id.val) v k.me.val v) ∧
      bytes s.val = l.foldl (fun sum v => xorBytes sum (joinMac k (bytes id.val) v v k.me.val)) (List.replicate 32 0) ⦄ := by
  have um := umax W
  unfold run.Run.begin_loop2
  refine index_loop _ (fun i (y : alloc.vec.Vec U8 × alloc.vec.Vec U8) => let l := ((nats T.val).take i).filter (· != k.me.val)
    y.1.val.length ≤ 32 * i ∧ y.2.val.length = 32 ∧ bytes y.1.val = l.flatMap (fun v => joinMac k (bytes id.val) v k.me.val v) ∧
    bytes y.2.val = l.foldl (fun sum v => xorBytes sum (joinMac k (bytes id.val) v v k.me.val)) (List.replicate 32 0)) _ _ _ _ (by simp)
    ⟨by simp [ho], by simpa using congrArg List.length hk, by simp [ho], by simpa using hk⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi e ⟨I0, I1, I2, I3⟩
    have hi : i.val < T.val.length := by simpa using hi
    have tk : (nats T.val).take (i.val + 1) = (nats T.val).take i.val ++ [(T.val[i.val]).val] := by
      rw [List.take_add_one]; simp [nats, hi]
    dsimp only at I0 I1 I2 I3
    simp only [run.Run.begin_loop2.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    split <;> rename_i c
    · have ne : v ≠ k.me := by simpa using c
      have ne' : ((T.val[i.val]).val != k.me.val) = true := by rw [← hv]; simpa [nums] using ne
      simp only [rule.JOIN_ENDS, rule.off, lift, bind_tc_ok, Bool.false_eq_true, if_false, Array.to_slice_mut]
      step as ⟨j, hj⟩
      have hv' := hv ▸ hT _ (List.getElem_mem hi)
      step with mac_spec k F v hv' ne id (Array.make 2#usize [UScalar.cast .U8 k.me, UScalar.cast .U8 v]).to_slice k.me v rfl as ⟨s1, hs1⟩
      step with squeeze_array s1 _ hs1 as ⟨s2, y0, hy, _⟩
      generalize (Array.repeat 32#usize 0#u8).from_slice y0 = y at *
      have ly : y.val.length = 32 := y.property
      step with extend_spec o y.to_slice (by simp; omega) as ⟨o', ho'⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with mac_spec k F v hv' ne id (Array.make 2#usize [a, b]).to_slice v k.me (by rw [ha, hb]; rfl) as ⟨s3, hs3⟩
      step with squeeze_array s3 _ hs3 as ⟨s4, z0, hz, _⟩
      generalize y.from_slice z0 = z at *
      step with xor_spec s z I1 as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [ho', ly]; omega
      · simpa [xorBytes, I1] using congrArg List.length hs'
      · simp only [tk, List.filter_append, List.filter_singleton, ne', cond_true, List.flatMap_append, ho', bytes_append, I2]
        simp [hy, joinMac, ← hv]
      · simp only [tk, List.filter_append, List.filter_singleton, ne', cond_true, List.foldl_append, hs', I3]
        simp [hz, joinMac, ← hv]
    · have ne' : ((T.val[i.val]).val != k.me.val) = false := by rw [← hv]; simpa [nums] using c
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, I1, ?_, ?_⟩ <;> simp only [tk, List.filter_append, List.filter_singleton, ne', cond_false, List.append_nil]
      exacts [I2, I3]
  · rintro it it' ⟨o, s⟩ e ⟨-, -, I2, I3⟩
    simp only [run.Run.begin_loop2.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at I2 I3
    exact (spec_ok _).2 ⟨_, rfl, I2, I3⟩

/-- List number t holds the numbers under i that p t admits. -/
def Bins (n i : ℕ) (p : ℕ → ℕ → Bool) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) : Prop :=
  v.val.map (nats ·.val) = (List.range n).map fun t => (List.range i).filter (p t)
theorem Bins.length {n i p v} (h : Bins n i p v) : v.val.length = n := by simpa using congrArg List.length h
theorem Bins.skip {n i p v} (h : Bins n i p v) (c : ∀ t < n, p t i = false) : Bins n (i + 1) p v :=
  h.trans (List.map_congr_left fun t ht => by simp [List.range_succ, List.filter_append, c t (List.mem_range.1 ht)])
theorem Bins.short {n i p v} (h : Bins n i p v) {t : ℕ} (ht : t < v.val.length) : (v.val[t]).val.length ≤ i := by
  have e : nats (v.val[t]).val = (List.range i).filter (p t) := by simpa [ht, ← h.length] using congrArg (·[t]?) h
  rw [← nats_length, e]; exact (List.length_filter_le _ _).trans (by simp)
theorem Bins.push {n p v} {i t : Usize} (h : Bins n i.val p v) (ht : t.val < v.val.length) (c : ∀ s, p s i.val = true ↔ s = t.val)
    {b : alloc.vec.Vec Usize} (hb : b.val = (v.val[t.val]).val ++ [i]) : Bins n (i.val + 1) p (v.set t b) := by
  have l := h.length
  refine List.ext_getElem (by simp [l]) fun s h1 h2 => ?_
  have hs : s < n := by simpa using h2
  have e : nats (v.val[s]).val = (List.range i.val).filter (p s) := by simpa [l, hs] using congrArg (·[s]?) h
  by_cases d : s = t.val
  · subst d
    simp [hb, e, List.range_succ, List.filter_append, (c _).2 rfl]; rfl
  · have : p s i.val = false := by simpa [d] using (c s).not
    simp [List.getElem_set_ne (Ne.symm d), e, List.range_succ, List.filter_append, this]

theorem bins_spec (W : Words64) (P : Plan) (h : Framed P) (last : alloc.vec.Vec Usize)
    (hl : nats last.val = (List.range P.nodes.val.length).map (lastRead P)) (n : Usize) (hn : n.val = rounds P) (a b g)
    (ha : a.val = List.replicate (n.val + 1) (.new Usize)) (hb : b.val = List.replicate (n.val + 1) (.new Usize)) (hg : g.val = []) :
    run.Run.begin_loop3 ⟨0#usize, P.nodes.len⟩ P.nodes last n a b g ⦃ a' b' g' =>
      a'.val.map (nats ·.val) = (List.range (rounds P + 1)).map (waitsAt P) ∧
      b'.val.map (nats ·.val) = (List.range (rounds P + 1)).map (dropsAt P) ∧ nats g'.val = givens P ⦄ := by
  have um := umax W
  have := cap_eq
  have hc := h.lengths.1
  have ll : last.val.length = P.nodes.val.length := by simpa using congrArg List.length hl
  unfold run.Run.begin_loop3
  refine index_loop _ (fun i (y : _ × _ × alloc.vec.Vec Usize) =>
    Bins (n.val + 1) i (fun r w => decide ((node P w).ready.val = r ∧ Local (node P w).op)) y.1 ∧
    Bins (n.val + 1) i (fun r w => decide (lastRead P w = r)) y.2.1 ∧
    nats y.2.2.val = (List.range i).filter fun w => (node P w).op = .Given) _ _ _ _ (by simp)
    ⟨by simp [Bins, ha, nats, List.map_const'], by simp [Bins, hb, nats, List.map_const'], by simp [hg, nats]⟩ ?_ ?_
  · rintro i it it' ⟨a, b, g⟩ hi e ⟨I1, I2, I3⟩
    have hi : i.val < P.nodes.val.length := by simpa using hi
    dsimp only at I1 I2 I3
    have lg : g.val.length ≤ i.val := by rw [← nats_length, I3]; exact (List.length_filter_le _ _).trans (by simp)
    have li : (last.val[i.val]).val = lastRead P i.val := by simpa [nats, ll, hi] using congrArg (·[i.val]?) hl
    have nd := h.nodes _ hi
    simp only [run.Run.begin_loop3.body, e, bind_tc_ok]
    step with node_at i hi as ⟨x, hx⟩
    refine spec_bind (?_ : _ ⦃ c => (c = true ↔ (node P i.val).op = .Given) ⦄) fun c hc => ?_
    · rw [hx]; cases (node P i.val).op <;> simp
    refine spec_bind (?_ : _ ⦃ g' => nats g'.val = (List.range (i.val + 1)).filter fun w => (node P w).op = .Given ⦄) fun g' hg' => ?_
    · split <;> rename_i d
      · step as ⟨g', hg'⟩
        rw [hg', nats_append, I3]; simp [List.range_succ, List.filter_append, hc.1 d, nats]
      · rw [spec_ok, I3]; simp [List.range_succ, List.filter_append, hc.not.1 d]
    step with node_at i hi as ⟨y, hy⟩
    subst hy
    refine spec_bind (?_ : _ ⦃ Bins (n.val + 1) (i.val + 1) fun r w => decide ((node P w).ready.val = r ∧ Local (node P w).op) ⦄)
      fun a' ha' => ?_
    · split <;> rename_i d
      · step with node_at i hi as ⟨z, hz⟩
        refine spec_bind (?_ : _ ⦃ c => (c = true ↔ ¬ Local (node P i.val).op) ⦄) fun c hc => ?_
        · rw [hz]; have := nd.2.2.2.2; revert this; cases (node P i.val).op <;> simp [Local]
        have la : (node P i.val).ready.val < a.val.length := by rw [I1.length]; simp only [nums] at d; omega
        have := I1.short la
        split <;> rename_i c'
        · exact (spec_ok _).2 (I1.skip fun t _ => by simp [hc.1 c'])
        · step as ⟨u, back, hu, hback⟩
          step as ⟨w, hw⟩
          rw [hback]
          exact I1.push la (fun s => by simp [not_not.1 (hc.not.1 c'), eq_comm]) (hu ▸ hw)
      · exact (spec_ok _).2 (I1.skip fun t ht => by simp only [nums] at d; simp; omega)
    step as ⟨t, ht⟩
    split <;> rename_i d
    · have lb : t.val < b.val.length := by rw [I2.length]; simp only [nums] at d; omega
      have := I2.short lb
      step as ⟨t', ht'⟩
      obtain rfl : t' = t := ht'.trans ht.symm
      step as ⟨u, back, hu, hback⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ha', ?_, hg'⟩
      rw [hback]
      exact I2.push lb (fun s => by simp [← li, ← ht, eq_comm]) (hu ▸ hw)
    · exact (spec_ok _).2 ⟨_, rfl, ha', I2.skip fun s hs => by simp only [nums] at d; simp [← li, ← ht]; omega, hg'⟩
  · rintro it it' ⟨a, b, g⟩ e ⟨I1, I2, I3⟩
    simp only [run.Run.begin_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ I1, hn ▸ I2, I3⟩

end Join

theorem Join.empty_of (W : Words64) (k : keys.Keys) (id : Array U8 64#usize) (P : Plan) (h : Valid P.terms) {Q}
    (key : run.Run.empty_loop ⟨0#usize, P.folds.len⟩ P.terms P.folds (.new _) ⦃ Q ⦄) (s kept u) :
    run.Run.empty k id P s kept u ⦃ r => ∃ e z p, IsSmall e (deg P) ∧ Q z ∧ p.map (bytes ·.val.val) = printOf k ∧
      r = ⟨P, k.me, k.«name», e, id, id, .Joined, 0#usize, s, none, .new _, none, kept, .new _, .new _, .new _, .new _, .new _, z, .new _, .new _, u,
        none, none, p, ⟨Array.repeat 32#usize 0#u8⟩⟩ ⦄ := by
  unfold run.Run.empty
  step with key as ⟨z, hz⟩
  step with small_spec P.terms h as ⟨e, he⟩
  step with ((tags_holds W).1 k).1 as ⟨p, hp⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, spec_ok]
  exact ⟨e, z, p, he, hz, hp, rfl⟩
theorem Join.no_powers (P : Plan) (h : P.folds.val = []) :
    run.Run.empty_loop ⟨0#usize, P.folds.len⟩ P.terms P.folds (.new _) ⦃ z => z.val = [] ⦄ := by
  unfold run.Run.empty_loop
  refine index_loop _ (fun _ (z : alloc.vec.Vec lam.Lam) => z.val = []) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp [h] at hi) ?_
  intro it it' z e I
  simp only [run.Run.empty_loop.body, e, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem Join.empty_spec (W : Words64) (k : keys.Keys) (id : Array U8 64#usize) (P : Plan) (h : Regular P) (s kept u) :
    run.Run.empty k id P s kept u ⦃ r => ∃ e z p, IsSmall e (deg P) ∧ Powers P z.val ∧ p.map (bytes ·.val.val) = printOf k ∧
      r = ⟨P, k.me, k.«name», e, id, id, .Joined, 0#usize, s, none, .new _, none, kept, .new _, .new _, .new _, .new _, .new _, z, .new _, .new _, u,
        none, none, p, ⟨Array.repeat 32#usize 0#u8⟩⟩ ⦄ := by
  have key : run.Run.empty_loop ⟨0#usize, P.folds.len⟩ P.terms P.folds (.new _) ⦃ z => Powers P z.val ⦄ := by
    unfold run.Run.empty_loop
    refine list_loop P.folds.val _ (fun l (z : alloc.vec.Vec lam.Lam) =>
      (AnyL l → ArePowersL (deg P) (checkBits P) z.val) ∧ (¬ AnyL l → z.val = [])) _ _ _ (by simp) ⟨by simp [AnyL], fun _ => rfl⟩ ?_ ?_
    · intro i it it' z hi e I _
      simp only [run.Run.empty_loop.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      have mem : f.ring ∈ checkRings P := List.mem_map.2 ⟨_, hf ▸ List.getElem_mem hi, rfl⟩
      have same (c : ∀ n, f.ring ≠ .L n) : AnyL (P.folds.val.take i.val ++ [P.folds.val[i.val]]) ↔ AnyL (P.folds.val.take i.val) := by
        simp only [AnyL, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← hf, c, exists_false, or_false]
      rcases h.rings_whole mem with c | c | ⟨n, c, n1, n2⟩ | c | c | c <;> rw [c] at same ⊢
      · exact (spec_ok _).2 ⟨_, rfl, by rw [same nofun]; exact I⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [same nofun]; exact I⟩
      · have yes : AnyL (P.folds.val.take i.val ++ [P.folds.val[i.val]]) := ⟨_, List.mem_append_right _ (List.mem_singleton_self _), n, hf ▸ c⟩
        refine spec_bind (small_spec _ h.terms) fun e he => spec_bind ((inLam_holds W n n1 (by omega)).2.2.2 e _ he).1 fun z' hz => ?_
        exact (spec_ok _).2 ⟨_, rfl, fun _ => bits_of_fold P h (c ▸ mem) ▸ hz, fun d => (d yes).elim⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [same nofun]; exact I⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [same nofun]; exact I⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [same nofun]; exact I⟩
    · intro it it' z e I
      simp only [run.Run.empty_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      unfold Powers
      split <;> rename_i c
      · refine I.2 fun ⟨f, hf, n, e⟩ => ?_
        have mem : .L n ∈ checkRings P := List.mem_map.2 ⟨f, hf, e⟩
        have := (RingOk.bits (.inr (h.rings_whole mem).ok)).1
        have := bits_of_fold P h mem
        omega
      · refine I.1 (not_not.1 fun d => c (Nat.le_zero.1 (checkBits_eq P h.kind.1 ▸ foldr_max_le fun y hy => ?_)))
        obtain ⟨_, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hz
        cases q : f.ring <;> first | exact le_rfl | exact (d ⟨f, hf, _, q⟩).elim
  exact Join.empty_of W k id P h.terms key s kept u

theorem joins_of (W : Words64) {k s q} (held : Slice U8) {P} (F : Paired k) (h : Basic P)
    (serves : program.covering.Plan.serves P k = ok (decide (P.terms = k.terms ∧ GuardedAs P k))) (hq : q.body.val.length < 2 ^ 32) :
    run.Run.start k s q held P ⦃ o => Matches (fun a b => Runs a.1 b.1 ∧ Same a.2 b.2) o (start k s q (bytes held.val) P) ⦄ := by
  have um := umax W
  have := cap_eq
  have pl := h.plain
  unfold run.Run.start run.Run.begin start
  simp only [rule.OWN_SALT]
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  rw [hb, if_neg nofun]
  step with admits_on q k s ⟨F.valid, F.me⟩ as ⟨o, ho⟩
  rw [ho, orOrder]
  by_cases c : Admits q k s
  swap
  · simp [c, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches]
  obtain ⟨p, ep, hp⟩ := spec_imp_exists (((tags_holds W).1 k).2 s.print)
  replace hp : p = decide (printOf k = saltPrint s) := by rw [Bool.eq_iff_iff, hp, decide_eq_true_eq]; rfl
  simp only [c, if_true, true_and, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, h.batch, serves, firm.Plan.is_firm, pl.kind.1, ep, hp]
  by_cases c0 : P.terms = k.terms ∧ P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders ∧ printOf k = saltPrint s ∧ GuardedAs P k
  swap
  · rw [if_neg c0]
    by_cases a0 : P.terms = k.terms ∧ GuardedAs P k
    · have : ¬ (P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders ∧ printOf k = saltPrint s) := by tauto
      by_cases a1 : P.parties.preparers = q.preparers <;> by_cases a2 : P.parties.outsiders = q.outsiders <;> simp_all [Matches]
    · by_cases a1 : P.parties.preparers = q.preparers <;> by_cases a2 : P.parties.outsiders = q.outsiders <;> simp [a0, a1, a2, Matches]
  rw [if_pos c0]
  obtain ⟨c1, c2, c3, c4, c5⟩ := c0
  simp only [c1, c2, c3, c5, decide_eq_true c4, core.option.Option.is_some, Option.isSome_none, if_true, and_self, decide_true, Bool.not_true,
    Bool.false_eq_true, not_false_eq_true, if_false, bind_tc_ok]
  have ls : q.salts.val.length ≤ 32 := by rw [c.1.2.2.2.2.2.2.2, targets_eq]; exact members_le _
  have tl := pl.targets_le
  have rl := pl.each_le
  have rc := pl.lengths.2.2.2.2.2.1
  step as ⟨id, hid⟩
  step as ⟨T, hT⟩
  have lT : T.val.length = (allTargets P).length := by rw [← hT, nats_length]
  step as ⟨i2, _⟩
  step with verdict_bytes_spec W P pl as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with fromElem_spec core.clone.CloneU8 0#u8 rfl i4 as ⟨z, hz⟩
  step as ⟨z', hz'⟩
  step with Join.macs_spec W k F id T 0#u64 (fun v hv => c1 ▸ pl.target_lt (hT ▸ List.mem_map_of_mem hv)) (by omega)
    (.with_capacity U8 i2) z' rfl (by rw [hz', hz, List.take_replicate, show min 32 i4.val = 32 by omega]; rfl) as ⟨out, kept, hout, hkept⟩
  step
  step with lastReads_holds W P pl h.readers as ⟨last, hlast⟩
  step as ⟨n, hn⟩
  step as ⟨n1, hn1⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (.new Usize) (vecClone_eq _ (fun _ => rfl) _) n1 as ⟨a, ha⟩
  step as ⟨n2, hn2⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (.new Usize) (vecClone_eq _ (fun _ => rfl) _) n2 as ⟨a', ha'⟩
  step with Join.bins_spec W P pl last hlast n hn a a' (.new Usize) (hn1 ▸ ha) (hn2 ▸ ha') rfl as ⟨wait, drop, given, h1, h2, h3⟩
  step with helps_holds.1 as ⟨v0, hv0⟩
  step with helps_holds.1 as ⟨v1, hv1⟩
  step with helps_holds.1 as ⟨v2, hv2⟩
  step with helps_holds.1 as ⟨v3, hv3⟩
  step with Join.empty_spec W k id P pl as ⟨r, e, zs, pr, he, hzs, hpr, hr⟩
  subst hr
  have er : (allTargets P).erase k.me.val = (allTargets P).filter (· != k.me.val) := (listed_nodup _).erase_eq_filter _
  have me : k.me.val ∈ allTargets P := by
    have := c.1.2.2.2.2.2.1
    rw [targets_eq, ← listed_toFinset, List.mem_toFinset, UScalar.val_or, ← c2, ← c3] at this
    exact this
  rw [hT, hid, ← er] at hout hkept
  refine ⟨⟨⟨rfl, rfl, rfl, hid, he⟩, ⟨hid, rfl, rfl, hkept, rfl⟩, ⟨?_, ?_, ?_, ?_, .nil, nofun⟩, ⟨.none, nofun⟩, by simp, .none, ⟨h1, by simp, ?_⟩,
    ⟨h2, h3⟩, by simp, ⟨me, by simp, nofun, nofun⟩, ⟨hzs, rfl, rfl⟩, rfl, hpr, by simp [bytes]; rfl⟩, hout⟩
  · simp [hv0]
  · simp [hv1]
  · simp [Shows, hv2]
  · simp [hv3]
  · intro l hl w hw
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
    simpa [waitsAt] using And.imp_right (fun d => by simp at d; exact d.2) (List.mem_filter.1 hw)
theorem joins_holds : Joins := fun W _ _ _ held _ F h hq => joins_of W held F h (serves_terms h.plain.whole.1 F) hq

end Refine.SeedEngine.Batch.Proof
