import Refine.Nunatak.Proof.Keygen.Kem
import Refine.Nunatak.Proof.Keygen.RoundsLate
/-! # round and finish -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)


variable {H : Hashes} {own : Bytes} {x : nunatak.keygen.Keygen} {st st' : State H}
variable (H) in
/-- The echo that the party expects from party j. -/
def echoFrom (st : State H) (ρ : Rho) (t : Vec 6 Fq) (S : Party → ModPair) (j : Party) : Str64 :=
  oracle H (.digest ((record H (st.keys (third j st.me)) st.sid).echo j) (.echo st.sid ρ t (S (third j st.me))))
theorem ne_cases {m j : Party} (h : j ≠ m) : j = m + 1 ∨ j = m + 2 := by revert m j; decide
theorem succ_ne (m : Party) : m + 1 ≠ m ∧ m + 2 ≠ m ∧ m + 1 ≠ m + 2 := by revert m; decide
theorem Agree.wholeT (A : Agree 8 st st') (ρ) : wholeT H st' ρ = wholeT H st ρ := by
  have n := succ_ne st.me
  have b (j) (c : Prop) [Decidable c] : st'.body (if c then 6 else 7) j = st.body (if c then 6 else 7) j :=
    A.body (by split <;> omega) j
  unfold Keygen.wholeT PState.tReceived PState.takeT
  simp only [A.me, A.roles, b, A.valuesAt, A.tPiece (by omega) _ n.1, A.tPiece (by omega) _ n.2.1]
  rw [A.me]
theorem run_echoTo {ρ t i j s} (h : run H own (st.piece (third i j)) = some s) : run H own (st.echoTo ρ t i j) =
    some (oracle H (.digest ((record H (st.keys (third i j)) st.sid).echo i) (.echo st.sid ρ t s))) := by
  unfold PState.echoTo
  rw [run_bind, run_valuesAt, Option.bind_some, run_bind, h]
  rfl
attribute [local irreducible] run
/-- The last delivery of the model, on the plain bytes. -/
theorem run_last (h : Holds H own x st) (nine : st.stage = 9) (P : Party → Bytes) {ρ t} {S : Party → ModPair}
    (hρ : run H own (st.rhoNow noExt) = some ρ) (ht : run H own (wholeT H st ρ) = some t)
    (hS : ∀ p ≠ st.me, run H own (st.piece p) = some (S p)) : ∃ st₂ : State H, Agree 8 st st₂ ∧
      (∀ j ≠ st.me, st₂.got 8 j = some (.echo (read64 (P j)) (read64 ((P j).drop 64)))) ∧
      run H own (st.last noExt expandA (inbox H own st P)) =
        if (∀ j ≠ st.me, read64 (P j) = echoFrom H st ρ t S j) ∧ read64 ((P (st.me + 1)).drop 64) = read64 ((P (st.me + 2)).drop 64)
        then some (fun _ => none, { st₂ with stage := 10, kept := some ⟨Function.update (Function.update 0 (st.me + 1)
          (S (st.me + 1))) (st.me + 2) (S (st.me + 2)), ((ρ, expandA ρ), t)⟩ }) else none := by
  have len (j) (ne : j ≠ st.me) : bodyLength st.roles 8 j st.me ≠ 0 := by simp [bodyLength, ne]
  have body (j) : bodyAt H st P j = .echo (read64 (P j)) (read64 ((P j).drop 64)) := by rw [bodyAt, nine]; rfl
  obtain ⟨a, b, others, ab, na, nb⟩ : ∃ a b, st.others = [a, b] ∧ a ≠ b ∧ a ≠ st.me ∧ b ≠ st.me := by
    unfold PState.others
    generalize st.me = m
    fin_cases m
    exacts [⟨1, 2, by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩, ⟨0, 1, by decide, by decide⟩]
  have known (j) : st.roles.symm j ≠ 0 → heldFrom st (st.roles.symm j) ≤ 8 + 1 ∨
      (run H own ((st.keep 8 j (bodyAt H st P j)).delta (st.roles.symm j))).isSome := fun _ => .inl (by
    unfold heldFrom; split_ifs <;> omega)
  have A₁ := (Agree.refl 8 st).keep le_rfl a (bodyAt H st P a)
  have A₂ := A₁.keep le_rfl b (bodyAt H st P b)
  have got (j) (ne : j ≠ st.me) : ((st.keep 8 a (bodyAt H st P a)).keep 8 b (bodyAt H st P b)).got 8 j =
      some (.echo (read64 (P j)) (read64 ((P j).drop 64))) := by
    have := (others_mem j).2 ne
    rw [others, List.mem_pair] at this
    rcases this with rfl | rfl
    · rw [keep_got_ne _ (.inr ab), keep_got, body]
    · rw [keep_got, body]
  refine ⟨_, A₂, got, ?_⟩
  generalize hs₂ : (st.keep 8 a (bodyAt H st P a)).keep 8 b (bodyAt H st P b) = st₂ at A₂ got
  have fold : run H own (st.others.foldlM (fun st₁ j => do pure (← st₁.take 8 j (inbox H own st P)).2) st) = some st₂ := by
    rw [others, List.foldlM_cons, run_bind, run_bind, take_ok h nine (by omega) (Agree.refl 8 st) na (len a na) (known a)]
    simp only [Option.bind, run_pure, List.foldlM_cons, run_bind, take_ok h nine (by omega) A₁ nb (len b nb) (known b),
      List.foldlM_nil, hs₂]
  obtain ⟨n₁, n₂, n₃⟩ := succ_ne st.me
  have piece (p) (ne : p ≠ st.me) : run H own (st₂.piece p) = some (S p) := by
    rw [A₂.piece (by split_ifs <;> omega) ne, hS p ne]
  have echo (j) (ne : j ≠ st.me) : run H own (st₂.echoTo ρ t j st.me) = some (echoFrom H st ρ t S j) := by
    rw [run_echoTo (piece _ (third_ne ne).2), A₂.keys, A₂.sid]; rfl
  rw [← A₂.wholeT, wholeT, run_bind] at ht
  unfold PState.last
  rw [run_bind, run_expect (by omega) _ fun j ne => by rw [nine, others_mem]; exact iff_of_true (len j ne) ne]
  rw [Option.bind, run_bind, fold, Option.bind, run_bind, A₂.rhoNow (by split <;> omega), hρ, Option.bind]
  cases e : run H own st₂.tReceived with
  | none => rw [e] at ht; cases ht
  | some y =>
    rw [e, Option.bind_some] at ht
    dsimp only at ht
    have all : (∀ j ≠ st.me, read64 (P j) = echoFrom H st ρ t S j) ↔ read64 (P (st.me + 1)) = echoFrom H st ρ t S (st.me + 1) ∧
        read64 (P (st.me + 2)) = echoFrom H st ρ t S (st.me + 2) :=
      ⟨fun a => ⟨a _ n₁, a _ n₂⟩, fun a j ne => by rcases ne_cases ne with rfl | rfl; exacts [a.1, a.2]⟩
    simp only [run_bind, e, Option.bind, ht, A₂.me, run_body, got _ n₁, got _ n₂, run_pure, echo _ n₁, echo _ n₂, run_need,
      piece _ n₁, piece _ n₂, all]
    split_ifs <;> simp_all
variable [nunatak.Ext] (R : Runs H)
include R
theorem share_spec (K : Keyed H x st) {S : Party → ModPair} (hs : ∀ p ≠ st.me, IsPiece (x.pieces.val[p.val]!).val (S p)) (sl) :
    nunatak.keygen.Keygen.share x sl ⦃ y => y.party = x.party ∧ y.keys = x.keys ∧ y.pk.val = x.pk.val ∧ y.t0.val = x.t0.val ∧
      y.seal = sl ∧ ∀ p : Party, if p = st.me then (y.s1.val[p.val]!).val = [] ∧ (y.s2.val[p.val]!).val = [] ∧
        bytes (y.salts.val[p.val]!).val = List.replicate 32 0 else IsPair (y.s1.val[p.val]!).val (y.s2.val[p.val]!).val (S p) ∧
        bytes (y.salts.val[p.val]!).val = str32 (record H (st.keys p) st.sid).hashSalt ⦄ := by
  have clone (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ v => v.val = s.val ⦄ := by
    step as ⟨v, hv⟩
    rw [hv]; rfl
  unfold nunatak.keygen.Keygen.share nunatak.keygen.Keygen.share_loop
  refine spec_bind (index_loop _ (fun k (y : Std.Array (alloc.vec.Vec U32) 3#usize × Std.Array (alloc.vec.Vec U32) 3#usize ×
      Std.Array (Std.Array U8 32#usize) 3#usize) => ∀ p : Party, if p = st.me ∨ k ≤ p.val then (y.1.val[p.val]!).val = [] ∧
        (y.2.1.val[p.val]!).val = [] ∧ bytes (y.2.2.val[p.val]!).val = List.replicate 32 0
      else IsPair (y.1.val[p.val]!).val (y.2.1.val[p.val]!).val (S p) ∧
        bytes (y.2.2.val[p.val]!).val = str32 (record H (st.keys p) st.sid).hashSalt)
    (fun y => y.1 = x ∧ ∀ p : Party, if p = st.me then (y.2.1.val[p.val]!).val = [] ∧ (y.2.2.1.val[p.val]!).val = [] ∧
        bytes (y.2.2.2.val[p.val]!).val = List.replicate 32 0 else IsPair (y.2.1.val[p.val]!).val (y.2.2.1.val[p.val]!).val (S p) ∧
        bytes (y.2.2.2.val[p.val]!).val = str32 (record H (st.keys p) st.sid).hashSalt) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · intro p
    rw [if_pos (.inr (Nat.zero_le _))]
    fin_cases p <;> exact ⟨rfl, rfl, rfl⟩
  · rintro k it it' ⟨a, b, c⟩ hk en hy
    have hk : k.val < 3 := hk
    obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨k.val, hk⟩, rfl⟩
    simp only [nunatak.keygen.Keygen.share_loop.body, en, bind_tc_ok, s1_len]
    change (if (k != x.party) = true then _ else _) ⦃ _ ⦄
    split
    · rename_i ne
      have ne : j ≠ st.me := fun e => by simp [usize_ext, hj, K.party, e] at ne
      have l : (x.pieces.val[j.val]!).val.length = 2816 := (hs j ne).length
      step as ⟨v, hv⟩
      rw [bang _ hj] at hv
      have : 1280 ≤ v.val.length := by rw [hv]; omega
      step as ⟨s, hs1, _⟩
      step with clone as ⟨v1, hv1⟩
      step
      step as ⟨v2, back, _, hback⟩
      step as ⟨a', ha'⟩
      step as ⟨v3, hv3⟩
      rw [bang _ hj] at hv3
      have : 1280 ≤ v3.val.length := by rw [hv3]; omega
      step as ⟨s3, hs3, _⟩
      step with clone as ⟨v4, hv4⟩
      step
      step as ⟨v5, back1, _, hback1⟩
      step as ⟨b', hb'⟩
      have so := salt_of_spec R K k hj
      step with so as ⟨salt, hsalt⟩
      step as ⟨c', hc'⟩
      refine ⟨_, rfl, fun p => ?_⟩
      simp only [ha', hb', hc', hback, hback1, get3 _ hk, hj, Fin.val_inj]
      by_cases e : p = j
      · subst e
        simp only [if_true]
        rw [if_neg (by rintro (z | z); exacts [ne z, by omega]), hv1, hv4, hs1, hs3, hv, hv3]
        exact ⟨by simpa [List.slice] using (hs p ne).pair, hsalt⟩
      · have : p.val ≠ j.val := fun z => e (Fin.ext z)
        simp only [e, if_false]
        exact (if_congr (or_congr_right (by omega)) rfl rfl).mp (hy p)
    · rename_i eq
      have eq : j = st.me := Fin.ext (by simpa [usize_ext, hj, K.party] using eq)
      refine (spec_ok _).2 ⟨_, rfl, fun p => (if_congr ?_ rfl rfl).mp (hy p)⟩
      simp only [← eq, Fin.ext_iff]; omega
  · rintro it it' ⟨a, b, c⟩ en hy
    simp only [nunatak.keygen.Keygen.share_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, fun p => (if_congr (or_iff_left (not_le.2 p.isLt)) rfl rfl).mp (hy p)⟩
  · rintro ⟨_, a, b, c⟩ ⟨rfl, hy⟩
    refine spec_bind (to_vec_spec _) fun pk hpk => spec_bind (clone _) fun t0 ht0 => (spec_ok _).2 ?_
    exact ⟨rfl, rfl, hpk.trans (deref_val _), ht0.trans (deref_val _), rfl, hy⟩
theorem keep_spec (K : Keyed H x st) {ρ t} {S : Party → ModPair} (hρ : bytes x.rho.val = rhoBytes ρ) (ht : Below q x.t.val t)
    (hs : ∀ p ≠ st.me, IsPiece (x.pieces.val[p.val]!).val (S p)) (parts : Std.Array (alloc.vec.Vec U8) 3#usize) (P : Party → Bytes)
    (hP : ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧ (P i).length = 128) :
    nunatak.keygen.Keygen.keep x parts ⦃ r => if ∃ j ≠ st.me, read64 (P j) ≠ echoFrom H st ρ t S j then r = .Err .Mac
      else if (P (st.me + 1)).drop 64 ≠ (P (st.me + 2)).drop 64 then r = .Err .Key else
      ∃ y, r = .Ok y ∧ y.party = x.party ∧ y.keys = x.keys ∧ y.pk.val = x.pk.val ∧ y.t0.val = x.t0.val ∧
        bytes y.seal.val = (P (st.me + 1)).drop 64 ∧ ∀ p : Party, if p = st.me then (y.s1.val[p.val]!).val = [] ∧
          (y.s2.val[p.val]!).val = [] ∧ bytes (y.salts.val[p.val]!).val = List.replicate 32 0
        else IsPair (y.s1.val[p.val]!).val (y.s2.val[p.val]!).val (S p) ∧
          bytes (y.salts.val[p.val]!).val = str32 (record H (st.keys p) st.sid).hashSalt ⦄ := by
  unfold nunatak.keygen.Keygen.keep nunatak.keygen.Keygen.keep_loop
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ ∀ j ≠ st.me, j.val < k → read64 (P j) = echoFrom H st ρ t S j)
    (fun y => y.1 = x ∧ (y.2 = true ↔ ∀ j ≠ st.me, read64 (P j) = echoFrom H st ρ t S j)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro k it it' b hk en hb
    have hk : k.val < 3 := hk
    obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨k.val, hk⟩, rfl⟩
    have lt (i : Party) : i.val < k.val + 1 ↔ i.val < k.val ∨ i = j := by rw [Fin.ext_iff]; omega
    simp only [nunatak.keygen.Keygen.keep_loop.body, en, bind_tc_ok, echo_len]
    change (if (k != x.party) = true then _ else _) ⦃ _ ⦄
    split
    · rename_i ne
      have ne : j ≠ st.me := fun e => by simp [usize_ext, hj, K.party, e] at ne
      obtain ⟨ep, lp⟩ := hP j ne
      have et := echo_tag_spec R K k hj x.party K.party ne hρ ht (hs _ (third_ne ne).2)
      step with et as ⟨a, ha⟩
      step as ⟨s, hs'⟩
      step as ⟨v, hv⟩
      rw [bang _ hj] at hv
      have : 64 ≤ v.val.length := by rw [hv, ← bytes_length, ep]; omega
      step as ⟨s1, hs1, _⟩
      step as ⟨g, hg⟩
      have e : g = true ↔ read64 (P j) = echoFrom H st ρ t S j := by
        rw [hg, hs', Array.val_to_slice, ha, hs1, List.slice, bytes_take, List.drop_zero, hv, ep, read64_eq_iff (by omega)]
        exact eq_comm
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hb, e]
      exact ⟨fun a i n l => ((lt i).1 l).elim (a.1 i n) fun z => z ▸ a.2, fun a => ⟨fun i n l => a i n (by omega), a j ne (by omega)⟩⟩
    · rename_i eq
      have eq : j = st.me := Fin.ext (by simpa [usize_ext, hj, K.party] using eq)
      exact (spec_ok _).2 ⟨_, rfl, hb.trans ⟨fun a i n l => ((lt i).1 l).elim (a i n) fun z => absurd (z.trans eq) n,
        fun a i n l => a i n (by omega)⟩⟩
  · intro it it' b en hb
    simp only [nunatak.keygen.Keygen.keep_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, hb.trans ⟨fun a j n => a j n j.isLt, fun a j n _ => a j n⟩⟩
  rintro ⟨_, b⟩ ⟨rfl, hb⟩
  dsimp only at hb
  refine spec_bind (ct.open_spec _ _) ?_
  rintro _ rfl
  split
  swap
  · rename_i g
    exact (spec_ok _).2 ((if_pos (by simpa using mt hb.2 g)).mpr rfl)
  rename_i g
  have fine : ¬ ∃ j ≠ st.me, read64 (P j) ≠ echoFrom H st ρ t S j := by simpa using hb.1 g
  simp only [fine, if_false, echo_len]
  obtain ⟨n₁, n₂, -⟩ := succ_ne st.me
  obtain ⟨i1, h1, e1⟩ := succ_eq (β := core.result.Result nunatak.keygen.Share Abort) K.party 1#usize 1 rfl
  obtain ⟨i2, h2, e2⟩ := succ_eq (β := core.result.Result nunatak.keygen.Share Abort) K.party 2#usize 2 rfl
  have := party_lt h1
  have := party_lt h2
  obtain ⟨p1, l1⟩ := hP _ n₁
  obtain ⟨p2, l2⟩ := hP _ n₂
  rw [e1]
  step as ⟨v, hv⟩
  rw [bang _ h1] at hv
  have : 64 ≤ v.val.length := by rw [hv, ← bytes_length, p1]; omega
  step as ⟨first, hf, lf⟩
  rw [e2]
  step as ⟨w, hw⟩
  rw [bang _ h2] at hw
  have : 64 ≤ w.val.length := by rw [hw, ← bytes_length, p2]; omega
  step as ⟨second, hsec, _⟩
  have ef : bytes first.val = (P (st.me + 1)).drop 64 := by rw [hf, bytes_drop, hv, p1]
  step as ⟨c, hc⟩
  rw [ef, hsec, bytes_drop, hw, p2] at hc
  refine spec_bind (ct.open_spec _ _) ?_
  rintro _ rfl
  split
  swap
  · rename_i g
    exact (spec_ok _).2 ((if_pos (mt hc.2 g)).mpr rfl)
  rename_i g
  have lf' : first.val.length = 64 := by rw [← bytes_length, ef, List.length_drop, l1]
  step as ⟨s, back, hs', hback⟩
  have : s.val.length = first.val.length := by simp [hs', lf']
  step as ⟨s1, hs1⟩
  have sh := share_spec R K hs (back s1)
  step with sh as ⟨y, a1, a2, a3, a4, a5, a6⟩
  refine (if_neg (not_not.2 (hc.1 g))).mpr ⟨y, rfl, a1, a2, a3, a4, ?_, a6⟩
  rw [a5, hback, Array.from_slice_val _ _ (by rw [hs1]; exact lf'), hs1, ef]
theorem calls_finish (own x st) (incoming : Slice U8) (h : Holds H own x st) : nunatak.keygen.Keygen.finish x incoming ⦃ r =>
    Gives r (if st.stage = 9 then next H own st (early H x st) (bytes incoming.val) else .error .Order) fun y z =>
      ∃ sh ∈ z.2.kept, IsShare H y z.2 sh ⦄ := by
  obtain ⟨roles, job, hρ⟩ := h.job
  unfold nunatak.keygen.Keygen.finish
  rw [job, last_step_eq, bind_tc_ok]
  split
  · rename_i ne
    have : st.stage ≠ 9 := fun e => by simp [usize_ext, h.place.2.1, e] at ne
    rw [if_neg this]; exact (spec_ok _).2 rfl
  rename_i nine
  have nine : st.stage = 9 := by simpa [usize_ext, h.place.2.1] using nine
  rw [if_pos nine, next]
  obtain ⟨⟨r, x'⟩, e, g⟩ := spec_imp_exists (receives R own x st incoming h)
  rw [e, bind_tc_ok]
  change Gives r _ _ at g
  cases r <;> cases eo : opened H own st (bytes incoming.val) <;> rw [eo] at g <;> try exact g.elim
  swap
  · obtain rfl : _ = _ := g
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rename_i parts P
  obtain ⟨hP, T⟩ := g
  obtain ⟨F, f1, -, f3, f4, f5, f6, -⟩ := T.fields
  obtain ⟨ρ, eρ, bρ, -, whole⟩ := h.rho (by split <;> omega)
  obtain ⟨t, et, bt, bpk, bt0⟩ := whole nine
  have pieces (p) (ne : p ≠ st.me) := h.pieces p ne (by split_ifs <;> omega)
  choose! S eS bS using pieces
  have K := (Holds.keyed H h (by omega)).fixed F
  have len (i) (ne : i ≠ st.me) : (P i).length = 128 := by rw [(hP i).2, nine]; simp [bodyLength, ne]
  obtain ⟨st₂, A, got, last⟩ := run_last h nine P eρ et eS
  have es : st.step noExt expandA (inbox H own st P) = st.last noExt expandA (inbox H own st P) := by
    unfold PState.step; rw [nine]; rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (keep_spec R K (f3 ▸ bρ) (f4 ▸ bt) (f1 ▸ bS) parts P fun i ne => ⟨(hP i).1, len i ne⟩) fun r g => ?_
  refine spec_bind (wipe_spec _) fun _ _ => (spec_ok _).2 ?_
  obtain ⟨n₁, n₂, n₃⟩ := succ_ne st.me
  have seals : read64 ((P (st.me + 1)).drop 64) = read64 ((P (st.me + 2)).drop 64) ↔ (P (st.me + 1)).drop 64 = (P (st.me + 2)).drop 64 :=
    ⟨fun e => by rw [← str64_read64' (x := (P (st.me + 1)).drop 64) (by simp [len _ n₁]), e, str64_read64' (by simp [len _ n₂])],
      congrArg _⟩
  have echo (j) (ne : j ≠ st.me) : run H own (st.echoTo ρ t j st.me) = some (echoFrom H st ρ t S j) :=
    run_echoTo (eS _ (third_ne ne).2)
  have kind : refusal H own st (early H x st) P = if ∀ j ≠ st.me, read64 (P j) = echoFrom H st ρ t S j then .Key else .Mac := by
    unfold refusal
    rw [nine]
    refine if_congr ⟨fun a j ne => ((((a.eq eρ).eq et) j ne).eq (echo j ne)), fun a => ⟨_, eρ, _, et, fun j ne => ⟨_, echo j ne, a j ne⟩⟩⟩
      rfl rfl
  change Gives r (match run H own (st.step noExt expandA (inbox H own st P)) with
    | some o => pure o | none => throw (refusal H own st (early H x st) P)) _
  rw [es, last, kind]
  simp only [seals]
  by_cases echoes : ∀ j ≠ st.me, read64 (P j) = echoFrom H st ρ t S j
  swap
  · rw [if_pos (by simpa using echoes)] at g
    rw [g, if_neg (echoes ·.1), if_neg echoes]; rfl
  rw [if_neg (by simpa using echoes)] at g
  split at g
  · rw [g, if_neg (‹_ ≠ _› ·.2), if_pos echoes]; rfl
  obtain ⟨y, rfl, a1, a2, a3, a4, a5, a6⟩ := g
  rw [if_pos ⟨echoes, not_not.1 ‹_›⟩]
  refine ⟨_, rfl, by rw [a1]; exact K.party.trans (congrArg _ A.me.symm), fun p => by rw [a2]; exact A.keys ▸ K.keys p,
    fun p ne => ?_, ?_, ⟨rfl, by rw [a3, f5]; exact bpk, by rw [a4, f6]; exact bt0⟩, read64 (P (st.me + 1)),
    read64 ((P (st.me + 1)).drop 64), by have := got _ n₁; rw [← A.me] at this; rw [← A.me]; exact this, ?_⟩
  · replace ne : p ≠ st.me := A.me ▸ ne
    have := (if_neg ne).mp (a6 p)
    refine ⟨?_, by rw [this.2, ← A.keys, ← A.sid]⟩
    rcases ne_cases ne with rfl | rfl
    · simpa only [Function.update_of_ne n₃, Function.update_self] using this.1
    · simpa only [Function.update_self] using this.1
  · have := (if_pos rfl).mp (a6 st.me)
    rw [← A.me] at this
    exact this
  · rw [a5, str64_read64' (by simp [len _ n₁])]
theorem calls_advance (acts : ∀ s ≤ 8, Acts H s) (own x st) (incoming : Slice U8) (h : Holds H own x st) :
    nunatak.keygen.Keygen.advance x incoming ⦃ r =>
      Gives r (if st.stage = 9 then .error .Order else next H own st (early H x st) (bytes incoming.val)) fun y z =>
        Holds H own y.1 z.2 ∧ bytes y.2.val = sealed H z.2 st.stage z.1 ⦄ := by
  have big := usize_big
  obtain ⟨roles, job, hρ⟩ := h.job
  obtain ⟨-, step, nine, -⟩ := h.place
  unfold nunatak.keygen.Keygen.advance
  rw [job, last_step_eq, bind_tc_ok]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  have eight : st.stage ≤ 8 := by scalar_tac
  rw [if_neg (by omega), next]
  obtain ⟨⟨r, x'⟩, e, g⟩ := spec_imp_exists (receives R own x st incoming h)
  rw [e, bind_tc_ok]
  change Gives r _ _ at g
  cases r <;> cases eo : opened H own st (bytes incoming.val) <;> rw [eo] at g <;> try exact g.elim
  swap
  · obtain rfl : _ = _ := g
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rename_i parts P
  obtain ⟨⟨out, y⟩, ea, ga⟩ := spec_imp_exists (acts _ eight own x x' st parts P rfl h g.1 g.2)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ea]
  refine spec_bind (wipe_spec _) fun _ _ => ?_
  change _ ⦃ r => Gives r (match run H own (st.step noExt expandA (inbox H own st P)) with
    | some o => pure o | none => throw (refusal H own st (early H x st) P)) _ ⦄
  revert ga
  cases run H own (st.step noExt expandA (inbox H own st P)) <;> intro ga
  · obtain rfl : out = _ := ga
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  obtain ⟨o, rfl, ys, a, -, A, O, heads⟩ := ga
  have ys : y.step.val = st.stage := by rw [ys, step]
  simp only [branch_ok, bind_tc_ok]
  have sd := sends R own y _ o _ (by omega) A (by omega) (ys ▸ O) (ys ▸ heads)
  step with sd as ⟨reply, _, hr⟩
  step as ⟨n, hn⟩
  exact ⟨A n hn, ys ▸ hr⟩

end Refine.Nunatak.Keygen
