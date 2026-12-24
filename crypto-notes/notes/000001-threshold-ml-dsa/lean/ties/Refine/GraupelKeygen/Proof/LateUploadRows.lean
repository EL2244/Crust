import Refine.GraupelKeygen.Proof.LateUploadDeal
import Refine.GraupelKeygen.Proof.Rows
import Refine.Graupel.Proof.Offsets
/-! # src/late.rs: an uploader's rows -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Round24
abbrev Ints := zeroize.Zeroizing (alloc.vec.Vec I64)
omit X in theorem error_loop (o : late.Own) (a n : Usize) (e : Ints) (v : ℕ → ℤ) (he : ints e.val.val = upTo n.val fun k => v (a.val + k))
    (small : ∀ k, |v k| < 2 ^ 13) (fit : a.val + n.val ≤ o.errors.val.val.length) : late.Own.add_error_loop ⟨0#usize, n⟩ o a e ⦃ o' =>
      ∃ z, o' = { o with errors := z } ∧ z.val.val.length = o.errors.val.val.length ∧ ∀ k < o.errors.val.val.length,
        z.val.val[k]!.val = if a.val ≤ k ∧ k < a.val + n.val then v k else o.errors.val.val[k]!.val ⦄ := by
  have le : e.val.val.length = n.val := by simpa using congrArg List.length he
  unfold late.Own.add_error_loop
  refine index_loop _ (fun j (o' : late.Own) => ∃ z, o' = { o with errors := z } ∧ z.val.val.length = o.errors.val.val.length ∧
    ∀ k < o.errors.val.val.length, z.val.val[k]!.val = if a.val ≤ k ∧ k < a.val + j then v k else o.errors.val.val[k]!.val) _ _ _ _ (by simp)
    ⟨o.errors, rfl, rfl, fun k _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro i it it' _ hi en ⟨z, rfl, lz, hz⟩
    unfold late.Own.add_error_loop.body
    simp only [en, bind_tc_ok, Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get, plumb]
    have := z.val.property
    step as ⟨x, hx⟩
    step as ⟨j, hj⟩
    step as ⟨y, back, hy, hb⟩
    have ex : x.val = v j.val := by
      have := congrArg (·[i.val]?) he
      simpa [ints, hx, hj, le, hi, upTo] using this
    have ec : (IScalar.cast .I16 x).val = v j.val := by
      have := abs_lt.1 (small j.val)
      rw [IScalar.cast_val_eq, ex]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
    refine ⟨_, rfl, _, rfl, by simp [hb, lz], fun k hk => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    by_cases c : k = j.val
    · rw [c, if_pos (by omega), ← ec]; simp_lists
    · rw [show (z.val.val.set j.val (IScalar.cast .I16 x))[k]! = z.val.val[k]! by simp_lists, hz k hk]
      exact if_congr (by omega) rfl rfl
  · rintro it it' _ en ⟨z, rfl, hz⟩
    unfold late.Own.add_error_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, z, rfl, hz⟩
/-- The errors of the first r rows are drawn, and the places of the others are 0 or already right. -/
def Drawn (g : Lines) (r : ℕ) (z : List I16) (errors : List Ints) : Prop := z.length = 54 * 61440 ∧
  (∀ n < 54 * 61440, z[n]!.val = error g n ∨ z[n]!.val = 0 ∧ ∀ i < r, ¬ (offset i ≤ n ∧ n < offset i + (shape i).count)) ∧
  errors.map (ints ·.val.val) = upTo r fun i => upTo (shape i).count (rowError g i)
theorem add_error_spec (o : late.Own) (errors) (key : late.ErrorKey) (r a : Usize) (row) (hr : r.val < 72) (hrow : RowIs row (shape r.val))
    (ha : a.val = offset r.val) (h : Drawn (lines calls (bytes (alloc.vec.Vec.val key))) r.val o.errors.val.val errors.val) :
    late.Own.add_error o (.Ok ()) errors key r row a ⦃ x => x.1 = .Ok () ∧ ∃ z, x.2.1 = { o with errors := z } ∧
      Drawn (lines calls (bytes (alloc.vec.Vec.val key))) (r.val + 1) z.val.val x.2.2.val ⦄ := by
  set g := lines calls (bytes (alloc.vec.Vec.val key))
  obtain ⟨h1, h2, h3⟩ := h
  have := @usize_big
  have le : errors.val.length = r.val := by simpa using congrArg List.length h3
  obtain ⟨-, -, -, -, -, fit, -⟩ := shape_fine r.val hr
  unfold late.Own.add_error
  rw [branch_ok, bind_tc_ok]
  dsimp only
  refine spec_bind (Pₘ := fun b : Bool => b ↔ (shape r.val).kind = .Seed) (by rw [← hrow.1]; cases row.kind <;> simp) fun b hb => ?_
  refine spec_bind (row_errors_spec _ key g (key_lines key) r row.count b hr hrow.2.2.2 hb) ?_
  rintro _ ⟨v, rfl, hv⟩
  rw [branch_ok, bind_tc_ok]
  dsimp only
  refine spec_bind (error_loop o a row.count v (error g) (by
    rw [hv, ha]; exact upTo_congr fun k hk => (error_at g hr (hrow.2.2.2 ▸ hk)).symm) (fun k => (mask_sizes g k 0).2.2.2.2.2.2.2.2.2.2)
    (by rw [ha, hrow.2.2.2, h1]; exact fit)) ?_
  rintro _ ⟨z, rfl, lz, hz⟩
  refine spec_bind (alloc.vec.Vec.push_spec errors v (by omega)) fun es hes => (spec_ok _).2 ⟨rfl, z, rfl, lz.trans h1, fun n hn => ?_, ?_⟩
  · rw [hz n (by omega), ha, hrow.2.2.2]
    split
    · exact .inl rfl
    · rename_i out
      refine (h2 n hn).imp_right fun c => ⟨c.1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c' | rfl
      exacts [c.2 i c', out]
  · rw [hes, List.map_append, h3, upTo_succ, List.map_singleton, hv, hrow.2.2.2]
omit X in theorem rows_at {rows : List graupel_fhe.table.Row} (h : List.Forall₂ RowIs rows shapes) :
    rows.length = 72 ∧ ∀ r (hr : r < rows.length), RowIs rows[r] (shape r) := by
  have l := h.length_eq.trans shapes_length
  refine ⟨l, fun r hr => ?_⟩
  have := List.Forall₂.get h hr (by rw [shapes_length]; omega)
  rwa [List.get_eq_getElem, List.get_eq_getElem, ← List.getD_eq_getElem shapes ⟨.Zero, 0, [], 0⟩] at this
theorem errors_loop (o : late.Own) (key : late.ErrorKey) (rows groups) (n : Usize) (hn : n.val = 72) (hrows : List.Forall₂ RowIs rows.val shapes)
    (hg : GroupsAre groups.val) (errors) (h : Drawn (lines calls (bytes (alloc.vec.Vec.val key))) 0 o.errors.val.val errors.val) :
    late.Late.own_rows_loop0 ⟨0#usize, n⟩ o key rows groups errors (.Ok ()) ⦃ x => x.2.2 = .Ok () ∧ ∃ z, x.1 = { o with errors := z } ∧
      Drawn (lines calls (bytes (alloc.vec.Vec.val key))) 72 z.val.val x.2.1.val ⦄ := by
  obtain ⟨lr, hr⟩ := rows_at hrows
  have lg : groups.val.length = 72 := by simpa using congrArg List.length hg
  have := @usize_big
  unfold late.Late.own_rows_loop0
  refine index_loop _ (fun k (x : late.Own × alloc.vec.Vec Ints × core.result.Result Unit moulin_mpc.error.Abort) => x.2.2 = .Ok () ∧
    ∃ z, x.1 = { o with errors := z } ∧ Drawn (lines calls (bytes (alloc.vec.Vec.val key))) k z.val.val x.2.1.val) _ _ _ _ (by simp)
    ⟨rfl, o.errors, rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨_, es, _⟩ hi en ⟨rfl, z, rfl, hz⟩
    unfold late.Late.own_rows_loop0.body
    simp only [en, bind_tc_ok]
    have eg : nats groups.val[i.val].val = [offset i.val / 61440, offset i.val % 61440 / 15360] := by
      have := congrArg (·[i.val]?) hg
      simpa [lg, show i.val < 72 by omega, upTo] using this
    obtain ⟨-, -, -, -, -, fit, md⟩ := shape_fine i.val (by omega)
    have eM : draws.places.MAIN.val = 61440 := by simp [draws.places.MAIN]
    have eO : draws.places.OPENING.val = 15360 := by simp [draws.places.OPENING]
    step as ⟨a, ha⟩
    step as ⟨g, eg0⟩
    have e0 : g.val = offset i.val / 61440 := by
      have := congrArg (·[0]?) eg; simpa [nats, eg0, ha] using this
    step as ⟨i1, e1⟩
    step as ⟨a1, ha1⟩
    step as ⟨u, eu0⟩
    have e2 : u.val = offset i.val % 61440 / 15360 := by
      have := congrArg (·[1]?) eg; simpa [nats, eu0, ha1] using this
    step as ⟨i3, e3⟩
    step as ⟨at', e4⟩
    step as ⟨row, er⟩
    refine spec_bind (add_error_spec { o with errors := z } es key i at' row (by omega) (er ▸ hr _ _) (by rw [eM] at e1; rw [eO] at e3; omega) hz) ?_
    rintro ⟨_, _, es'⟩ ⟨rfl, z', rfl, h'⟩
    exact (spec_ok _).2 ⟨_, rfl, rfl, z', rfl, h'⟩
  · rintro it it' ⟨_, es, _⟩ en ⟨rfl, z, rfl, hz⟩
    unfold late.Late.own_rows_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, z, rfl, hn ▸ hz⟩
omit X in theorem ints_ext {ty} {z : List (IScalar ty)} {n} {f : ℕ → ℤ} (hl : z.length = n) (h : ∀ k (hk : k < z.length), z[k].val = f k) :
    ints z = upTo n f :=
  List.ext_getElem (by rw [ints_length, upTo_length, hl]) fun k h1 _ => by rw [upTo_getElem, ← h k (by simpa using h1)]; simp [ints]
omit X in theorem Drawn.all {g z errors} (h : Drawn g 72 z errors) : ints z = upTo (54 * 61440) (error g) :=
  ints_ext h.1 fun n hn => by
    have := h.2.1 n (h.1 ▸ hn)
    rw [getElem!_pos z n hn] at this
    refine this.elim id fun c => c.1.trans (Finset.sum_eq_zero fun i hi => ?_).symm
    exact absurd (Finset.mem_filter.1 hi).2 (c.2 i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))

/-! ## The message -/
omit X in theorem write_append {a b : List Form} {u v : List (List ℕ)} (h : a.length = u.length) :
    write (a ++ b) (u ++ v) = write a u ++ write b v := by
  rw [write, List.zipWith_append h, List.flatten_append]; rfl
/-- The forms of row r. -/
def rowForms (r : ℕ) : List Form := (shape r).primes.map (.mod · (shape r).count)
omit X in theorem shapes_eq : shapes = upTo 72 shape :=
  List.ext_getElem (by rw [shapes_length, upTo_length]) fun r h1 _ => by rw [upTo_getElem, shape, List.getD_eq_getElem]
omit X in theorem write_rows (v : ℕ → List (List ℕ)) (h : ∀ r < 72, (v r).length = (shape r).primes.length) : ∀ k ≤ 72,
    ((List.range k).flatMap rowForms).length = ((List.range k).flatMap v).length ∧
    write ((List.range k).flatMap rowForms) ((List.range k).flatMap v) = (List.range k).flatMap fun r => write (rowForms r) (v r)
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨a, b⟩ := write_rows v h k (by omega)
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    exact ⟨by rw [a, rowForms, List.length_map, h k (by omega)], by rw [write_append a, b]⟩
omit X in theorem write_all (seed ξ γ ρ e) : write (ofUploaders 24) (formAll U seed ξ γ ρ e) =
    ((List.range 72).flatMap fun r => write (rowForms r) (formRow U seed ξ γ (shape r) (e r))) ++
      Wire.pack (bitsOf q) (List.ofFn fun i => (tPart U ξ ρ i).val) := by
  obtain ⟨a, b⟩ := write_rows (fun r => formRow U seed ξ γ (shape r) (e r)) (fun r hr => (formRow_fine seed ξ γ (e r) hr).length_eq.symm) 72 le_rfl
  have e1 : limbForms = (List.range 72).flatMap rowForms := by rw [limbForms, shapes_eq, upTo, List.flatMap_map]; rfl
  have e2 : (shapes.zipIdx.flatMap fun (s, r) => formRow U seed ξ γ s (e r)) = (List.range 72).flatMap fun r => formRow U seed ξ γ (shape r) (e r) := by
    have : shapes.zipIdx = (List.range 72).map fun r => (shape r, r) :=
      List.ext_getElem (by simp [shapes_length]) fun r h1 _ => by simp [shape, (by simpa using h1 : r < shapes.length)]
    rw [this, List.flatMap_map]
  rw [ofUploaders, formAll, e1, e2, write_append a, b]
  exact congrArg (_ ++ ·) (List.append_nil _)
omit X in theorem rows_loop (w : Wide) (rows formed) (n : Usize) (hn : n.val = 72) (hrows : List.Forall₂ RowIs rows.val shapes)
    (v : ℕ → List (List ℕ)) (hf : formed.val.map (nats ·.val) = upTo 72 fun r => (v r).flatten)
    (hv : ∀ r < 72, List.Forall₂ (fun p (x : List ℕ) => x.length = (shape r).count ∧ ∀ y ∈ x, y < p) (shape r).primes (v r))
    (m : alloc.vec.Vec U8) (hm : m.val = []) : late.Late.own_rows_loop1 ⟨0#usize, n⟩ rows formed m ⦃ y => y.val.length ≤ 2 ^ 33 ∧
      bytes y.val = (List.range 72).flatMap fun r => write (rowForms r) (v r) ⦄ := by
  obtain ⟨lr, hr⟩ := rows_at hrows
  have lf : formed.val.length = 72 := by simpa using congrArg List.length hf
  unfold late.Late.own_rows_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length ≤ k * 2 ^ 26 ∧
    bytes y.val = (List.range k).flatMap fun r => write (rowForms r) (v r)) _ _ _ _ (by simp) (by simp [hm]) ?_ ?_
  · rintro i it it' y hi en ⟨h1, h2⟩
    unfold late.Late.own_rows_loop1.body
    simp only [en, bind_tc_ok]
    step as ⟨row, er⟩
    step as ⟨c, ec⟩
    have hc : nats c.deref.val = (v i.val).flatten := by
      have := congrArg (·[i.val]?) hf
      simpa [ec, lf, show i.val < 72 by omega, upTo] using this
    refine spec_bind (write_row_spec y row i.val c.deref (v i.val) (by omega) (er ▸ hr _ _) hc w (by omega) (hv _ (by omega))) fun y' hy' =>
      (spec_ok _).2 ⟨_, rfl, ?_, by rw [hy', h2, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl⟩
    obtain ⟨-, few, -, pr, cnt, -⟩ := shape_fine i.val (by omega)
    have : len (rowForms i.val) ≤ 2 ^ 26 := by
      refine (List.sum_le_card_nsmul _ (2 ^ 20) fun x hx => ?_).trans (by simp [rowForms]; omega)
      simp only [rowForms, List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have b := (chain_fine p (List.mem_cons_of_mem _ (pr p hp))).2.2
      have : bitsOf p ≤ 30 := (Nat.clog_le_iff_le_pow (by norm_num)).2 b.le
      have c' : (shape i.val).count ≤ 61440 := by rw [cnt]; split <;> omega
      have := Nat.mul_le_mul c' this
      simp only [Form.len, Form.mod]; omega
    rw [← bytes_length, hy', List.length_append, bytes_length, write_length (List.forall₂_map_left_iff.2 ((hv _ (by omega)).imp fun _ _ h => h.1))]
    change _ + len (rowForms i.val) ≤ _
    omega
  · rintro it it' y en ⟨h1, h2⟩
    unfold late.Late.own_rows_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, hn ▸ h2⟩
omit X in theorem engine_err (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Abort.Insts.CoreConvertFromAbort (.Err a) ⦃ r => r = .Err (.Engine a) ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]
theorem own_rows_spec (hU : Lawful U) {s : late.Late} {st : Late} (h : Sits U s st) (hc : CoinsIs s.coins st.coins) (o f) (ho : OwnIs o f)
    (seed) (hs : bytes seed.val = st.pub.seed) (hρ : fixed 32 s.public.rho.val = st.pub.rho) :
    late.Late.own_rows s o seed ⦃ r => match st.coins.bytes calls .dither "dither" 0 [st.ch.dg] with
      | .error a => r.1 = .Err (.Engine a)
      | .ok k => ∃ y c z, r = (.Ok y, { s with coins := c }, { o with errors := z }) ∧ CoinsIs c (st.coins.erase .dither) ∧
          ints z.val.val = upTo (54 * 61440) (error (lines calls k)) ∧ y.val.length < 2 ^ 40 ∧ bytes y.val = write (ofUploaders 24)
            (formAll U st.pub.seed (secretMask f) (gammaShare f) st.pub.rho (rowError (lines calls k))) ⦄ := by
  have ⟨w, _, hh, _, hf⟩ := hU
  have hN := h.valid.2.2.1; have hT := h.valid.2.1
  have l1 : o.secrets.val.val.length = 222784 := by simpa using congrArg List.length ho.1
  have l2 : o.bare.val.val.length = 34188 := by simpa [At.long, At.m] using congrArg List.length ho.2
  have sec : ints o.secrets.val.val = upTo At.bits (secretMask f) := ho.1.trans (upTo_congr fun k hk => by rw [own, if_pos hk])
  unfold late.Late.own_rows
  refine spec_bind (dither_spec hc (d := 0#u16) (by simp) s.channel.digest) fun r hr => ?_
  rw [Coins.bytes, Coins.stream]
  cases ek : st.coins.key .dither with
  | none =>
    rw [ek] at hr
    obtain ⟨a, rfl⟩ : ∃ a, r = .Err a := by cases r <;> simp_all [Ends, due]
    obtain rfl : a = .OutOfTurn := by simpa [Ends, due] using hr
    rw [branch_err, bind_tc_ok]
    exact spec_bind (engine_err _ _) fun r e => (spec_ok _).2 e
  | some k =>
  rw [ek] at hr
  obtain ⟨x, rfl⟩ : ∃ a, r = .Ok a := by cases r <;> simp_all [Ends, due]
  simp only [Ends, due] at hr
  simp only [due, ok_bind, pure, Except.pure, Functor.map, Except.map]
  rw [branch_ok, bind_tc_ok]
  simp only [plumb, Refine.Graupel.Residues.zz_get, Refine.Graupel.Residues.zz_new]
  step as ⟨v, ev, lv⟩
  step as ⟨t, back, et, _⟩
  have yt : Yields t (calls.prf k (purpose "draw") [Wire.ascii "dither", Wire.le 2 0, st.ch.dg]) := by
    rw [et, ← h.channel.dg]; simp only [hr]; exact Wire.yields_opened _
  refine spec_bind (stream_fill yt v.slice) ?_
  rintro ⟨t', key⟩ ⟨-, hk⟩
  simp only [Std.uncurry_apply_pair] at hk ⊢
  replace hk : bytes key.val = Stream.first _ 64 := hk.trans (congrArg _ (show v.val.length = 64 by simpa using lv))
  refine spec_bind (erase_spec hc .Dither) fun c hc' => ?_
  refine spec_bind hf.rows fun rows hrows => ?_
  refine spec_bind (groups_spec hf) fun groups hg => ?_
  have eM : draws.places.MAIN.val = 61440 := by simp [draws.places.MAIN]
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨z0, ez0, lz0⟩
  have lr := (rows_at hrows).1
  have l0 : z0.val.length = 54 * 61440 := by rw [ez0, List.length_replicate, ei1, ei, eM]
  refine spec_bind (errors_loop { o with errors := ⟨z0⟩ } ⟨key⟩ rows groups _ (by simpa using lr) hrows hg _
    ⟨l0, fun n hn => .inr ⟨by
      show z0.val[n]!.val = 0
      have hn' : n < z0.val.length := l0 ▸ hn
      rw [getElem!_pos z0.val n hn', List.eq_of_mem_replicate ((congrArg (z0.val[n] ∈ ·) ez0).mp (List.getElem_mem hn'))]; rfl,
      fun _ h => absurd h (by omega)⟩, rfl⟩) ?_
  rintro ⟨_, es, _⟩ ⟨rfl, z, rfl, hz⟩
  rw [vec_mk_val, hk] at hz
  set g := lines calls (Stream.first (calls.prf k (purpose "draw") [Wire.ascii "dither", Wire.le 2 0, st.ch.dg]) 64)
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  have les : es.val.length = 72 := by simpa using congrArg List.length hz.2.2
  step
  step as ⟨r1, a1, a2⟩
  step as ⟨γ, eγ, lγ⟩
  have hγ : ints γ.val = upTo 128 (gammaShare f) := by
    rw [eγ, ints_slice ho.2 _ _ (by rw [a2]; norm_num [At.long, At.m]) (by omega), a1, a2]
    exact upTo_congr fun j hj => by
      simp only [own, At.m, At.bits, At.m2, At.m3, At.n, At.gamma]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 222786 + (34060 + j) - 256846 = j by omega]
  have sz := mask_sizes f
  refine spec_bind (rows_spec hU o.secrets.val.deref γ seed es.deref (secretMask f) (gammaShare f) (rowError g) (by rw [deref_val]; exact sec) hγ
    (fun k => (sz k 0).1.trans (by norm_num)) (fun k => (sz k 0).2.2.2.2.2.2.2.1.trans (by norm_num))
    (fun r k => (mask_sizes g k r).2.2.2.2.2.2.2.2.2.1.trans (by norm_num)) (.inr (by rw [deref_val]; exact hz.2.2))) fun formed hfm => ?_
  refine spec_bind (sizes_spec (s := { s with coins := c }) h.com) ?_
  rintro ⟨t1, n1⟩ ⟨et1, en1⟩
  simp only [Std.uncurry_apply_pair] at et1 en1 ⊢
  refine spec_bind (of_uploaders_spec hf rounds.UPLOAD) fun fo hfo => ?_
  rw [show rounds.UPLOAD.val = 24 by simp [rounds.UPLOAD], if_pos (.inl rfl)] at hfo
  obtain ⟨fl, rfl, efl⟩ := Option.map_eq_some_iff.1 hfo
  have ee : formsOf fl.entry.deref.val = ofUploaders 24 := by rw [deref_val]; exact congrArg Field.entry efl
  obtain ⟨-, u2, u3⟩ := uploads_sane 24
  rw [due_some, bind_tc_ok, branch_ok, bind_tc_ok]
  dsimp only
  refine spec_bind (len_ok w (fun f hf => sane_fine w (u3 f (ee ▸ hf)).1) (by rw [ee]; omega)) fun i3 e3 => ?_
  rw [ee] at e3
  have hw : Usize.max = 2 ^ 64 - 1 := w
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have : i5.val * i4.val ≤ 323820 * 128 := by rw [e5]; exact Nat.mul_le_mul_left _ (by omega)
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [hs] at hfm
  refine spec_bind (rows_loop w rows formed _ (by simpa using lr) hrows _ hfm (fun r hr => formRow_fine _ _ _ _ hr) _ rfl) fun m ⟨lm, hm⟩ => ?_
  step as ⟨r3, b1, b2⟩
  step as ⟨sv, esv, lsv⟩
  refine spec_bind (t_part_spec hh s.public.rho sv (secretMask f) (by
    rw [esv, ints_slice sec _ _ (by rw [b2]; norm_num [At.bits]) (by omega), b1, b2]; rfl) fun k => (sz k 0).1.trans (by norm_num)) fun tv htv => ?_
  refine spec_bind (widen_spec _) fun tw htw => ?_
  rw [deref_val, htv, hρ] at htw
  refine spec_bind Refine.Graupel.Picking.Q_spec fun q' eq' => ?_
  have lt : tw.val.length = 1536 := by rw [← nats_length, htw, List.length_ofFn]
  refine spec_bind (Refine.Graupel.write_spec m tw.deref q' (by omega) (fun x hx => ?_) (by simp [Slice.length, lt]; omega)) fun y hy =>
    (spec_ok _).2 ⟨y, c, z, rfl, hc', hz.all, ?_, ?_⟩
  · have : x.val ∈ nats tw.val := List.mem_map_of_mem (by simpa using hx)
    rw [htw, List.mem_ofFn] at this
    obtain ⟨i, e⟩ := this
    rw [← e, eq']; exact ZMod.val_lt _
  · rw [← bytes_length, hy, List.length_append, bytes_length, Refine.Graupel.pack_length, nats_length, deref_val, lt, eq']
    have : (8380417 - 1 : ℕ).size ≤ 23 := Nat.size_le.2 (by norm_num)
    omega
  · rw [hy, hm, write_all, deref_val, htw, eq', pack_eq (by norm_num)]
end Round24
end Refine.GraupelKeygen
