import Refine.Flat.Proof.Own.Reader
import Refine.Flat.Proof.Blind
import Refine.Aggregate.Proof.Opening.Top
import Refine.Aggregate.Proof.Oracle
import Refine.Flat.Statement.Calls
/-! # The start of the reader, the opening and the end -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate Refine.Flat aggregate_flat_verify
open Aggregate.Iop.Fields (K E2 lam)
open Aggregate.Outer (keyCell)
open Refine.Aggregate.Opening (pairs5 levelsRange LvRange LvFits LevelsFit l2 on_bind_some on_bind_none batch_cases)
open Refine.Aggregate.Math.Steps aggregate_verify.outer.shared
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The state after the known words. -/
def startAt (b : Cls) (bits : ℕ) (known proof : List Word) : Tx :=
  ⟨⟨b, none, 0, 0, known⟩, proof.take ((bits + 63) / 64), 0, proof.drop ((bits + 63) / 64), fun _ _ => none, fun _ => none⟩
/-- A context for the key κ, whose hash differs from that of the model on key lists alone. -/
theorem ctx_of {G : Refine.Aggregate.In → Val} {T : Aggregate.Flat.Addr → Aggregate.Flat.Ring.Stream} (h : rounds.withStreams.Frames X.sha512 (both G T)) (κ : Fin 8 → Word) (bits : ℕ) :
    ∃ c : Ctx, c.bits = bits ∧ (∀ b ws, c.I.named b ws ↔ cv (G (none, .round b 0 0 (cut ws))) = κ) ∧
      Alike c.g fun x => G (keyCell κ x) := by
  classical
  let G' : Refine.Aggregate.In → Val := fun x => if ∃ l, x = (none, .keys l) then
    fun w => wordAt (X.sha512 (slice (Refine.Aggregate.frame x (w.val / 8)))) (w.val % 8) else G x
  have hG : Refine.Aggregate.Frames X.outer.sha512 G' := fun x w hw => by
    by_cases q : ∃ l, x = (none, .keys l)
    · simp only [G', if_pos q]
      rfl
    · have e : w.val < rounds.width x := by
        rcases x with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, v, m⟩⟩
        all_goals first | exact absurd ⟨_, rfl⟩ q | exact hw
      have := h (.inl x) w e
      simp only [both, Sum.elim_inl, padded, dif_pos w.isLt, Framing.read, Framing.withStreams, rounds] at this
      simp only [G', if_neg q]
      exact this
  obtain ⟨I, -, hn⟩ := implements (X := X.outer) hG κ
  refine ⟨⟨_, I, bits⟩, rfl, fun b ws => (hn b ws).trans ?_, fun x hx => ?_⟩
  · rw [show G' (none, .round b 0 0 (cut ws)) = G _ from if_neg fun ⟨_, e⟩ => nomatch e]
  · cases x with
    | keys l => exact absurd rfl (hx l)
    | _ => exact if_neg fun ⟨_, e⟩ => nomatch e
omit X in
theorem named_ok (x : Failed) : ∃ y, transcript.subfield.named x = ok y := by
  unfold transcript.subfield.named
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩
omit X in
theorem failed_of (α : Type) (x : aggregate_verify.base.Error) : ∃ y,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α Failed.Insts.CoreConvertFromError
      (.Err x) = ok (.Err y) := by
  cases x <;> simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    Failed.Insts.CoreConvertFromError.from]
theorem over_spec (c : Ctx) (a : ℕ) (cls : U8) (known : Slice U64) (bits : Usize) (proof : Slice U64) (hb : bits.val = c.bits)
    (hn : c.I.named (byte cls) (wds known.val)) (hk : known.length ≤ 2 ^ 16) (hp : proof.length + bits.val + 63 < 65535) :
    transcript.subfield.Reader.over cls known bits proof ⦃ r => match r with
      | .Ok tr => Rounds.Starts c.bits (wds proof.val) ∧
          Rep c a cap tr (startAt (byte cls) c.bits (wds known.val) (wds proof.val)) False
      | .Err _ => ¬ Rounds.Starts c.bits (wds proof.val) ⦄ := by
  unfold transcript.subfield.Reader.over Transcript.new
  obtain ⟨κ, e1, hκ⟩ := WP.spec_imp_exists (Opening.key_of_spec c.I cls known hn (by simp only [Nw]; scalar_tac))
  obtain ⟨r, e2, hr⟩ := WP.spec_imp_exists (Rounds.new_spec c.I κ hκ cls bits proof hp)
  rw [hb] at hr
  simp only [e1, e2, bind_tc_ok]
  cases r with
  | Err x =>
    obtain ⟨y, e3⟩ := failed_of Transcript x
    obtain ⟨z, e4⟩ := named_ok y
    simp only [branch_err, bind_tc_ok, e3, e4, WP.spec_ok]
    exact hr
  | Ok t =>
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨t', e3, h3⟩ := WP.spec_imp_exists (Rounds.absorb_spec h2 known (.inr rfl)
      (by simp only [Rounds.start, List.length_nil, List.length_drop, wds_length, Nw]; scalar_tac))
    simp only [branch_ok, bind_tc_ok, e3, WP.spec_ok]
    exact ⟨h1, h3, iff_of_true rfl (.inr rfl), by simp, .inl ⟨.inr rfl, le_rfl⟩⟩

/-- The first root, points and halves of the code stand for those of the model. -/
def IsFirst (x : aggregate_verify.outer.shared.First) (f : Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) : Prop :=
  (fn x.1, pairs5 x.2.1, pairs5 x.2.2) = f
omit X in
theorem recv_fresh {M : Type} {d : Decode M} {g} {t t' : Tx} {x : M} (e : (recv d).on g t = some (x, t')) (h : 1 ≤ d.w) :
    t'.link.fresh := by
  rw [on_recv] at e
  split at e <;> cases e
  exact fresh_took h ‹_›
theorem first_spec (h : Rep c a k tr s m) (hf : tr.fresh = true) : transcript.subfield.Reader.impl.first tr ⦃ r tr' =>
    Agrees (Rep c a cap) m IsFirst r tr' (lifted c.g firstOne s) ⦄ := by
  have eq : firstOne = recv WordReading.quad >>= fun root => Ref.points >>= fun pt =>
      recv (Decode.points e2 5) >>= fun hv => pure (root, pt, hv) := by
    simp only [firstOne, Ref.points, bind_assoc, pure_bind]
  unfold transcript.subfield.Reader.impl.first Transcript.first
  rw [eq]
  obtain ⟨⟨r, o1⟩, c1, m1⟩ := WP.spec_imp_exists (Rounds.digest_spec h.outer)
  rcases batch_cases m1 with ⟨x, rfl, e1⟩ | ⟨root, _, t1, rfl, e1, rfl, k1⟩
  · obtain ⟨y, e3⟩ := failed_of First x
    obtain ⟨z, e4⟩ := named_ok y
    simp only [c1, branch_err, bind_tc_ok, uncurry_apply_pair, e3, e4, WP.spec_ok, WP.uncurry']
    exact Agrees.err.2 (lifted_none (on_bind_none e1 _))
  have f1 := recv_fresh e1 (by decide)
  obtain ⟨⟨r, o2⟩, c2, m2⟩ := WP.spec_imp_exists (Opening.draw_spec k1 ((left_fresh f1).mono (by decide)))
  rcases batch_cases m2 with ⟨x, rfl, e2⟩ | ⟨pt, _, t2, rfl, e2, rfl, k2⟩
  · obtain ⟨y, e3⟩ := failed_of First x
    obtain ⟨z, e4⟩ := named_ok y
    simp only [c1, c2, branch_ok, branch_err, bind_tc_ok, uncurry_apply_pair, e3, e4, WP.spec_ok, WP.uncurry']
    exact Agrees.err.2 (lifted_none (by rw [on_bind_some e1, Opening.batch_points f1, on_bind_none e2]))
  obtain ⟨⟨r, o3⟩, c3, m3⟩ := WP.spec_imp_exists (Opening.halves_spec k2)
  rcases batch_cases m3 with ⟨x, rfl, e3⟩ | ⟨hv, _, t3, rfl, e3, rfl, k3⟩
  · obtain ⟨y, e5⟩ := failed_of First x
    obtain ⟨z, e4⟩ := named_ok y
    simp only [c1, c2, c3, branch_ok, branch_err, bind_tc_ok, uncurry_apply_pair, e5, e4, WP.spec_ok, WP.uncurry']
    exact Agrees.err.2 (lifted_none (by rw [on_bind_some e1, Opening.batch_points f1, on_bind_some e2, on_bind_none e3]))
  have f3 := recv_fresh e3 (by decide)
  simp only [c1, c2, c3, branch_ok, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry']
  exact Agrees.ok.2 ⟨_, t3, _, lifted_some (by rw [on_bind_some e1, Opening.batch_points f1, on_bind_some e2, on_bind_some e3]; rfl),
    rfl, k3, iff_of_true hf f3, by rw [or_false]; exact h.missed, .inl ⟨f3, le_rfl⟩⟩

/-- The shapes of the code are the levels. -/
def ShapesAre (shapes : List (Array Usize 4#usize)) (lvs : List Lv) : Prop :=
  List.Forall₂ (fun x lv => x.val.map (·.val) = [lv.k, lv.rate, lv.gq, lv.t]) shapes lvs
/-- The ranges that the opening of a table of 2^mu words on cols columns keeps. -/
def InRange (cols mu : ℕ) (lvs : List Lv) : Prop :=
  levelsRange cols 0 mu lvs = true ∧ 2 ≤ lvs.length ∧ lvs.length ≤ 4 ∧ mu ≤ 30 ∧ (∀ lv ∈ lvs, 1 ≤ lv.rate) ∧
    ∀ lv ∈ lvs.head?, cols ≤ 2 ^ lv.k
omit X in
theorem range_at {cols : ℕ} : ∀ {lvs : List Lv} {i₀ before : ℕ}, levelsRange cols i₀ before lvs = true →
    ∀ i (h : i < lvs.length), LvRange cols (i₀ + i) (lastVars before (lvs.take i)) lvs[i]
  | lv :: lvs, i₀, before, hr, i, h => by
    rw [levelsRange, Bool.and_eq_true, decide_eq_true_eq] at hr
    cases i with
    | zero => exact hr.1
    | succ i =>
      have := range_at hr.2 i (Nat.lt_of_succ_lt_succ h)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
omit X in
theorem fit_of {cols : ℕ} : ∀ {lvs : List Lv} {ls : List aggregate_verify.outer.params.Level} {i₀ before : ℕ},
    ls.length = lvs.length → (∀ i (h : i < lvs.length), ∀ l ∈ ls[i]?, LvFits cols (i₀ + i) (lastVars before (lvs.take i)) l lvs[i]) →
    LevelsFit cols i₀ before ls lvs
  | [], [], _, _, _, _ => trivial
  | lv :: lvs, l :: ls, i₀, before, hl, h => ⟨h 0 (Nat.succ_pos _) l rfl, fit_of (Nat.succ.inj hl) fun i hi y hy => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact h (i + 1) (Nat.succ_lt_succ hi) y hy⟩
omit X in
theorem shape_at {shapes : List (Array Usize 4#usize)} {lvs : List Lv} (hs : ShapesAre shapes lvs) {i : ℕ}
    (h : i < lvs.length) (h' : i < shapes.length) : shapes[i].val[0]!.val = lvs[i].k ∧ shapes[i].val[1]!.val = lvs[i].rate ∧
      shapes[i].val[2]!.val = lvs[i].gq ∧ shapes[i].val[3]!.val = lvs[i].t := by
  have := (List.forall₂_iff_get.1 hs).2 i h' h
  obtain ⟨x0, x1, x2, x3, e⟩ := Field.four shapes[i]
  simp only [List.get_eq_getElem, e, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
  rw [e]
  exact this
omit X in
theorem level_of_spec (x : Array Usize 4#usize) (i columns before : Usize) {lv : Lv}
    (hx : x.val[0]!.val = lv.k ∧ x.val[1]!.val = lv.rate ∧ x.val[2]!.val = lv.gq ∧ x.val[3]!.val = lv.t)
    (hr : LvRange columns.val i.val before.val lv) (h1 : 1 ≤ lv.rate) (h0 : i.val = 0 → columns.val ≤ 2 ^ lv.k) :
    level_of x i columns before ⦃ r => ∃ l, r = .Ok l ∧ LvFits columns.val i.val before.val l lv ⦄ := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := id hr
  obtain ⟨x0, x1, x2, x3⟩ := hx
  have hb := before.hBounds
  unfold level_of
  rw [index_eq x 0#usize (by decide), index_eq x 1#usize (by decide), index_eq x 2#usize (by decide),
    index_eq x 3#usize (by decide)]
  simp only [bind_tc_ok, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
    show (3#usize).val = 3 from rfl]
  generalize x.val[0]! = k at *
  generalize x.val[1]! = rate at *
  generalize x.val[2]! = gq at *
  generalize x.val[3]! = t at *
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  step as ⟨k3, hk3⟩
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac), decide_eq_true (by scalar_tac)]
  simp only [bind_tc_ok, aggregate_verify.base.demand, if_true, branch_ok]
  step as ⟨n, hn⟩
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  step as ⟨d, hd⟩
  rw [decide_eq_true (by scalar_tac)]
  simp only [bind_tc_ok, if_true, branch_ok]
  have hp : 2 ^ k.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have g : lift (UScalar.cast .U64 gq) ⦃ w => w.val = lv.gq ⦄ := by
    step as ⟨w, hw⟩
    rw [hw, UScalar.cast_val_eq]
    exact x2 ▸ Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  by_cases q : i = 0#usize
  · have q' : i.val = 0 := by rw [q]; rfl
    rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]
    step with Opening.level_shift k (by omega) as ⟨u, hu⟩
    rw [decide_eq_true (by have := h0 q'; scalar_tac)]
    simp only [bind_tc_ok, if_true, branch_ok, if_pos q]
    step as ⟨d', hd'⟩
    step with g as ⟨w, hw⟩
    obtain ⟨_, e, y, rfl, hy⟩ := WP.spec_imp_exists (grinding_ok w (by omega))
    simp only [e, bind_tc_ok, branch_ok, WP.spec_ok]
    exact ⟨_, rfl, x0, by dsimp only; omega, by dsimp only; omega, by rw [if_pos q'], hy.trans hw, x3, hr⟩
  · have q' : i.val ≠ 0 := fun e => q (UScalar.eq_of_val_eq e)
    rw [if_pos (by scalar_tac)]
    simp only [bind_tc_ok, if_true, branch_ok, if_neg q]
    step with Opening.code_shl 2#usize k (by omega) (by simp; omega) as ⟨u, hu⟩
    step as ⟨d', hd'⟩
    step with g as ⟨w, hw⟩
    obtain ⟨_, e, y, rfl, hy⟩ := WP.spec_imp_exists (grinding_ok w (by omega))
    simp only [e, bind_tc_ok, branch_ok, WP.spec_ok]
    exact ⟨_, rfl, x0, by dsimp only; omega, by dsimp only; omega, by rw [if_neg q', ← x0]; simpa using hu, hy.trans hw, x3, hr⟩
omit X in
theorem lastVars_succ (mu : ℕ) (lvs : List Lv) {i : ℕ} (h : i < lvs.length) :
    lastVars mu (lvs.take (i + 1)) = lastVars mu (lvs.take i) - lvs[i].k := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, lastVars, lastVars, List.foldl_append]
  rfl
omit X in
theorem levels_of_spec (shapes : Slice (Array Usize 4#usize)) (columns n : Usize) {lvs : List Lv}
    (hs : ShapesAre shapes.val lvs) (hr : InRange columns.val n.val lvs) :
    levels_of shapes columns n ⦃ r => ∃ v, r = .Ok v ∧ LevelsFit columns.val 0 n.val v.val lvs ⦄ := by
  obtain ⟨h1, h2, h4, -, h5, h6⟩ := hr
  have hl : shapes.val.length = lvs.length := hs.length_eq
  unfold levels_of levels_of_loop
  simp only [if_pos (show 2#usize ≤ shapes.len by scalar_tac), decide_eq_true (show shapes.len ≤ 4#usize by scalar_tac),
    bind_tc_ok, aggregate_verify.base.demand, if_true, branch_ok]
  refine Rounds.range_loop (σ := Usize × alloc.vec.Vec aggregate_verify.outer.params.Level) _ shapes.len
    (fun j x => x.1.val = lastVars n.val (lvs.take j) ∧ x.2.val.length = j ∧
      ∀ i (h : i < lvs.length), ∀ l ∈ x.2.val[i]?, LvFits columns.val i (lastVars n.val (lvs.take i)) l lvs[i])
    _ ?_ ?_ _ _ (by simp) (by simp [lastVars])
  · rintro i it it' ⟨b, v⟩ hi ⟨a1, a2, a3⟩ e
    have hi' : i.val < lvs.length := by scalar_tac
    dsimp only at a1 a2 a3
    simp only [levels_of_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain ⟨_, e1, l, rfl, hf⟩ := WP.spec_imp_exists (level_of_spec x i columns b (lv := lvs[i.val])
      (hx ▸ shape_at hs hi' (by omega)) (by simpa only [Nat.zero_add, a1] using range_at h1 i hi')
      (h5 _ (List.getElem_mem _)) fun q => h6 _ (by rw [List.head?_eq_getElem?, ← q]; exact List.getElem?_eq_getElem hi'))
    simp only [e1, bind_tc_ok, branch_ok]
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by rw [lastVars_succ _ _ hi', ← a1]; exact hf.n, by simp [hv', a2], fun j hj y hy => ?_⟩
    dsimp only at hy
    rw [hv'] at hy
    by_cases q : j < i.val
    · rw [List.getElem?_append_left (by omega)] at hy
      exact a3 j hj y hy
    · rw [List.getElem?_append_right (by omega), Option.mem_def, List.getElem?_singleton] at hy
      split at hy <;> cases hy
      obtain rfl : j = i.val := by omega
      exact a1 ▸ hf
  · rintro it it' ⟨b, v⟩ ⟨a1, a2, a3⟩ e
    simp only [levels_of_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, v, rfl, fit_of (by scalar_tac) fun i hi => by rw [Nat.zero_add]; exact a3 i hi⟩
omit X in
theorem elements_spec (w : Slice (Array U64 2#usize)) : elements w ⦃ v => v.val = w.val ⦄ := by
  unfold elements elements_loop
  refine Rounds.range_loop _ w.len (fun j (x : alloc.vec.Vec aggregate_verify.subfield.S2) => x.val = w.val.take j)
    _ ?_ ?_ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity])
  · intro i it it' x hi hx e
    simp only [elements_loop.body, e, bind_tc_ok]
    have : x.val.length ≤ i.val := by rw [hx]; simp
    step as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    exact ⟨_, rfl, by rw [hx', hx, hy, List.take_succ_eq_append_getElem]⟩
  · intro it it' x hx e
    simp only [elements_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx⟩
omit X in
theorem down_spec (x : e.E) : transcript.subfield.down x ⦃ z => toE2 z = lam 0 (toL x) ⦄ := by
  unfold transcript.subfield.down Projection.new Projection.of
  step with Field.Lam_new_spec (Array.repeat 2#usize 0#u64) as ⟨p, hp⟩
  refine WP.spec_mono (Field.Lam_of_spec p x) fun z hz => ?_
  have z0 := Field.toE2_ZERO
  unfold aggregate_verify.subfield.S2.ZERO at z0
  rw [hz _ (z0 ▸ hp), toL_toE4]
omit X in
theorem all_down_spec (p : Slice e.E) {n : ℕ} {q : ℕ → L} (hp : Pt IsL p.val n q) :
    transcript.subfield.all_down p ⦃ v => Agree n (l2 v.val) fun i => lam 0 (q i) ⦄ := by
  unfold transcript.subfield.all_down transcript.subfield.all_down_loop
  have hl := hp.1
  refine Rounds.range_loop _ p.len (fun j (x : alloc.vec.Vec (Array U64 2#usize)) =>
    Pt (fun z y => toE2 z = y) x.val j fun i => lam 0 (q i)) _ ?_ ?_ _ _ (by simp) Pt.nil
  · intro i it it' x hi hx e
    simp only [transcript.subfield.all_down_loop.body, e, bind_tc_ok]
    have := hx.1
    step as ⟨y, hy⟩
    step with down_spec y as ⟨z, hz⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, hx' ▸ (hx.push hz).congr fun j hj => ?_⟩
    rw [Function.update_apply]
    split
    · subst j
      rw [hy, hp.get]
    · rfl
  · intro it it' x hx e
    simp only [transcript.subfield.all_down_loop.body, e, bind_tc_ok]
    have h1 : x.val.length = n := hx.1.trans (by simpa using hl)
    exact ⟨_, rfl, by simpa using h1, fun i hi => by rw [Opening.switch_pt _ (by omega), hx.get]⟩
omit X in
theorem claim_eq {coins s : List E2} {δ : ℕ → E2} {sl : Fin 64 → E2} (hc : Agree 64 coins (eqv 6 δ))
    (hs : Agree 64 s (pt0 sl)) : dotS coins (claimSums Opening.xE s coins.length) =
      ∑ i ∈ Finset.range 64, eqv 6 δ i * ∑ z : Fin 64, algebraMap K E2 (Fields.β z) * sl z ^ 2 ^ i := by
  have hx : ∀ z : Fin 64, algebraMap K E2 (Fields.β z) = Opening.xE ^ z.val := fun z => by
    rw [Fields.β_apply, map_pow, Opening.xE]
  generalize Opening.xE = x at hx ⊢
  rw [hc.1, claimSums, dotS_eq (n := 64) (by simp [hc.1]) hc.2 (agree_map _).2]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [packedFrom_zero, squares_length, hs.1, Finset.sum_range]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pt_squares, hx, show pt s z = sl z from (hs.2 z z.2).trans (dif_pos z.2)]
omit X in
theorem weight_eq {mu : ℕ} {coins rp p : List E2} {δ ρ : ℕ → E2} (hc : Agree 64 coins (eqv 6 δ)) (hr : Agree mu rp ρ)
    (hp : p.length = mu) : dotS coins (weightEach rp p coins.length) = ∑ y ∈ Finset.range (2 ^ mu), eqv mu (pt p) y *
      ∑ i ∈ Finset.range 64, eqv 6 δ i * eqPt mu (fun b => ρ b ^ 2 ^ i) (bitsOf y) := by
  rw [← Front.AffOn.extends (Front.AffOn.sum _ fun _ _ => (Front.AffOn.eqPt_right _ _).const_mul _), hc.1, weightEach,
    dotS_eq (n := 64) (by simp [hc.1]) hc.2 (agree_map _).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eqS_eq (n := mu) (by simp [hr.1, hp]) (fun b hb => by rw [pt_squares, hr.2 b hb]) fun _ _ => rfl]
/-- What the end needs of the reader. -/
def Done (c : Ctx) (tr : Reader) (s : St c) (m : Prop) : Prop := Rounds.Rep c.I c.bits tr.outer s ∧ (tr.missed = true ↔ m)
theorem open_spec (h : Rep c a k tr s m) (shapes : Slice (Array Usize 4#usize)) (columns : Usize)
    (first : aggregate_verify.outer.shared.First) (point bit : Slice e.E) (value : e.E) {lvs : List Lv} {mu : ℕ} {f}
    {rp bp : ℕ → L} {v : L} (hs : ShapesAre shapes.val lvs) (hr : InRange columns.val mu lvs) (hf : IsFirst first f)
    (hp : Pt IsL point.val mu rp) (hb : Pt IsL bit.val 6 bp) (hv : IsL value v) :
    tr.open (shapes, columns) first (point, bit) value ⦃ r tr' => Agrees (Done c) m (fun _ _ => True) r tr'
      (lifted c.g (openOne mu columns.val lvs f (fun i => lam 0 (rp i)) (fun i => lam 0 (bp i)) (lam 0 v)) s) ⦄ := by
  obtain ⟨lv, c0, ls, rfl, hfit⟩ := WP.spec_imp_exists (levels_of_spec shapes columns point.len hs
    (by rw [show point.len.val = mu from hp.1]; exact hr))
  rw [show point.len.val = mu from hp.1] at hfit
  obtain ⟨h1, h2, -, h30, -, -⟩ := hr
  obtain ⟨hk, hlast⟩ := Opening.top_k h1
  obtain ⟨root, ahead, sent⟩ := first
  subst hf hv
  unfold transcript.subfield.Reader.open
  simp only [uncurry_apply_pair]
  step with all_down_spec point hp as ⟨pv, hpv⟩
  step with all_down_spec bit hb as ⟨bv, hbv⟩
  step with down_spec value as ⟨z, hz⟩
  suffices key : Transcript.open tr.outer (shapes, columns) (root, ahead, sent) (pv.deref, bv.deref) z ⦃ r o =>
      Meets (Rounds.Rep c.I c.bits) (fun _ _ => True) r o ((openOne mu columns.val lvs (fn root, pairs5 ahead, pairs5 sent)
        (fun i => lam 0 (rp i)) (fun i => lam 0 (bp i)) (lam 0 (toL value))).on c.g s) ⦄ by
    obtain ⟨⟨r, o⟩, e, hr⟩ := WP.spec_imp_exists key
    dsimp only [WP.uncurry'] at hr
    rcases batch_cases hr with ⟨x, rfl, e1⟩ | ⟨_, _, t, rfl, e1, -, k1⟩
    · obtain ⟨y, e2⟩ := named_ok x
      simp only [e, bind_tc_ok, uncurry_apply_pair, e2, WP.spec_ok, WP.uncurry']
      exact Agrees.err.2 (lifted_none e1)
    · simp only [e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry']
      exact Agrees.ok.2 ⟨_, t, _, lifted_some e1, trivial, k1, by rw [or_false]; exact h.missed⟩
  have stop : ∀ (x : aggregate_verify.base.Error) (o : Transcript) {t : Option (Unit × Tx)}, t = none → (do
      let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
        Failed.Insts.CoreConvertFromError (.Err x)
      ok (r, o)) ⦃ r o => Meets (Rounds.Rep c.I c.bits) (fun _ _ => True) r o t ⦄ := fun x o t e => by
    obtain ⟨y, e2⟩ := failed_of Unit x
    simp only [e2, bind_tc_ok, WP.spec_ok, WP.uncurry', e]
    trivial
  have lp : pv.deref.len = point.len := UScalar.eq_of_val_eq (by simpa [Opening.switch_deref, ← hp.1] using hpv.1)
  have lb : bv.deref.len = 6#usize := UScalar.eq_of_val_eq (by simpa [Opening.switch_deref] using hbv.1)
  unfold Transcript.open openOne
  simp only [uncurry_apply_pair, lp, lb, c0, bind_tc_ok, branch_ok, decide_true, aggregate_verify.base.demand, if_true,
    levels_eq, Opening.rounds_eq _ _ _ _ _ _ hk, ground_eq (powG_ne_zero 6) (WordReading.reads e2 6) (by decide), pull_reads,
    bind_assoc, pure_bind]
  obtain ⟨⟨r, o1⟩, c1, m1⟩ := WP.spec_imp_exists (Rounds.list_spec h.outer 64#usize)
  dsimp only [WP.uncurry'] at m1
  rcases batch_cases m1 with ⟨x, rfl, e1⟩ | ⟨sl, sv, t1, rfl, e1, hsl, k1⟩
  · simp only [c1, bind_tc_ok, uncurry_apply_pair, branch_err]
    exact stop x o1 (on_bind_none e1 _)
  have hsl : Agree 64 (l2 sl.val) (pt0 (n := 64) sv) := by
    rw [show l2 sl.val = _ from hsl]
    exact agree_ofFn (n := 64) sv
  simp only [c1, bind_tc_ok, uncurry_apply_pair, branch_ok]
  rw [on_bind_some (a := recv (WordReading.list e2 64)) e1]
  step with elements_spec bv.deref as ⟨b1, hb1⟩
  rw [Opening.switch_deref] at hb1
  step with Field.two_eq_table_spec b1.deref (Opening.batch_short b1 (n := 6) (by rw [hb1]; simpa using hbv.1) (by decide)) as ⟨tb, htb⟩
  have atb : Agree 64 (l2 tb.val) (eqv 6 fun i => lam 0 (bp i)) := by
    have := Opening.batch_table b1.val (hb1 ▸ hbv)
    rwa [← Opening.switch_deref b1, ← show _ = _ from htb] at this
  step with Field.two_dot_spec as ⟨d, hd⟩
  have hd : toE2 d = ∑ y : Fin 64, eqv 6 (fun i => lam 0 (bp i)) y * sv y := by
    rw [hd, Opening.switch_dot, Opening.switch_deref, Opening.switch_deref,
      dotS_eq (n := 64) (by rw [atb.1, hsl.1]; rfl) atb.2 hsl.2, Finset.sum_range]
    exact Finset.sum_congr rfl fun y _ => congrArg _ (dif_pos y.2)
  step with Field.S2_eq_spec as ⟨b, hb'⟩
  rw [Rounds.check_eq, Act.on_bind, on_need, ← hd, ← hz]
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err]
    exact stop _ o1 (by rw [if_neg fun x => by simp_all]; rfl)
  rw [if_pos (show toE2 d = toE2 z by simp_all), Option.bind_some]
  simp only [if_true, bind_tc_ok, branch_ok]
  obtain ⟨⟨r, o2⟩, c2, m2⟩ := WP.spec_imp_exists (Rounds.pow_spec k1 6#u32)
  dsimp only [WP.uncurry'] at m2
  rcases batch_cases m2 with ⟨x, rfl, e2⟩ | ⟨_, _, t2, rfl, e2, -, k2⟩
  · simp only [c2, bind_tc_ok, uncurry_apply_pair, branch_err]
    exact stop x o2 (on_bind_none e2 _)
  simp only [c2, bind_tc_ok, uncurry_apply_pair, branch_ok]
  rw [on_bind_some (a := Ref.grind (powG 6)) e2]
  step with Rounds.chals_spec k2 6#usize ((left_grind (powG_ne_zero _) e2).mono (by simp)) as ⟨dv, o3, h3⟩
  obtain ⟨_, t3, e3, ⟨rfl, ld⟩, k3⟩ := h3.some
  rw [on_bind_some (a := Ref.chals 6) e3]
  step with Field.two_eq_table_spec dv.deref (Opening.batch_short dv ld (by decide)) as ⟨delta, hdelta⟩
  generalize hδ : (pt0 fun j : Fin 6 => pt (List.map toE2 dv.val) j) = δ
  have coins : Agree 64 (l2 delta.val) (eqv 6 δ) := by
    have := Opening.batch_table dv.val (Opening.batch_agree hδ (by simpa using ld))
    rwa [← Opening.switch_deref dv, ← show _ = _ from hdelta] at this
  step with Opening.switch_claim_spec as ⟨cl, hcl⟩
  rw [Opening.switch_deref, ← List.length_map (f := toE2), claim_eq coins hsl] at hcl
  obtain ⟨⟨r, o4⟩, c4, m4⟩ := WP.spec_imp_exists (Opening.rounds_spec k3 ls.deref root cl ahead sent
    (by rw [Opening.switch_deref]; exact hfit) h2 h30)
  rw [← hcl]
  dsimp only [WP.uncurry'] at m4
  rcases batch_cases m4 with ⟨x, rfl, e4⟩ | ⟨op, y, t4, rfl, e4, hop, k4⟩
  · simp only [c4, bind_tc_ok, uncurry_apply_pair, branch_err]
    exact stop x o4 (on_bind_none e4 _)
  simp only [c4, bind_tc_ok, uncurry_apply_pair, branch_ok]
  rw [on_bind_some e4]
  step with elements_spec pv.deref as ⟨p1, hp1⟩
  step with Opening.switch_weight_spec as ⟨w, hw⟩
  rw [Opening.switch_deref, Opening.switch_deref, hp1, Opening.switch_deref, hop.point, ← List.length_map (f := toE2),
    weight_eq coins hpv (by rw [← hop.point, List.length_map, hop.len])] at hw
  obtain ⟨r, c5, h5⟩ := WP.spec_imp_exists (Opening.Opened_close_spec op w hop hlast h30)
  rw [hw] at h5
  rw [Ref.final, on_need]
  cases r with
  | Err x =>
    simp only [c5, bind_tc_ok, branch_err]
    exact stop x o4 (if_neg fun q => nomatch h5.2 q)
  | Ok u =>
    simp only [c5, bind_tc_ok, branch_ok, WP.spec_ok, WP.uncurry']
    split
    · exact ⟨trivial, k4⟩
    · exact absurd (h5.1 rfl) ‹_›
theorem finish_spec (h : Done c tr s m) : tr.finish ⦃ r => match r with
    | .Ok _ => ¬ m ∧ s.taken = c.bits ∧ s.rest = []
    | .Err _ => ¬ (¬ m ∧ s.taken = c.bits ∧ s.rest = []) ⦄ := by
  unfold transcript.subfield.Reader.finish Transcript.finish
  rw [need_eq]
  by_cases q : tr.missed = true
  · simp only [q, not_true, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual_err, WP.spec_ok]
    exact fun x => x.1 (h.2.1 q)
  · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Rounds.finish_spec h.1)
    rw [on_need] at hr
    rw [if_pos (decide_eq_true q)]
    simp only [bind_tc_ok, branch_ok, e]
    rcases batch_cases hr with ⟨x, rfl, e1⟩ | ⟨_, _, _, rfl, e1, -⟩
    · obtain ⟨y, e2⟩ := failed_of Unit x
      simp only [branch_err, bind_tc_ok, e2]
      have z : ¬ (¬ m ∧ s.taken = c.bits ∧ s.rest = []) := fun z => by simp [z.2] at e1
      cases y <;> simpa only [WP.spec_ok] using z
    · simp only [branch_ok, bind_tc_ok, WP.spec_ok]
      exact ⟨fun z => q (h.2.2 z), by_contra fun z => by simp [z] at e1⟩

/-! ## Bits of nonces -/

omit X in
theorem width_spec (gv : U32) (h : gv.val ≠ 0) :
    aggregate_verify.outer.shared.width gv ⦃ r => r.val = Aggregate.Reader.width gv.val ⦄ := by
  unfold aggregate_verify.outer.shared.width
  step as ⟨i, hi⟩
  rw [Field.castU32_val, hi, Aggregate.Reader.width, if_neg h]
  rfl
omit X in
theorem opening_nonce_bits_spec (shapes : Slice (Array Usize 4#usize)) (n : Usize) {cols : ℕ} {lvs : List Lv}
    (hs : ShapesAre shapes.val lvs) (hr : InRange cols n.val lvs) :
    aggregate_verify.outer.shared.opening_nonce_bits shapes n ⦃ r => r.val =
      ((powG 6 :: lvs.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
        List.replicate (lastVars n.val lvs) (powG 2)).map Aggregate.Reader.width).sum ⦄ := by
  obtain ⟨h1, h2, h4, h30, -, -⟩ := hr
  have hl : shapes.val.length = lvs.length := hs.length_eq
  have fold : ∀ c, ((foldGrinds c).map Aggregate.Reader.width).sum = (c + 1) * 21 + c * 19 := fun c => by
    induction c with
    | zero => rfl
    | succ c ih => rw [foldGrinds, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; show 21 + (19 + _) = _; omega
  have pw : ∀ (d : U32) (v : ℕ), Aggregate.Reader.width (powG d.val) = v → (do
      let i ← aggregate_verify.outer.params.pow_grind d
      aggregate_verify.outer.shared.width i) ⦃ r => r.val = v ⦄ := fun d v e => by
    step as ⟨i, hi⟩
    exact WP.spec_mono (width_spec i (hi ▸ powG_ne_zero _)) fun r hr => by rw [hr, hi, e]
  obtain ⟨w6, e6, v6⟩ := WP.spec_imp_exists (pw 6#u32 22 rfl)
  obtain ⟨w4, e4, v4⟩ := WP.spec_imp_exists (pw 4#u32 21 rfl)
  obtain ⟨w1, e1, v1⟩ := WP.spec_imp_exists (pw 1#u32 19 rfl)
  obtain ⟨w2, e2, v2⟩ := WP.spec_imp_exists (pw 2#u32 20 rfl)
  unfold opening_nonce_bits opening_nonce_bits_loop
  rw [← bind_assoc, e6, bind_tc_ok]
  refine WP.spec_bind (Rounds.range_loop (σ := Usize × Usize) _ shapes.len
    (fun j x => x.1.val = lastVars n.val (lvs.take j) ∧ x.2.val ≤ 22 + 500 * j ∧ x.2.val = 22 +
      (((lvs.take j).flatMap fun l => l.gq :: foldGrinds (l.k - 1)).map Aggregate.Reader.width).sum)
    (fun x => x.1.val = lastVars n.val lvs ∧ x.2.val ≤ 2022 ∧ x.2.val = 22 +
      ((lvs.flatMap fun l => l.gq :: foldGrinds (l.k - 1)).map Aggregate.Reader.width).sum) ?_ ?_ _ _ (by simp)
    (by simp [lastVars, v6])) ?_
  · rintro i it it' ⟨b, v⟩ hi ⟨a1, a2, a3⟩ e
    have hi' : i.val < lvs.length := by scalar_tac
    dsimp only at a1 a2 a3
    obtain ⟨r1, r2, r3, -, -, -, r7, r8, r9, -⟩ := range_at h1 i hi'
    simp only [opening_nonce_bits_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain ⟨x0, -, x2, -⟩ := shape_at hs hi' (show i.val < shapes.val.length by omega)
    rw [← hx] at x0 x2
    rw [index_eq x 0#usize (by decide), index_eq x 2#usize (by decide)]
    simp only [bind_tc_ok, show (0#usize).val = 0 from rfl, show (2#usize).val = 2 from rfl]
    generalize x.val[0]! = k at *
    generalize x.val[2]! = gq at *
    rw [← bind_assoc, e4, bind_tc_ok]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4'⟩
    rw [← bind_assoc, e1, bind_tc_ok]
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    have h9 : i9.val = lvs[i.val].gq := by
      rw [h9, UScalar.cast_val_eq]
      exact x2 ▸ Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step with width_spec i9 (by omega) as ⟨i10, h10⟩
    have hw : i10.val ≤ 62 := by rw [h10, h9, Aggregate.Reader.width]; split_ifs <;> omega
    rw [v4] at h3
    rw [v1] at h7
    step as ⟨i11, h11⟩
    step as ⟨b1, hb1⟩
    step as ⟨n1, hn1⟩
    refine ⟨_, rfl, by rw [lastVars_succ _ _ hi', ← a1, ← x0]; exact hn1, by dsimp only; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem hi', List.flatMap_append, List.map_append, List.sum_append, List.flatMap_singleton,
      List.map_cons, List.sum_cons, fold, ← h9, ← h10]
    dsimp only
    omega
  · rintro it it' ⟨b, v⟩ ⟨a1, a2, a3⟩ e
    simp only [opening_nonce_bits_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by scalar_tac)] at a1 a3
    exact ⟨_, rfl, a1, by scalar_tac, a3⟩
  · rintro ⟨n1, b1⟩ ⟨a1, a2, a3⟩
    have := (Opening.top_k h1).2
    dsimp only at a1 a2 a3
    rw [uncurry_apply_pair, ← bind_assoc, e2, bind_tc_ok]
    step as ⟨i4, h4'⟩
    step as ⟨z, hz⟩
    rw [hz, h4', a3, a1, v2, List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate_nat, Nat.add_assoc]
    rfl

end Refine.Flat.Code
