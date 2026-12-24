import Refine.GraupelReshare.Proof.GameLink
/-! # The calls of signing carry the field key_file along, and W1 alone reads it -/
noncomputable section
namespace Refine.GraupelReshare.Field
open Aeneas Aeneas.Std Aeneas.Std.WP Result Aeneas.Data.Coinductive graupel
variable {α β σ σ' : Type}

/-! ## Loops whose bodies agree up to maps -/
unseal Result in
theorem flat {x y : Result α} (h : Lean.Order.PartialOrder.rel x y) : x = .div ∨ x = y := by
  rcases (ITree.le_unfold (E := RustEffect) (R := α) x y).mp h with e | ⟨r, a, b⟩ | ⟨i, k, k', a, b, -⟩
  · exact .inl e
  · exact .inr (a.trans b.symm)
  · cases i
    exact .inr (a.trans ((congrArg _ (funext fun o => o.elim)).trans b.symm))
unseal Result in
theorem div_le (y : Result α) : Lean.Order.PartialOrder.rel (Result.div : Result α) y :=
  (ITree.le_unfold (E := RustEffect) (R := α) ITree.div y).mpr (.inl rfl)
theorem admits {P : Result α → Prop} (h : P .div) : Lean.Order.admissible P := fun c hc all => by
  by_cases e : ∀ y, c y → y = .div
  · rw [(flat (Lean.Order.csup_le hc fun y m => e y m ▸ Lean.Order.PartialOrder.rel_refl)).elim id id]; exact h
  · push Not at e
    obtain ⟨y, m, ne⟩ := e
    rw [← (flat (Lean.Order.le_csup hc m)).resolve_left ne]; exact all y m
theorem map_ok (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := bind_tc_ok ..
theorem map_then {γ : Type} (f : β → γ) (x : Result α) (k : α → Result β) : f <$> (x >>= k) = x >>= fun a => f <$> k a := bind_assoc_eq ..
theorem then_map {γ : Type} (f : α → β) (x : Result α) (k : β → Result γ) : (f <$> x) >>= k = x >>= fun a => k (f a) :=
  (bind_assoc_eq ..).trans (congrArg _ (funext fun _ => bind_tc_ok ..))
theorem vis_eq {γ : Type} (i k) (f : α → Result γ) (g : β → Result γ) (k') : (Result.vis i k >>= f) = (Result.vis i k' >>= g) := by
  rw [bind_tc_vis, bind_tc_vis]; cases i; exact congrArg _ (funext fun o => o.elim)
def turn {β' : Type} (φ : σ → σ') (ψ : β → β') : ControlFlow σ β → ControlFlow σ' β'
  | .cont x => .cont (φ x) | .done y => .done (ψ y)
theorem loop_map {β' : Type} (body : σ → Result (ControlFlow σ β)) (body' : σ' → Result (ControlFlow σ' β')) (φ : σ → σ') (ψ : β → β')
    (h : ∀ x, body' (φ x) = turn φ ψ <$> body x) (x : σ) : loop body' (φ x) = ψ <$> loop body x := by
  refine Lean.Order.PartialOrder.rel_antisymm ?_ ?_
  · refine loop.fixpoint_induct body' (fun f => ∀ x, Lean.Order.PartialOrder.rel (f (φ x)) (ψ <$> loop body x)) ?_ ?_ x
    · exact Lean.Order.admissible_pi _ fun x => Lean.Order.admissible_apply
        (fun _ (z : Result β') => Lean.Order.PartialOrder.rel z (ψ <$> loop body x)) (φ x) (admits (div_le _))
    · intro f ih x
      rw [loop.eq_def body]
      show Lean.Order.PartialOrder.rel (body' (φ x) >>= _) (ψ <$> (body x >>= _))
      rw [h, then_map, map_then]
      cases body x with
      | ret r => rw [bind_tc_ok, bind_tc_ok]; cases r with
        | cont y => exact ih y
        | done y => rw [map_ok]; exact Lean.Order.PartialOrder.rel_refl
      | div => rw [bind_tc_div]; exact div_le _
      | vis i k => exact vis_eq i k _ _ k ▸ Lean.Order.PartialOrder.rel_refl
  · refine loop.fixpoint_induct body (fun f => ∀ x, Lean.Order.PartialOrder.rel (ψ <$> f x) (loop body' (φ x))) ?_ ?_ x
    · exact Lean.Order.admissible_pi_apply (fun x (z : Result β) => Lean.Order.PartialOrder.rel (ψ <$> z) (loop body' (φ x))) fun x =>
        admits (by rw [show ψ <$> (Result.div : Result β) = Result.div from bind_tc_div ..]; exact div_le _)
    · intro f ih x
      rw [loop.eq_def body']
      show Lean.Order.PartialOrder.rel (ψ <$> (body x >>= _)) (body' (φ x) >>= _)
      rw [h, then_map, map_then]
      cases body x with
      | ret r => rw [bind_tc_ok, bind_tc_ok]; cases r with
        | cont y => exact ih y
        | done y => rw [map_ok]; exact Lean.Order.PartialOrder.rel_refl
      | div => rw [bind_tc_div]; exact div_le _
      | vis i k => exact vis_eq i k _ _ k ▸ Lean.Order.PartialOrder.rel_refl
theorem done' {f : α → β} {a : α} {b : β} (h : b = f a) : ok b = f <$> (ok a : Result α) := by rw [map_ok, h]
theorem both {γ : Type} {φ : β → γ} {x x' : Result α} {k : α → Result β} {k' : α → Result γ} (h : x' = x) (g : ∀ a, k' a = φ <$> k a) :
    x' >>= k' = φ <$> (x >>= k) := by rw [map_then, h]; exact congrArg _ (funext g)
theorem after {γ δ : Type} {φ : β → γ} {ψ : α → δ} {x : Result α} {x' : Result δ} {k : α → Result β} {k' : δ → Result γ} (h : x' = ψ <$> x)
    (g : ∀ a, k' (ψ a) = φ <$> k a) : x' >>= k' = φ <$> (x >>= k) := by rw [map_then, h, then_map]; exact congrArg _ (funext g)
/-- The map on the value of a call that succeeds. -/
def onOk {ε ε' : Type} (f : α → β) (g : ε → ε') : core.result.Result α ε → core.result.Result β ε' | .Ok a => .Ok (f a) | .Err e => .Err (g e)
theorem residual (f : α → β) (r : core.result.Result core.convert.Infallible Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) r =
      onOk f id <$> core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) r := by
  rcases r with e | e
  · exact nomatch e
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
    exact done' rfl

/-! ## The field, set to v -/
variable [X : graupel.Ext] {E B A : Type} (I : engine.Engine E B A) (v : alloc.vec.Vec U8)
def signer (s : party.Signer) : party.Signer := { s with key_file := v }
def batch (b : party.Batch E B A) : party.Batch E B A := { b with signer := signer v b.signer }
def committed (x : party.CoinCommitted) : party.CoinCommitted := { x with signer := signer v x.signer }
def opened (x : party.CoinOpened) : party.CoinOpened := { x with signer := signer v x.signer }
def bound (x : party.NoncesCommitted E B A) : party.NoncesCommitted E B A := { x with signer := signer v x.signer }
def requested (x : party.WOpened E B A) : party.WOpened E B A := { x with batch := batch v x.batch }
def told (x : party.StatisticShared E B A) : party.StatisticShared E B A := { x with batch := batch v x.batch }
omit X in
theorem open_coin (x y) : (committed v x).open_coin y = onOk (Prod.map (opened v) id) id <$> x.open_coin y := by
  unfold party.CoinCommitted.open_coin
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem commit_nonces (x tb y) : party.CoinOpened.commit_nonces I (opened v x) tb y =
    onOk (Prod.map (bound v) id) id <$> party.CoinOpened.commit_nonces I x tb y := by
  unfold party.CoinOpened.commit_nonces
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem finish (x y) : party.NoncesCommitted.finish I (bound v x) y = onOk (batch v) id <$> party.NoncesCommitted.finish I x y := by
  unfold party.NoncesCommitted.finish party.NoncesCommitted.finish_loop
  refine after (loop_map _ _ id (Prod.map (signer v) id) ?_ _) ?_
  · rintro ⟨_, _, _⟩
    unfold party.NoncesCommitted.finish_loop.body
    refine both rfl ?_
    rintro ⟨_ | _, _⟩
    · exact done' rfl
    refine both rfl fun p => both rfl fun _ => ?_
    cases p
    exacts [both rfl fun _ => done' rfl, done' rfl]
  rintro ⟨_, _, _ | _⟩
  · exact done' rfl
  refine both rfl ?_
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
omit X in
theorem wipe (b i) : party.Batch.wipe I (batch v b) i = batch v <$> party.Batch.wipe I b i := by
  unfold party.Batch.wipe
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
omit X in
theorem rest (b) : party.Batch.rest I (batch v b) = batch v <$> party.Batch.rest I b := by
  unfold party.Batch.rest
  refine both rfl fun _ => ?_
  split
  · refine after (ψ := signer v) ?_ fun _ => done' rfl
    unfold party.Signer.erase
    repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
  exact done' rfl
omit X in
theorem wipe_at (x i) : party.WOpened.wipe I (requested v x) i = requested v <$> party.WOpened.wipe I x i := by
  unfold party.WOpened.wipe
  exact both rfl fun _ => both rfl fun _ => after (wipe ..) fun _ => done' rfl
omit X in
theorem abandon (x) : party.WOpened.abandon I (requested v x) = batch v <$> party.WOpened.abandon I x := by
  unfold party.WOpened.abandon party.WOpened.abandon_loop
  refine after (loop_map _ _ (Prod.map id (requested v)) (requested v) ?_ (_, x)) fun _ => rest ..
  rintro ⟨_, _⟩
  unfold party.WOpened.abandon_loop.body
  refine both rfl ?_
  rintro ⟨_ | _, _⟩
  exacts [done' rfl, after (wipe_at ..) fun _ => done' rfl]
omit X in
theorem abandon' (x) : party.StatisticShared.abandon I (told v x) = batch v <$> party.StatisticShared.abandon I x := by
  unfold party.StatisticShared.abandon party.StatisticShared.abandon_loop
  refine after (loop_map _ _ (Prod.map id (batch v)) (batch v) ?_ (_, x.batch)) fun _ => rest ..
  rintro ⟨_, _⟩
  unfold party.StatisticShared.abandon_loop.body
  refine both rfl ?_
  rintro ⟨_ | _, _⟩
  exacts [done' rfl, both rfl fun _ => after (wipe ..) fun _ => done' rfl]
theorem share_statistic (x tb y) : party.WOpened.share_statistic I (requested v x) tb y =
    onOk (Prod.map (told v) id) id <$> party.WOpened.share_statistic I x tb y := by
  have inner (i x o w l m) : party.WOpened.share_statistic_loop I i (requested v x) tb o w l m =
      Prod.map (requested v) id <$> party.WOpened.share_statistic_loop I i x tb o w l m := by
    unfold party.WOpened.share_statistic_loop
    refine loop_map _ _ (Prod.map id (Prod.map (requested v) id)) _ ?_ (i, x, l, m)
    rintro ⟨_, _, _, _⟩
    unfold party.WOpened.share_statistic_loop.body
    refine both rfl ?_
    rintro ⟨_ | _, _⟩
    · exact done' rfl
    refine both rfl fun _ => both rfl ?_
    rintro ⟨_ | _, _⟩
    exacts [after (wipe_at ..) fun _ => done' rfl, both rfl fun _ => done' rfl]
  unfold party.WOpened.share_statistic
  repeat' first | exact done' rfl | exact residual .. | refine after (inner ..) ?_ | refine both rfl ?_ | split | intro _
theorem respond (x tb y) : party.StatisticShared.respond I (told v x) tb y =
    onOk (Prod.map (batch v) id) id <$> party.StatisticShared.respond I x tb y := by
  have inner (i b l) : party.StatisticShared.respond_loop1 I i (batch v b) l = batch v <$> party.StatisticShared.respond_loop1 I i b l := by
    unfold party.StatisticShared.respond_loop1
    refine loop_map _ _ (Prod.map id (batch v)) _ ?_ (i, b)
    rintro ⟨_, _⟩
    unfold party.StatisticShared.respond_loop1.body
    refine both rfl ?_
    rintro ⟨_ | _, _⟩
    exacts [done' rfl, both rfl fun _ => after (wipe ..) fun _ => done' rfl]
  unfold party.StatisticShared.respond
  repeat' first | exact done' rfl | exact residual .. | refine after (inner ..) ?_ | refine after (rest ..) ?_ | refine both rfl ?_ | split | intro _
/-- On an approval that is no key file's, W1 does not read the field. -/
theorem open_w (b y a) (h : party.Approval.is_key_file a = ok false) : party.Batch.open_w I (batch v b) y a =
    onOk (Prod.map (requested v) id) (fun e => { e with batch := batch v e.batch }) <$> party.Batch.open_w I b y a := by
  have refusal : party.Batch.refusal I (batch v b) y a = party.Batch.refusal I b y a := by
    unfold party.Batch.refusal
    simp only [h, bind_tc_ok, Bool.false_eq_true, if_false]
    rfl
  unfold party.Batch.open_w
  refine both refusal ?_
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
/-- P1 on a share with the mark sets the field to the form f of its report, and on the same share with no mark to nothing. -/
theorem start (k : key.KeyShare) (tb : table.Table E) (y seed) {f}
    (h : (if k.mark then k.report >>= fun r => session.key_file_form r.deref else ok (alloc.vec.Vec.new U8)) = ok f) :
    party.start { k with mark := false } tb y seed = onOk (Prod.map (committed (alloc.vec.Vec.new U8)) id) id <$> party.start k tb y seed ∧
    ∀ z, party.start k tb y seed = ok (.Ok z) → z.1.signer.key_file = f := by
  have one : party.start k tb y seed = onOk (Prod.map (committed f) id) id <$> party.start { k with mark := false } tb y seed := by
    unfold party.start
    simp only [h, bind_tc_ok, Bool.false_eq_true, if_false]
    repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
  constructor
  · unfold party.start
    simp only [h, bind_tc_ok, Bool.false_eq_true, if_false]
    repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
  · intro z e
    rw [one] at e
    cases e' : party.start { k with mark := false } tb y seed with
    | ret r =>
      rw [e', map_ok, Result.ok.injEq] at e
      cases r <;> cases e
      rfl
    | div => rw [e', show _ <$> (Result.div : Result _) = Result.div from bind_tc_div ..] at e; simp at e
    | vis i c => rw [e', show _ <$> (Result.vis i c : Result _) = _ from bind_tc_vis ..] at e; simp at e

/-! ## The identifier of a batch stays -/
omit X in
theorem kept {α γ ε : Type} {c : Result (core.result.Result α ε)} {f : α → α} {f' : ε → ε} (get : α → γ) {g : γ} (hf : ∀ a, get (f a) = g)
    (h : c = onOk f f' <$> c) {y} (e : c = ok (.Ok y)) : get y = g := by
  rw [e, map_ok, Result.ok.injEq] at h
  rw [core.result.Result.Ok.inj h]; exact hf _
omit X in
theorem kept' {α γ : Type} {c : Result α} {f : α → α} (get : α → γ) {g : γ} (hf : ∀ a, get (f a) = g) (h : c = f <$> c) {y} (e : c = ok y) : get y = g := by
  rw [e, map_ok, Result.ok.injEq] at h
  rw [h]; exact hf _
variable (a : Std.Array U8 64#usize)
def named (b : party.Batch E B A) : party.Batch E B A := { b with id := a }
omit X in
theorem wipe_id (b i) : party.Batch.wipe I (named a b) i = named a <$> party.Batch.wipe I b i := by
  unfold party.Batch.wipe
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
omit X in
theorem rest_id (b) : party.Batch.rest I (named a b) = named a <$> party.Batch.rest I b := by
  unfold party.Batch.rest
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
omit X in
theorem wipe_at_id (x : party.WOpened E B A) (i) : party.WOpened.wipe I { x with batch := named a x.batch } i =
    (fun y => { y with batch := named a y.batch }) <$> party.WOpened.wipe I x i := by
  unfold party.WOpened.wipe
  exact both rfl fun _ => both rfl fun _ => after (wipe_id ..) fun _ => done' rfl
theorem finish_id {x y b} (h : party.NoncesCommitted.finish I x y = ok (.Ok b)) : b.id = x.batch := by
  refine kept (·.id) (f := named x.batch) (f' := id) (fun _ => rfl) ?_ h
  unfold party.NoncesCommitted.finish
  refine both rfl ?_
  rintro ⟨_, _, _ | _⟩
  · exact done' rfl
  refine both rfl ?_
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem open_w_batch {b y c z} (h : party.Batch.open_w I b y c = ok (.Ok z)) : z.1.batch.id = b.id ∧ z.1.batch.signer = b.signer := by
  refine Prod.ext_iff.1 (kept (fun z => (z.1.batch.id, z.1.batch.signer)) (g := (b.id, b.signer)) (f' := id)
    (f := fun z => ({ z.1 with batch := { z.1.batch with id := b.id, signer := b.signer } }, z.2)) (fun _ => rfl) ?_ h)
  unfold party.Batch.open_w
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
omit X in
theorem abandon_id {x b} (h : party.WOpened.abandon I x = ok b) : b.id = x.batch.id := by
  refine kept' (·.id) (f := named x.batch.id) (fun _ => rfl) ?_ h
  unfold party.WOpened.abandon party.WOpened.abandon_loop
  refine after (loop_map _ _ (Prod.map id fun y => { y with batch := named x.batch.id y.batch }) (fun y => { y with batch := named x.batch.id y.batch })
    ?_ (_, x)) fun _ => rest_id ..
  rintro ⟨_, _⟩
  unfold party.WOpened.abandon_loop.body
  refine both rfl ?_
  rintro ⟨_ | _, _⟩
  exacts [done' rfl, after (wipe_at_id ..) fun _ => done' rfl]
omit X in
theorem abandon_id' {x b} (h : party.StatisticShared.abandon I x = ok b) : b.id = x.batch.id := by
  refine kept' (·.id) (f := named x.batch.id) (fun _ => rfl) ?_ h
  unfold party.StatisticShared.abandon party.StatisticShared.abandon_loop
  refine after (loop_map _ _ (Prod.map id (named x.batch.id)) (named x.batch.id) ?_ (_, x.batch)) fun _ => rest_id ..
  rintro ⟨_, _⟩
  unfold party.StatisticShared.abandon_loop.body
  refine both rfl ?_
  rintro ⟨_ | _, _⟩
  exacts [done' rfl, both rfl fun _ => after (wipe_id ..) fun _ => done' rfl]
theorem share_statistic_id {x tb y z} (h : party.WOpened.share_statistic I x tb y = ok (.Ok z)) : z.1.batch.id = x.batch.id := by
  refine kept (·.1.batch.id) (f := Prod.map (fun y => { y with batch := named x.batch.id y.batch }) id) (f' := id) (fun _ => rfl) ?_ h
  have inner (i o w l m) : party.WOpened.share_statistic_loop I i x tb o w l m =
      Prod.map (fun y => { y with batch := named x.batch.id y.batch }) id <$> party.WOpened.share_statistic_loop I i x tb o w l m := by
    unfold party.WOpened.share_statistic_loop
    refine loop_map _ _ (Prod.map id (Prod.map (fun y => { y with batch := named x.batch.id y.batch }) id)) _ ?_ (i, x, l, m)
    rintro ⟨_, _, _, _⟩
    unfold party.WOpened.share_statistic_loop.body
    refine both rfl ?_
    rintro ⟨_ | _, _⟩
    · exact done' rfl
    refine both rfl fun _ => both rfl ?_
    rintro ⟨_ | _, _⟩
    exacts [after (wipe_at_id ..) fun _ => done' rfl, both rfl fun _ => done' rfl]
  unfold party.WOpened.share_statistic
  iterate 2 refine both rfl fun _ => ?_
  split; swap; · exact residual ..
  iterate 3 refine both rfl fun _ => ?_
  split; swap; · exact residual ..
  iterate 2 refine both rfl fun _ => ?_
  split; swap; · exact residual ..
  exact both rfl fun _ => after (inner ..) fun _ => done' rfl
theorem respond_id {x tb y z} (h : party.StatisticShared.respond I x tb y = ok (.Ok z)) : z.1.id = x.batch.id := by
  refine kept (·.1.id) (f := Prod.map (named x.batch.id) id) (f' := id) (fun _ => rfl) ?_ h
  have inner (i l) : party.StatisticShared.respond_loop1 I i x.batch l = named x.batch.id <$> party.StatisticShared.respond_loop1 I i x.batch l := by
    unfold party.StatisticShared.respond_loop1
    refine loop_map _ _ (Prod.map id (named x.batch.id)) _ ?_ (i, x.batch)
    rintro ⟨_, _⟩
    unfold party.StatisticShared.respond_loop1.body
    refine both rfl ?_
    rintro ⟨_ | _, _⟩
    exacts [done' rfl, both rfl fun _ => after (wipe_id ..) fun _ => done' rfl]
  unfold party.StatisticShared.respond
  iterate 2 refine both rfl fun _ => ?_
  split; swap; · exact residual ..
  iterate 2 refine both rfl fun _ => ?_
  split; swap; · exact residual ..
  exact both rfl fun _ => both rfl fun _ => both rfl fun _ => after (inner ..) fun _ => after (rest_id ..) fun _ => done' rfl

/-! ## The field stays -/
omit X in
theorem open_coin_file {x : party.CoinCommitted} {y z} (h : x.open_coin y = ok (.Ok z)) : z.1.signer.key_file = x.signer.key_file :=
  kept (f := Prod.map (opened x.signer.key_file) id) (·.1.signer.key_file) (fun _ => rfl) (open_coin x.signer.key_file x y) h
theorem commit_nonces_file {x tb y z} (h : party.CoinOpened.commit_nonces I x tb y = ok (.Ok z)) : z.1.signer.key_file = x.signer.key_file :=
  kept (f := Prod.map (bound x.signer.key_file) id) (·.1.signer.key_file) (fun _ => rfl) (commit_nonces I x.signer.key_file x tb y) h
theorem finish_file {x y z} (h : party.NoncesCommitted.finish I x y = ok (.Ok z)) : z.signer.key_file = x.signer.key_file :=
  kept (f := batch x.signer.key_file) (·.signer.key_file) (fun _ => rfl) (finish I x.signer.key_file x y) h
theorem share_statistic_file {x tb y z} (h : party.WOpened.share_statistic I x tb y = ok (.Ok z)) : z.1.batch.signer.key_file = x.batch.signer.key_file :=
  kept (f := Prod.map (told x.batch.signer.key_file) id) (·.1.batch.signer.key_file) (fun _ => rfl) (share_statistic I x.batch.signer.key_file x tb y) h
theorem respond_file {x tb y z} (h : party.StatisticShared.respond I x tb y = ok (.Ok z)) : z.1.signer.key_file = x.batch.signer.key_file :=
  kept (f := Prod.map (batch x.batch.signer.key_file) id) (·.1.signer.key_file) (fun _ => rfl) (respond I x.batch.signer.key_file x tb y) h
omit X in
theorem abandon_file {x z} (h : party.WOpened.abandon I x = ok z) : z.signer.key_file = x.batch.signer.key_file :=
  kept' (f := batch x.batch.signer.key_file) (·.signer.key_file) (fun _ => rfl) (abandon I x.batch.signer.key_file x) h
omit X in
theorem abandon_file' {x z} (h : party.StatisticShared.abandon I x = ok z) : z.signer.key_file = x.batch.signer.key_file :=
  kept' (f := batch x.batch.signer.key_file) (·.signer.key_file) (fun _ => rfl) (abandon' I x.batch.signer.key_file x) h
end Refine.GraupelReshare.Field
