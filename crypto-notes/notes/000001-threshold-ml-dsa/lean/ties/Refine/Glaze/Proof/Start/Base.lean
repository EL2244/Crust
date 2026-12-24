import Refine.Glaze.Proof.Reader
/-! # Rules for steps that read a message and may refuse -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

namespace Start
variable {α β γ δ σ : Type}

/-- One read: the parser fails and the code holds Malformed, or both go on. -/
theorem read_then {R : α → β → Prop} {p : Parse β} {s r} {x : Result (core.result.Result α session.Abort × session.Reader)}
    (hx : x ⦃ y => Parsed R p s r y ⦄) {k : core.result.Result α session.Abort × session.Reader → Result γ} {t : Option δ}
    {Q : γ → δ → Prop} (bad : p.run s = none → ∀ r', Runs (k (.Err .Malformed, r')) t Q)
    (good : ∀ y s' a r', p.run s = some (y, s') → R a y → Left r' s' → r'.b = r.b → Runs (k (.Ok a, r')) t Q) :
    Runs (x >>= k) t Q := by
  refine Runs.step (spec_mono hx ?_)
  rintro ⟨x1, r'⟩ ⟨hb, h⟩
  cases e : p.run s with
  | none => simp only [e] at h; cases h; exact bad e r'
  | some y =>
    obtain ⟨y, s'⟩ := y
    simp only [e] at h
    obtain ⟨a, rfl, h1, h2⟩ := h
    exact good y s' a r' e h1 h2 hb
theorem done_then {r s} (h : Left r s) {k : core.result.Result Unit session.Abort → Result γ} {t : Option δ}
    {Q : γ → δ → Prop} (bad : s ≠ [] → Runs (k (.Err .Malformed)) t Q) (good : s = [] → Runs (k (.Ok ())) t Q) :
    Runs (session.Reader.done r >>= k) t Q := by
  refine Runs.step (spec_mono (done_spec h) ?_)
  rintro _ rfl
  split
  · exact good ‹_›
  · exact bad ‹_›

@[simp] theorem lift_ok (a : α) (f : α → Run β) : ((liftM (Except.ok a : Except Abort α) : Run α) >>= f) = f a := rfl
@[simp] theorem lift_error (e : Abort) (f : α → Run β) :
    ((liftM (Except.error e : Except Abort α) : Run α) >>= f) = throw e := rfl
@[simp] theorem keep_throw (s : σ) (e : Abort) : Run.keep s (throw e : Run (α × σ)) = some (.error e, s) := rfl
@[simp] theorem keep_pure (s : σ) (x : α × σ) : Run.keep s (pure x : Run (α × σ)) = some (.ok x.1, x.2) := rfl
@[simp] theorem keep_error (s : σ) (e : Abort) :
    Run.keep s (liftM (Except.error e : Except Abort (α × σ)) : Run (α × σ)) = some (.error e, s) := rfl
@[simp] theorem keep_ok (s : σ) (x : α × σ) :
    Run.keep s (liftM (Except.ok x : Except Abort (α × σ)) : Run (α × σ)) = some (.ok x.1, x.2) := rfl
theorem keep_option (s : σ) (x : Option β) (f : β → Run (α × σ)) :
    Run.keep s ((liftM x : Run β) >>= f) = x >>= fun y => Run.keep s (f y) := by cases x <;> rfl
theorem need_pos {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (e : Abort) : need p e = .error e := if_neg h
@[simp] theorem ok_bind (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind (e : Abort) (f : α → Except Abort β) : ((Except.error e : Except Abort α) >>= f) = .error e := rfl

@[simp] theorem branch_ok (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α session.Abort) =
    ok (.Continue a) := rfl
@[simp] theorem branch_err (e) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α session.Abort) =
    ok (.Break (.Err e)) := rfl
@[simp] theorem residual (T : Type) (e : session.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame session.Abort)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem state_at (p : session.Pool) {b : ℕ} (h : b < p.state.val.length) : (poolOf p).state[b]! = blockOf p.state.val[b] := by
  simp [poolOf, h]
theorem put_eq (p : session.Pool) (v : Vec session.Block) (b : ℕ) (x) (h : v.val = p.state.val.set b x) :
    poolOf { p with state := v } = (poolOf p).put b (blockOf x) := by
  simp [poolOf, Pool.put, h, List.map_set]
theorem put_words {p : session.Pool} (hp : PoolWords p) (v : Vec session.Block) (b : ℕ) (x) (h : v.val = p.state.val.set b x)
    (hx : BlockWords x) : PoolWords { p with state := v } :=
  ⟨hp.coins, hp.link, hp.toss, fun y hy => by
    rw [h] at hy
    rcases List.mem_or_eq_of_mem_set hy with c | rfl
    · exact hp.state y c
    · exact hx⟩
theorem refused {f : α → β} {p : session.Pool} (hp : PoolWords p) (e : session.Abort) :
    Runs (ok (core.result.Result.Err e, p)) (some (.error (abort e), poolOf p)) (Gave f) := Runs.ok ⟨rfl, rfl, hp⟩
theorem outcome_error {f : α → β} {r e'} (h : outcome f r = .error e') : ∃ e, r = .Err e ∧ abort e = e' := by
  cases r with
  | Ok => cases h
  | Err e => cases h; exact ⟨e, rfl, rfl⟩
theorem outcome_ok {f : α → β} {r y} (h : outcome f r = .ok y) : ∃ x, r = .Ok x := by
  cases r with
  | Ok x => exact ⟨x, rfl⟩
  | Err e => cases h
theorem strs_at {N : Usize} (l : List (Std.Array U8 N)) {i : ℕ} (h : i < l.length) : (strs l)[i]! = bytes l[i].val := by
  simp [strs, h]
theorem slice_ne (a b : Slice U8) : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b
    ⦃ r => r = true ↔ bytes a.val ≠ bytes b.val ⦄ := by
  unfold core.cmp.impls.PartialEqShared.ne
  have : (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8).ne a b = ok (!decide (a.val = b.val)) :=
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq a b)
  rw [this]
  simp
theorem take_length {n s y s'} (h : (Parse.take n).run s = some (y, s')) : y.length = n ∧ n ≤ s.length := by
  simp only [StateT.run, Parse.take] at h
  split at h
  · cases h; simp; omega
  · cases h
@[step] theorem cells_bytes_spec (g : session.Group) (hg : (setting g).Ok g) :
    session.Group.cells_bytes g ⦃ r => r.val = (setting g).cells * (setting g).bits / 8 ∧ r.val < 2 ^ 12 ⦄ := by
  have hb := hg.bits
  have hk := setting_kl g
  have := usize_big
  unfold session.Group.cells_bytes
  simp only [setting, Setting.cells] at hb hk ⊢
  step as ⟨k, ek⟩
  have : k.val ≤ 8 := by omega
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2' : i2.val = g.row.cell_bits.val := by rw [e2]; scalar_tac
  have : i1.val * i2.val ≤ 2048 * 15 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  rw [e4, e3, e1, ek, e2']
  refine ⟨rfl, ?_⟩
  rw [← ek, ← e2', ← e1]
  omega
theorem two_cast (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = two x.val := by
  rw [u16_to_le, two, UScalar.cast_val_eq]
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append, UScalarTy.numBits]
  congr 1
  · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
  · congr 1; exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
theorem each_ok {Z : Type} {f : Z → Result Z} (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih =>
    obtain ⟨y, e, -⟩ := spec_imp_exists (hf x)
    obtain ⟨m, e', -⟩ := spec_imp_exists ih
    simp [zeroize.each, e, e']
theorem clear_ok {Z : Type} (i : zeroize.Zeroize Z) (hf : ∀ x, i.zeroize x ⦃ _ => True ⦄) (v : Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  obtain ⟨m, e, -⟩ := spec_imp_exists (each_ok hf v.val)
  simp [e]

theorem clear_u16 (v : Vec U16) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  clear_ok _ (fun _ => (spec_ok _).2 trivial) v
theorem clear_fp (v : Vec Fp) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  clear_ok _ (fun _ => (spec_ok _).2 trivial) v

/-- One turn of a map that may refuse, on the values so far. -/
def grow (f : ℕ → Run β) : Except Abort (List β) → ℕ → Option (Except Abort (List β))
  | .error e, _ => some (.error e)
  | .ok xs, k => (f k).run.map (·.map fun x => xs ++ [x])
theorem mapM_eq (f : ℕ → Run β) (n : ℕ) : ((List.range n).mapM f).run = (List.range' 0 n).foldlM (grow f) (.ok []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, List.range'_concat, List.foldlM_append, ← ih]
    simp only [ExceptT.run_bind, List.mapM_cons, List.mapM_nil, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul]
    rcases ((List.range n).mapM f).run with _ | e | xs
    · rfl
    · rfl
    · simp only [grow, Option.bind_eq_bind, Option.bind_some]
      rcases (f n).run with _ | e | x <;> rfl
/-- A loop on 0..n whose turns may refuse or not end. After a refusal it only carries its state on. -/
theorem mapM_loop (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (f : ℕ → Run β) (R : List β → σ → Prop)
    (B : Abort → σ → Prop) (post : γ → Except Abort (List β) → Prop) (n : Usize) (s : σ) (h0 : R [] s)
    (hs : ∀ (k : Usize) it it' s xs, k.val < n.val → nextOf it = .ok (some k, it') → xs.length = k.val → R xs s →
      Runs (body (it, s)) (f k.val).run fun r y => ∃ s', r = .cont (it', s') ∧
        match y with | .ok x => R (xs ++ [x]) s' | .error e => B e s')
    (hb : ∀ (k : Usize) it it' s e, nextOf it = .ok (some k, it') → B e s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ B e s' ⦄)
    (hd : ∀ it it' s y, nextOf it = .ok (none, it') → (match y with | .ok xs => xs.length = n.val ∧ R xs s | .error e => B e s) →
      body (it, s) ⦃ r => ∃ z, r = .done z ∧ post z y ⦄) :
    Runs (loop body (⟨0#usize, n⟩, s)) ((List.range n.val).mapM f).run post := by
  rw [mapM_eq]
  refine Runs.index_loop body (grow f) (fun k s t => match t with | .ok xs => xs.length = k ∧ R xs s | .error e => B e s) post
    0#usize n s (.ok []) (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' s (e | xs) - hk en h
    · exact Runs.some (hb k it it' s e en h)
    · have := hs k it it' s xs hk en h.1 h.2
      simp only [grow]
      rcases d : (f k.val).run with _ | e | x
      · rw [d] at this; exact this
      · rw [d] at this; exact this
      · rw [d] at this
        refine spec_mono this ?_
        rintro _ ⟨s', rfl, h'⟩
        exact ⟨s', rfl, by simpa using h.1, h'⟩
  · rintro it it' s y en h
    exact hd it it' s y en h
theorem keep_bind (s : σ) (x : Run β) (f : β → Run (α × σ)) : Run.keep s (x >>= f) =
    x.run >>= fun y => match y with | .ok v => Run.keep s (f v) | .error e => some (.error e, s) := by
  unfold Run.keep
  rw [ExceptT.run_bind]
  rcases x.run with _ | e | v <;> rfl
end Start

end Refine.Glaze
