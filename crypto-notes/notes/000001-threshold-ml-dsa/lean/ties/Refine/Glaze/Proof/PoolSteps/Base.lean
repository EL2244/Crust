import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Tree
import Refine.Glaze.Proof.Link
/-! # Shared facts for the steps of a pool -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace PoolSteps

variable {α β γ σ : Type}

theorem branch_ok {T E : Type} (a : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result T E) = ok (.Continue a) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem residual_err (T : Type) (e : session.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame session.Abort)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- A message that is read whole by one read. The code goes on with the value, or leaves with Malformed. -/
theorem read_whole {R : α → β → Prop} {p : Parse β} {s : Bytes} {r : session.Reader}
    {x : core.result.Result α session.Abort × session.Reader} (hx : Parsed R p s r x) :
    (p.all s = .error .malformed ∧ (x.1 = .Err .Malformed ∨ ∃ a, x.1 = .Ok a ∧ session.Reader.done x.2 = ok (.Err .Malformed))) ∨
    ∃ a y, x.1 = .Ok a ∧ R a y ∧ p.run s = some (y, []) ∧ p.all s = .ok y ∧ session.Reader.done x.2 = ok (.Ok ()) := by
  obtain ⟨-, h⟩ := hx
  unfold Parse.all
  rcases e : p.run s with _ | ⟨y, s'⟩
  · rw [e] at h; exact .inl ⟨rfl, .inl h⟩
  · rw [e] at h
    obtain ⟨a, h1, h2, h3⟩ := h
    obtain ⟨d, e1, e2⟩ := spec_imp_exists (done_spec h3)
    rcases s' with _ | ⟨c, s'⟩
    · exact .inr ⟨a, y, h1, h2, rfl, rfl, by simpa [e2] using e1⟩
    · exact .inl ⟨rfl, .inr ⟨a, h1, by simpa [e2] using e1⟩⟩

theorem keep_ok (s s' : σ) (r : α) : Run.keep s ((.ok (r, s') : Except Abort (α × σ)) : Run (α × σ)) = some (.ok r, s') := rfl
theorem keep_error (s : σ) (e : Abort) : Run.keep s ((.error e : Except Abort (α × σ)) : Run (α × σ)) = some (.error e, s) := rfl
/-- The result r stands for E, with the pool p kept on a refusal. -/
def Kept (f : α → β) (p : session.Pool) (E : Except Abort (β × Pool))
    (r : core.result.Result α session.Abort × session.Pool) : Prop :=
  Gave f r (match E with | .ok y => (.ok y.1, y.2) | .error e => (.error e, poolOf p))
/-- A step that always ends. -/
theorem _root_.Refine.Glaze.Runs.keep {f : α → β} {p x} {E : Except Abort (β × Pool)} (h : x ⦃ r => Kept f p E r ⦄) :
    Runs x (Run.keep (poolOf p) (E : Run (β × Pool))) (Gave f) := by
  rcases E with e | ⟨r, s'⟩ <;> exact h
theorem Kept.refuse {f : α → β} {p p'} {E : Except Abort (β × Pool)} {a} (hw : PoolWords p) (e : E = .error (abort a))
    (e' : p' = p) : Kept f p E (.Err a, p') := by
  subst e e'; exact ⟨rfl, rfl, hw⟩
theorem Kept.reply {f : α → β} {p p'} {E : Except Abort (β × Pool)} {a} (hw : PoolWords p') (e : E = .ok (f a, poolOf p')) :
    Kept f p E (.Ok a, p') := by
  subst e; exact ⟨rfl, rfl, hw⟩
theorem same_link {p : session.Pool} {l} (h : p.link = l) : { p with link := l } = p := by subst h; rfl
theorem link_of {p : session.Pool} {l} (h : p.link = l) : (poolOf p).link = linkOf l := by subst h; rfl
theorem _root_.Refine.Glaze.PoolWords.relink {p : session.Pool} (h : PoolWords p) {l} (hl : LinkWords l) : PoolWords { p with link := l } :=
  ⟨h.coins, hl, h.toss, h.state⟩
theorem need_ok {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem need_error {p : Prop} (h : ¬ p) (e : Abort) : need p e = .error e := if_neg h
theorem set_length (p : session.Pool) : (poolOf p).set.length = p.set.val.length := by simp [poolOf]

theorem strs_length {N : Usize} (l : List (Std.Array U8 N)) : (strs l).length = l.length := by simp [strs]
theorem strs_get {N : Usize} (l : List (Std.Array U8 N)) (i : ℕ) (h : i < l.length) : (strs l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ _ (by rwa [strs_length])]; simp [strs]
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa)]; simp [nats]
theorem bytes_array_inj {N : Usize} {a b : Std.Array U8 N} : bytes a.val = bytes b.val ↔ a = b := by
  rw [bytes_inj]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
theorem two_cast (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = two x.val := by
  rw [u16_to_le, two]
  have : (UScalar.cast .U16 x).val = x.val % 2 ^ 16 := by simp [UScalar.cast_val_eq]
  rw [this]
  simp only [le, List.map_inj_left, List.mem_range]
  intro i hi
  refine Fin.ext ?_
  simp only [Fin.ofNat]
  interval_cases i <;> omega

theorem _root_.Refine.Glaze.Held.tree_shape {g K O ρ p} (h : Held g K O ρ p) :
    Shape (treeOf p.tree) (depth (p.blocks.val + p.coins.length)) := by
  have := h.good.tree
  simpa [poolOf, Shape, treeOf] using this
theorem _root_.Refine.Glaze.Held.count [Ext] {g K O ρ p} (S : Premises g K O ρ) (h : Held g K O ρ p) : p.coins.val.length < 2 ^ 26 := by
  have h1 := h.good.attempts.1
  have h2 := h.good.blocks.2.1
  have h3 := S.group.perBlock
  simp only [poolOf, List.length_map] at h1 h2
  rw [h1]
  calc _ ≤ p.blocks.val * 2 ^ 10 := Nat.mul_le_mul_left _ h3
    _ < _ := by omega
theorem _root_.Refine.Glaze.Held.members {g K O ρ p} (h : Held g K O ρ p) : p.set.val.length < 2 ^ 16 ∧ p.place.val < p.set.val.length := by
  have h1 := h.good.set.2.2.1
  have h2 := h.good.place.1
  simpa [poolOf] using And.intro h1 h2

theorem ok_bind {ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind {ε : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl
theorem two_of {x : Usize} {y : U16} {a : Std.Array U8 2#usize} (h : y = UScalar.cast .U16 x)
    (e : a.val = y.bv.toLEBytes.map (@UScalar.mk .U8)) : bytes a.val = two x.val := by
  rw [← two_cast, ← h, e]; simp [core.num.U16.to_le_bytes]
theorem lift_ok (a : α) (f : α → Run β) : ((liftM (Except.ok a : Except Abort α) : Run α) >>= f) = f a := rfl
theorem lift_error (s : σ) (e : Abort) (f : α → Run (β × σ)) :
    Run.keep s ((liftM (Except.error e : Except Abort α) : Run α) >>= f) = some (.error e, s) := rfl
theorem keep_throw (s : σ) (e : Abort) : Run.keep s (throw e : Run (β × σ)) = some (.error e, s) := rfl
theorem keep_pure (s : σ) (y : β × σ) : Run.keep s (pure y : Run (β × σ)) = some (.ok y.1, y.2) := rfl
/-- A call that may not end, inside a step. -/
theorem _root_.Refine.Glaze.Runs.keep_bind {δ : Type} {x : Result α} {o : Option β} {Q : α → β → Prop} {f : α → Result γ} {s : σ}
    {g : β → Run (δ × σ)} {R : γ → Except Abort δ × σ → Prop} (h : Runs x o Q)
    (h' : ∀ a, ∀ y ∈ o, Q a y → Runs (f a) (Run.keep s (g y)) R) : Runs (x >>= f) (Run.keep s ((liftM o : Run β) >>= g)) R := by
  have : Run.keep s ((liftM o : Run β) >>= g) = o >>= fun y => Run.keep s (g y) := by cases o <;> rfl
  rw [this]; exact h.bind h'
theorem refused {f : α → β} {p p' : session.Pool} {a} (hw : PoolWords p) (e : p' = p) :
    Runs (ok (.Err a, p')) (some (.error (abort a), poolOf p)) (Gave f) := by
  subst e; exact Runs.ok ⟨rfl, rfl, hw⟩
theorem FP_val : session.FP_BYTES.val = 6 := by simp [session.FP_BYTES]
theorem _root_.Refine.Glaze.Runs.reply {x : Result γ} {s : σ} {y : β × σ} {R : γ → Except Abort β × σ → Prop}
    (h : x ⦃ r => R r (.ok y.1, y.2) ⦄) : Runs x (Run.keep s (pure y : Run (β × σ))) R := h
theorem canons_deref {v : Vec Fp} (h : ∀ w ∈ v.val, Canon w) : Canons v.deref.val := by rw [deref_val]; exact h
end PoolSteps

end Refine.Glaze
