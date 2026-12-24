import Refine.GlazeProof.Proof.Prover.Base
import Rust.GlazeProver.Funs
/-! # The leaf -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)

@[step] theorem size_safe (x : I64) (h : |x.val| < 2 ^ 62) : relation.size x ⦃ r => r.val = |x.val| ⦄div := by
  unfold relation.size
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  step as ⟨s, hs⟩
  step as ⟨y, hy⟩
  have := Scalar.sign_xor hs x
  rw [← hy] at this
  have : y.val - s.val = |x.val| := by
    rw [this, hs]; split
    · rw [abs_of_neg ‹_›]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have := abs_nonneg x.val
  onward
theorem half_eq (m : Usize) (hm : m.val ≤ 10) : relation.half m ⦃ y => y.val = half m.val ∧ 0 ≤ y.val ∧ y.val < 2 ^ 31 ⦄div :=
  total (half_has m hm) fun _ h => ⟨h, h ▸ half_small _ hm⟩
@[step] theorem half_safe (m : Usize) (hm : m.val ≤ 10) : relation.half m ⦃ y => 0 ≤ y.val ∧ y.val < 2 ^ 31 ⦄div :=
  dspec_mono' (half_eq m hm) fun _ h => h.2
@[step] theorem balanced_safe (x : I64) (m : Usize) (h : |x.val| < 2 ^ 62) (hm : m.val ≤ 10) :
    relation.balanced x m ⦃ o => ∀ v ∈ o, v.val.val.length = m.val ∧ |x.val| ≤ half m.val ⦄div := by
  unfold relation.balanced; simp only [plain]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  step as ⟨s, hs⟩; step with half_eq m hm as ⟨k, hk⟩; step as ⟨b, hb⟩
  split
  · exact .ret nofun
  have c : |x.val| ≤ half m.val := by rw [← hs, ← hk]; scalar_tac
  obtain ⟨c1, c2⟩ := abs_le.1 c
  step with half_eq m hm as ⟨k', hk'⟩; step as ⟨y, hy⟩
  have : (IScalar.hcast .U64 y).val < 2 ^ 63 := by
    rw [IScalar.hcast_val_eq]
    show ((_ : ℤ) % 2 ^ 64).toNat < _
    omega
  generalize IScalar.hcast .U64 y = z at *
  refine dspec_bind' (Pₘ := fun v => v.val.val.length = m.val) ?_ fun v hv => .ret (by simp [hv, c])
  unfold relation.balanced_loop
  refine dspan _ (fun k s => s.1.val.val.length = k ∧ s.2.val < 2 ^ 63)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨v, u⟩ ha hi e hI => ?_) fun _ _ ⟨v, u⟩ e hI => by
      simp only [relation.balanced_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.balanced_loop.body, e, plain] at hI ⊢
  have := usize_big
  step as ⟨up, hup⟩; step as ⟨a, ha⟩; step as ⟨d, hd⟩
  have : (UScalar.hcast .I64 d).val = d.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  onward

/-- n words below P. -/
def Words (l : List field.Fp) (n : ℕ) : Prop := l.length = n ∧ ∀ w ∈ l, Canon w
theorem Words.set {l n} (h : Words l n) (i : ℕ) {w} (c : Canon w) : Words (l.set i w) n :=
  ⟨by simpa using h.1, fun x m => (List.mem_or_eq_of_mem_set m).elim (h.2 x) (· ▸ c)⟩
theorem cast_small (x : I32) : (IScalar.cast .I64 x).val = x.val ∧ |x.val| < 2 ^ 62 := ⟨by simp, by rw [abs_lt]; scalar_tac⟩
/-- The result of a call with refusals: a value that meets p, or a refusal. -/
def Good {α ε : Type} (p : α → Prop) : core.result.Result α ε → Prop
  | .Ok v => p v
  | .Err _ => True
/-- The operator ? on an option. -/
theorem try_or {α ε γ : Type} {o : Option α} {err : ε} {f : _ → Result γ} {post : γ → Prop}
    (h1 : ∀ v ∈ o, f (.Continue v) ⦃ post ⦄div) (h2 : f (.Break (.Err err)) ⦃ post ⦄div) :
    (do let r ← core.option.Option.ok_or o err; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; f cf) ⦃ post ⦄div := by
  cases o <;> simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  exacts [h2, h1 _ rfl]
/-- The operator ? on a result. -/
theorem try_res {α ε γ : Type} {r : core.result.Result α ε} {p : α → Prop} (g : Good p r) {f : _ → Result γ} {post : γ → Prop}
    (h1 : ∀ v, p v → f (.Continue v) ⦃ post ⦄div) (h2 : ∀ err, f (.Break (.Err err)) ⦃ post ⦄div) :
    (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; f cf) ⦃ post ⦄div := by
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  exacts [h1 _ g, h2 _]
/-- The refusal that ? hands on. -/
@[simp] theorem handed {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
@[simp] theorem good_err {α ε : Type} (p : α → Prop) (e : ε) : Good p (.Err e) := trivial
@[step] theorem map_err_safe {α : Type} (r : core.result.Result α relation.Unfit) :
    core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r proof.Fail.Unfit.constructor ⦃ x => ∀ p, Good p r → Good p x ⦄div := by
  cases r
  · exact .ret fun _ h => h
  · simp [core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail.call_once, proof.Fail.Unfit.constructor, Good]

theorem digits_of_a (v : zeroize.Zeroizing Fps) (t : Usize) (ds : zeroize.Zeroizing (alloc.vec.Vec I64)) (hv : Words v.val.val 1035)
    (ht : t.val < 257) (hd : ds.val.val.length = 4) :
    relation.Pre.entries_loop0_loop0 ⟨0#usize, relation.A_DIGITS⟩ v t ds ⦃ r => Words r.val.val 1035 ⦄div := by
  unfold relation.Pre.entries_loop0_loop0
  refine dspan _ (fun _ s => Words s.val.val 1035)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' v ha hi e hI => ?_) fun _ _ v e hI => by
      simp only [relation.Pre.entries_loop0_loop0.body, e, plain] at hI ⊢; sizes
  simp only [relation.Pre.entries_loop0_loop0.body, e, plain] at hI ⊢
  have := vNA; have := vAD; have := hI.1
  onward
  simp only [*]; exact hI.set _ ‹_›
/-- The entries of a direction lie within four digits. -/
def Fits (x : relation.Pre) : Prop := ∀ a ∈ x.a.val, |a.val| ≤ 3280
@[step] theorem entries_safe (x : relation.Pre) : relation.Pre.entries x ⦃ Good fun v =>
    v.val.val.length = 1035 ∧ (BeforeOk x → ∀ w ∈ v.val.val, Canon w) ∧ Fits x ⦄div := by
  unfold relation.Pre.entries; simp only [plain]
  have := vNA; have := vAD; have := usize_big
  have la : x.a.val.length = 257 := x.a.property
  step with leaf_len as ⟨n, hn⟩
  step as ⟨v, h1, h2⟩
  unfold relation.Pre.entries_loop0
  refine dspan _ (fun k s => Words s.val.val 1035 ∧ ∀ j (h : j < x.a.val.length), j < k → |x.a.val[j].val| ≤ 3280)
    _ _ _ _ (by sizes) (by exact ⟨⟨h1.trans hn, fun w m => h2 w m ▸ zero_canon⟩, fun _ _ h => by simp at h⟩) (fun i _ it' v ha hi e hI => ?_) (fun _ _ v e hI => ?_) <;>
    simp only [relation.Pre.entries_loop0.body, e, plain] at hI ⊢
  · step as ⟨a, ea⟩
    obtain ⟨c1, c2⟩ := cast_small a
    step with balanced_safe _ relation.A_DIGITS (c1 ▸ c2) (by omega) as ⟨o, ho⟩
    refine try_or (fun ds m => ?_) (by simp)
    obtain ⟨l, b⟩ := ho ds m
    step with digits_of_a v i ds hI.1 (by omega) (by omega) as ⟨r, hr⟩
    refine (dspec_ok _).2 (turn_cont.2 ⟨hr, fun j h h' => ?_⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h' with q | rfl
    · exact hI.2 j h q
    · rw [c1, vAD, ea] at b; exact b
  · have := hI.1.1
    have lm : x.mu.val.length = 4 := x.mu.property
    onward
    refine ⟨by simp [*], fun ok w m => ?_, fun a m => ?_⟩
    · simp only [*, List.mem_append, List.mem_singleton, to_slice_val] at m
      rcases m with (((m | rfl) | rfl) | rfl) | m
      exacts [hI.1.2 w (List.mem_of_mem_take m), f_post, f1_post, ok.1, ok.2 w m]
    · obtain ⟨j, h, rfl⟩ := List.getElem_of_mem m
      exact hI.2 j h (by omega)

@[step] theorem coins_safe (l c : Slice U8) (s) (h : 0 < l.val.length) (h' : l.val.length < 2 ^ 32) (hc : c.val.length < 2 ^ 30) :
    proof.coins l c s ⦃ Live ⦄div := by
  unfold proof.coins
  onward
/-- The places lie in 146 rows of 16 entries. -/
def Within (p : List (Usize × Usize)) : Prop := ∀ x ∈ p, x.1.val < 146 ∧ x.2.val < 16
@[step] theorem leaf_places_safe (l : relation.Layout) (h : LayoutIs l) :
    relation.Layout.leaf_places l ⦃ v => v.val.length = 1035 ∧ Within v.val ⦄div := total (leaf_places_spec l h) fun v e =>
  ⟨by rw [← places_length, e, leafPlaces_inside.1], fun x m => leafPlaces_inside.2 (x.1.val, x.2.val) (e ▸ List.mem_map_of_mem m)⟩
@[step] theorem post_places_safe (l : relation.Layout) (h : LayoutIs l) :
    relation.Layout.post_places l ⦃ v => v.val.length = 671 ∧ Within v.val ⦄div := total (post_places_spec l h) fun v e =>
  ⟨by rw [← places_length, e, laterPlaces_inside.1], fun x m => laterPlaces_inside.2 (x.1.val, x.2.val) (e ▸ List.mem_map_of_mem m)⟩
/-- 146 rows of 16 words below P. -/
def Masks (m : List Fps) : Prop := Mx m 146 16 ∧ ∀ v ∈ m, ∀ w ∈ v.val, Canon w
@[step] theorem draw_at_safe (m : Slice Fps) (p : Slice (Usize × Usize)) (c) (hm : Masks m.val) (hp : Within p.val) (hc : Live c) :
    proof.draw_at m p c ⦃ m' c' => Masks m'.val ∧ Live c' ⦄div := by
  unfold proof.draw_at proof.draw_at_loop
  refine dspan _ (fun _ s => Masks s.1.val ∧ Live s.2)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨m, c⟩ ha hi e hI => ?_) fun _ _ ⟨m, c⟩ e hI => by
      simp only [proof.draw_at_loop.body, e, plain] at hI ⊢; sizes
  simp only [proof.draw_at_loop.body, e, plain] at hI ⊢
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, hc⟩ := hI
  step as ⟨xy, e1, m1⟩; obtain ⟨r, c⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨xy, e2, m2⟩; obtain ⟨r', c'⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hp _ m1; have := hp _ m2
  step as ⟨xy, cf, hc1⟩; obtain ⟨f, c1⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨xy, ev, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  have := l2 v mv
  step as ⟨xy, ew, mw, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
  have : Words (back' f).val 16 := hb' f ▸ Words.set ⟨l2 v mv, l3 v mv⟩ _ cf
  refine (dspec_ok _).2 (turn_cont.2 ⟨⟨hb _ ▸ Mx.set ⟨l1, l2⟩ _ this.1, fun u m => ?_⟩, hc1⟩)
  exact (List.mem_or_eq_of_mem_set (hb _ ▸ m)).elim (l3 u) (· ▸ this.2)
@[step] theorem mask_safe (su : proof.Setup) (L : Level) (h : SetupIs su L) (c) (hc : Live c) :
    proof.mask su c ⦃ m c' => Masks m.val.val ∧ Live c' ⦄div := by
  unfold proof.mask; simp only [plain]
  have := h.layout
  step as ⟨v, h1, h2⟩
  step as ⟨m, h3, h4⟩
  have : Masks m.slice.val := ⟨by rwa [h1, h.p.s, this.rows] at h3, fun u q w q' => h2 w (h4 u q ▸ q') ▸ zero_canon⟩
  onward
theorem leaf_at_safe (su : proof.Setup) (L : Level) (h : SetupIs su L) (c : Slice U8) (hc : c.val.length < 2 ^ 30) (s x) (hx : BeforeOk x) :
    proof.leaf_at su c s x ⦃ Good fun v => Words v.val 1035 ∧ Fits x ⦄div := by
  unfold proof.leaf_at; simp only [plain]
  have := h.layout; have := usize_big
  step as ⟨c0, _⟩; step as ⟨xy, hm, _⟩; obtain ⟨m, c1⟩ := xy; simp only [uncurry_apply_pair] at *; step as ⟨r, hr⟩; step as ⟨r1, hr1⟩
  refine try_res (hr1 _ hr) (fun z ⟨l, cz, fits⟩ => ?_) (by simp)
  step as ⟨p, lp, hp⟩
  refine dspec_bind' (Pₘ := fun v => Words v.val 1035) ?_ fun v hv => .ret ⟨hv, fits⟩
  unfold proof.leaf_at_loop
  refine dspan _ (fun k s => Words s.val k)
    _ _ _ _ (by sizes) (by exact ⟨rfl, nofun⟩) (fun i _ it' v ha hi e hI => ?_) fun _ _ v e hI => by
      simp only [proof.leaf_at_loop.body, e, plain] at hI ⊢; sizes
  simp only [proof.leaf_at_loop.body, e, plain] at hI ⊢
  have := hI.1; have := hm.1.1
  step as ⟨xy, e1, m1⟩; obtain ⟨r, c⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hp _ m1
  step as ⟨f, _, mf⟩; step as ⟨u, _, mu⟩
  have := hm.1.2 u mu
  step as ⟨g, _, mg⟩; step as ⟨d, cd⟩; step as ⟨v', ev⟩
  refine (dspec_ok _).2 (turn_cont.2 ⟨by simp [*], fun w q => ?_⟩)
  exact (List.mem_append.1 (ev ▸ q)).elim (hI.2 w) fun q => List.mem_singleton.1 q ▸ cd (cz hx f mf) (hm.2 u mu g mg)

end Refine.Glaze.Safe
