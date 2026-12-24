import Refine.NunatakCores.Statement.Parts
import Refine.NunatakCores.Proof.Circuit
import Refine.NunatakCores.Proof.Profile
import Refine.NunatakCores.Proof.Values
import Refine.SeedEngine.Proof.Program.Sound
/-! # Loops against scripts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {C α β σ τ ρ : Type} {ty : UScalarTy}

theorem pure_ok {a b : α} {c d : C} (h : (pure a : Script C α) c = ok (b, d)) : a = b ∧ c = d := by
  simpa [run_pure] using h
theorem map_ok {g : α → β} {x : Script C α} {c d : C} {b} (h : (g <$> x) c = ok (b, d)) : ∃ a, x c = ok (a, d) ∧ b = g a := by
  obtain ⟨⟨a, e⟩, h1, h2⟩ := bind_ok (run_map g x c ▸ h)
  obtain ⟨rfl, rfl⟩ : g a = b ∧ e = d := by simpa using h2
  exact ⟨a, h1, rfl⟩
theorem call_ok {f : Program → Result (α × Program)} {c d a} (h : call f c = ok (a, d)) :
    ∃ x, f c.program = ok (a, x) ∧ d = { c with program := x } := by
  obtain ⟨⟨b, x⟩, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ : b = a ∧ { c with program := x } = d := by simpa using h2
  exact ⟨x, h1, rfl⟩
theorem act_ok {f : Program → Result Program} {c d a} (h : act f c = ok (a, d)) : ∃ x, f c.program = ok x ∧ d = { c with program := x } := by
  obtain ⟨x, h1, h2⟩ := bind_ok h
  obtain rfl : { c with program := x } = d := by simpa using h2
  exact ⟨x, h1, rfl⟩
theorem look_ok {f : Program → Result Usize} {c d a} (h : look f c = ok (a, d)) : ∃ x, f c.program = ok x ∧ a = x.val ∧ d = c := by
  obtain ⟨x, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ : x.val = a ∧ c = d := by simpa using h2
  exact ⟨x, h1, rfl, rfl⟩
theorem after_ok {r c d a} (h : after r c = ok (a, d)) : r < 2 ^ 32 ∧ a = r + 1 ∧ d = c := by
  unfold after at h; split at h <;> simp_all
theorem get_ok {c d a : C} (h : (get : Script C C) c = ok (a, d)) : a = c ∧ d = c := by
  obtain ⟨rfl, rfl⟩ := pure_ok (show (pure c : Script C C) c = ok (a, d) from h); exact ⟨rfl, rfl⟩
theorem item_get {l : List α} {i : ℕ} {c d : C} {x} (h : item l i c = ok (x, d)) : ∃ hi : i < l.length, x = l[i] ∧ d = c := by
  obtain ⟨h1, h2⟩ := item_ok h
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h1
  exact ⟨hi, e.symm, h2⟩
theorem mapM_cons_ok {f : α → Script C β} {a} {l : List α} {c d : C} {out : List β} (h : (a :: l).mapM f c = ok (out, d)) :
    ∃ b e rest, f a c = ok (b, e) ∧ l.mapM f e = ok (rest, d) ∧ out = b :: rest := by
  rw [List.mapM_cons] at h
  obtain ⟨b, e, h1, h⟩ := run_bind_ok h
  obtain ⟨rest, e', h2, h⟩ := run_bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨b, e, rest, h1, h2, rfl⟩
theorem mapM_length {f : α → Script C β} {l : List α} {c d : C} {out : List β} (h : l.mapM f c = ok (out, d)) : out.length = l.length := by
  induction l generalizing c out with
  | nil => obtain ⟨rfl, -⟩ := pure_ok h; rfl
  | cons a l ih => obtain ⟨b, e, rest, -, h2, rfl⟩ := mapM_cons_ok h; simp [ih h2]
/-- Each item of the result comes from a turn. -/
theorem mapM_mem {f : α → Script C β} {l : List α} {c d : C} {out : List β} (h : l.mapM f c = ok (out, d)) : ∀ b ∈ out, ∃ a ∈ l, ∃ c c', f a c = ok (b, c') := by
  induction l generalizing c out with
  | nil => obtain ⟨rfl, -⟩ := pure_ok h; simp
  | cons a l ih =>
    obtain ⟨b, e, rest, h1, h2, rfl⟩ := mapM_cons_ok h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, by simp, _, _, h1⟩
    · obtain ⟨y, hy, r⟩ := ih h2 x hx; exact ⟨y, by simp [hy], r⟩
theorem mapM_get {f : α → Script C β} {l : List α} {c d : C} {out : List β} (h : l.mapM f c = ok (out, d)) (i : ℕ) (hi : i < l.length) (ho : i < out.length) :
    ∃ c c', f l[i] c = ok (out[i], c') := by
  induction l generalizing c out i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨b, e, rest, h1, h2, rfl⟩ := mapM_cons_ok h
    cases i with
    | zero => exact ⟨_, _, h1⟩
    | succ i => exact ih h2 i (by simpa using hi) (by simpa using ho)
theorem times_length {n} {x : Build α} {c d out} (h : times n x c = ok (out, d)) : out.length = n := by simpa using mapM_length h
theorem mapM_append_ok {f : α → Script C β} {l l' : List α} {c d : C} {out : List β} (h : (l ++ l').mapM f c = ok (out, d)) :
    ∃ a e b, l.mapM f c = ok (a, e) ∧ l'.mapM f e = ok (b, d) ∧ out = a ++ b := by
  rw [List.mapM_append] at h
  obtain ⟨a, e, h1, h⟩ := run_bind_ok h
  obtain ⟨b, e', h2, h⟩ := run_bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨a, e, b, h1, h2, rfl⟩
/-- A map whose turns leave the state as it is. -/
theorem mapM_same {f : α → Script C β} (hf : ∀ a c b d, f a c = ok (b, d) → d = c) {l : List α} {c d : C} {out : List β} (h : l.mapM f c = ok (out, d)) :
    d = c ∧ ∀ i (hi : i < l.length) (ho : i < out.length), f l[i] c = ok (out[i], c) := by
  induction l generalizing out with
  | nil => obtain ⟨-, rfl⟩ := pure_ok h; simp
  | cons a l ih =>
    obtain ⟨b, e, rest, h1, h2, rfl⟩ := mapM_cons_ok h
    obtain rfl := hf _ _ _ _ h1
    refine ⟨(ih h2).1, fun i hi ho => ?_⟩
    cases i with
    | zero => exact h1
    | succ i => exact (ih h2).2 i (by simpa using hi) (by simpa using ho)

/-- A loop on a range against a fold. R t c s relates the state of the fold to that of the loop. -/
theorem sim_foldlM {inst : core.iter.range.Step (UScalar ty)} (hi : ByOne inst) (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) τ))
    (post : τ → Prop) (a b : UScalar ty) (s : σ) {l : List α} {f : ρ → α → Script C ρ} {t c t' c'} (e : l.foldlM f t c = ok (t', c'))
    (R : ℕ → ρ → C → σ → Prop) (hl : b.val - a.val = l.length) (h0 : R 0 t c s)
    (hs : ∀ (i : UScalar ty) it it' s k (hk : k < l.length) t c t' d, i.val = a.val + k → core.iter.range.IteratorRange.next inst it = ok (some i, it') →
      R k t c s → f t l[k] c = ok (t', d) → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R (k + 1) t' d s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next inst it = ok (none, it') → R l.length t' c' s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine span_loop hi body (fun j s => ∃ t c, R (j - a.val) t c s ∧ (l.drop (j - a.val)).foldlM f t c = ok (t', c')) post a b s
    ⟨t, c, by simpa using h0, by simpa using e⟩ ?_ ?_
  · rintro i it it' s h1 h2 n ⟨t, c, r, e⟩
    have hk : i.val - a.val < l.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldlM_cons] at e
    obtain ⟨t₁, d, e1, e2⟩ := run_bind_ok e
    refine spec_mono (hs i it it' s _ hk t c t₁ d (by omega) n r e1) ?_
    rintro _ ⟨s', rfl, r'⟩
    have : i.val + 1 - a.val = i.val - a.val + 1 := by omega
    exact .inl ⟨s', rfl, t₁, d, this ▸ r', this ▸ e2⟩
  · rintro it it' s n ⟨t, c, r, e⟩
    rw [show max a.val b.val - a.val = l.length by omega] at r e
    rw [List.drop_length] at e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    exact hd it it' s n r
def gather (f : α → Script C β) (acc : List β) (a : α) : Script C (List β) := f a >>= fun b => pure (acc ++ [b])
theorem mapM_fold (f : α → Script C β) (l : List α) (pre : List β) : l.foldlM (gather f) pre = (pre ++ ·) <$> l.mapM f := by
  induction l generalizing pre with
  | nil => simp
  | cons a l ih => rw [List.foldlM_cons]; simp only [ih]; simp [gather]
/-- A loop on a range against a map. R pre c s relates the results so far and the state of the script to the state of the loop. -/
theorem sim_mapM {inst : core.iter.range.Step (UScalar ty)} (hi : ByOne inst) (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) τ))
    (post : τ → Prop) (a b : UScalar ty) (s : σ) {l : List α} {f : α → Script C β} {c out c'} (e : l.mapM f c = ok (out, c'))
    (R : List β → C → σ → Prop) (hl : b.val - a.val = l.length) (h0 : R [] c s)
    (hs : ∀ (i : UScalar ty) it it' s pre (hk : pre.length < l.length) c y d, i.val = a.val + pre.length →
      core.iter.range.IteratorRange.next inst it = ok (some i, it') → R pre c s → f l[pre.length] c = ok (y, d) →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R (pre ++ [y]) d s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next inst it = ok (none, it') → R out c' s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  have e' : l.foldlM (gather f) [] c = ok (out, c') := by rw [mapM_fold, run_map, e]; simp
  refine sim_foldlM hi body post a b s e' (fun k t c s => t.length = k ∧ R t c s) hl ⟨rfl, h0⟩ ?_ fun it it' s n r => hd it it' s n r.2
  rintro i it it' s _ hk t c t' d h n ⟨rfl, r⟩ e
  obtain ⟨y, d', e1, e2⟩ := run_bind_ok e
  obtain ⟨rfl, rfl⟩ := pure_ok e2
  exact spec_mono (hs i it it' s t hk c y d' h n r e1) fun _ ⟨s', u, v⟩ => ⟨s', u, by simp, v⟩
theorem forM_mapM {f : α → Script C Unit} {l : List α} {c u d} (h : l.forM f c = ok (u, d)) : ∃ out, l.mapM f c = ok (out, d) := by
  induction l generalizing c with
  | nil => obtain ⟨-, rfl⟩ := pure_ok h; exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨x, e, h1, h2⟩ := run_bind_ok (show (f a >>= fun _ => l.forM f) c = _ from h)
    obtain ⟨out, h3⟩ := ih h2
    exact ⟨x :: out, by rw [List.mapM_cons, run_bind, h1, bind_tc_ok, run_bind, h3, bind_tc_ok, run_pure]⟩

theorem vec_eq' {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : Batch.Build.vec l = v := (Batch.Build.vec_eq h).symm
theorem slice_eq' {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : (Batch.Build.vec l).slice = v.deref := by
  rw [vec_eq' h]; apply Slice.ext; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
theorem set_of_val (x : U32) : word32 x.val = x := (set_eq rfl).symm
theorem product_eq (a b : Wire) (e : Option Wire) : Form.product a b e = ok (product a b e) := by
  simp only [Form.product, product, lift, bind_tc_ok]
  congr 2
  exact (vec_eq' (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val])).symm
theorem linear_eq (a : Wire) : Form.impl.linear a = ok ⟨Batch.Build.vec [], some a, none⟩ := by
  simp only [Form.impl.linear]
  congr 2

theorem of_set_runs {c c' : circuit.Builder} {U : U32} {lanes n : Usize} {out} (hn : n.val < 2 ^ 16)
    (e : times n.val (call (Program.of_set · U lanes 0#usize)) c = ok (out, c')) :
    layout.of_set c U lanes n ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  unfold layout.of_set layout.of_set_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d - n ⟨v, rfl, rfl⟩ e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    simp only [layout.of_set_loop.body, n, bind_tc_ok, e1]
    simp at hk
    step*
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [layout.of_set_loop.body, n]

end Refine.NunatakCores.Proof.Lay
