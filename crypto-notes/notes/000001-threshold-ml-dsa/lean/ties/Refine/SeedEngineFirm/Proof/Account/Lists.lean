import Refine.SeedEngineFirm.Statement.ProveCalls
import Refine.SeedEngineFirm.Statement.Probe
import Refine.SeedEngineFirm.Proof.Mirror.Blanks
import Refine.SeedEngine.Proof.Plan.Decode
import Refine.SeedEngine.Proof.Terms.Values
import Refine.SeedEngine.Proof.Gr.Lifts
/-! # Loops on vectors, and the bytes of vectors -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {T R σ α β : Type}

/-- x[i] becomes op x[i] y[i], where y may be longer. -/
theorem zip_less [Inhabited T] [Inhabited R] {G : T → Prop} {φ : T → R} {op f} (hop : Terms.Does G φ op f) (x y : Slice T)
    (hx : ∀ a ∈ x.val, G a) (hy : ∀ a ∈ y.val, G a) (h : x.val.length ≤ y.val.length) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done s)
      | some i =>
        let a ← Slice.index_usize s i
        let b ← Slice.index_usize y i
        let c ← op a b
        let s' ← Slice.update s i c
        ok (.cont (it', s'))) (⟨0#usize, x.len⟩, x) ⦃ r => (∀ a ∈ r.val, G a) ∧
      r.val.map φ = List.zipWith f (x.val.map φ) (y.val.map φ) ⦄ := by
  refine spec_mono (Terms.write_loop (·.val) _ (fun j v => G v ∧ φ v = f (φ x.val[j]!) (φ y.val[j]!)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec s i (by omega)) fun a ha => ?_
    refine spec_bind (Residue.slice_at_spec y i (by omega)) fun b hb => ?_
    refine spec_bind (hop a b (by rw [ha, p]; exact Terms.get_all hx this) (hb ▸ Terms.get_all hy (by omega))) fun c hc => ?_
    step as ⟨s', hs⟩
    exact ⟨_, c, rfl, by simp [hs], by rwa [← p, ← ha, ← hb]⟩
  · rintro it it' s e
    simp [e]
  · rintro r ⟨l, p, -⟩
    refine Terms.all_of (by simp [l, h]) fun j hj => ?_
    rw [Terms.get_zip f (by simpa [← l]) (by simp; omega), Terms.get_map (by omega), Terms.get_map (by omega)]
    exact p j (by simpa [← l])
/-- x[i] becomes op x[i]. -/
theorem map_each [Inhabited T] [Inhabited R] {G G' : T → Prop} {φ : T → R} {op : T → Result T} {f : R → R}
    (hop : ∀ a, G a → op a ⦃ r => G' r ∧ φ r = f (φ a) ⦄) (x : Slice T) (hx : ∀ a ∈ x.val, G a) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done s)
      | some i =>
        let a ← Slice.index_usize s i
        let c ← op a
        let s' ← Slice.update s i c
        ok (.cont (it', s'))) (⟨0#usize, x.len⟩, x) ⦃ r => r.val.length = x.val.length ∧ (∀ a ∈ r.val, G' a) ∧ r.val.map φ = (x.val.map φ).map f ⦄ := by
  refine spec_mono (Terms.write_loop (·.val) _ (fun j v => G' v ∧ φ v = f (φ x.val[j]!)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec s i (by omega)) fun a ha => ?_
    refine spec_bind (hop a (by rw [ha, p]; exact Terms.get_all hx this)) fun c hc => ?_
    step as ⟨s', hs⟩
    exact ⟨_, c, rfl, by simp [hs], by rwa [← p, ← ha]⟩
  · rintro it it' s e
    simp [e]
  · rintro r ⟨l, p, -⟩
    refine ⟨l, Terms.all_of (by simp [l]) fun j hj => ?_⟩
    rw [List.map_map, Terms.get_map (by omega)]
    exact p j (by simpa [← l])
/-- Turn i appends what g gives for item i of a list. -/
theorem join_loop (view : σ → List β) (l : List α) (g : α → List β) (J : σ → Prop) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (n : Usize) (s : σ) (hn : n.val = l.length) (h0 : J s)
    (hs : ∀ (i : Usize) it it' x (hi : i.val < l.length), nextOf it = ok (some i, it') → J x →
      (view x).length + (g l[i.val]).length ≤ (view s).length + (l.flatMap g).length →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ view x' = view x ++ g l[i.val] ∧ J x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => view r = view s ++ l.flatMap g ∧ J r ⦄ := by
  refine Batch.Proof.list_loop l body (fun k x => view x = view s ++ k.flatMap g ∧ J x) _ n s hn ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩ sub
    have := (sub.flatMap g).length_le
    refine spec_mono (hs i it it' x hi e h2 (by
      rw [List.flatMap_append, List.flatMap_singleton, List.length_append] at this; rw [h1, List.length_append]; omega)) ?_
    rintro _ ⟨x', rfl, e', h⟩
    exact ⟨_, rfl, by rw [e', h1, List.flatMap_append, List.flatMap_singleton, List.append_assoc], h⟩
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun r h' => ⟨x, h', h⟩
/-- The same where a turn is one call on item i, which appends n entries. -/
theorem join_each (view : σ → List β) {op : σ → T → Result σ} {g : T → List β} (x : Slice T) (s : σ) (n : ℕ) (hg : ∀ a, (g a).length = n)
    (hop : ∀ o, ∀ a ∈ x.val, (view o).length ≤ (view s).length + n * x.val.length → op o a ⦃ r => view r = view o ++ g a ⦄) :
    loop (fun (it, o) => do
      let (c, it') ← nextOf it
      match c with
      | none => ok (.done o)
      | some i =>
        let a ← Slice.index_usize x i
        let o' ← op o a
        ok (.cont (it', o'))) (⟨0#usize, x.len⟩, s) ⦃ r => view r = view s ++ x.val.flatMap g ⦄ := by
  refine spec_mono (join_loop view x.val g (fun _ => True) _ _ s (by simp) trivial ?_ ?_) fun r h => h.1
  · intro i it it' o hi e _ hl
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [length_flatMap hg] at hl
    refine spec_bind (hop o a (ha ▸ List.getElem_mem hi) (by omega)) fun o' h => (spec_ok _).2 ⟨o', rfl, by rw [← ha]; exact h⟩
  · intro it it' o e
    simp [e]

/-- The same where a turn appends the words of an array. -/
theorem flat_each {N : Usize} (inst : core.clone.Clone T) (hc : ∀ a, inst.clone a = ok a) (x : Slice (Array T N)) (s : alloc.vec.Vec T)
    (h : s.val.length + N.val * x.val.length ≤ Usize.max) : loop (fun (it, o) => do
      let (c, it') ← nextOf it
      match c with
      | none => ok (.done o)
      | some i =>
        let a ← Slice.index_usize x i
        let u ← lift (Array.to_slice a)
        let o' ← alloc.vec.Vec.extend_from_slice inst o u
        ok (.cont (it', o'))) (⟨0#usize, x.len⟩, s) ⦃ r => r.val = s.val ++ x.val.flatMap (·.val) ⦄ := by
  refine spec_mono (join_loop (·.val) x.val (·.val) (fun _ => True) _ _ s (by simp) trivial ?_ ?_) fun r h => h.1
  · intro i it it' o hi e _ hl
    simp only [e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    rw [length_flatMap (n := N.val) (by simp), ← ha] at hl
    exact spec_bind (extend_spec' inst hc o _ (by rw [to_slice_val]; omega)) fun o' h => (spec_ok _).2 ⟨o', rfl, by rw [h, to_slice_val, ha]⟩
  · intro it it' o e
    simp [e]

theorem pack_nil (w : ℕ) : pack w [] = [] := by simp [pack, le]
theorem pack_append {w k : ℕ} {a : List ℕ} (b : List ℕ) (hk : a.length * w = 8 * k) (h : ∀ x ∈ a, x < 2 ^ w) :
    pack w (a ++ b) = pack w a ++ pack w b := by
  have e : (2 ^ w) ^ a.length = 256 ^ k := by rw [← pow_mul, mul_comm, hk, pow_mul]; rfl
  have lt := Put.ofDigits_lt h
  rw [pow_mul, e] at lt
  unfold pack
  rw [List.length_append, Nat.add_mul, hk, show (8 * k + b.length * w + 7) / 8 = k + (b.length * w + 7) / 8 by omega, Nat.ofDigits_append, e,
    Put.le_add, Put.le_high, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add, show (8 * k + 7) / 8 = k by omega]
theorem pack_flat {w k : ℕ} {f : α → List ℕ} (hk : ∀ a, (f a).length * w = 8 * k) (h : ∀ a, ∀ x ∈ f a, x < 2 ^ w) (l : List α) :
    pack w (l.flatMap f) = l.flatMap fun a => pack w (f a) := by
  induction l with
  | nil => exact pack_nil w
  | cons a l ih => rw [List.flatMap_cons, pack_append _ (hk a) (h a), ih, List.flatMap_cons]
theorem coords_el {n : ℕ} (h : 1 ≤ n) (a : lam.Lam) : coordsL n (elL n a) = (nats a.val).map (· % 2 ^ n) := by
  rw [elL, coordsL_list h]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos _ i (by simpa using h2)]
theorem read_el {n h : ℕ} (le : n ≤ h) (a : lam.Lam) : readAt (genL n) (elL h a) = elL n a := by
  rw [← down_eq le, elL, along_map, down_gen, elL]
theorem wipe_words {ty} (inst : zeroize.DefaultIsZeroes (UScalar ty)) (h : ∃ z, inst.coredefaultDefaultInst.default = ok z)
    (v : alloc.vec.Vec (UScalar ty)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket inst) v ⦃ _ => True ⦄ :=
  (Polys.wipes_blanket h).vec v
theorem wipe_lam (a : lam.Lam) : zeroize.Zeroize.Blanket.zeroize lam.Lam.Insts.ZeroizeDefaultIsZeroes a ⦃ _ => True ⦄ := by
  obtain ⟨b, e⟩ := Polys.wipes_blanket (d := lam.Lam.Insts.ZeroizeDefaultIsZeroes) ⟨_, rfl⟩ a
  rw [show zeroize.Zeroize.Blanket.zeroize lam.Lam.Insts.ZeroizeDefaultIsZeroes a = ok b from e]; exact (spec_ok _).2 trivial

section Put
variable (W : Words64) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 59)
include W ho
theorem put_k (x : Slice k.K) (h : x.val.length < 2 ^ 40) :
    firm.tally.put_k out x ⦃ r => bytes r.val = bytes out.val ++ (elsK x.val).flatMap kBytes ⦄ := by
  have := umax W
  rw [elsK, List.flatMap_map]
  exact join_each (fun o : alloc.vec.Vec U8 => bytes o.val) x out 32 (fun _ => kBytes_length _) fun o a _ hl =>
    encodeK_spec a o (by simp only [bytes_length] at hl; omega)
theorem put_f (x : Slice fq.F) (h : x.val.length < 2 ^ 40) (hx : RedF x.val) :
    firm.tally.put_f out x ⦃ r => bytes r.val = bytes out.val ++ (elsF x.val).flatMap fBytes ⦄ := by
  rw [elsF, List.flatMap_map]
  exact join_each (fun o : alloc.vec.Vec U8 => bytes o.val) x out 32 (fun _ => fBytes_length _) fun o a ha hl =>
    put_f_spec W o a (by simp only [bytes_length] at hl; omega) (hx a ha)
theorem put_p (x : Slice fp.P) (h : x.val.length < 2 ^ 40) (hx : RedPs x.val) :
    firm.account.forms.put_p out x ⦃ r => bytes r.val = bytes out.val ++ encode 2 .P26 (.p26 (elsP x.val)) ⦄ := by
  have := umax W
  unfold firm.account.forms.put_p
  have d : fp.DEGREE.val = 26 := by simp [fp.DEGREE]
  step as ⟨i, hi⟩
  refine spec_bind (flat_each _ (fun _ => rfl) x (.with_capacity _ i) (by simp; omega)) fun v hv => ?_
  have hv : v.val = x.val.flatMap (·.val) := by simpa using hv
  have lv := flat_length x.val
  have lt := flat_lt hx
  refine spec_bind (put_values_spec W out _ _ (by omega) (by simp at lv ⊢; rw [hv]; simp; omega) (by simp) fun z hz => ?_) fun r hr => ?_
  · exact (lt _ (List.mem_map_of_mem (by simpa [hv] using hz))).trans (by simp)
  refine spec_bind (wipe_words _ ⟨_, rfl⟩ _) fun _ _ => (spec_ok _).2 ?_
  rw [hr, ← pList_nats, Codes.encode_p26 (by simpa using lv) lt, deref_val, hv]; rfl
theorem put_large (x : Slice large.Six) (h : x.val.length < 2 ^ 40) (hx : Large.RedSix x.val) :
    firm.account.forms.put_large out x ⦃ r => bytes r.val = bytes out.val ++ encode 2 .Large6 (.large6 (Large.elsSix x.val)) ⦄ := by
  have := umax W
  unfold firm.account.forms.put_large
  step as ⟨i, hi⟩
  refine spec_bind (flat_each _ (fun _ => rfl) x (.with_capacity _ i) (by simp; omega)) fun v hv => ?_
  have hv : v.val = x.val.flatMap (·.val) := by simpa using hv
  have lv := flat_length x.val
  have lt := flat_lt hx
  refine spec_bind (put_wide_spec W out _ _ (by omega) (by simp at lv ⊢; rw [hv]; simp; omega) (by simp)) fun r hr => ?_
  refine spec_bind (wipe_words _ ⟨_, rfl⟩ _) fun _ _ => (spec_ok _).2 ?_
  rw [hr, ← wholeLarge_nats, Codes.encode_large6 (by simpa using lv) lt, deref_val, hv, Codes.map_mod fun z hz => (lt z hz).trans (by decide)]; rfl
theorem put_wide (x : Slice U64) (n : Usize) (h : x.val.length < 2 ^ 50) (hn : n.val ≤ 56) :
    firm.account.forms.put_wide out x n ⦃ r => bytes r.val = bytes out.val ++ pack n.val ((nats x.val).map (· % 2 ^ n.val)) ⦄ := by
  unfold firm.account.forms.put_wide
  refine spec_bind (toVec_spec _ (fun _ => rfl) x) fun v hv => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Gr.cut_spec v.slice n (by omega)) fun u hu => ?_
  rw [show v.slice.val = x.val from hv] at hu
  have lu : u.val.length = x.val.length := by simpa using congrArg List.length hu
  refine spec_bind (put_wide_spec W out _ _ (by omega) (by simp; omega) hn) fun r hr => ?_
  refine spec_bind (wipe_words _ ⟨_, rfl⟩ _) fun _ _ => (spec_ok _).2 ?_
  rw [hr, deref_val, show nats (⟨u⟩ : alloc.vec.Vec U64).val = _ from hu]; simp [Function.comp_def]
theorem put_l (x : Slice lam.Lam) (n : Usize) (h : x.val.length < 2 ^ 40) (h1 : 1 ≤ n.val) (hn : n.val ≤ 56) :
    firm.account.forms.put_l out x n ⦃ r => bytes r.val = bytes out.val ++ pack n.val ((x.val.map (elL n.val)).flatMap (coordsL n.val)) ⦄ := by
  rw [pack_flat (k := 32 * n.val) (fun a => by rw [(coordsL_spec a).1]; ring) fun a => (coordsL_spec a).2.1, List.flatMap_map]
  unfold firm.account.forms.put_l firm.account.forms.put_l_loop
  refine spec_mono (join_loop (fun o : alloc.vec.Vec U8 => bytes o.val) x.val _ (fun _ => True) _ _ out (by simp) trivial ?_ ?_) fun r h => h.1
  · intro i it it' o hi e _ hl
    rw [length_flatMap (n := 32 * n.val) fun a => by rw [Codes.pack_length, (coordsL_spec _).1]; omega] at hl
    have : 32 * n.val * x.val.length ≤ 32 * 56 * 2 ^ 40 := by gcongr
    simp only [firm.account.forms.put_l_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    refine spec_bind (Polys.lend_array a) fun ⟨s, back⟩ ⟨e1, e2⟩ => spec_bind (Gr.cut_spec s n (by omega)) fun u hu => ?_
    have lu : u.val.length = 256 := by simpa [e1] using congrArg List.length hu
    simp only [lift, bind_tc_ok]
    refine spec_bind (put_wide_spec W o _ _ (by simp only [bytes_length] at hl; omega) (by simp) hn) fun r hr => ?_
    refine spec_bind (wipe_lam _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, to_slice_val, e2 u lu, hu, e1, ← ha, coords_el h1]; simp [Function.comp_def]
  · intro it it' o e
    simp [firm.account.forms.put_l_loop.body, e]
end Put

end Refine.SeedEngineFirm.Proof.Account
