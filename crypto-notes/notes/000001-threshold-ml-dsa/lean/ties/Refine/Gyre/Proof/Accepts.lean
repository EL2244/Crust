import Refine.Gyre.Proof.Signed
/-! # The public test, the third opening and the signature -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth matAct nth_lt nth_val pack unpack)
open Mldsa (Poly AllRed Red vq rq fv)
variable {key : finish.Key} {rho : Rho} {t : Vec 6 Fq} {ch : finish.Challenge} {mu : Bytes} {w1 : Vec 6 (ZMod 16)}
  {f : ℕ → Fq} {n : ℕ}

theorem card_range {k : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin k => P i).card = (List.range k).countP fun i => decide (P i) := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0) k]
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, List.range_succ, List.countP_append, ← ih]; simp [List.countP_cons]
/-- The value `v` of the test at place `k`. -/
def vAt (O : ℕ → Fq) (w1 : Vec 6 (ZMod 16)) (k : ℕ) : ℤ := (((O (1280 + k)).val + (nth w1 k).val) / 16 : ℕ) - 261880
def Risky (O : ℕ → Fq) (w1 : Vec 6 (ZMod 16)) (e : ℕ → ℤ) (k : ℕ) : Prop :=
  261888 < vAt O w1 k + 9 + e k ∨ vAt O w1 k - 8 + e k ≤ -261888
instance (O w1 e) : DecidablePred (Risky O w1 e) := fun _ => by unfold Risky; infer_instance
theorem accepts_row {a : Array Poly 6#usize} {o : Slice U32} {O : ℕ → Fq} {i : Usize} {ct0 : Poly} {e : ℕ → ℤ} {b : Bool} {h : I32}
    (ha : ∀ i < 6, ∀ j < 256, ((a.val[i]!).val[j]!).val = (nth w1 (256 * i + j)).val) (ho : Reads o.val 2816 O) (hi : i.val < 6)
    (hc : ∀ j < 256, (ct0.val[j]!).val < q ∧ modpm (ct0.val[j]!).val q = e (256 * i.val + j)) (he : ∀ k, |e k| ≤ 200704)
    {P : Prop} (hb : b = true ↔ P ∧ ∀ k < 256 * i.val, -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682)
    (hh : h.val = (List.range (256 * i.val)).countP fun k => decide (Risky O w1 e k)) :
    finish.accepts_loop1_loop0 { start := 0#usize, «end» := 256#usize } a o b h i ct0 ⦃ b' h' =>
      (b' = true ↔ P ∧ ∀ k < 256 * (i.val + 1), -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682) ∧
      h'.val = (List.range (256 * (i.val + 1))).countP fun k => decide (Risky O w1 e k) ⦄ := by
  have h1 := N1_val
  have hs : circuit.SHIFT.val = 261880 := by unfold circuit.SHIFT; rfl
  have hg : finish.GAMMA2.val = 261888 := by unfold finish.GAMMA2; rfl
  unfold finish.accepts_loop1_loop0
  refine index_loop _ (fun m (s : Bool × I32) => (s.1 = true ↔ P ∧ ∀ k < 256 * i.val + m, -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682) ∧
    s.2.val = (List.range (256 * i.val + m)).countP fun k => decide (Risky O w1 e k)) _ _ _ _ (by simp) ⟨hb, hh⟩ ?_ ?_
  · rintro j it it' ⟨b, h⟩ hj e' ⟨hb, hh⟩
    have hj : j.val < 256 := hj
    dsimp only at hb hh
    have hcount : h.val ≤ 1536 ∧ 0 ≤ h.val := by
      have := List.countP_le_length (p := fun k => decide (Risky O w1 e k)) (l := List.range (256 * i.val + j.val))
      rw [List.length_range] at this; omega
    simp only [finish.accepts_loop1_loop0.body, e', bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (read_slice ho (k := 1280 + (256 * i.val + j.val)) (by omega) (by omega)) fun y hy =>
      spec_bind (Mldsa.read_spec a i hi) fun r er => spec_bind (Mldsa.read_spec r j hj) fun w ew => ?_
    have hw : w.val = (nth w1 (256 * i.val + j.val)).val := by rw [ew, er, ha _ hi _ hj]
    have hw' : w.val < 16 := hw ▸ ZMod.val_lt _
    have hy' : y.val < 8380417 := hy.1
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    simp only [lift, bind_tc_ok]
    have c7 := Mldsa.signed_val (x := i7) (by omega)
    have c8 := Mldsa.signed_val (x := circuit.SHIFT) (by omega)
    step as ⟨v, ev⟩
    have hv : v.val = vAt O w1 (256 * i.val + j.val) := by rw [ev, c7, c8, hs, e7, e6, vAt, ← hy.val, ← hw]; rfl
    refine spec_bind (Mldsa.read_spec ct0 j hj) fun u eu => spec_bind (Mldsa.centre_spec u (eu ▸ (hc _ hj).1)) fun z ez => ?_
    rw [eu, (hc _ hj).2] at ez
    have := abs_le.1 (he (256 * i.val + j.val))
    have hv' : -261880 ≤ v.val ∧ v.val ≤ 300000 := by rw [ev, c7, c8]; omega
    step as ⟨near, en⟩
    have key : (if v < (-261683)#i32 then ok (false, it') else do
        let b ← if v > 261682#i32 then ok false else ok b
        ok (b, it') : Result (Bool × _)) ⦃ s => s.2 = it' ∧ (s.1 = true ↔ P ∧ ∀ k < 256 * i.val + (j.val + 1),
          -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682) ⦄ := by
      have step' : (P ∧ ∀ k < 256 * i.val + (j.val + 1), -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682) ↔
          b = true ∧ -261683 ≤ v.val ∧ v.val ≤ 261682 := by
        rw [hb, hv, ← add_assoc, Nat.forall_lt_succ_right, and_assoc]
      rw [step']
      split
      · exact (spec_ok _).2 ⟨rfl, by simp; scalar_tac⟩
      · split <;> simp only [bind_tc_ok] <;> exact (spec_ok _).2 ⟨rfl, by simp; scalar_tac⟩
    refine spec_bind key ?_
    rintro ⟨b', it2⟩ ⟨rfl, hb'⟩
    have cnt : (List.range (256 * i.val + (j.val + 1))).countP (fun k => decide (Risky O w1 e k)) =
        (List.range (256 * i.val + j.val)).countP (fun k => decide (Risky O w1 e k)) +
          if 261888 < near.val + 9 ∨ near.val - 8 ≤ -261888 then 1 else 0 := by
      rw [← add_assoc, List.range_succ, List.countP_append, List.countP_singleton]
      refine congrArg _ (if_congr ?_ rfl rfl)
      rw [decide_eq_true_iff, Risky, en, ez, hv]; omega
    step as ⟨i12, e12⟩
    split
    · step as ⟨h', eh⟩
      exact ⟨_, rfl, hb', by rw [cnt, if_pos (by scalar_tac)]; push_cast; omega⟩
    · step as ⟨i13, e13⟩
      step as ⟨i14, e14⟩
      split
      · step as ⟨h', eh⟩
        exact ⟨_, rfl, hb', by rw [cnt, if_pos (by scalar_tac)]; push_cast; omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, hb', by rw [cnt, if_neg (by scalar_tac)]; exact hh⟩
  · rintro it it' ⟨b, h⟩ e' hs
    simp only [finish.accepts_loop1_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem accepts_spec (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) {o : Slice U32} {O : ℕ → Fq} (ho : Reads o.val 2816 O) :
    finish.accepts key ch o ⦃ b => b = true ↔
      Gyre.Online.Passes t (cOf mu w1) (w1, fun i => O i, fun k => O (1280 + k)) ⦄ := by
  have h1 := N1_val; have hq := Mldsa.Q_val
  have hβ : finish.BETA.val = 196 := by unfold finish.BETA; rfl
  set e := nth (scale (cOf mu w1) (low t)) with he
  unfold finish.accepts finish.accepts_loop0 finish.accepts_loop1
  refine spec_bind (all_loop _ (fun c => 8 * 196 ≤ (O c).val ∧ (O c).val < q - 8 * 196) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro c it it' x _ hc' e'
    simp only [finish.accepts_loop0.body, e', bind_tc_ok]
    refine spec_bind (read_slice ho rfl (by omega)) fun y hy => ?_
    have := hy.val
    step as ⟨i1, e1⟩
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp; scalar_tac⟩
    · refine spec_bind (read_slice ho rfl (by omega)) fun z hz => ?_
      have := hz.val
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      split
      · exact (spec_ok _).2 ⟨_, rfl, by simp [q]; scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp [q]; scalar_tac⟩
  · intro it it' x e'
    simp [finish.accepts_loop0.body, e']
  refine spec_bind (index_loop _ (fun i (s : Bool × I32) =>
      (s.1 = true ↔ b = true ∧ ∀ k < 256 * i, -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682) ∧
      s.2.val = (List.range (256 * i)).countP fun k => decide (Risky O w1 e k))
    (fun s : Bool × I32 => (s.1 = true ↔ b = true ∧ ∀ k < 1536, -261683 ≤ vAt O w1 k ∧ vAt O w1 k ≤ 261682) ∧
      s.2.val = (((List.range 1536).countP fun k => decide (Risky O w1 e k) : ℕ) : ℤ)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨b', h⟩ hi e' ⟨h2, h3⟩
    have hi : i.val < 6 := hi
    simp only [finish.accepts_loop1.body, e', bind_tc_ok]
    refine spec_bind (Mldsa.read_spec _ i hi) fun r er => ?_
    subst er
    refine spec_bind (low_spec hk hc hi) fun ct0 h0 => spec_bind (accepts_row hc.high ho hi h0 (low_bound _ t) h2 h3) ?_
    rintro ⟨b2, h'⟩ hs
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' ⟨b', h⟩ e' hs
    simp only [finish.accepts_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  rintro ⟨b', h⟩ ⟨h2, h3⟩
  dsimp only at h2 h3
  have key : Gyre.Online.Passes t (cOf mu w1) (w1, fun i => O i, fun k => O (1280 + k)) ↔ b' = true ∧ h.val ≤ 55 := by
    have c3 := card_range (k := 6 * 256) (Risky O w1 e)
    rw [h2, hb, h3, ← show _ = (List.range 1536).countP fun k => decide (Risky O w1 e k) from c3, and_assoc]
    unfold Gyre.Online.Passes
    refine and_congr ⟨fun h => ⟨rfl, fun j _ hj => h ⟨j, by omega⟩⟩, fun h i => h.2 i (by simp) (by have := i.2; omega)⟩
      (and_congr ⟨fun h k hk => ?_, fun h k => ?_⟩ ?_)
    · have := h ⟨k, hk⟩
      rwa [vAt, nth_lt w1 (show k < 6 * 256 from hk)]
    · have := h k k.2
      rwa [vAt, nth_val] at this
    · rw [Nat.cast_le_ofNat]
      refine iff_of_eq (congrArg (· ≤ 55) (congrArg Finset.card (Finset.ext fun k => ?_)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Risky, vAt, he, nth_val]
  rw [key]
  cases b' <;> simp
theorem mask_spec {ready : circuit.Ready} {m : Vec 5 Fq} (hm : Reads ready.m.val 1280 (nth m)) :
    finish.mask ready ⦃ r => Has r.val 640 (pack 2 1024 (m + Gyre.Circuit.const 288)) ⦄ := by
  have h1 := N1_val
  unfold finish.mask finish.mask_loop finish.MASK_VALUES
  step as ⟨i, _⟩
  step as ⟨o, eo⟩
  step as ⟨i1, e1⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val k (pack 2 1024 (m + Gyre.Circuit.const 288))) _ _ _ _ (by simp)
    (eo ▸ has_nil) ?_ ?_
  · intro g it it' o hg e h
    have h288 := is_lit 288#u32 288 rfl (by norm_num [q])
    simp only [finish.mask_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    refine spec_bind (read_vec hm ea (by omega)) fun u hu => spec_bind (add_is hu h288) fun u' hu' => ?_
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    refine spec_bind (read_vec hm (k := 2 * g.val + 1) (by omega) (by omega)) fun v hv => spec_bind (add_is hv h288) fun v' hv' =>
      spec_bind (mul_is hv' (is_lit 1024#u32 1024 rfl (by norm_num [q]))) fun w hw => spec_bind (add_is hu' hw) fun z hz =>
      spec_bind (push_has h (hz.of_eq ?_) (by omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ho⟩
    have c288 (j : ℕ) (hj : j < 5 * 256) : nth (Gyre.Circuit.const 288 : Vec 5 Fq) j = 288 := by
      rw [nth_lt _ hj]; simp [Gyre.Circuit.const]
    simp only [pack, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, nth_add, add_zero, nsmul_eq_mul]
    rw [c288 _ (by omega), c288 _ (by omega)]
    push_cast; ring
  · intro it it' o e h
    simp only [finish.mask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show i1.val = 640 by omega] at h⟩
theorem signature_spec (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) {psi o : Slice U32} {O M : ℕ → Fq}
    (hp : Reads psi.val 2816 O) (ho : Reads o.val 640 M) :
    finish.signature key ch psi o ⦃ Signed key ch (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1)
      (w1, fun i => O i, fun k => O (1280 + k)) fun i => (unpack 2 1024 M i : ℤ) - 288) ⦄ := by
  have h1 := N1_val
  have hC : circuit.CENTRE.val = 523776 := by unfold circuit.CENTRE; rfl
  let Z (c : ℕ) : Fq := (((O c).val / 8 : ℕ) : Fq) - 523776 - (((unpack 2 1024 M c : ℤ) - 288 : ℤ) : Fq)
  unfold finish.signature finish.signature_loop
  refine spec_bind (index_loop _ (fun k (x : Array Poly 5#usize) => ∀ c < k, Is (cellOf x.val c) (Z c))
    (fun x => ∀ c < 1280, Is (cellOf x.val c) (Z c)) _ _ _ (by simp) (by simp) ?_ ?_) fun z hz => ?_
  · intro c it it' x hc' e h
    simp only [finish.signature_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    refine spec_bind (read_slice ho ei (by omega)) fun y hy => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨r, er⟩
    refine spec_bind (read_slice hp rfl (by omega)) fun p hp' => ?_
    step as ⟨i6, e6⟩
    have := hp'.1
    refine spec_bind (add_is (is_lit i6 _ rfl (by omega)) (is_lit 288#u32 288 rfl (by norm_num [q]))) fun a ha => ?_
    step as ⟨i8, e8⟩
    refine spec_bind (sub_is ha (is_lit i8 _ rfl (by unfold q; omega))) fun w hw => ?_
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    refine write_cell x i10 i11 w e10 e11 (by show i10.val < 5; omega) (fun a => ok (cont (it', a))) fun x' hx' => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun k hk' => ?_⟩
    rw [hx']; split_ifs with ek
    · subst ek
      have eu : unpack 2 1024 M c.val = r.val := by
        rw [unpack, er, e4, e3, e2, ← hy.val, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
      refine hw.of_eq ?_
      simp only [Z]
      rw [eu, e8, hC, e6, ← hp'.val]
      push_cast; ring
    · exact h k (by omega)
  · intro it it' x e h
    simp only [finish.signature_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => h c (by omega)⟩
  exact signed_tail hk hc z (zv := fun c => Z c) (fun c hc => (hz c hc).of_eq (Gyre.Circuit.nth_fun (n := 5 * 256) Z hc).symm) _ rfl _ rfl
end Refine.Gyre
