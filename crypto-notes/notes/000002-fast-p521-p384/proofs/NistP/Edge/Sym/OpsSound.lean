import NistP.Edge.Sym.WideSound
/-!
# Operations on integers and pointers
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {s : S} {E : Env}

theorem bin64_good (nz : List SV) (o : Edge.Op) {t : Ty} (ht : t.bits ≤ 64) (a b : Num) : Good F σ (bin64 nz o t a b) fun r =>
    (∀ a ∈ nz, den σ a ≠ 0) → ∀ A B, a.Is σ A → b.Is σ B → ∃ n, o.eval t A B = some n ∧ r.Is Γ σ s (.int n) ∧
      (o = .add → n = (A + B) % 2 ^ 64) ∧ (o = .mul → n = A * B % 2 ^ 64) := by
  have pw : 2 ^ t.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) ht
  unfold bin64
  split
  · refine (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨_, rfl, ?_, nofun, nofun⟩
    have k : A &&& B = (den σ r).toNat := by rw [e, ea, eb]; exact (BitVec.toNat_and ..).symm
    rw [k]; exact mk_is (k ▸ Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left ha, Nat.le_trans Nat.and_le_right hb⟩)
  · refine (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨_, rfl, ?_, nofun, nofun⟩
    have k : A ||| B = (den σ r).toNat := by rw [e, ea, eb]; exact (BitVec.toNat_or ..).symm
    rw [k]; exact mk_is (k ▸ le_ones (Nat.or_lt_two_pow (lt_ones (by omega)) (lt_ones (by omega))))
  · refine (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨_, rfl, ?_, nofun, nofun⟩
    have k : A ^^^ B = (den σ r).toNat := by rw [e, ea, eb]; exact (BitVec.toNat_xor ..).symm
    rw [k]; exact mk_is (k ▸ le_ones (Nat.xor_lt_two_pow (lt_ones (by omega)) (lt_ones (by omega))))
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ?_
    have k : (den σ r).toNat = (A + B) % 2 ^ 64 := by rw [e, ea, eb]; exact BitVec.toNat_add ..
    refine ⟨_, ?_, mk_is (by omega), fun _ => k, nofun⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at c
    rcases c with c | c
    · rw [e, ea, eb]; exact add_bv c.1 c.2 ..
    · have := plain_lt c (Nat.add_le_add ha hb)
      rw [Op.eval, plain_val c (n := A) (by omega), plain_val c (n := B) (by omega), ← Int.natCast_add, plain_fit c (by omega), k,
        Nat.mod_eq_of_lt (by omega)]
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ?_
    have k : (den σ r).toNat = A * B % 2 ^ 64 := by rw [e, ea, eb]; exact BitVec.toNat_mul ..
    have m := Nat.mul_le_mul ha hb
    refine ⟨_, ?_, mk_is (k ▸ Nat.le_trans (Nat.mod_le ..) m), nofun, fun _ => k⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at c
    rcases c with c | c
    · rw [e, ea, eb]; exact mul_bv c.1 c.2 ..
    · rw [Op.eval, plain_val c.1.2 ha, plain_val c.2 hb, ← Int.natCast_mul, plain_fit c.1.1 m, k,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (plain_lt c.1.1 m) pw)]
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨_, ?_, mk_is (le_top _), nofun, nofun⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    rw [e, ea, eb]; exact sub_bv c.1 c.2 ..
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨_, ?_, mk_is (le_top _), nofun, nofun⟩
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at c
    have l : (den σ b.v).toNat < 64 := by omega
    rw [e, ea, eb, Isa.Op.eval, if_pos l]; exact shl_bv c.1.1 c.1.2 _ l
  · refine .check' fun c => .cond' (fun p => ?_) fun _ => ?_
    · simp only [Bool.and_eq_true, Nat.blt_eq] at c p
      have k : ∀ r A B, den σ r = Isa.Op.eval .shr (den σ a.v) (den σ b.v) (den σ (.c 0)) → a.Is σ A → b.Is σ B →
          (den σ r).toNat = A >>> B ∧ Op.eval .shr t A B = some (den σ r).toNat := fun r A B e ⟨ea, ha⟩ ⟨eb, hb⟩ => by
        have k : (den σ r).toNat = A >>> B := by rw [e, Isa.Op.eval, if_pos (by omega), ea, eb, BitVec.toNat_ushiftRight]
        refine ⟨k, ?_⟩
        rw [Op.eval, if_pos (by omega), plain_val p.1 ha, ← Int.natCast_shiftRight, Ty.pat_nat, k,
          Nat.mod_eq_of_lt (plain_lt p.1 (Nat.le_trans (Nat.shiftRight_le ..) ha))]
      split
      · rename_i n e0
        refine (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ha hb => ⟨_, (k r A B e ha hb).2, mk_is ?_, nofun, nofun⟩
        rw [(k r A B e ha hb).1, hb.1, e0, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right ha.2
      · refine (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ha hb => ⟨_, (k r A B e ha hb).2, mk_is ?_, nofun, nofun⟩
        rw [(k r A B e ha hb).1]; exact Nat.le_trans (Nat.shiftRight_le ..) ha.2
    · refine .check' fun g => (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨_, ?_, mk_is (le_top _), nofun, nofun⟩
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at c g
      have l : (den σ b.v).toNat < 64 := by omega
      rw [e, ea, eb, Isa.Op.eval, Nat.min_eq_left (by omega)]; exact sar_bv g.1 g.2 _ l
  · refine .check' fun c => ?_
    rw [Bool.and_eq_true] at c
    have k : ∀ A B, a.Is σ A → b.Is σ B → Op.eval .lt t A B = some (decide (A < B)).toNat := fun A B ha hb => by
      simp only [Op.eval, plain_val c.1 ha.2, plain_val c.2 hb.2, Int.ofNat_lt]
    have g : Good F σ (do pure (mk (← op .ltu a.v b.v) 1)) fun r =>
        (∀ a ∈ nz, den σ a ≠ 0) → ∀ A B, a.Is σ A → b.Is σ B → ∃ n, Op.eval .lt t A B = some n ∧ r.Is Γ σ s (.int n) ∧
          (Edge.Op.lt = .add → n = (A + B) % 2 ^ 64) ∧ (Edge.Op.lt = .mul → n = A * B % 2 ^ 64) := by
      refine (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ha hb => ⟨_, k A B ha hb, ?_, nofun, nofun⟩
      have z : (decide (A < B)).toNat = (den σ r).toNat := by rw [e, Isa.Op.eval, toNat_ofBool, ha.1, hb.1]
      rw [z]; exact mk_is (z ▸ Bool.toNat_le _)
    split
    · rename_i n e0
      refine .cond' (fun l => .pure' fun _ A B ha hb => ⟨_, k A B ha hb, ?_, nofun, nofun⟩) fun _ => g
      have : A < B := by rw [hb.1, e0]; exact Nat.lt_of_le_of_lt ha.2 (Nat.blt_eq ▸ l)
      rw [decide_eq_true this]; rfl
    · exact g
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e _ A B ha hb => ⟨(decide (B < A)).toNat, ?_, ?_, nofun, nofun⟩
    · rw [Bool.and_eq_true] at c
      simp only [Op.eval, plain_val c.1 ha.2, plain_val c.2 hb.2, gt_iff_lt, Int.ofNat_lt]
    · have z : (decide (B < A)).toNat = (den σ r).toNat := by rw [e, Isa.Op.eval, toNat_ofBool, ha.1, hb.1]
      rw [z]; exact mk_is (z ▸ Bool.toNat_le _)
  · refine .check' fun c => .pure' fun _ A B ha hb => ⟨_, rfl, ?_, nofun, nofun⟩
    show _ = _
    rw [hb.1, isZero_den c, ha.1, Bool.bne_false, ← toNat_ne]; rfl
  · refine .check' fun c => .pure' fun _ A B ha hb => ⟨_, rfl, ?_, nofun, nofun⟩
    show _ = _
    rw [hb.1, isZero_den c, ha.1, Bool.bne_true, ← toNat_ne, bne, Bool.not_not]; rfl
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e z A B ha hb => ?_
    simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem] at c
    have := ctz_bv c.1 (z _ c.2) B (den σ (cst 0)) (den σ (.c 0))
    rw [← e, ← ha.1] at this
    exact ⟨_, this.1, mk_is this.2, nofun, nofun⟩
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e z A B ha hb => ?_
    simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem] at c
    have := clz_bv c.1 (z _ c.2) B (den σ (cst 0)) (den σ (.c 0))
    rw [← e, ← ha.1] at this
    exact ⟨_, this.1, mk_is this.2, nofun, nofun⟩
  · exact .fail'

theorem affine_is {o : Edge.Op} {x r : V} {n A R : Nat} (hx : x.Is Γ σ s (.int A)) (hr : r.Is Γ σ s (.int R))
    (ha : o = .add → R = (A + n) % 2 ^ 64) (hm : o = .mul → R = A * n % 2 ^ 64) : (affine o x n r).Is Γ σ s (.int R) := by
  unfold affine
  split
  · rename_i r
    obtain ⟨_, e, hr'⟩ := id hr
    cases e
    have fin : ∀ (a : Num) k c i, a.Is σ i → A = k * i + c →
        (o = .add → (bif Nat.ble (k * a.most + c + n) top then V.ix r a k (c + n) else .w r).Is Γ σ s (.int R)) ∧
        (o = .mul → (bif Nat.ble (n * k * a.most + n * c) top then V.ix r a (n * k) (n * c) else .w r).Is Γ σ s (.int R)) :=
      fun a k c i hi e => by
        have := Nat.mul_le_mul_left k hi.2
        have := Nat.mul_le_mul_left (n * k) hi.2
        have m : A * n = n * k * i + n * c := by rw [e, Nat.mul_comm, Nat.mul_add, Nat.mul_assoc]
        constructor <;> intro z
        · cases b : Nat.ble (k * a.most + c + n) top
          · exact hr
          · have := Nat.le_of_ble_eq_true b
            exact ⟨_, i, rfl, hr', hi, by have := ha z; unfold top at *; omega⟩
        · cases b : Nat.ble (n * k * a.most + n * c) top
          · exact hr
          · have := Nat.le_of_ble_eq_true b
            exact ⟨_, i, rfl, hr', hi, by have := hm z; unfold top at *; omega⟩
    cases x with
    | w a =>
      obtain ⟨_, e, h⟩ := hx
      cases e
      have := fin a 1 0 A h (by omega)
      cases o <;> first | exact this.1 rfl | exact this.2 rfl | exact hr
    | ix a y k c =>
      obtain ⟨_, i, e, _, h, e'⟩ := hx
      cases e
      have := fin y k c i h e'
      cases o <;> first | exact this.1 rfl | exact this.2 rfl | exact hr
    | _ => exact hr
  · exact hr

theorem linOf_is {x : V} {e A} (c : linOf x = some e) (h : x.Is Γ σ s (.int A)) : ((A : Int) - e.eval Γ.nu) % 2 ^ 64 = 0 := by
  unfold linOf at c
  split at c <;> cases c
  · cases (h : Val.int A = _); simp [ProcC.At.eval]
  · obtain ⟨_, e, _, k⟩ := h; cases e; exact k

theorem scale_eval (k : Int) (e : ProcC.At) (ν) : (scale k e).eval ν = k * e.eval ν := by
  obtain ⟨c, t⟩ := e
  simp only [scale, ProcC.At.eval, Int.mul_add, List.map_map]
  congr 1
  induction t with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Function.comp, Int.mul_add, Int.mul_assoc]

theorem linear_is {o t x y r A B n} (hx : x.Is Γ σ s (.int A)) (hy : y.Is Γ σ s (.int B)) (e : Edge.Op.eval o t A B = some n)
    (hr : r.Is Γ σ s (.int n)) : (linear o t x y r).Is Γ σ s (.int n) := by
  unfold linear
  split
  case h_2 => exact hr
  rename_i a p q c1 c2
  cases c : (Nat.beq t.bits 64 && !(p.t.isEmpty && q.t.isEmpty))
  · exact hr
  have ht := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 c).1
  have h1 := linOf_is c1 hx
  have h2 := linOf_is c2 hy
  have vl : ∀ k : Nat, (t.val k - k) % 2 ^ 64 = 0 := fun k => by simp only [Ty.val, ht]; split <;> omega
  have fit : ∀ z, t.fit z = some n → ((n : Int) - z) % 2 ^ 64 = 0 := fun z f => by
    simp only [Ty.fit, Option.ite_none_right_eq_some, Option.some.injEq] at f
    rw [← f.2, Ty.pat, ht]; omega
  have va := vl A
  have vb := vl B
  have mul : ∀ {u w u' w' : Int}, (u - u') % 2 ^ 64 = 0 → (w - w') % 2 ^ 64 = 0 → (u * w - u' * w') % 2 ^ 64 = 0 := fun {u w u' w'} a b => by
    have : u * w - u' * w' = (u - u') * w + u' * (w - w') := by rw [Int.sub_mul, Int.mul_sub]; omega
    rw [this]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero a))
      (Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero b)))
  obtain ⟨_, en, ha⟩ := id hr
  cases en
  simp only [cond_true]
  split
  · have := fit _ e
    exact ⟨n, rfl, ha, by simp only [ProcC.At.eval, List.map_append, List.sum_append] at *; omega⟩
  · have := fit _ e
    have s1 := scale_eval (-1) q Γ.nu
    exact ⟨n, rfl, ha, by simp only [ProcC.At.eval, List.map_append, List.sum_append, scale] at *; omega⟩
  · rename_i z
    have := fit _ e
    have m := mul (u := t.val A) (w := t.val B) (u' := p.eval Γ.nu) (w' := q.eval Γ.nu) (by omega) (by omega)
    have : p.eval Γ.nu = p.c := by simp [ProcC.At.eval, z]
    exact ⟨n, rfl, ha, by rw [scale_eval]; rw [this] at m; omega⟩
  · rename_i z
    have := fit _ e
    have m := mul (u := t.val A) (w := t.val B) (u' := p.eval Γ.nu) (w' := q.eval Γ.nu) (by omega) (by omega)
    rename_i hq
    have : q.eval Γ.nu = q.c := by simp [ProcC.At.eval, hq]
    exact ⟨n, rfl, ha, by rw [scale_eval, Int.mul_comm]; rw [this] at m; omega⟩
  · exact hr

theorem short_is {o t x y r} (e : short o t x y = some r) : Evals Γ σ s o t x y r := by
  have key : ∀ {n c m : Nat}, plain t m = true → n + c ≤ m → Edge.Op.eval .sub t (n + c) n = some c := fun p l => by
    rw [Op.eval, plain_val p l, plain_val p (by omega), ← plain_fit p (Nat.le_trans (Nat.le_add_left ..) l)]
    congr 1; omega
  unfold short at e
  split at e <;> (try simp only [Bool.cond_eq_ite] at e) <;> (repeat' split at e) <;> cases e
  all_goals rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  · rintro X Y ⟨n, i, rfl, h1, h2, rfl⟩ ⟨n', i', rfl, _, h3, rfl⟩
    obtain ⟨⟨⟨⟨rfl, e⟩, rfl⟩, c1⟩, c2⟩ := hc
    obtain rfl : i = i' := by rw [h2.1, h3.1, e]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c1
    exact ⟨_, _, _, rfl, rfl, by rw [← Nat.add_assoc, Nat.add_sub_cancel_left]; exact key c2 (Nat.add_assoc .. ▸ h1.2), rfl⟩
  · rintro X Y ⟨n, i, rfl, h1, h2, rfl⟩ ⟨n', i', rfl, _, h3, rfl⟩
    obtain ⟨⟨⟨⟨rfl, e⟩, rfl⟩, c1⟩, c2⟩ := hc
    obtain rfl : i = i' := by rw [h2.1, h3.1, e]
    exact ⟨_, _, 0, rfl, rfl, by rw [Op.lt_unsigned c2, decide_eq_false (by omega)]; rfl, rfl⟩
  · rintro X Y k ⟨n, i, rfl, h1, -, -⟩
    obtain ⟨⟨rfl, c1⟩, c2⟩ := hc
    have := h1.2
    exact ⟨_, _, 0, k, rfl, by rw [Op.lt_unsigned c2, decide_eq_false (by omega)]; rfl, rfl⟩
  · rintro X Y k ⟨m, i, rfl, h1, -, -⟩
    obtain ⟨⟨⟨rfl, c1⟩, -⟩, c2⟩ := hc
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_trans h1.2 c1)
    have := h1.2
    exact ⟨_, _, d, k, rfl, by rw [hd] at c2 ⊢; exact key c2 (Nat.le_refl _), d, by omega, rfl⟩
  · rintro X Y ⟨n, i, rfl, -, -, rfl⟩ k
    obtain ⟨⟨rfl, c1⟩, c2⟩ := hc
    obtain ⟨d, rfl⟩ := Nat.dvd_of_mod_eq_zero c2
    refine ⟨_, _, _, rfl, k, ?_, rfl⟩
    generalize Nat.log2 _ = j at c1
    rw [Op.eval, c1, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_assoc, Nat.mul_add_mod]
  · rintro X Y ⟨n, i, rfl, -, -, rfl⟩ k
    simp only [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    refine ⟨_, _, _, rfl, k, ?_, rfl⟩
    obtain ⟨rfl | rfl, c1⟩ := hc <;> simp only [Op.eval, bne, beq_false_of_ne (Nat.ne_of_gt (Nat.lt_add_left _ c1))] <;> rfl
  · rintro X Y ⟨n, i, rfl, h1, h2, rfl⟩ ⟨i', rfl, h3⟩
    obtain ⟨⟨⟨rfl, e⟩, rfl⟩, c2⟩ := hc
    obtain rfl : i = i' := by rw [h2.1, h3.1, e]
    exact ⟨_, _, _, rfl, rfl, by rw [Nat.one_mul] at h1 ⊢; exact key c2 h1.2, rfl⟩
  · rintro X Y ⟨n, rfl, h⟩ k
    obtain ⟨rfl, c⟩ := hc
    have := Nat.le_trans h.2 c
    exact ⟨_, _, n, rfl, k, by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl, n, rfl, h⟩

theorem bin_good (nz : List SV) (o : Edge.Op) (t : Ty) (x y : V) : Good F σ (bin nz o t x y) fun r =>
    (∀ a ∈ nz, den σ a ≠ 0) → ∀ X Y, x.Is Γ σ s X → y.Is Γ σ s Y →
      ∃ a b n, X = .int a ∧ Y = .int b ∧ o.eval t a b = some n ∧ r.Is Γ σ s (.int n) := by
  unfold bin
  split
  · exact .some?' fun n e => .pure' fun _ _ _ h k => ⟨_, _, n, h, k, e, rfl⟩
  · rename_i a neg
    refine .cond' (fun c => .pure' fun _ _ _ h k => ⟨_, _, _, h, k, ?_, rfl⟩) fun _ =>
      .cond' (fun c => .pure' fun _ _ _ h k => ⟨_, _, _, h, k, ?_, rfl⟩) fun _ => .fail' <;>
    rw [eq_of_beq c] <;> generalize decide (den σ a ≠ 0) = p <;> cases p <;> cases neg <;> rfl
  · refine (num_good _).bind' fun i => .check' fun c => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at c
    obtain ⟨rfl, g⟩ := c
    refine .cond' (fun l => (op_good _ _ _ _).bind' fun r => .pure' fun e h _ X Y hx ⟨j, hj, ey⟩ => ?_) fun _ =>
      .check' fun c => .pure' fun _ _ X Y hx ⟨j, hj, ey⟩ => ?_
    · obtain ⟨A, rfl, ha⟩ := h _ _ _ hx
      have := Nat.lt_of_le_of_lt ha.2 (Nat.blt_eq ▸ l)
      have z : (decide (A < j)).toNat = (den σ r).toNat := by rw [e, Isa.Op.eval, toNat_ofBool, ← ha.1, ← hj.1]
      refine ⟨_, _, _, rfl, ey, (Op.lt_unsigned g).trans ?_, mk_is (z ▸ Bool.toNat_le _)⟩
      rw [← z]; congr 2; simp only [decide_eq_decide]; omega
    · rw [eq_of_beq c] at hx
      exact ⟨_, _, 0, hx, ey, by rw [Op.lt_unsigned g, decide_eq_false (by omega)]; rfl, rfl⟩
  · refine .cond' (fun c => .pure' fun _ _ _ ⟨i, l, h⟩ k => ⟨_, _, 0, h, k, ?_, rfl⟩) fun _ => .fail'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Nat.ble_eq] at c
    rw [c.1.1, Op.lt_unsigned c.1.2, decide_eq_false (by omega)]; rfl
  · refine .cond' (fun c => .pure' fun _ _ _ ⟨i, hi, l, h⟩ ⟨j, hj, l', k⟩ => ⟨_, _, _, h, k, ?_, rfl⟩) fun _ => .fail'
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq] at c
    obtain ⟨⟨⟨⟨rfl, e⟩, rfl⟩, c1⟩, c2⟩ := c
    have : i = j := by rw [hi.1, hj.1, e]
    subst this
    rw [Op.eval, plain_val c2 (Nat.sub_le ..), plain_val c2 (by omega), ← plain_fit c2 (Nat.sub_le ..)]
    congr 1; omega
  split
  · exact .pure' fun _ => short_is ‹_›
  refine .cond' (fun c => (bin128_good o (Nat.eq_of_beq_eq_true c) x y).mono fun _ h _ => h) fun _ => .check' fun c => ?_
  refine (num_good x).bind' fun a => (num_good y).bind' fun b =>
    (bin64_good (Γ := Γ) (s := s) nz o (Nat.le_of_ble_eq_true c) a b).bind' fun r => ?_
  have all : ∀ {r' : V}, (∀ A B n, x.Is Γ σ s (.int A) → y.Is Γ σ s (.int B) → o.eval t A B = some n → r.Is Γ σ s (.int n) →
      (o = .add → n = (A + B) % 2 ^ 64) → (o = .mul → n = A * B % 2 ^ 64) → r'.Is Γ σ s (.int n)) → Good F σ (pure r') fun r' =>
      ((∀ a ∈ nz, den σ a ≠ 0) → ∀ A B, a.Is σ A → b.Is σ B → ∃ n, o.eval t A B = some n ∧ r.Is Γ σ s (.int n) ∧
        (o = .add → n = (A + B) % 2 ^ 64) ∧ (o = .mul → n = A * B % 2 ^ 64)) →
      (∀ Γ s x, y.Is Γ σ s x → ∃ n, x = .int n ∧ b.Is σ n) → (∀ Γ s z, x.Is Γ σ s z → ∃ n, z = .int n ∧ a.Is σ n) →
      (∀ a ∈ nz, den σ a ≠ 0) → ∀ X Y, x.Is Γ σ s X → y.Is Γ σ s Y →
        ∃ a b n, X = .int a ∧ Y = .int b ∧ o.eval t a b = some n ∧ r'.Is Γ σ s (.int n) := fun k =>
    .pure' fun h hy hx z X Y ex ey => by
      obtain ⟨A, rfl, ha⟩ := hx _ _ _ ex
      obtain ⟨B, rfl, hb⟩ := hy _ _ _ ey
      obtain ⟨n, e, h1, h2, h3⟩ := h z A B ha hb
      exact ⟨A, B, n, rfl, rfl, e, k A B n ex ey e h1 h2 h3⟩
  split
  · exact all fun A B n hx hy e hr ha hm => linear_is hx hy e (by cases (hy : Val.int B = _); exact affine_is hx hr ha hm)
  · exact all fun A B n hx hy e hr ha hm => linear_is hx hy e (by
      cases (hx : Val.int A = _); exact affine_is hy hr (Nat.add_comm .. ▸ ha) (Nat.mul_comm .. ▸ hm))
  · exact all fun _ _ _ hx hy e hr _ _ => linear_is hx hy e hr

theorem ext_nat (x y z : W) (n : Nat) : (Isa.Op.eval (.ext 0 n) x y z).toNat = x.toNat % 2 ^ n := by
  simp only [Isa.Op.eval, W.ext, Nat.shiftRight_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt)

theorem ext_is {r a : SV} {n k : Nat} {z : W} (e : den σ r = Isa.Op.eval (.ext 0 n) (den σ a) (den σ (cst 0)) z) :
    (mk r (2 ^ n - 1) k).Is Γ σ s (.int ((den σ a).toNat % 2 ^ n)) := by
  have := ext_nat (den σ a) (den σ (cst 0)) z n
  rw [← e] at this
  rw [← this]
  exact mk_is (by have := Nat.mod_lt (den σ a).toNat (Nat.two_pow_pos n); omega)

theorem cast_good (t u : Ty) (x : V) : Good F σ (cast t u x) fun r => ∀ X, x.Is Γ σ s X →
    ∃ a, X = .int a ∧ r.Is Γ σ s (.int (u.pat (t.val a))) := by
  unfold cast
  split
  · exact .pure' fun _ h => ⟨_, h, rfl⟩
  · rename_i a neg
    refine .check' fun c => .pure' fun _ h => ⟨_, h, ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq] at c
    have := Nat.pow_le_pow_right (n := 2) (by decide) c.2
    have l := Bool.toNat_le (decide (den σ a ≠ 0) != neg)
    rw [plain_val c.1 l, Ty.pat_nat, Nat.mod_eq_of_lt (by omega)]; rfl
  · rename_i lo hi
    refine .check' fun c => .cond' (fun e => .pure' fun _ ⟨n, i, h, h1, h2⟩ => ⟨_, h, n, i, ?_, h1, h2⟩) fun _ => .check' fun l => ?_
    · have := h1.1 ▸ (den σ _).isLt
      have := h2.1 ▸ (den σ _).isLt
      rw [Nat.beq_eq] at c e
      rw [pat_val (by omega), e, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.beq_eq] at c
    rw [Nat.ble_eq] at l
    refine .cond' (fun e => .pure' fun _ ⟨n, i, h, h1, _⟩ => ⟨_, h, ?_⟩) fun _ =>
      (op_good _ _ _ _).bind' fun r => .pure' fun e _ ⟨n, i, h, h1, _⟩ => ⟨_, h, ?_⟩
    · have := h1.1 ▸ (den σ _).isLt
      rw [pat_val (by omega), Nat.eq_of_beq_eq_true e, show (n + 2 ^ 64 * i) % 2 ^ 64 = n by omega]
      exact ofNum_is h1
    · obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le l
      rw [pat_val (by omega), ed, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left, h1.1]
      exact ext_is e
  refine (num_good x).bind' fun a => .cond' (fun c => .pure' fun h X e => ?_) fun _ => .cond' (fun c => ?_) fun _ => ?_
  · obtain ⟨n, rfl, k⟩ := h _ _ _ e
    simp only [Bool.and_eq_true, Nat.blt_eq] at c
    refine ⟨n, rfl, ?_⟩
    rwa [plain_val c.1 k.2, Ty.pat_nat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k.2 c.2)]
  · simp only [Bool.and_eq_true, Nat.ble_eq] at c
    refine .cond' (fun l => .pure' fun h X e => ?_) fun _ => (op_good _ _ _ _).bind' fun r => .pure' fun e' h X e => ?_ <;>
      obtain ⟨n, rfl, k⟩ := h _ _ _ e <;> refine ⟨n, rfl, ?_⟩
    · rwa [pat_val c.1, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k.2 (Nat.blt_eq ▸ l))]
    · rw [pat_val c.1, k.1]; exact ext_is e'
  · refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e' h X e => ?_
    obtain ⟨n, rfl, k⟩ := h _ _ _ e
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    refine ⟨n, rfl, ?_⟩
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) a.v r
    rw [e'] at this
    rw [k.1, val_signed c.1.1 c.1.2, pat_eq c.2]
    exact (congrArg (fun x : C.U128 => V.Is Γ σ s _ (.int x.toNat)) (C.sext_ok _)).mpr this

theorem seen_good (ew : Nat) (a : Num) : Good F σ (seen ew a) fun r => ∀ n, a.Is σ n → n < 256 ^ ew → r.Is Γ σ s (.int n) := by
  refine .cond' (fun _ => (op_good _ _ _ _).bind' fun r => .pure' fun e n h l => ?_) fun _ => .pure' fun _ h _ => ofNum_is h
  have k : (den σ r).toNat = n := by rw [e, ext_nat, ← h.1, Nat.pow_mul]; exact Nat.mod_eq_of_lt l
  rw [← k]
  exact mk_is (by have := h.2; omega)

theorem below_good (x : Num) (count : Nat) : Good F σ (below x count) fun r => den σ r.2 = 0 → ∀ n, x.Is σ n →
    r.1.Is σ n ∧ r.1.most < count := by
  refine .check' fun c => (op_good _ _ _ _).bind' fun r => .pure' fun e z n h => ?_
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at c
  have := congrArg BitVec.toNat (e.symm.trans z)
  rw [Isa.Op.eval, toNat_ofBool, den_cst (by omega), ← h.1] at this
  have l : ¬count - 1 < n := fun l => by rw [decide_eq_true l] at this; cases this
  have := h.2
  exact ⟨⟨h.1, by dsimp only; omega⟩, by dsimp only; omega⟩

/-- The reference of a pointer. -/
def V.ref : V → Option Ref
  | .ptr r .. | .row r .. => some r
  | _ => none

theorem Ctx.At.move {r lo hi off ex p} (h : Γ.At r lo hi off ex p) {o o' : Nat} (e : o' = Γ.offOf r + o) :
    Γ.At r lo hi o ex { p with off := o' } := ⟨h.1, e, h.2.2⟩

theorem step_good (size : Int) (t : Ty) (p i : V) : Good F σ (step size t p i) fun r => den σ r.2 = 0 →
    (∀ f, p.ref = some f → s.Live f) → ∀ X Y, p.Is Γ σ s X → i.Is Γ σ s Y →
      ∃ q k, X = .ptr q ∧ Y = .int k ∧ (q.lo : Int) ≤ q.off + size * t.val k ∧ q.off + size * t.val k ≤ q.hi ∧
        r.1.Is Γ σ s (.ptr { q with off := (q.off + size * t.val k).toNat }) := by
  unfold step
  split
  · refine .cond' (fun c => .pure' fun _ l X Y hp hi => ?_) fun _ => .fail'
    obtain ⟨q, rfl, a⟩ := hp.2 (l _ rfl)
    have c := of_decide_eq_true c
    have ⟨_, _, _, _, _⟩ := a
    exact ⟨q, _, rfl, hi, by omega, by omega, hp.1, fun _ => ⟨_, rfl, a.move (by omega)⟩⟩
  · rename_i r lo hi x k c ex mov n
    refine .cond' (fun c => .pure' fun _ l X Y hp hi => ?_) fun _ => .fail'
    obtain ⟨q, j, rfl, hj, a⟩ := hp.2 (l _ rfl)
    have c := of_decide_eq_true c
    have ⟨_, _, _, _, _⟩ := a
    have := Nat.mul_le_mul_left k hj.2
    refine ⟨q, _, rfl, hi, ?_, ?_, hp.1, fun _ => ⟨_, j, rfl, hj, a.move (by omega)⟩⟩ <;>
      cases mov <;> simp only [cond_true, cond_false, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  · rename_i r lo hi off ex _
    refine (num_good i).bind' fun a => ?_
    have main : ∀ (x : Num) k c, (∀ Y A, i.Is Γ σ s Y → Y = .int A → a.Is σ A → ∃ j, x.Is σ j ∧ off + size.toNat * A = k * j + c) →
        Good F σ (do
          check (decide (0 < size) && Nat.blt 0 k && Nat.ble lo c)
          bif Nat.ble (c + k * x.most) hi then do check (plain t a.most); pure (V.row r lo hi x k c ex false, cst 0)
          else do
            check (Nat.ble (c + size.toNat) hi && Nat.beq t.bits 64 && Nat.blt hi (2 ^ 63))
            let y ← below x ((hi - c - size.toNat) / k + 1)
            pure (V.row r lo hi y.1 k c ex false, y.2)) fun u =>
          (∀ Γ s x, i.Is Γ σ s x → ∃ n, x = .int n ∧ a.Is σ n) → den σ u.2 = 0 →
          (∀ f, (V.ptr r lo hi off ex).ref = some f → s.Live f) → ∀ X Y, (V.ptr r lo hi off ex).Is Γ σ s X → i.Is Γ σ s Y →
          ∃ q k, X = .ptr q ∧ Y = .int k ∧ (q.lo : Int) ≤ q.off + size * t.val k ∧ q.off + size * t.val k ≤ q.hi ∧
            u.1.Is Γ σ s (.ptr { q with off := (q.off + size * t.val k).toNat }) := fun x k c lin => by
      refine .check' fun c0 => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at c0
      obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt c0.1.1)
      rw [Int.toNat_natCast] at *
      have fin : ∀ (y : Num) q A j, s.Known r → Γ.At r lo hi off ex q → t.val A = A → y.Is σ j → off + e * A = k * j + c → k * j + c ≤ hi →
          (q.lo : Int) ≤ q.off + e * t.val A ∧ q.off + e * t.val A ≤ q.hi ∧
            (V.row r lo hi y k c ex false).Is Γ σ s (.ptr { q with off := (q.off + e * t.val A).toNat }) :=
        fun y q A j kn a v hy l1 l2 => by
          have ⟨_, _, _, _, _⟩ := a
          rw [v, ← Int.natCast_mul]
          exact ⟨by omega, by omega, kn, fun _ => ⟨_, j, rfl, hy, a.move (by omega)⟩⟩
      refine .cond' (fun c1 => .check' fun c2 => .pure' fun h _ l X Y hp hi => ?_) fun _ => .check' fun c2 =>
        (below_good _ _).bind' fun y => .pure' fun hy h z l X Y hp hi => ?_ <;>
        obtain ⟨q, rfl, a'⟩ := hp.2 (l _ rfl) <;> obtain ⟨A, rfl, hA⟩ := h _ _ _ hi <;> obtain ⟨j, hj, ej⟩ := lin _ A hi rfl hA <;>
        refine ⟨q, A, rfl, rfl, ?_⟩
      · have := Nat.mul_le_mul_left k hj.2
        exact fin x q A j hp.1 a' (plain_val c2 hA.2) hj ej (by rw [Nat.ble_eq] at c1; omega)
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at c2
        obtain ⟨h1, h2⟩ := hy z j hj
        have := Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt h1.2 h2))) (Nat.mul_div_le ..)
        have := Nat.le_mul_of_pos_left A (show 0 < e by omega)
        exact fin y.1 q A j hp.1 a' (Ty.val_small (by rw [c2.1.2]; omega)) h1 ej (by omega)
    split
    · refine main _ _ _ fun Y A ⟨n, j, e1, _, hj, e2⟩ e3 _ => ⟨j, hj, ?_⟩
      cases e3.symm.trans e1
      rw [e2, Nat.mul_add, Nat.mul_assoc]; omega
    · exact main _ _ _ fun Y A _ _ h => ⟨A, h, Nat.add_comm ..⟩
  · exact .fail'

theorem narrow_is {p k r : V} (e : narrow p k = some r) (l : ∀ f, p.ref = some f → s.Live f) {X Y}
    (hp : p.Is Γ σ s X) (hk : k.Is Γ σ s Y) : ∃ q n, X = .ptr q ∧ Y = .int n ∧ q.lo ≤ q.off ∧ q.off + n ≤ q.hi ∧
      r.Is Γ σ s (.ptr { q with lo := q.off, hi := q.off + n }) := by
  unfold narrow at e
  split at e
  · rw [Bool.cond_eq_ite] at e
    split at e <;> cases e
    rename_i c
    simp only [Bool.and_eq_true, Nat.ble_eq] at c
    obtain ⟨q, rfl, a, b, _, _, _, g⟩ := hp.2 (l _ rfl)
    exact ⟨q, _, rfl, hk, by omega, by omega, hp.1, fun _ =>
      ⟨_, rfl, a, b, Nat.le_of_eq b, by dsimp only; omega, .inl (by dsimp only; omega), g⟩⟩
  · rename_i r lo hi x k c ex mov n
    rw [Bool.cond_eq_ite] at e
    split at e <;> cases e
    rename_i c
    simp only [Bool.and_eq_true, Nat.ble_eq] at c
    obtain ⟨q, j, rfl, hj, a, b, _, _, _, g⟩ := hp.2 (l _ rfl)
    have := Nat.mul_le_mul_left k hj.2
    refine ⟨q, _, rfl, hk, ?_, ?_, hp.1, fun _ => ⟨_, j, rfl, hj, a, b, ?_, ?_, .inl ?_, g⟩⟩ <;>
      cases mov <;> simp only [cond_true, cond_false, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  · cases e

theorem span_is {p r : V} (e : span p = some r) (l : ∀ f, p.ref = some f → s.Live f) {X} (hp : p.Is Γ σ s X) :
    ∃ q, X = .ptr q ∧ r.Is Γ σ s (.int (q.hi - q.off)) := by
  unfold span at e
  split at e
  · rename_i ex
    cases e
    obtain ⟨q, rfl, _, _, _, _, h, _⟩ := hp.2 (l _ rfl)
    refine ⟨q, rfl, ?_⟩
    cases ex
    · exact ⟨_, by omega, rfl⟩
    · exact congrArg Val.int (by simp only [Bool.true_eq_false, false_and, or_false] at h; omega)
  · rename_i x k c mov
    obtain ⟨q, j, rfl, hj, _, _, _, _, h, _⟩ := hp.2 (l _ rfl)
    refine ⟨q, rfl, ?_⟩
    have := Nat.mul_le_mul_left k hj.2
    cases mov <;> simp only [cond_true, cond_false, Bool.false_eq_true, Bool.true_eq_false, false_and, or_false, ite_true, ite_false] at *
    · rw [Bool.cond_eq_ite] at e
      split at e <;> cases e
      rename_i c
      rw [Nat.ble_eq] at c
      exact ⟨j, hj, by omega, congrArg Val.int (by omega)⟩
    · cases e
      exact congrArg Val.int (by omega)
  · cases e

theorem cond_inl {v : V} {c : Bool} (e : cond v = some (.inl c)) {X} (h : v.Is Γ σ s X) : X.truth = some c := by
  cases v <;> cases e
  cases (h : X = _); rfl
theorem cond_inr {v : V} {a : SV} {neg : Bool} (e : cond v = some (.inr (a, neg))) {X} (h : v.Is Γ σ s X) :
    X.truth = some (decide (den σ a ≠ 0) != neg) := by
  cases v <;> cases e
  · obtain ⟨n, rfl, k⟩ := h
    rw [k.1, Bool.bne_false, ← toNat_ne]; rfl
  · obtain ⟨n, _, rfl, k, _⟩ := h
    rw [k.1, Bool.bne_false, ← toNat_ne]; rfl
  · cases (h : X = _)
    generalize (decide (den σ a ≠ 0) != neg) = p
    cases p <;> rfl
  · obtain ⟨n, rfl, k, _⟩ := h
    rw [k.1, Bool.bne_false, ← toNat_ne]; rfl

theorem mergeNum_good (c : SV) (a b : Num) : Good F σ (mergeNum c a b) fun r => ∀ n,
    (if den σ c ≠ 0 then a else b).Is σ n → r.Is σ n := by
  refine .cond' (fun e => .pure' fun n h => ?_) fun _ => (op_good _ _ _ _).bind' fun r => .pure' fun e n h => ?_
  · split at h
    · exact ⟨h.1, Nat.le_trans h.2 (Nat.le_max_left ..)⟩
    · exact ⟨eq_of_beq e ▸ h.1, Nat.le_trans h.2 (Nat.le_max_right ..)⟩
  · rw [ev_mux] at e
    split at h <;> rename_i z
    · rw [if_pos z] at e; exact ⟨e ▸ h.1, Nat.le_trans h.2 (Nat.le_max_left ..)⟩
    · rw [if_neg z] at e; exact ⟨e ▸ h.1, Nat.le_trans h.2 (Nat.le_max_right ..)⟩

theorem mergeV_good (c : SV) (a b : V) : Good F σ (mergeV c a b) fun r => ∀ Γ s x,
    (if den σ c ≠ 0 then a else b).Is Γ σ s x → r.Is Γ σ s x := by
  refine .cond' (fun e => .pure' fun _ _ _ h => ?_) fun _ => .cond' (fun _ => ?_) fun _ => .cond' (fun _ => ?_) fun _ =>
    .pure' fun _ _ _ _ => trivial
  · rwa [← eq_of_beq e, ite_self] at h
  · refine (num_good a).bind' fun p => (num_good b).bind' fun q => (mergeNum_good c p q).bind' fun r => .pure' fun k hb ha _ _ _ h => ?_
    split at h <;> rename_i z
    · obtain ⟨n, rfl, h⟩ := ha _ _ _ h
      exact ofNum_is (k n (by rwa [if_pos z]))
    · obtain ⟨n, rfl, h⟩ := hb _ _ _ h
      exact ofNum_is (k n (by rwa [if_neg z]))
  · refine (wide_pair a).bind' fun ⟨p, q⟩ => (wide_pair b).bind' fun ⟨p', q'⟩ => (op_good _ _ _ _).bind' fun u => (op_good _ _ _ _).bind' fun v =>
      .pure' fun e2 e1 hb ha Γ s _ h => ?_
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) u v
    rw [e1, e2, ev_mux, ev_mux] at this
    split at h <;> rename_i z
    · rw [if_pos z, if_pos z] at this; rwa [ha _ _ _ h]
    · rw [if_neg z, if_neg z] at this; rwa [hb _ _ _ h]

theorem mergeE_good (c : SV) (a b : V) : Good F σ (mergeE c a b) fun r => ∀ Γ s x,
    (if den σ c ≠ 0 then a else b).Is Γ σ s x → r.Is Γ σ s x := by
  unfold mergeE
  split
  case h_2 => exact mergeV_good c _ _
  rename_i n a
  refine (op_good _ _ _ _).bind' fun u => (same_good _ _).bind' fun q =>
    .cond' (fun z => .pure' fun e2 e1 _ _ _ h => ?_) fun _ => (mergeV_good c _ _).mono fun _ h _ _ => h
  rw [Bool.and_eq_true] at z
  rw [e2 z.1, e1, Isa.Op.eval, den_cst (Nat.le_of_ble_eq_true z.2)] at h
  by_cases l : n < (den σ a.v).toNat
  · rw [decide_eq_true l, if_pos (by decide)] at h
    exact ⟨_, top_is .., h.trans (congrArg _ (by omega))⟩
  · rw [decide_eq_false l, if_neg (by decide)] at h
    obtain ⟨i, rfl, k⟩ := h
    exact ⟨i, ⟨k.1, k.1 ▸ le_top _⟩, congrArg _ (by have := k.1; omega)⟩

end NistP.Edge.Sym
