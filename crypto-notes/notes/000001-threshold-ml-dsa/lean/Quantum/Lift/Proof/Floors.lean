import Quantum.Lift.Statement.Floors
/-! # The counts are met exactly -/
noncomputable section
namespace Quantum.Floors
open Classical Common Common.KeyOnly Matrix
variable {I J Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem mass_ground : mass ground = 1 := by
  unfold mass ground
  rw [Finset.sum_eq_single (fun _ => (), 0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
theorem caps_layers {f f' : Prog Q R (ZMod 2)} {t : Tree two Q R α} {o ok q d h} :
    (Tree.layer {0, 1} (fun _ => f) (.act 0 (fun _ => 1) fun _ => .layer {0} (fun _ => f') t) : Tree two Q R α).Caps o ok q d h ↔
      ok f ∧ ok f' ∧ 3 ≤ q ∧ 2 ≤ d ∧ t.Caps o ok (q - 3) (d - 2) h := by
  have two : ({0, 1} : Finset (Fin 2)).card = 2 := rfl
  have e : q - 2 - 1 = q - 3 ∧ d - 1 - 1 = d - 2 := ⟨rfl, rfl⟩
  simp only [Tree.Caps, forall_const, Finset.card_singleton, two, e]
  refine ⟨fun ⟨a, b, c, _, a', b', c', r⟩ => ⟨a, a', by omega, by omega, r⟩, fun ⟨a, a', b, c, r⟩ =>
    ⟨a, by omega, by omega, ?_, a', by omega, by omega, r⟩⟩
  simp only [conjTranspose_one, Matrix.mul_one]
  exact (Fin.sum_univ_one _).trans (by congr; exact Subsingleton.elim _ _)
theorem caps_twice {f : Prog Q R (ZMod 2)} {a : α} {i : I} {o ok q d h} : ((twice f a).tree i).Caps o ok q d h ↔ ok f ∧ 3 ≤ q ∧ 2 ≤ d :=
  caps_layers.trans ⟨fun ⟨a, _, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, a, b, c, trivial⟩⟩
theorem meets_mixed {f o ok q d h} : (mixed f).Meets o ok q d h ↔ ok f ∧ 3 ≤ q ∧ 2 ≤ d ∧ (o false).toNat + 2 * (o true).toNat ≤ h := by
  have u := PMF.mem_support_uniformOfFintype (α := Bool)
  refine ⟨fun h => ?_, fun ⟨a, b, c, e⟩ => ⟨mass_ground, fun i z _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ?_⟩⟩⟩⟩
  · obtain ⟨a, b⟩ := h.2 () true (u _)
    obtain ⟨c, e⟩ := b 0
    obtain ⟨g, k⟩ := e 0
    have := caps_twice.1 (k 0)
    exact ⟨this.1, this.2.1, this.2.2, by omega⟩
  · cases z
    · exact caps_twice.2 ⟨a, b, c⟩
    · exact ⟨by omega, fun _ => caps_twice.2 ⟨a, b, c⟩⟩
theorem leaves_all {P : β → Prop} (h : ∀ b, P b) : ∀ p : Prog Q R β, Leaves P p
  | .ret b => h b | .draw _ k => fun b => leaves_all h (k b) | .ask _ k => fun r => leaves_all h (k r)
theorem live_twice {f : Prog Q R (ZMod 2)} {a : α} {i : I} {c ψ n} : ((twice f a).tree i).Live c ψ n :=
  leaves_all (fun _ _ _ => leaves_all (fun _ => trivial) _) _
theorem exact : Exact := fun j q d h => by
  intro one both
  have p₁ (o : Bool → Bool) (j) : Law.Plain o one j ↔ o true ∧ 1 ≤ j := ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ => trivial⟩⟩
  have p₂ (o : Bool → Bool) (j) : Law.Plain o both j ↔ o true ∧ 2 ≤ j :=
    ⟨fun h => ⟨h.1, by have := (h.2.2 0).2.1; omega⟩, fun h => ⟨h.1, by omega, fun _ => ⟨h.1, by omega, fun _ => trivial⟩⟩⟩
  have o₁ : Once id (fun _ r => r) one := ⟨true, rfl, rfl⟩
  have o₂ : ¬ Once id (fun _ r => r) both := fun ⟨x, hx, e⟩ => by
    obtain rfl : x = true := hx
    exact nomatch congrFun (eq_of_heq (Prog.ask.inj e).2) 0
  have k₂ : ¬ Known id (fun _ r => r) both := fun h => h.elim o₂ fun ⟨_, e⟩ => nomatch e
  have live : ((mixed one).tree ()).Live id (mixed one).start h ↔ 2 ≤ h := by
    refine ⟨fun l => ?_, fun e z _ => ⟨Nat.zero_le _, fun _ => ⟨le_trans one_le_two e, fun _ => ?_⟩⟩⟩
    · have : 1 ≤ h - 0 - 1 := (((l true (PMF.mem_support_uniformOfFintype _)).2 0).2 0).1
      omega
    · cases z
      · exact live_twice
      · exact ⟨show 1 ≤ h - 0 - 1 by omega, fun _ => live_twice⟩
  refine ⟨meets_mixed.trans ?_, meets_mixed.trans ?_, meets_mixed.trans ?_, fun h => o₂ (meets_mixed.1 h).1, fun h => k₂ (meets_mixed.1 h).1,
    ?_, meets_mixed.trans ?_, fun h => absurd ((p₂ _ _).1 (meets_mixed.1 h).1).2 (by decide)⟩
  · exact and_congr ((p₁ id j).trans (and_iff_right rfl)) Iff.rfl
  · exact and_congr ((p₂ id j).trans (and_iff_right rfl)) Iff.rfl
  · exact and_iff_right o₁
  · exact ⟨fun ⟨m, l⟩ => let ⟨a, b, c, _⟩ := meets_mixed.1 m; ⟨((p₁ id j).1 a).2, b, c, live.1 (l ())⟩,
      fun ⟨a, b, c, l⟩ => ⟨meets_mixed.2 ⟨(p₁ id j).2 ⟨rfl, a⟩, b, c, le_rfl⟩, fun _ => live.2 l⟩⟩
  · exact and_iff_right ((p₁ _ 1).2 ⟨rfl, le_rfl⟩)
theorem caps_some [∀ y, Nonempty (RG y)] {k : β → Tree S G RG α} {o ok q d} : ∀ {p : Prog G RG β} {n},
    (after p k).Caps o ok q d n → ∃ b m, (k b).Caps o ok q d m
  | .ret b, n, h => ⟨b, n, h⟩
  | .draw l _, _, h => caps_some (h _ l.support_nonempty.some_mem)
  | .ask _ _, _, h => caps_some (h.2 (Classical.arbitrary _))
theorem cut_some [∀ y, Nonempty (RG y)] {k : β → Tree S G RG α} {c o ok q d a} : ∀ {p : Prog G RG β} {n m}, Law.Calls c p n →
    ((after p k).cut c a n).Caps o ok q d m → ∃ b n m, ((k b).cut c a n).Caps o ok q d m
  | .ret b, n, m, _, h => ⟨b, n, m, h⟩
  | .draw l _, _, _, u, h => cut_some (u _ l.support_nonempty.some_mem) (h _ l.support_nonempty.some_mem)
  | .ask x _, n, _, u, h => by
    simp only [after, Tree.cut] at h
    have := u.1
    have := u.2 (Classical.arbitrary _)
    cases hx : c x <;> simp only [hx, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at *
    · exact cut_some this (h.2 _)
    · rw [if_neg (by omega)] at h
      exact cut_some this (h.2 _)
theorem lifts_floor [Nonempty J] [∀ y, Nonempty (RG y)] {f} {a : α} {F : (I → Prog Q R α) → J → Prog G RG β} {c ok q d n}
    (h : Lifts F (twice f a) c ok q d n) : 3 ≤ q ∧ 2 ≤ d :=
  let ⟨_, _, w, _⟩ := h; let ⟨_, _, h⟩ := caps_some (w.1.2 (Classical.arbitrary J)); let h := caps_layers.1 h; ⟨h.2.2.1, h.2.2.2.1⟩
theorem kept : Kept := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lifts_floor, fun _ _ _ _ _ _ _ _ h => lifts_floor h.1, ?_⟩
  intro I P Q α RP R _ Γ _ _ F c f a enc q d n N first h
  have : ∀ y, Nonempty (Two R (fun _ : Bytes => Option Γ.Sig) y) := fun | .inl _ => inferInstance | .inr _ => ⟨none⟩
  obtain ⟨_, _, _, h⟩ := cut_some (first (Classical.arbitrary _)) ((h.2 (Classical.arbitrary _)).1.2 _)
  have h := caps_layers.1 h
  exact ⟨h.2.2.1, h.2.2.2.1⟩
theorem serve_on (p : Prog Q R α) : (p.serve (fun x s => (·, s) <$> call x) ()).bind (fun r => .ret r.1) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- The first step of the code: k calls. -/
def lead : ℕ → Prog Bool Bit (Unit × Unit) | 0 => .ret ((), ()) | k + 1 => .ask true fun _ => lead k
theorem lead_run (p : Unit → Prog Bool Bit Unit) {g} (e : g ((), ()) = p ()) : ∀ k, (lead k).bind g = late k p ()
  | 0 => e | k + 1 => congrArg _ (funext fun _ => lead_run p e k)
theorem lead_tree {t : Tree two Bool Bit Unit} {ψ ok q d} (c : t.Caps (fun _ => false) ok q d 0) (l : ∀ n, t.Live id ψ n) : ∀ k,
    (after (lead k) fun _ => t).Caps (fun _ => false) ok q d 0 ∧ (∀ n, k ≤ n → (after (lead k) fun _ => t).Live id ψ n) ∧
      (after (lead k) fun _ => t).shadow ψ = late k (fun _ => t.shadow ψ) ()
  | 0 => ⟨c, fun n _ => l n, rfl⟩
  | k + 1 => let ⟨a, b, e⟩ := lead_tree c l k
    ⟨⟨le_rfl, fun _ => a⟩, fun _ h => ⟨le_trans (Nat.le_add_left 1 k) h, fun _ => b _ (Nat.le_sub_one_of_lt h)⟩, congrArg _ (funext fun _ => e)⟩
theorem own_calls {t : β → Tree two Bool Bit Unit} {ψ} {g : β → Prog Bool Bit Unit} (hg : ∀ b, ∃ k, g b = .draw (.pure ()) k) :
    ∀ k (p : Prog Bool Bit β) n, late k (fun _ => .draw (.pure ()) .ret) () = p.bind g → (after p t).Live id ψ n → k ≤ n
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, .ret b, _, e, _ => by obtain ⟨_, e'⟩ := hg b; exact nomatch e.trans e'
  | _ + 1, .draw .., _, e, _ => nomatch e
  | k + 1, .ask x f, n, e, h => by
    obtain ⟨rfl, e⟩ := Prog.ask.inj e
    have := own_calls hg k (f 0) _ (congrFun (eq_of_heq e) 0) (h.2 0)
    have : 1 ≤ n := h.1
    change k ≤ n - 1 at *
    omega
theorem own : Own := fun k n => by
  refine ⟨fun ⟨c, e, w, _⟩ => own_calls (fun _ => ⟨_, rfl⟩) k _ n (e _ ()) (w.2 ()), fun h => ?_⟩
  · obtain ⟨a, b, e⟩ := lead_tree (ψ := ground) ((caps_twice (R := Bit) (f := call true) (a := ()) (i := ()) (ok := (Law.Plain id · 1))).2
      ⟨show Law.Plain (R := Bit) id (.ask true .ret) 1 from ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl⟩) (fun _ => live_twice) k
    exact ⟨⟨Unit, fun _ => lead k, fun x s => (·, s) <$> call x, fun a _ => pure a⟩, fun p _ => (lead_run p (serve_on _) k).symm,
      ⟨⟨mass_ground, fun _ => a⟩, fun _ => b n h⟩, fun _ σ g s => congrArg (lawWith g · s) e.symm⟩
theorem root_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
set_option exponentiation.threshold 1024 in
theorem sizes : Sizes := by
  have main : let v := Gains.quantum (2 ^ 128) (2 ^ 64) (2 ^ 128); let n := 2 ^ 80
      v.hideX 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 95 ∧ v.hideE 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 255 ∧ v.search 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 189 ∧
      v.freshX 1 n (2 ^ 64) (1 / 2 ^ 512) ≤ 1 / 2 ^ 159 ∧ v.freshE 1 n (2 ^ 64) (1 / 2 ^ 512) ≤ 1 / 2 ^ 318 ∧ v.factor 1 n (2 ^ 512) ≤ 1 / 2 ^ 121 := by
    simp only [Gains.quantum, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have a : √((1 : ℝ) * 2 ^ 64 * 2 ^ 128 * (1 / 2 ^ 384)) ≤ 1 / 2 ^ 96 := root_le (by positivity) (by norm_num)
    have b : √(((2 : ℝ) ^ 80 + 1 * 2 ^ 128) * (1 / 2 ^ 384)) ≤ 1 / 2 ^ 127 := root_le (by positivity) (by norm_num)
    have p : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    refine ⟨by linarith [show (1 : ℝ) / 2 ^ 95 = 2 * (1 / 2 ^ 96) by norm_num], by norm_num, ?_, root_le (by positivity) (by norm_num), by norm_num, ?_⟩
    · refine (pow_le_pow_left₀ (by positivity) (add_le_add b (mul_le_mul_of_nonneg_left a zero_le_two)) 2).trans ?_
      norm_num
    · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p (by positivity)) (by positivity)).trans ?_
      norm_num
  intro v hv
  rcases List.mem_pair.1 hv with rfl | rfl <;> exact main
set_option exponentiation.threshold 1024 in
theorem classicalSizes : ClassicalSizes := by
  simp only [ClassicalSizes, Gains.counted]
  push_cast
  norm_num
end Quantum.Floors
