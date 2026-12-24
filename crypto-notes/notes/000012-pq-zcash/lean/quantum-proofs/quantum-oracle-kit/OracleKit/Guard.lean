import OracleKit.Slip
import OracleKit.Commit
import OracleKit.LinkRun
import OracleKit.PartyRuns
/-! The halting rule beside an attacker, an extractor with defaults, and the empty database. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- The first D rounds ask at most D n inputs. -/
theorem asked_first {M C : Type} {n T : ℕ} [Fintype M] [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (D : ℕ) (H H' : X → Y) :
    P.asked (·.rounds < D) H H' ≤ D * n := by
  have := Prog.sum_le (f := fun (c : Cfg X Y M C n T) (o : Op X Y M C n T) => match o with
    | .round inp => if c.rounds < D then ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0 else 0
    | _ => 0) (f' := fun _ _ => 0) (g := fun _ => 0) (g' := fun _ => 0) (fun _ => True)
    (fun c => ((D - c.rounds : ℕ) * n : ℝ) * nm (c.ψ H H') ^ 2) (fun _ _ _ _ _ => trivial)
    (fun c _ => by positivity) (fun c o _ _ => ?_) P .start (P.all_true _) trivial
  · rw [show P.sum (fun _ _ => 0) (fun _ => 0) .start = 0 from nodes_zero P] at this
    refine le_trans (Prog.sum_mono (fun c o => by by_cases m : c.rounds < D <;> cases o <;> simp [m]) (fun _ => le_rfl) _ _) (this.trans (le_of_eq ?_))
    simp [Cfg.start, nm_sq, apply_ite (‖·‖ ^ 2)]
  have iso : ∑ e, nm ((c.next o e).ψ H H') ^ 2 = nm (c.ψ H H') ^ 2 := kraus_iso _ _ o _
  cases o with
  | round inp =>
    rw [show ∑ e, ((D - (c.next (.round inp) e).rounds : ℕ) * n : ℝ) * nm ((c.next (.round inp) e).ψ H H') ^ 2
      = ((D - (c.rounds + 1) : ℕ) * n : ℝ) * nm (c.ψ H H') ^ 2 by rw [← iso, mul_sum]; rfl, zero_add]
    dsimp only
    split_ifs with k
    · have : ∑ w, (if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0) ≤ n * nm (c.ψ H H') ^ 2 := by
        rw [nm_sq, mul_sum]
        refine sum_le_sum fun w _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)) (sq_nonneg _)
        · positivity
      rw [show D - c.rounds = D - (c.rounds + 1) + 1 by omega]
      push_cast; linarith
    · rw [show D - c.rounds = D - (c.rounds + 1) by omega, zero_add]
  | _ => rw [← iso, mul_sum]; exact le_rfl

section guard
variable {M S : Type} {n T : ℕ} [Fintype M] [Inhabited M] [Fintype S] [Nonempty S] (pt : S ↪ X)
  (V : Y → Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ) (hV : ∀ y c, (V y c)ᴴ * V y c = 1)
  (inp : Y → M → Fin n → Option X) (f : St Y M n T → X) (j : Fin n)
omit [Inhabited M] in
theorem guard_halts : Halts (· = true) (unguarded pt V hV inp f j) (guarded pt V hV inp f j) :=
  .step _ fun s => .step _ fun y => .step _ fun _ => .step _ fun _ => .step _ fun x : X => by
    show Halts _ _ (@ite _ _ (_) _ _)
    split_ifs
    exacts [.halt _ rfl, .step _ fun _ => .step _ fun _ => .stop]
theorem guard_all {q : Cfg X Y M Bool n T → Op X Y M Bool n T → Prop} (h0 : q .start (salt pt))
    (h1 : ∀ s c, c.cl = {pt s} → q c (.call (pt s)) ∧ q c (.release {pt s})) (h2 : ∀ c V h, q c (.act V h))
    (h3 : ∀ c i, c.rounds = 0 → q c (.round i)) (h4 : ∀ c, q c (.read X f) ∧ q c (.note true))
    (h5 : ∀ s c x, c.cl = {pt s} → c.rounds = 1 → x ≠ pt s → q c (askOpen j x)) : (guarded pt V hV inp f j).All q .start :=
  ⟨h0, fun s => ⟨(h1 s _ (empty_union _)).1, fun y => ⟨h2 _ _ _, fun _ => ⟨h3 _ _ rfl, fun _ => ⟨(h4 _).1, fun x : X => by
    show Prog.All q (@ite _ _ (_) _ _) _
    split_ifs with k
    · exact ⟨(h4 _).2, fun _ => trivial⟩
    · exact ⟨h5 s _ _ (empty_union _) rfl k, fun _ => ⟨(h1 s _ (empty_union _)).2, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
theorem guard_misses : (guarded pt V hV inp f j).Misses (·.rounds < 1) :=
  guard_all pt V hV inp f j (fun _ _ _ _ _ => id) (fun _ _ _ => ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩)
    (fun _ _ _ _ _ _ _ _ => id) (fun _ _ z k => (k (z.trans_lt zero_lt_one)).elim) (fun _ => ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩)
    fun s c x k _ ne _ _ _ _ _ ⟨_, i, y, m, e⟩ => ne (by
      rw [k] at m
      dsimp only at e
      split_ifs at e
      exact (Option.some.inj e).trans (mem_singleton.1 (mem_sdiff.1 m).1))
theorem guard_open (y : Y) : (probe V hV inp f y fun x => askOpen j x ⨾ .stop).Open :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
theorem guard_hidden (q : ℕ → Prop) : (unguarded pt V hV inp f j).HiddenFrom (fun _ _ => ()) (fun c => q c.rounds) (1 / Fintype.card S) :=
  hidden_rounds _ _ (by positivity) (commit_hidden pt (O := fun _ _ => .stop) (guard_open V hV inp f j) fun _ _ => trivial) q
theorem guard_bound (E : Bool → St Y M n T → (X → Y) → Prop) :
    |(unguarded pt V hV inp f j).prL E - (unguarded pt V hV inp f j).prR E| ≤ 2 * √(n / Fintype.card S) + 2 * √(T / Fintype.card S)
      + (guarded pt V hV inp f j).prR fun l _ _ => l = true := by
  have h := guard_halts pt V hV inp f j
  obtain ⟨a, b, c⟩ := commit_legal pt (O := fun _ _ => .stop) (guard_open V hV inp f j) fun _ _ => trivial
  obtain ⟨-, -, a', -, b', c'⟩ := halts_lower h (D := 0) (N := 0) (p := 1 / Fintype.card S) (by positivity)
  have num : (guarded pt V hV inp f j).Numbers (·.rounds < 1) (·.rounds) 1 :=
    Prog.All.mono (fun c o _ => ⟨fun e => by cases o <;> simp [Cfg.next], fun r k => ⟨k, fun e => by
      cases o <;> first | exact r.elim | simp [Cfg.next]⟩⟩) (Prog.all_true _ _)
  have al := (halts_alphaBy h (guard_misses pt V hV inp f j)).trans (alphaBy_le _ _ _ (by positivity)
    (guard_hidden pt V hV inp f j (· < 1)) (t := n) (expect_le univ_nonempty fun H' _ => expect_le univ_nonempty fun H _ =>
      (asked_first (unguarded pt V hV inp f j) 1 H H').trans_eq (by simp)))
  refine (halting h h (fun E => ?_) E).1
  have k := k3_party _ (a' a) num (guard_misses pt V hV inp f j) (b' b) (paid_of_coined _ (by positivity) (c' c)) (by positivity) E
  have s := Real.sqrt_le_sqrt al
  simp only [range_zero, sum_empty, add_zero, mul_one_div, Nat.cast_one, one_mul] at k s
  exact ⟨k.1.trans (by linarith), k.2.trans (by linarith)⟩
end guard

namespace Links
variable {Dg : Type} {h : ℕ} (k : Links X Y Dg h) (J : X → DB X Y → Y → Prop)
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem below_eq {Γ Γ' : DB X Y} {z : X} (e : ∀ x ≠ z, k.Reach Γ z x ∨ k.Reach Γ' z x → Γ x = Γ' x) : k.below Γ z = k.below Γ' z := by
  have ne : ∀ {Γ x' l x}, k.Reach Γ z x' → l ∈ k.lnk x' → x ∈ l.2 → x ≠ z := fun r a b m =>
    (r.le k).elim (fun i => (k.low _ _ a _ b).ne (by rw [i, m])) fun i => ((k.low _ _ a _ b).trans i).ne (by rw [m])
  have i : ∀ x, k.Reach Γ z x ↔ k.Reach Γ' z x := fun x =>
    ⟨fun r => r.copy k (P := fun _ => True) (fun _ _ _ _ => trivial)
        (fun _ _ x r _ a b _ c => e x (ne r a b) (.inl (.down r a b c)) ▸ c) trivial,
      fun r => r.copy k (P := fun _ => True) (fun _ _ _ _ => trivial)
        (fun _ _ x r _ a b _ c => (e x (ne r a b) (.inr (.down r a b c))).symm ▸ c) trivial⟩
  funext x
  simp only [below, ← i]
  split_ifs with a
  exacts [e x a.2 (.inl a.1), rfl]
omit [Fintype Y] [AddCommGroup Y] in
theorem lucky_local : k.Local (k.Lucky J) :=
  ⟨fun z Γ ⟨y, e, _⟩ => by simp [e], fun z Γ Γ' e a => by
    rwa [Lucky, ← k.below_eq fun x _ => e x, ← e z (.inl .top)]⟩
omit [Fintype X] in
theorem lucky_thin {ε : ℝ} (t : ∀ z Γ, Thin (J z Γ) ε) (z : X) (Γ : DB X Y) :
    Thin (fun y => k.Lucky J z (Function.update Γ z (some y))) ε :=
  (t z (k.below Γ z)).mono fun y ⟨y', e, a⟩ => by
    rw [Function.update_self] at e
    rw [k.below_eq (Γ' := Γ) fun x n _ => Function.update_of_ne n _ _] at a
    exact Option.some.inj e ▸ a
end Links

theorem betaList_from {M C : Type} {n T : ℕ} [Fintype M] (H H' : X → Y) : ∀ (P : Prog X Y M C n T) c L,
    P.All (fun c o => ∀ Z, o = .close Z → c.closes < 0) c → P.sumL (fun c L o =>
      wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H')) (fun _ _ => 0) c L = 0
  | .stop, _, _, _ => rfl
  | .step o k, c, L, a => by
    rw [Prog.sumL, sum_eq_zero fun e _ => betaList_from H H' (k e) _ _ (a.2 e), add_zero]
    exact sum_eq_zero fun _ _ => if_neg fun ⟨Z, e, _⟩ => (a.1 Z e).not_ge (Nat.zero_le _)
theorem two_layers_classic {M C : Type} {n T : ℕ} [Fintype M] [Inhabited M] [Inhabited C] (pt : Bool × Y ↪ X) (V hV inp) (N : ℕ)
    (cl : (many pt V hV inp N ∅ : Prog X Y M C n T).Classic) (E : C → St Y M n T → (X → Y) → Prop) :
    |(many pt V hV inp N ∅).prL E - (many pt V hV inp N ∅).prR E| ≤ T * (N * (2 / Fintype.card Y)) := by
  have f := fun H H' => many_fits (C := C) pt V hV inp H H' N N ∅ .start rfl rfl (zero_add N).le
  have := k3c_classic _ cl ((f 0 0).1.mono fun _ _ a => a.1) (many_paidList pt V hV inp N ∅ _ rfl) E
  rw [Prog.betaList, expect_eq_zero fun H _ => expect_eq_zero fun H' _ =>
    betaList_from H H' _ _ _ ((f 0 0).1.mono fun _ _ a => a.2.2)] at this
  simpa [Prog.alpha, Prog.nodes, fun H H' => (f H H').2.2] using this

/-- After one query, the database is empty with probability 1/|Y|. -/
theorem asked_empty (a : X) (H' : X → Y) :
    (askAt a ⨾ .stop : One X Y).cpr H' (fun _ _ Γ => Γ = fun _ => none) = 1 / Fintype.card Y := by
  have c : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have am : ∀ (ψ : (X → Y) → St Y Unit 1 1 → ℂ) w, amp ψ w (fun _ => none) = 𝔼 H, ψ H w := fun ψ w => by
    have : (√(Fintype.card (X → Y)) : ℝ) = √(Fintype.card Y) ^ Fintype.card X := by
      rw [Fintype.card_fun, Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt c.le]
    have s : ((√(Fintype.card Y) : ℝ) : ℂ) * (√(Fintype.card Y) : ℝ) = Fintype.card Y := by exact_mod_cast Real.mul_self_sqrt c.le
    simp only [amp, swap, alpha, Option.elim, reduceCtorEq, if_false, prod_const, card_univ, ← mul_sum, this,
      Fintype.expect_eq_sum_div_card]
    rw [Fintype.card_fun]
    push_cast
    rw [← s, mul_pow]
    have : ((√(Fintype.card Y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 c).ne'
    field_simp
    simp [mul_comm, ← mul_assoc, this]
  have one : ∀ w : St Y Unit 1 1, (𝔼 H : X → Y, ket ((1 : Fin 2), (), fun _ : Fin 1 => H a) w)
      = if w.1 = 1 then (1 / Fintype.card Y : ℝ) else 0 := fun ⟨i, _, η⟩ => by
    by_cases k : i = 1
    · have := congrArg (fun t : ℝ => (t : ℂ)) (coord_eq' a (η 0))
      simp only [Complex.ofReal_expect] at this
      rw [if_pos k, ← this]
      refine expect_congr rfl fun H _ => ?_
      by_cases e : η 0 = H a <;> simp [ket, k, e, funext_iff, Fin.forall_fin_one]
    · simp [ket, k]
  simp only [Prog.cpr, Prog.leaves, Prog.sum, Op.seq, askAt, Fintype.sum_bool, compressed, sum_ite_eq', mem_univ, if_true, am,
    Cfg.next, Op.kraus, start_eq, query_ket, cut_ket, Fits, wid_one]
  simp [merge, one, apply_ite (‖·‖ ^ 2), Fintype.sum_prod_type]
  field_simp

end OracleKit
