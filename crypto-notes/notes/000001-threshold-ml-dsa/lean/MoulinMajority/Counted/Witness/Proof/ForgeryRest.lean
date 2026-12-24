import Cost.Proof.Circuit.Run
import Cost.Proof.Control.Data
import Cost.Proof.Table
import Quantum.Witness.GroverMat
import Moulin.Counted.Fits
import MoulinMajority.Counted.Witness.Forgery
import MoulinMajority.Proof.Packed.Base
open Cost MoulinMajority.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace MoulinMajority.Counted.Forgery.Witness
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit
open Cost.Data (code)
variable {G : Setup}

theorem slot : Slot := fun G α _ a x h =>
  ⟨⟨Quantum.Wit.one 2, Quantum.Wit.first 2, fun _ => .layer {0}
      (fun i => .ask (Call.h [i.castLE (by decide)]) fun r => .ret (r 0).val) (.ret a)⟩,
    ⟨Quantum.Wit.mass_first (by norm_num), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, trivial⟩⟩,
    fun c => Nat.not_succ_le_zero 0 ((card_singleton _).ge.trans (c.2 fun _ => []).2.1),
    ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩,
      fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => h⟩⟩⟩,
    fun _ => ⟨fun c => Nat.not_succ_le_zero 0 c.1, fun _ _ => rfl⟩⟩

def rank : Call G → ℕ
  | .committee .. => 2 | .outside .. => 3 | .start .. => 4 | .reply .. => 5 | .abort _ => 6 | .sign .. => 7 | .hedge .. => 8
  | .h _ => 9 | .a _ => 10 | .hash _ => 11 | .g .. => 12 | .prf .. => 13 | .refused .. => 14
theorem code_rank (z : Call G) : (code z).fst = num (rank z) := by cases z <;> rfl
theorem call_inj : Witness.Inj (Call G) := by
  intro x y e
  have r : rank x = rank y := num.inj ((code_rank x).symm.trans ((congrArg Val.fst e).trans (code_rank y)))
  replace e := congrArg Val.snd e
  cases x <;> cases y <;> first | (simp only [rank] at r; omega) | clear r
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Shared.Gauss.Key) e; rfl
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Bytes × Bytes) e; rfl
  · cases code_inj (α := Bytes × Bytes × Bytes) e; rfl
  · cases code_inj (α := ℕ × Bytes) e; rfl
  · cases code_inj (α := Party G × Bytes × (Bytes ⊕ List Bytes) × Bytes × Bytes × Bytes × Bytes) e; rfl
  · cases code_inj (α := Party G × Bytes) e; rfl
  · cases code_inj (α := ℕ × Bytes × Bytes) e; rfl
  · cases code_inj (α := ℕ) e; rfl
  · cases code_inj (α := ℕ × Bytes) e; rfl
  · cases code_inj (α := Bytes × ℕ) e; rfl
  · cases code_inj (α := ℕ × Party G) e; rfl
theorem reply_inj : ∀ z : Call G, Witness.Inj z.Reply
  | .h _ => Faithful.inj (α := Out) | .a _ => Faithful.inj (α := Mat) | .hash _ => Faithful.inj (α := Dig)
  | .g .. | .prf .. => Faithful.inj (α := ℕ)
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. =>
    Faithful.inj (α := Option Bytes)
theorem digits_eq {n : ℕ} (s : Fin n → Fin 256) : digits s = (finFunctionFinEquiv s).val := (finFunctionFinEquiv_apply s).symm
theorem apart : Apart := fun _ => ⟨call_inj, reply_inj, fun _ s s' e =>
  finFunctionFinEquiv.injective (Fin.ext ((digits_eq s).symm.trans (e.trans (digits_eq s'))))⟩

theorem string_holds {y : Bytes} {n : ℕ} (h : 8 * y.length + 1 ≤ n) : (Shape.cell n (.known (num 0)) (.known (num 0))).Holds (code y) := by
  have s := bytes_size y
  change (code y).nat.size + 1 = _ at s
  show (code y).nat.size ≤ n
  omega
theorem sites : Sites := fun _ _ _ _ =>
  ⟨fun _ h => ⟨⟨rfl, string_holds h⟩, rfl, string_holds h⟩,
    fun r h => ⟨rfl, string_holds (y := List.ofFn r) (by rw [List.length_ofFn]; exact h)⟩,
    fun _ _ h h' => ⟨rfl, string_holds h, string_holds h'⟩, fun _ _ _ h h' h'' => ⟨rfl, string_holds h, string_holds h', string_holds h''⟩⟩
theorem digits_size {n : ℕ} (s : Fin n → Fin 256) : (digits s).size ≤ 8 * n := Nat.size_le.2 (by
  rw [digits_eq, pow_mul]; exact (finFunctionFinEquiv s).isLt)
theorem stream_fits (s : Stream) : (Shape.bits (2 ^ 28)).Holds (num (digits s)) :=
  bits_iff'.2 ((digits_size s).trans (by norm_num))
theorem answers : Answers := fun _ z hz => by
  cases z with
  | h y => exact fun r => out_holds (ρ := 0) r
  | a rho => exact fun r => matrix_holds (ρ := 0) r
  | hash y => exact fun (r : Dig) => (bits_iff' (z := 513)).2 (Nat.le_of_succ_le_succ ((bytes_size (List.ofFn r)).le.trans (by rw [List.length_ofFn])))
  | g w y => exact fun s => stream_fits s
  | prf key w y => exact fun s => stream_fits s
  | _ => simp [Call.isOra, Call.kind] at hz

theorem lends_laws (k : Kit G) (D y) (below : Bool) (j : ℕ) (t u : Shape) (hu : (lends below).out (some j) t = some u) (v : Val)
    (hv : t.Holds v) : ∀ w ∈ ((setting k D y).law j v).support, u.Holds w := fun w hw => by
  have e : j = 1 ∨ j = 2 := by
    by_contra e
    simp only [lends, Option.some.injEq, reduceCtorEq, false_and, or_false, if_neg e] at hu
  replace hu : (Circuit.lent (2 ^ 14) 0).out (some j) t = some u := by
    simpa only [lends, Option.some.injEq, reduceCtorEq, false_and, or_false, if_pos e] using hu
  obtain rfl | rfl := e
  · obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    have s : i.val.size ≤ v.snd.nat := Nat.size_le.2 i.isLt
    change (if t.right.width ≤ 32 then some (Shape.bits (t.right.value.elim (2 ^ t.right.width - 1) Val.nat)) else none) = some u at hu
    split_ifs at hu
    obtain rfl := Option.some.inj hu
    refine bits_iff'.2 (s.trans ?_)
    rcases v with _ | ⟨p, q⟩
    · exact Nat.zero_le _
    have hq := (parts_hold' hv).2
    cases e : t.right.value with
    | none => exact Nat.le_sub_one_of_lt (Nat.size_le.1 (width_le hq))
    | some r => rw [value_eq' e hq]; exact le_rfl
  · obtain ⟨A, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact Option.some.inj hu ▸ matrix_holds A
theorem lends_none (t : Shape) : (lends false).out none t = none := by simp [lends]
theorem lends_hash (t u : Shape) (hu : (lends true).out none t = some u) (x : Bytes) (hx : t.Holds (code x)) (r : Out) :
    u.Holds (code r) := lent_hash (ρ := 2 ^ 14) (σ := 0) (by simpa only [lends, reduceCtorEq, false_or, true_and, if_true] using hu) x hx r
theorem lent_fits : Lends := ⟨fun _ k D y => lends_laws k D y, lends_none, lends_hash⟩
theorem gives : Gives := ⟨fun _ _ => by simp only [lends, true_or, or_true, if_true]; rfl, fun _ _ n h => by
    have : n.size ≤ 32 := Nat.size_le.2 h
    simp only [lends, true_or, if_true]
    exact if_pos this, fun _ => by simp only [lends, reduceCtorEq, false_or, and_self, if_true]; rfl, fun n s i => by
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv s) i
    rw [Equiv.symm_apply_apply] at this
    rw [digits_eq, this]⟩
theorem sound : Sound := fun _ k D y _ _ _ _ _ _ hv =>
  ⟨fun h => ⟨lay_sound ⟨fun t _ e => absurd ((lends_none t).symm.trans e) nofun, lends_laws k D y false⟩ h hv,
      lay_sound ⟨fun t _ e => absurd ((lends_none t).symm.trans e) nofun, lends_laws k D y false⟩ h hv⟩,
    fun h => lay_sound ⟨fun t u e x hx r _ => lends_hash t u e x hx r, lends_laws k D y true⟩ h hv⟩
end MoulinMajority.Counted.Forgery.Witness
