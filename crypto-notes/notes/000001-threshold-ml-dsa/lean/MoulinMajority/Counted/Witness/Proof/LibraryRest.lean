import Quantum.Witness.GroverMat
import Moulin.Counted.MetSize
import MoulinMajority.Counted.Witness.Proof.LibraryKit
open Cost Cost.Met MoulinMajority.ManyKeys
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Witness
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup}

theorem opens : Opens := fun _ h G k D x ⟨a, b, c, d, e, f, g⟩ => h G k D x a b c d e f g
theorem figure : Figure :=
  ⟨_, trioKit (2 ^ 64) (2 ^ 23) (2 ^ 64) 0 (2 ^ 60) {0} (2 ^ 80), sampler, rfl, rfl, rfl, rfl, rfl, by rw [trio_on, univ_inter]; rfl,
    rfl, ByteMove.Wit.plain_fail, ByteMove.Wit.plain_clash, fun _ _ h => trio_hyps (card_singleton _).le (by omega)⟩
theorem slot : Slot := fun G α _ a x h =>
  ⟨⟨Quantum.Wit.one 2, Quantum.Wit.first 2, fun _ => .layer {0}
      (fun i => .ask (BlockCall.h [i.castLE (by decide)]) fun r => .ret (r 0).val) (.ret a)⟩,
    ⟨Quantum.Wit.mass_first (by norm_num), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, trivial⟩⟩,
    fun c => Nat.not_succ_le_zero 0 ((card_singleton _).ge.trans (c.2 fun _ => []).2.1),
    ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩,
      fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => h⟩⟩⟩,
    fun _ c => Nat.not_succ_le_zero 0 c.1⟩

theorem tag {a b : ℕ} {x y : Val} (e : pair (num a) x = pair (num b) y) : a = b := num.inj (pair.inj e).1
instance : Faithful Moulin.Proof.Class := ⟨fun x y h => by cases x <;> cases y <;> first | rfl | cases h⟩
instance : Faithful Sig := ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by
  have := code_inj (α := Bytes × Vec 5 Fq × Vec 6 Bool) e
  simp only [Prod.mk.injEq] at this; simp only [this]⟩
instance : Faithful Win := ⟨by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) e <;> first
    | (have := tag e; simp at this; done)
    | (have := code_inj (α := ℕ × ℕ × Bytes × Sig) e; simp only [Prod.mk.injEq] at this; simp only [this])
    | (have := code_inj (α := ℕ × ℕ × Pair) e; simp only [Prod.mk.injEq] at this; simp only [this])
    | (have := code_inj (α := ℕ × ℕ × Both Moulin.Fp) e; simp only [Prod.mk.injEq] at this; simp only [this])
    | (have := code_inj (α := ℕ × ℕ × Vec 5 Fq) e; simp only [Prod.mk.injEq] at this; simp only [this])⟩
def rank : BlockCall G → ℕ
  | .committee .. => 2 | .outside .. => 3 | .start .. => 4 | .reply .. => 5 | .abort _ => 6 | .sign .. => 7 | .hedge .. => 8
  | .h _ => 9 | .a _ => 10 | .hash _ => 11 | .g .. => 12 | .prf .. => 13
theorem code_rank (z : BlockCall G) : (code z).fst = num (rank z) := by cases z <;> rfl
theorem call_inj : Inj (BlockCall G) := by
  intro x y e
  have r : rank x = rank y := num.inj ((code_rank x).symm.trans ((congrArg Val.fst e).trans (code_rank y)))
  replace e := congrArg Val.snd e
  cases x <;> cases y <;> first | (simp only [rank] at r; omega) | clear r
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Shared.Gauss.Key) e; rfl
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Bytes × Bytes × Fin (2 ^ 19)) e; rfl
  · cases code_inj (α := Bytes × Bytes × Bytes × Fin (2 ^ 19)) e; rfl
  · cases code_inj (α := ℕ × Bytes) e; rfl
  · cases code_inj (α := Party G × Bytes × (Bytes ⊕ List Bytes) × Bytes × Bytes × Bytes × Bytes) e; rfl
  · cases code_inj (α := Party G × Bytes) e; rfl
  · cases code_inj (α := ℕ × Bytes × Bytes) e; rfl
  · cases code_inj (α := ℕ) e; rfl
  · cases code_inj (α := ℕ × Bytes) e; rfl
  · cases code_inj (α := Bytes × ℕ) e; rfl
theorem reply_inj : ∀ z : BlockCall G, Inj z.Reply
  | .h _ => Faithful.inj (α := Out) | .a _ => Faithful.inj (α := Mat)
  | .hash _ | .g .. | .prf .. => Faithful.inj (α := Dig)
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. => Faithful.inj (α := Option Bytes)
theorem hosts_inj (k : Kit G) : Inj (Hosts k → Bytes) := fun y y' e => funext fun h => by
  have := congrFun (code_inj (α := Party G → Bytes) e) h.1
  simpa only [dif_pos h.2] using this
theorem ask_inj (k : Kit G) : Inj (ManyKeys.Ask (Hosts k)) := by
  rintro (i | ⟨i, c⟩) (j | ⟨j, d⟩) e
  · exact congrArg _ (Subtype.ext (code_inj (α := Party G) (pair.inj e).2))
  · cases tag e
  · cases tag e
  · have := code_inj (α := Party G × Bytes) (pair.inj e).2
    obtain rfl : i = j := Subtype.ext (congrArg Prod.fst this)
    exact congrArg _ (congrArg Prod.snd this)
theorem apart : Apart := fun _ k =>
  ⟨⟨Faithful.inj, call_inj, reply_inj, Faithful.inj, Faithful.inj⟩,
    ⟨hosts_inj k, ask_inj k, fun | .enc _ => Faithful.inj (α := Option (Bytes × Coins)) | .dec .. => Faithful.inj (α := Option Coins),
      Faithful.inj⟩, ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj⟩, ⟨Faithful.inj, Faithful.inj, Faithful.inj⟩,
    ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj⟩, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj,
    fun e => e.elim⟩
theorem coins_size (c : Coins) : (code c).size = 258 := (bytes_size' (List.ofFn c)).trans (by rw [List.length_ofFn])
theorem fits : Fits := fun G k D x ⟨ok, _, _, _, _, _, short⟩ => by
  refine ⟨⟨fun o => by rw [out_size']; norm_num, fun y m key => ?_, by decide, ?_⟩, fun s => ?_, fun i => ?_⟩
  · show Nat.size 1 + 1 + ((code (k.K.enc y m).1).size + (code key).size + 1) + 1 ≤ _
    rw [bytes_size', ok.2.2.2, coins_size, Nat.size_one]; norm_num
  · rintro (_ | c)
    · decide
    · show Nat.size 1 + 1 + (code c).size + 1 ≤ _
      rw [coins_size, Nat.size_one]; norm_num
  · refine (fun_size' (b := 32770) (fun h => if e : k.host h = h then (k.K.gen (s ⟨h, e⟩)).1 else []) fun h => ?_).trans (by omega)
    rw [bytes_size']
    split_ifs with e
    · have := (short (s ⟨h, e⟩)).1; omega
    · simp
  · have := mat_size' i.1; have := vec_size' i.2
    show (code i.1).size + (code i.2).size + 1 ≤ _; omega
end MoulinMajority.Counted.Witness
