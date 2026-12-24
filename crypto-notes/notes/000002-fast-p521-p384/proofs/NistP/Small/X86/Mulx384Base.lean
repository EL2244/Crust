import NistP.Small.Words.Avx2
import NistP.Small.X86.Sound
import NistP.Small.X86.Mulx384Code
import Isa.FnTerm
/-! # The field mulx384: the negation in SCAN, which tests for zero -/
namespace NistP.Small.X86
variable [Routines]
open Isa NistP.Arith
set_option exponentiation.threshold 600
variable {G : Calls} {R : P384.S}

theorem carry_nat (a b c : W) : ((Op.carry 64).eval a b c).toNat = (a.toNat + b.toNat + c.toNat % 2) / 2 ^ 64 := by
  have := a.isLt; have := b.isLt
  simp only [Op.eval, W.ofBool]; split <;> simp_all <;> omega

theorem negate_number (x : List W) (h : number (words x (List.range 6)) < params384.p) :
    number (mulx384.negate.eval G x) < params384.p ∧ (number (mulx384.negate.eval G x) + number (words x (List.range 6))) % params384.p = 0 := by
  have s := mulx384.negate.nodes_sat G x rfl
  have i := mulx384.negate.nodes_in G x
  rw [show words x (List.range 6) = (List.range 6).map (mulx384.negate.nodes G.fn x) from List.map_congr_left fun k hk => (i k (List.mem_range.1 hk)).symm] at h ⊢
  unfold Fn.eval
  generalize Fn.nodes _ _ _ = σ at s h
  simp only [mulx384.negate, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, List.range, List.range.loop, List.map, number, and_true] at s h ⊢
  obtain ⟨a, b, c, d, e, f, g, s⟩ := s
  by_cases z : σ 10 = 0#64
  · have m : σ 12 = 0#64 := by rw [g, f, z]; rfl
    rw [e, d, c, b, a] at z
    simp only [Op.eval, BitVec.or_eq_zero_iff] at z
    simp only [s, m, z, catEval, catNat, Atom.eval]; decide +kernel
  · have m : σ 12 = .allOnes 64 := by
      rw [g, f, show (Op.borrow 64).eval 0#64 (σ 10) 0#64 = 1#64 by
        have : (σ 10).toNat ≠ 0 := fun k => z (BitVec.eq_of_toNat_eq k)
        simp only [Op.eval, Nat.mod_eq_of_lt (σ 10).isLt]; rw [decide_eq_true (by simp; omega)]; rfl]; rfl
    have n : ¬(σ 0 = 0#64 ∧ σ 1 = 0#64 ∧ σ 2 = 0#64 ∧ σ 3 = 0#64 ∧ σ 4 = 0#64 ∧ σ 5 = 0#64) := fun k => z (by rw [e, d, c, b, a]; simp only [k]; rfl)
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at n
    have flip (w u : W) : (Op.xor.eval w (.allOnes 64) u).toNat = 2 ^ 64 - 1 - w.toNat := by simp only [Op.eval, BitVec.xor_allOnes, BitVec.toNat_not]
    simp only [s, m, nat_adc, carry_nat, flip, show params384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 by decide +kernel] at h ⊢
    simp only [catEval, catNat, Atom.eval, m, Op.eval, BitVec.reduceAllOnes, BitVec.reduceAdd, BitVec.reduceToNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceShiftRight, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] at h ⊢
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; have := (σ 3).isLt; have := (σ 4).isLt; have := (σ 5).isLt
    omega

theorem negate_lane (x) : (onElems 6 [0] 0 (.sub (.num 0) (.var 0))).Holds (p := P384.p) format384 (ideal P384 R) x ((List.range 6).map ((mulx384.negate.eval G x).getD · 0)) := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨⟨⟨⟨-, -, lt⟩, v⟩, -⟩, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have l : (mulx384.negate.eval G x).length = 6 := List.length_map ..
  have w (y : List W) : wsum (class384 0).at' (words y (List.range 6)) = number (words y (List.range 6)) := wsum_words y (List.range 6)
  replace lt : number (words x (List.range 6)) < params384.p := w x ▸ lt _ rfl
  replace v : ((number (words x (List.range 6)) : ℕ) : ZMod params384.p) = _ := w x ▸ v
  obtain ⟨a, b⟩ := negate_number (G := G) x lt
  have u := w (mulx384.negate.eval G x)
  rw [words_self l] at u
  rw [range_self l]
  show (class384 0).Fits (words _ _) ∧ ((wsum (class384 0).at' (words _ _) : ℕ) : ZMod params384.p) = _
  rw [words_self l, u]
  refine ⟨⟨l, fun e he => ?_, fun _ hb => by cases hb; exact u ▸ a⟩, ?_⟩
  · rw [List.eq_of_mem_replicate (List.of_mem_zip he).2]; have := e.1.isLt; omega
  · simp only [Expr.value, List.getD_cons_zero, ← v, Nat.cast_zero, zero_sub]
    exact eq_neg_of_add_eq_zero_left ((Nat.cast_add ..).symm.trans ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero b)))

def tableless (L : Lane) : Bool := L.ins.all (fun | .data k _ => k == 0 | _ => true) && L.outs.all fun | .data k .. => k == 0 | _ => true

theorem halved {D x y} {l : List Lane} (s : l.all tableless) (h : l.Forall (Lane.Holds format384 D x y)) : l.Forall (Lane.Holds formatMulx384 D x y) :=
  List.forall_iff_forall_mem.2 fun L hL fx vs hv pre o ho => by
    have s := List.all_eq_true.1 s L hL
    simp only [tableless, Bool.and_eq_true, List.all_eq_true] at s
    have := List.forall_iff_forall_mem.1 h L hL fx vs (List.forall₂_of_length_eq_of_get hv.length_eq fun i a b => by
      have k := s.1 _ (List.get_mem L.ins ⟨i, a⟩)
      have e := hv.get a b
      generalize L.ins.get _ = A at k e
      cases A <;> first | exact e | simpa [Arg.Holds, Format.has, beq_iff_eq.1 k] using e) pre o ho
    have k := s.2 o ho
    cases o <;> first | exact this | simpa [Out.Holds, Format.has, beq_iff_eq.1 k] using this

theorem sound_mulx384 {t} (h : ∀ G, Gives G ((field "mulx384").fns P384.p P384.n t) → ∀ i,
      Means (p := P384.p) formatMulx384 (ideal P384 R) (G.fn i) ((field "mulx384").width i) ((field "mulx384").baseLanes P384.p P384.n t i)) :
    Sound P384 R formatMulx384 (field "mulx384") t := fun G g j tr f r ht e => by
  by_cases c : ∃ l, j = .look l
  · obtain ⟨l, rfl⟩ := c
    replace e : (if (false || l.all (·.bias.isNone)) = true then splitTest 6 l f else none) = some r := e
    split at e
    case isFalse => cases e
    rename_i n
    simp only [splitTest] at e
    split at e <;> cases e
    refine ⟨fun x L hL => ?_, fun _ => rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hL
    exact Avx2.look_in (C := P384) (Y := Avx2.six) (fun _ _ _ h => h) (fun b => by have := List.all_eq_true.1 (Bool.false_or _ ▸ n) s hs; simp_all [Option.isNone_iff_eq_none]) (List.all_eq_true.1 ‹_› s hs) x
  · exact Judge.test_core (C := P384) (T := (field "mulx384").scans) j (fun l e => absurd ⟨l, e⟩ c) (h G g) tr f r ht (by cases j <;> first | exact e | exact absurd ⟨_, rfl⟩ c | cases e)

end NistP.Small.X86
