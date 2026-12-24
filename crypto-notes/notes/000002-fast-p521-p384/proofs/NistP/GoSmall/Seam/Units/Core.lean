import NistP.GoSmall.Seam.Units.Base
import NistP.GoSmall.Seam.Touch
import NistP.GoSmall.Asm.Units
/-! # Cells before and after a run of a unit -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool} {s : St (impl h lanes)} {gs : List Given} {L : Lay} {m m' : Isa.Core.Mem}

theorem among_nat {a n : ℕ} {x : W} (b : a + n ≤ 2 ^ 64) (h : Asm.Among (.ofNat 64 a) n x) : a ≤ x.toNat ∧ x.toNat < a + n := by
  obtain ⟨o, ho, rfl⟩ := h
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem Laid.spot (A : Laid s.mem s.env gs (seen m) L) {c} (hc : c < L.count) : (L.cell c).1 = 0 ∧ (L.cell c).2 + 8 ≤ 2 ^ 64 ∧ Asm.word m (.ofNat 64 (L.cell c).2) 0 = s.mem c :=
  have r := (A.cells c hc).read (i := 0) rfl (by omega)
  ⟨r.1, r.2.1, ((A.cells c hc).word (i := 0) rfl).trans (BitVec.eq_of_toNat_eq (by simp))⟩

theorem Laid.after (A : Laid s.mem s.env gs (seen m) L) {c} (hc : c < L.count) (v) : (after s gs (seen m') L v).mem c = Asm.word m' (.ofNat 64 (L.cell c).2) 0 := by
  have ⟨z, b, _⟩ := A.spot hc
  show (if c < L.count then _ else _) = _
  rw [if_pos hc, word_nat, show L.cell c = (0, (L.cell c).2) from Prod.ext z rfl, peek_seen _ _ _ b]; rfl

/-- Word i from w on is cell σ i. -/
theorem Laid.both (A : Laid s.mem s.env gs (seen m) L) {c w i} (hc : c < L.count) (e : (L.cell c).2 = w + 8 * i) (v) :
    Asm.word m (.ofNat 64 w) i = s.mem c ∧ Asm.word m' (.ofNat 64 w) i = (Seam.after s gs (seen m') L v).mem c := by
  rw [A.after hc, ← (A.spot hc).2.2, e]; simp only [word_nat, Nat.mul_zero, Nat.add_zero, and_self]

/-- Cells that are not among those written stay. -/
theorem Laid.stays (A : Laid s.mem s.env gs (seen m) L) {low n} {S : ℕ → Prop} (b : low + n ≤ 2 ^ 64) (stack : ∀ c < L.count, Apart (L.cell c) 8 (0, low) n)
    (M : ∀ x, m' x = m x ∨ Asm.Among (.ofNat 64 low) n x ∨ ∃ c < L.count, S c ∧ Asm.Among (.ofNat 64 (L.cell c).2) 8 x) (v) (a) (ha : ¬ S a) : (Seam.after s gs (seen m') L v).mem a = s.mem a := by
  by_cases hc : a < L.count; swap
  · exact if_neg hc
  have ⟨z, b', e⟩ := A.spot hc
  rw [A.after hc, ← e, word_nat, word_nat]
  refine congrArg _ (Abi.readNat_congr _ _ _ _ _ fun j hj => ?_)
  have t : (BitVec.ofNat 64 ((L.cell a).2 + 8 * 0) + BitVec.ofNat 64 j).toNat = (L.cell a).2 + j := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rcases M _ with x | x | ⟨c, lt, sc, x⟩
  · exact x
  · have := among_nat b x; have := stack a hc; unfold Apart at this; simp only [z] at this; omega
  · have := among_nat (A.spot lt).2.1 x
    have := A.spaced a hc c lt fun e => ha (e ▸ sc)
    have := (A.spot lt).1
    unfold Apart at *; omega

theorem after_env (n : ∀ g ∈ gs, g.back = none) (μ) : (Seam.after s gs μ L []).env = s.env := funext fun i => by
  have : gs.zipIdx.flatMap (fun x => x.1.results s.env μ (L.object x.2)) = [] := List.flatMap_eq_nil_iff.2 fun x hx => by
    simp [Given.results, n _ (List.fst_mem_of_mem_zipIdx hx)]
  simp [Seam.after, this]

theorem constants_mono {e p} {a n b k : ℕ} (h : Asm.Constants e p m [(.ofNat 64 a, n)]) (x : a ≤ b) (y : b + k ≤ a + n) (z : a + n < 2 ^ 64) : Asm.Constants e p m [(.ofNat 64 b, k)] := fun j d hd => by
  obtain ⟨u, v, w, t⟩ := h j d hd
  refine ⟨u, v, w, fun q hq => ?_⟩
  cases List.mem_singleton.1 hq
  have := t _ (.head _)
  simp only [Asm.Apart, BitVec.toNat_ofNat] at this ⊢
  rw [Nat.mod_eq_of_lt (by omega)] at this ⊢; omega
theorem constants_two {e p x y} (a : Asm.Constants e p m [x]) (b : Asm.Constants e p m [y]) : Asm.Constants e p m [x, y] := fun j d hd =>
  ⟨(a j d hd).1, (a j d hd).2.1, (a j d hd).2.2.1, by simpa using ⟨(a j d hd).2.2.2 _ (.head _), (b j d hd).2.2.2 _ (.head _)⟩⟩

theorem sub_nat (sp : W) {b} (h : b ≤ sp.toNat) : sp - .ofNat 64 b = .ofNat 64 (sp.toNat - b) := by
  have := sp.isLt
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The entry of `Performs` and `Looks`. -/
theorem Enter.abi {arm e p name w size args kept changed σ label entry} {A : Asm.Abi} (E : Enter arm e p name (.ofNat 64 w :: args) kept changed σ) (a : A.a64 = arm) (b : A.below ≤ room) (gd : A.guard → !arm)
    (l : "Lgo_" ++ String.toLower name = label) (at' : p.labels.lookup label = some entry) (c : changed (0, w) (8 * size)) (al : w % 8 = 0) (f : ∀ x ∈ A.fixed, Asm.word σ.mem (.ofNat 64 w) x.1 = x.2) :
    A.Entry e p entry size (.ofNat 64 w) args σ := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := E.stack
  obtain ⟨n, h1, h2⟩ := E.rip
  have sp : A.sp = if arm then A64.spLoc else 4 := by rw [Asm.Abi.sp, a]
  have o := r4 _ _ (.inr c)
  simp only [Apart, List.length_cons, ne_eq, not_true, false_or] at o r2
  have wn : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [← sp] at r1 r2 r3 o r5
  unfold room at *
  refine ⟨?_, sp ▸ E.given, fun g => ?_, f, constants_two (r6 _ _ c) ?_, ⟨by omega, by omega, by omega⟩, ?_, fun x => ?_, by omega⟩
  · rw [l, at'] at h1; cases h1; exact h2
  · exact E.mxcsr (gd g)
  · rw [sub_nat _ (by omega)]; exact constants_mono r5 (by omega) (by omega) (by omega)
  · rw [sub_nat _ (by omega)]; simp only [Asm.Apart, wn, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := _ - _) (by omega)]; omega
  · rw [a] at x; simpa [x] using r3

theorem Enter.touch {arm e p name args kept changed σ} {A : Asm.Abi} (E : Enter arm e p name args kept changed σ) (a : A.a64 = arm) (lo : A.below ≤ room) {t : Task} {w size n x stored loaded}
    (hn : n + 1 = args.length) (near : ∀ i, t.Near i ∨ i ∈ A.fixed.map (·.1) → i < size) (st : stored (0, w) (8 * size)) (h : A.Touches e p t (.ofNat 64 w) (σ.reg A.sp) n x) :
    Touch arm e p args.length stored loaded σ x := by
  have sp : A.sp = if arm then A64.spLoc else 4 := by rw [Asm.Abi.sp, a]
  have r1 := E.stack.1
  unfold Touch
  rw [← sp] at r1 ⊢
  by_cases z : x.size = 0; · exact .inl z
  rcases h with h | h | h | ⟨s, h⟩ | ⟨i, k, h, c⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have : 0 < A.own := by obtain ⟨o, b, -⟩ := h; omega
    refine .inr (.inr (.inl (within_low lo r1 h ?_)))
    simp only [Asm.Abi.own, Asm.Abi.saved, a, room] at *
    cases arm <;> cases x.isStore <;> simp only [Bool.false_eq_true, if_true, if_false] at * <;> omega
  · refine .inr (.inr (.inl ?_))
    unfold Asm.Abi.Above at h
    rw [s, if_neg (by simp)]
    split at h
    · exact within_low (by simp only [Asm.Abi.saved, room]; split <;> omega) r1 h (by simp only [Asm.Abi.saved, room]; split <;> omega)
    · exact within_low (b := 0) (by omega) r1 (by simpa using h) (by omega)
  · have : 0 < k := by obtain ⟨o, b, -⟩ := h; omega
    have := near (i + (k - 1)) ((c _ (by omega)).imp_right (·.2))
    exact .inr (.inr (.inr ⟨_, _, .inl st, within_mono h (by omega)⟩))

theorem Enter.returns {arm e p name args kept changed σ σ' u k ev may} {own : At → Prop} {A : Asm.Abi} (E : Enter arm e p name args kept changed σ) (a : A.a64 = arm) (lo : A.below ≤ room)
    (r : Isa.Core.run e k u σ = some (σ', ev)) (tc : ∀ x ∈ ev, may x) (b : A.Back σ σ') (M : ∀ x, σ'.mem x = σ.mem x ∨ Asm.Among (σ.reg A.sp - .ofNat 64 A.below) A.own x ∨ own (0, x.toNat)) : Returns arm e u own may σ σ' := by
  obtain ⟨r1, r2, -⟩ := E.stack
  have sp : A.sp = if arm then A64.spLoc else 4 := by rw [Asm.Abi.sp, a]
  refine ⟨⟨k, ev, r, tc⟩, ?_, fun x => (M x).imp_right fun y => y.symm.imp_right fun y => ?_⟩
  · unfold Asm.Abi.Back at b
    cases arm <;> simp only [a, Bool.false_eq_true, if_true, if_false] at b ⊢
    · refine ⟨b.1, b.2.1, b.2.2.1, ?_, b.2.2.2.2⟩
      have := E.mxcsr rfl
      rw [b.2.2.2.1]; split; · rw [BitVec.or_assoc, BitVec.or_self, this]
      exact this
    · exact ⟨b.1, fun l hl => b.2 l (by revert l; simp)⟩
  · rw [sp, sub_nat _ (by omega)] at y
    have := among_nat (by unfold Asm.Abi.own; omega) y
    simp only [Asm.Abi.own, Asm.Abi.saved, a] at this
    cases arm <;> simp only [Bool.false_eq_true, if_true, if_false] at * <;> omega

end NistP.GoSmall.Seam
