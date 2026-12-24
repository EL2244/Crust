import Transfer.Go
import Compose.Met
import NistP.GoSmall.Asm.Meet
import NistP.GoSmall.Check.VectorPlanes
import NistP.GoSmall.Check.VectorPairs
import NistP.GoSmall.Check.VectorTrios
/-! # The premises of PerformsOn, LooksOn and ServesOn and of the processor can hold together -/
namespace Compose
open Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace

/-! ## Statements (trusted) -/

/-- For all arguments and all contents of the space (at w), the table (at τ) and the digits (at δ), and all tasks inside the space -/
def UnitMet (Ready : State → May → Prop) (Away : W → Prop) (sym : Sym → W) (p : Program) (A : Asm.Abi) (size : ℕ) : Prop :=
  ∃ w sp τ δ : W, τ.toNat + 2 ^ 18 ≤ 2 ^ 64 ∧ δ.toNat + 2 ^ 18 ≤ 2 ^ 64 ∧ τ.toNat % 8 = 0 ∧
    (∀ x ∈ [τ, δ], Asm.Apart x (2 ^ 18) (sp - .ofNat 64 A.below) A.below ∧ Asm.Apart x (2 ^ 18) w (8 * size)) ∧
    ∀ entry (l : List W) (m t : ℕ → W) (digits : ℕ → ℕ), l.length ≤ 16 → (∀ e ∈ A.fixed, e.1 < size ∧ m e.1 = e.2) →
      ∃ s, s.reg A.sp = sp ∧ (∀ args, l = w :: args → A.Entry (bare sym) p entry size w args s) ∧ (A = framedArm → Given (bare sym) p entry size w l s) ∧
        (∀ i < size, word s.mem w i = m i) ∧ (∀ i < 2 ^ 15, word s.mem τ i = t i) ∧ (∀ j < 2 ^ 17, digitAt s.mem δ j = digits j % 2 ^ 16) ∧ (∀ s', A.Back s s' → Away s'.rip) ∧
        ∀ (k : Task) n may, (∀ i, k.Near i → i < size) → n ≤ 16 →
          (∀ st a, may st a → bytes (fun e => A.Touches (bare sym) p k w sp n e ∨ e.isStore = false ∧ (Within τ (2 ^ 18) e ∨ Within δ (2 ^ 18) e)) st a) → Ready s may

/-! ## Proofs -/

def none' : Contract := ⟨0, [], [], [], [], .any, []⟩
theorem unit_met {A : Asm.Abi} (R : Admits Ready top code fl) (hh : small p none' dat top = true) (S : ∀ j, sym (.data j) = .ofNat 64 (dat.getD j 0)) (w : Away (2 ^ 21)) (below : A.below ≤ 1024) (hs : size ≤ 2 ^ 15)
    (b : ∀ e ∈ fl, 0 < e.2 ∧ e.1 ≠ A.sp ∧ e.1 ≠ A64.xLoc 30 ∧ (e.1 = Loc.mxcsr → 0x1f80 < e.2)) (mx : A.guard = true → A.a64 = false) : UnitMet Ready Away sym p A size := by
  obtain ⟨L, lo, h⟩ := small_met hh S
  obtain ⟨s, P, M, -⟩ := h [] code
  have ht : top ≤ 2 ^ 21 := by simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hh; omega
  have data (j : ℕ) (d : Data) (e : p.data[j]? = some d) : (sym (.data j)).toNat % d.align = 0 ∧ (sym (.data j)).toNat + d.size ≤ 2 ^ 21 ∧ ∀ o < d.size, s.mem (sym (.data j) + .ofNat 64 o) = byteOf d.words o := by
    obtain ⟨e2, al⟩ := L.data j d e
    replace e2 : sym (.data j) = _ := e2.symm
    refine ⟨by rw [e2]; exact al, ?_, fun o ho => by rw [e2]; exact P.data j d e o ho⟩
    simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
    have := hh.1.1.1.1.1 (d, j) (List.mem_zipIdx_iff_getElem?.2 e)
    rw [S, BitVec.toNat_ofNat]; dsimp only at this; omega
  have ⟨sp, e0⟩ : ∃ a : W, a.toNat = 2 ^ 21 + 1024 := ⟨2 ^ 21 + 1024, rfl⟩
  have ⟨w0, e1⟩ : ∃ a : W, a.toNat = 2 ^ 21 + 2 ^ 18 := ⟨2 ^ 21 + 2 ^ 18, rfl⟩
  have ⟨τ, e2⟩ : ∃ a : W, a.toNat = 2 ^ 21 + 2 ^ 19 := ⟨2 ^ 21 + 2 ^ 19, rfl⟩
  have ⟨δ, e3⟩ : ∃ a : W, a.toNat = 2 ^ 21 + 3 * 2 ^ 18 := ⟨2 ^ 21 + 3 * 2 ^ 18, rfl⟩
  have e4 (k) (hk : k ≤ 1024) : (sp - .ofNat 64 k).toNat = 2 ^ 21 + 1024 - k := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨w0, sp, τ, δ, by omega, by omega, by omega, ?_, fun entry l c t dg hn fx => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> simp only [Asm.Apart, e4 _ below] <;> omega
  let N := lay (lay (lay (lay s.mem sp 144 (bytesOf ((2 ^ 21 :: l).getD · 0))) w0 (8 * size) (bytesOf c)) τ (2 ^ 18) (bytesOf t)) δ (2 ^ 18) fun o => .ofNat 8 (dg (o / 2) >>> (8 * (o % 2)))
  let reg (x : Loc) : W := if x = A.sp then sp else if x = A64.xLoc 30 then 2 ^ 21 else if x = Loc.mxcsr then 0x1f80 else 0
  have rs : reg A.sp = sp := if_pos rfl
  have space (i) (hi : i < size) : word N w0 i = c i := word_of fun j hj => by
    simp only [N]
    rw [lay_out (k := 8 * size) (by unfold Asm.Apart; omega) (by omega) (by omega) (by omega), lay_out (k := 8 * size) (by unfold Asm.Apart; omega) (by omega) (by omega) (by omega), lay_in (by omega) (by omega)]
  have stack (i) (hi : i < 18) : word N sp i = (2 ^ 21 :: l).getD i 0 := word_of (f := ((2 ^ 21 :: l).getD · 0)) fun j hj => by
    simp only [N]
    rw [lay_out (k := 144) (by unfold Asm.Apart; omega) (by omega) (by omega) (by omega), lay_out (k := 144) (by unfold Asm.Apart; omega) (by omega) (by omega) (by omega),
      lay_out (k := 144) (by unfold Asm.Apart; omega) (by omega) (by omega) (by omega), lay_in (by omega) (by omega)]
  have given : (List.range l.length).map (fun i => word N sp (i + 1)) = l := List.ext_getElem (by simp) fun i h1 h2 => by
    rw [List.getElem_map, List.getElem_range, stack _ (by omega)]; simp [h2]
  have low (a : W) (h : a.toNat < 2 ^ 21) : N a = s.mem a := by
    have out {m b n f} (hb : 2 ^ 21 ≤ b.toNat) (hn : b.toNat + n ≤ 2 ^ 64) : lay m b n f a = m a := by rw [lay, if_neg]; rw [BitVec.toNat_sub]; omega
    simp only [N]; rw [out (by omega) (by omega), out (by omega) (by omega), out (by omega) (by omega), out (by omega) (by omega)]
  have consts k (hk : k ≤ 1024) : Constants (bare sym) p N [(w0, 8 * size), (sp - .ofNat 64 k, k)] := fun j d e => by
    obtain ⟨a, b, c⟩ := data j d e
    refine ⟨a, by show (sym _).toNat + _ ≤ _; omega, fun o ho => (low _ (by show (sym _ + _).toNat < _; rw [toNat_plus (by omega)]; omega)).trans (c o ho), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> refine .inr ?_ <;> show (sym _).toNat + _ ≤ _ <;> simp only [e4 _ hk] <;> omega
  refine ⟨⟨reg, N, sym (.code entry)⟩, rs, ?_, ?_, space, fun i hi => word_of fun j hj => ?_, fun j hj => ?_, fun s' B => ?_, fun k n may near hn' sub => R _ _ (fun st a m => ?_) (fun a l => (low a (by omega)).trans (M a l)) fun e he => ?_⟩
  · rintro args rfl
    simp only [List.length_cons] at hn given
    exact ⟨rfl, by simp only [rs]; exact given, fun g => by simp only [reg, Asm.Abi.sp, mx g]; rw [if_neg (by decide), if_neg (by decide)]; decide, fun e he => (space _ (fx e he).1).trans (fx e he).2, by simp only [rs]; exact consts _ below, by simp only [rs]; omega,
      by simp only [rs, Asm.Apart, e4 _ below]; omega, fun _ => by simp only [rs]; omega, by omega⟩
  · rintro rfl
    have rs : reg A64.spLoc = sp := rs
    have e5 := e4 32 (by omega)
    exact ⟨rfl, by simp only [rs]; exact given, by simp only [rs]; exact consts 32 (by omega), by simp only [rs]; omega, by simp only [rs, Asm.Apart]; exact .inr (by rw [show (32 : W) = .ofNat 64 32 from rfl, e5]; omega), by simp only [rs]; omega⟩
  · simp only [N]
    rw [lay_out (k := 2 ^ 18) (by unfold Asm.Apart; omega) (by omega) (by omega) (by omega), lay_in (by omega) (by omega)]
  · have b0 : N (δ + .ofNat 64 (2 * j)) = _ := lay_in (by omega) (by omega)
    have b1 : N (δ + .ofNat 64 (2 * j) + 1) = .ofNat 8 (dg ((2 * j + 1) / 2) >>> (8 * ((2 * j + 1) % 2))) := by
      rw [show (1 : W) = .ofNat 64 1 from rfl, plus]; exact lay_in (by omega) (by omega)
    simp only [digitAt, Mem.word, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, show min 8 2 = 2 from rfl, Mem.readNat, b0, b1, BitVec.toNat_ofNat,
      show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, Nat.shiftRight_eq_div_pow]
    omega
  · unfold Asm.Abi.Back at B; split at B <;> rename_i q
    · rw [B.1]; simp only [reg, Asm.Abi.sp, q]; exact w
    · have rs : reg 4 = sp := by rw [Asm.Abi.sp, if_neg q] at rs; exact rs
      rw [B.1]; simp only [rs, stack 0 (by omega)]; exact w
  · have inside {b : W} {n} (h : Within b n ⟨0, a, 1, st, []⟩) (hb : b.toNat + n ≤ 2 ^ 22) : b.toNat ≤ a.toNat ∧ a.toNat < 2 ^ 22 := by
      obtain ⟨o, x, y⟩ := h; dsimp only at x y; rw [y, toNat_plus (by omega)]; omega
    have sv : A.saved ≤ 8 := by unfold Asm.Abi.saved; split <;> omega
    obtain (z | ⟨z, j, d, e, x⟩ | x | ⟨z, x⟩ | ⟨i, k', x, y⟩) | ⟨z, x | x⟩ := sub st a m
    · cases z
    · have := data j d e; exact ⟨(inside x (by show (sym _).toNat + _ ≤ _; omega)).2, fun q => by cases q.symm.trans z⟩
    · have := inside x (by unfold Asm.Abi.own; rw [e4 _ below]; omega); rw [e4 _ below] at this; omega
    · unfold Asm.Abi.Above at x; split at x
      · have := inside x (by rw [e4 _ (by omega)]; omega); rw [e4 _ (by omega)] at this; omega
      · have := inside x (by omega); omega
    · obtain ⟨o, x1, x2⟩ := x; dsimp only at x1 x2
      have : i + (k' - 1) < size := (y _ (by omega)).elim (near _) fun q => by obtain ⟨e, he, q⟩ := List.mem_map.1 q.2; exact q ▸ (fx e he).1
      rw [x2, plus, toNat_plus (by omega)]; omega
    · have := inside x (by omega); omega
    · have := inside x (by omega); omega
  · obtain ⟨x, y, z, v⟩ := b e he
    simp only [reg, if_neg y, if_neg z]; split
    · exact v ‹_›
    · exact x
/-- Each unit has a task inside its space. -/
theorem tasks_inside : ∀ V ∈ [planes false, planes true, pairs false, pairs true, trios384, trios521], V.size ≤ 2 ^ 15 ∧ ∀ u ∈ V.units, ∃ args t, args.length < 16 ∧ V.task u (fun _ => 0) args = some t ∧ ∀ i, t.Near i → i < V.size := fun V hV => by
  have : [planes false, planes true, pairs false, pairs true, trios384, trios521].all (fun V => V.size ≤ 2 ^ 15 && V.units.all fun u =>
      ([[32, 64, 96, 8, 8, 0], [32, 64, 96, 8, 0], [32, 64, 96, 8, 8], [32, 64, 8, 8], [32, 64, 8, 4], [32, 64, 8, 0], [32, 64, 96, 8], [32, 64, 8], [32, 8, 0], [32, 8]].any fun args => args.length < 16 &&
        (V.task u (fun _ => 0) args).any fun t => (t.written ++ t.sources).all (· < V.size) && t.beside.all fun r => r.1 + r.2 ≤ V.size)) = true := by decide +kernel
  have := List.all_eq_true.1 this V hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Option.any_eq_true, List.mem_append] at this
  refine ⟨this.1, fun u hu => let ⟨a, _, l, t, e, x, y⟩ := this.2 u hu; ⟨a, t, l, e, fun i h => ?_⟩⟩
  rcases h with h | h | ⟨r, h, _, z⟩
  exacts [x i (.inl h), x i (.inr h), Nat.lt_of_lt_of_le z (y r h)]

end Compose
