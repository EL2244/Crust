import Honest.KTrue
/-! Form, Own and the tests on opened values in an honest key generation. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.zp play comAt
noncomputable section
theorem len_tab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem len_coords {F E : Type} [Field F] [Field E] (X : Ext F E) (e : E) : (coords X e).length = X.dim := len_tab _ _
theorem bit_or (b : Bool) : (Sig.Circ.bit b : FP) = 0 ∨ (Sig.Circ.bit b : FP) = 1 := by
  cases b
  · exact .inl Sig.Circ.bit_false
  · exact .inr Sig.Circ.bit_true
theorem iv_or (p : Prop) [Decidable p] : (Sig.iv p : FP) = 0 ∨ (Sig.iv p : FP) = 1 := by
  unfold Sig.iv; split
  · exact .inr rfl
  · exact .inl rfl

theorem three_or (a b c : Bool) : let z : FP := Sig.Circ.bit c * (Sig.Circ.bit a + Sig.Circ.bit b); z = 0 ∨ z = 1 ∨ z = 2 := by
  rcases bit_or a with x | x <;> rcases bit_or b with y | y <;> rcases bit_or c with z | z <;> simp only [x, y, z] <;> grind
theorem opened_core {zp : Nat → FP} {s : Pl → FP} {z1 z2 z8 : Nat → FP} (T : AllTrue s ((keygen realC).log zp) zp 0)
    (r0 : ∀ j, j < 22628 → zp j = z1 j) (r2 : ∀ j, j < 8064 → zp (22628 + j) = z2 j) (r7 : ∀ j, j < 92 → zp (38099 + j) = z8 j)
    (h0 : ∀ n, n < 22628 → z1 n ≠ 0) :
    (∀ n, n < 22628 → LK.NzSquare (z1 n)) ∧ (∀ j, j < 6500 → z2 j = 0 ∨ z2 j = 1 ∨ z2 j = 2) ∧ ∀ j, j < 92 → z8 j = 0 ∨ z8 j = 1 := by
  obtain ⟨o1, o2⟩ := LK.opens T
  have nz : ∀ n, n < 22628 → LK.NzSquare (zp n) := fun n hn => ⟨fun e => h0 n hn ((r0 n hn).symm.trans e), _, (o1 n hn).symm⟩
  obtain ⟨b2, b8⟩ := o2 nz
  refine ⟨fun n hn => r0 n hn ▸ nz n hn, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← r2 j (by omega), b2 j hj]; exact three_or _ _ _
  · rw [← r7 j hj, b8 j hj]; exact iv_or _
theorem lens_at : ((PE.kgLens.take 0).sum = 0 ∧ PE.kgLens.getD 0 0 = 22628) ∧ ((PE.kgLens.take 1).sum = 22628 ∧ PE.kgLens.getD 1 0 = 8064) ∧
    (PE.kgLens.take 7).sum = 38099 ∧ PE.kgLens.getD 7 0 = 92 := by decide

variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .keygen)
include hk in
theorem lst_K {r : Nat} {L : Lst} (hL : R.lst r = some L) :
    (r = 1 ∧ L.snd = R.places ∧ L.len = fun _ => (0, 0)) ∨ (r = 15 ∧ L.snd = R.D ∧ L.len = fun _ => (12, 32)) ∨
    ((r = 17 ∨ r = 19) ∧ L.snd = R.D ∧ L.len = fun _ => (12, 0)) ∨
    (r = 20 ∧ L.snd = R.S ∧ L.len = fun i => (if i ∈ R.D then 60 else 12, 32)) ∨ (r = 21 ∧ L.snd = R.S ∧ L.len = fun _ => (0, 0)) := by
  have np : ¬ R.pk := PE.npk_of (by rw [hk]; decide)
  have nr : ¬ R.kind = .reshare := by rw [hk]; decide
  unfold Par.lst at hL
  rw [if_neg np, PE.k_kg hk] at hL
  by_cases c1 : r = 1
  · rw [if_pos c1] at hL; cases hL; exact .inl ⟨c1, rfl, rfl⟩
  rw [if_neg c1, if_neg nr] at hL
  by_cases c2 : r = 15
  · rw [if_pos c2] at hL; cases hL; exact .inr (.inl ⟨c2, rfl, rfl⟩)
  rw [if_neg c2] at hL
  by_cases c3 : r = 15 + 2 ∨ r = 15 + 4
  · rw [if_pos c3] at hL; cases hL; exact .inr (.inr (.inl ⟨c3, rfl, rfl⟩))
  rw [if_neg c3] at hL
  by_cases c4 : r = 15 + 5
  · rw [if_pos c4] at hL; cases hL; exact .inr (.inr (.inr (.inl ⟨c4, rfl, rfl⟩)))
  rw [if_neg c4] at hL
  by_cases c5 : r = 15 + 6
  · rw [if_pos c5] at hL; cases hL; exact .inr (.inr (.inr (.inr ⟨c5, rfl, rfl⟩)))
  rw [if_neg c5] at hL; cases hL
include hk in
theorem ent_len_K (v : View) {j : Id} {tr : List Reply} {L : Lst} (hL : R.lst tr.length = some L) (hj : j ∈ L.snd) :
    (R.sendKB v j tr).ent.Len (L.len j) := by
  have dp := PE.dimP
  have dq := PE.dimQ
  have k := PE.k_kg hk
  unfold Par.sendKB
  dsimp only
  rcases lst_K hk hL with ⟨r, -, e⟩ | ⟨r, s, e⟩ | ⟨r | r, s, e⟩ | ⟨r, s, e⟩ | ⟨r, s, e⟩
  · rw [e, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact ⟨rfl, rfl⟩
  · rw [s] at hj
    rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun x => x hj), if_pos (by omega)]
    exact ⟨(len_coords _ _).trans dp, len_tab _ _⟩
  · rw [s] at hj
    rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun x => x hj), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    exact ⟨(len_coords _ _).trans dp, rfl⟩
  · rw [s] at hj
    rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun x => x hj), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨(len_coords _ _).trans dp, rfl⟩
  · rw [e, if_neg (by omega), if_pos (by omega)]
    unfold Par.gate
    dsimp only
    refine ⟨?_, (len_coords _ _).trans dq⟩
    by_cases c : j ∈ R.D
    · simp only [if_pos c, List.length_append, len_coords, dp]
    · simp only [if_neg c, List.length_append, len_coords, dp, List.length_nil]
  · rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases c : j ∈ R.D
    · rw [if_neg (fun x => x c), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨rfl, rfl⟩
    · rw [if_pos c]; exact ⟨rfl, rfl⟩
include hk in
theorem stop_K (i : Id) : R.stop i = 22 := by
  haveI := PE.Plain.of_kg hk
  rw [PE.stop_plain, if_neg (by rw [hk]; decide), PE.k_kg hk]
include h hk
theorem snd_K {r : Nat} {L : Lst} (hL : R.lst r = some L) {j : Id} (hj : j ∈ L.snd) : j ∈ R.places := by
  have e := places_K h hk
  rcases lst_K hk hL with ⟨-, s, -⟩ | ⟨-, s, -⟩ | ⟨-, s, -⟩ | ⟨-, s, -⟩ | ⟨-, s, -⟩ <;> rw [s] at hj
  · exact hj
  · exact e ▸ PE.D_sub h.1 hj
  · exact e ▸ PE.D_sub h.1 hj
  · exact e ▸ hj
  · exact e ▸ hj
omit h in
theorem msg_form {r : Nat} (h22 : r < 22) {i : Id} (hi : i ∈ R.places) :
    msg R A ω key sd r i = R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i) :=
  if_pos ⟨hi, .inl (by rw [stop_K hk]; exact h22)⟩
omit h in
theorem send_K (v : View) (k : Vec) (i : Id) (tr : List Reply) : R.send v k i tr = R.sendKB v i tr := by
  haveI := PE.Plain.of_kg hk
  rw [PE.send_plain, if_neg (by rw [hk]; decide)]
omit h hk in
theorem sum_len (r : Nat) : (comAt R A ω key sd r).sum.Len (R.sumLen r) := by
  rw [com_sum]; exact ⟨len_tab _ _, len_tab _ _⟩
omit h in
theorem word_K (r : Nat) : R.WordOk r (comAt R A ω key sd r).word := by
  rw [com_word R A ω key sd (PE.npk_of (by rw [hk]; decide))]
  exact fun x => by rw [hk] at x; exact absurd x.1 (by decide)

theorem own_K {r : Nat} (h22 : r < 22) {i : Id} (hi : i ∈ R.places) (L : Lst) (hL : R.lst r = some L) (hs : i ∈ L.snd) :
    (comAt R A ω key sd r).ents i = (R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i)).ent := by
  have _ := h
  rw [com_ents, hL]
  dsimp only
  rw [if_pos hs, msg_form A ω key sd hk h22 hi]
theorem form_K {r : Nat} (h22 : r < 22) {i : Id} (hi : i ∈ R.places) : R.Form i r (repAt R A ω key sd r i) := by
  have _ := hi
  haveI := PE.Plain.of_kg hk
  rw [PE.form_plain]
  refine ⟨sum_len A ω key sd r, word_K A ω key sd hk r, fun L hL j hj => ?_, fun h0 j => ?_⟩
  · show ((comAt R A ω key sd r).ents j).Len _
    rw [own_K A ω key sd h hk h22 (snd_K h hk hL hj) L hL hj, send_K hk]
    exact ent_len_K hk _ (by rw [tr_len]; exact hL) hj
  · subst h0
    have m : j ∈ R.D → msg R A ω key sd 0 j = R.dealMsg (vw ω j) j := fun hj => by
      rw [msg_form A ω key sd hk h22 (places_K h hk ▸ PE.D_sub h.1 hj), send_K hk]
      unfold Par.sendKB
      dsimp only
      rw [if_pos (tr_len R A ω key sd 0 j)]
    obtain ⟨a, b⟩ := rep_pieces R A ω key sd 0 i j
    refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [a, m s.1]; unfold Par.dealMsg Par.piece; dsimp only; rw [if_pos s, if_pos s]; exact ⟨len_tab _ _, len_tab _ _⟩
    · rw [b, m s.1]; unfold Par.dealMsg Par.piece; dsimp only; rw [if_pos s, if_pos s]; exact ⟨len_tab _ _, len_tab _ _⟩

omit h in
theorem row_K {r j : Nat} (hr : r < 14) (hj : j < PE.kgLens.getD r 0) :
    R.zp (play R A ω key sd 21).cs ((PE.kgLens.take r).sum + j) = (comAt R A ω key sd (r + 1)).sum.p.getD j 0 := by
  rw [← cs_get R A ω key sd (show r + 1 < 21 by omega)]
  have hl := cs_len R A ω key sd 21
  generalize (play R A ω key sd 21).cs = c0 at hl
  unfold Par.zp
  rw [PE.lens_kg hk, PE.rowOf_at _ _ r j (by simp; omega) hj]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  rw [Nat.add_comm 1 r, List.getElem?_eq_getElem (by omega)]; rfl
omit h hk in
theorem rare_K (hr : ¬ RareK R A ω key sd) : (∀ n, n < 22628 → (comAt R A ω key sd 1).sum.p.getD n 0 ≠ 0) ∧
    3840 ≤ ((List.range 6500).filter fun j => (comAt R A ω key sd 2).sum.p.getD j 0 = 0).length ∧
    73 ≤ ((List.range 92).filter fun j => (comAt R A ω key sd 8).sum.p.getD j 0 = 1).length := by
  rw [← cs_get R A ω key sd (show 1 < 22 by omega), ← cs_get R A ω key sd (show 2 < 22 by omega),
    ← cs_get R A ω key sd (show 8 < 22 by omega)]
  exact ⟨fun n hn e => hr (.inl ⟨n, hn, e⟩), Nat.le_of_not_lt fun e => hr (.inr (.inl e)),
    Nat.le_of_not_lt fun e => hr (.inr (.inr (.inl e)))⟩
theorem opened_K (hr : ¬ RareK R A ω key sd) :
    (∀ n, n < 22628 → LK.NzSquare ((comAt R A ω key sd 1).sum.p.getD n 0)) ∧
    ((∀ j, j < 6500 → (comAt R A ω key sd 2).sum.p.getD j 0 = 0 ∨ (comAt R A ω key sd 2).sum.p.getD j 0 = 1 ∨ (comAt R A ω key sd 2).sum.p.getD j 0 = 2) ∧
      3840 ≤ ((List.range 6500).filter fun j => (comAt R A ω key sd 2).sum.p.getD j 0 = 0).length) ∧
    (∀ j, j < 92 → (comAt R A ω key sd 8).sum.p.getD j 0 = 0 ∨ (comAt R A ω key sd 8).sum.p.getD j 0 = 1) ∧
      73 ≤ ((List.range 92).filter fun j => (comAt R A ω key sd 8).sum.p.getD j 0 = 1).length := by
  obtain ⟨n0, n2, n8⟩ := rare_K A ω key sd hr
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a7, b7⟩ := lens_at
  have C := opened_core (z1 := fun n => (comAt R A ω key sd 1).sum.p.getD n 0) (z2 := fun n => (comAt R A ω key sd 2).sum.p.getD n 0)
    (z8 := fun n => (comAt R A ω key sd 8).sum.p.getD n 0) (PE.good_true hk (good_K A ω key sd h hk))
    (fun j hj => by have := row_K A ω key sd hk (r := 0) (j := j) (by omega) (by omega); rwa [a0, Nat.zero_add] at this)
    (fun j hj => by have := row_K A ω key sd hk (r := 1) (j := j) (by omega) (by omega); rwa [a1] at this)
    (fun j hj => by have := row_K A ω key sd hk (r := 7) (j := j) (by omega) (by omega); rwa [a7] at this) n0
  exact ⟨C.1, ⟨C.2.1, n2⟩, C.2.2, n8⟩
theorem open_K (hr : ¬ RareK R A ω key sd) {r : Nat} (h15 : r < 15) : R.testKB (play R A ω key sd r).cs (comAt R A ω key sd r) := by
  obtain ⟨a, b, c⟩ := opened_K A ω key sd h hk hr
  have k := PE.k_kg hk
  have l := cs_len R A ω key sd r
  have s1 := (sum_len (R := R) A ω key sd 1).1
  unfold Par.sumLen at s1
  rw [if_neg (by rw [hk]; decide), if_neg (PE.npk_of (by rw [hk]; decide)), if_pos (by omega), PE.lens_kg hk] at s1
  have s1' : (comAt R A ω key sd 1).sum.p.length = 22628 := s1
  unfold Par.testKB
  dsimp only
  rw [l]
  refine ⟨fun e y hy => ?_, fun _ e => ?_, fun _ e => ?_, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩
  · subst e
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
    have := a n (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn] at this
  · subst e; exact b
  · subst e; exact c
end
end E2E.Hon
