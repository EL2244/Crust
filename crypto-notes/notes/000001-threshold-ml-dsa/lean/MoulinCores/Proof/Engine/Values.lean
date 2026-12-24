import MoulinCores.Proof.Engine.Gates
import MoulinCores.Proof.Engine.Spec
import MoulinCores.Proof.Circuits.Lifts
import MoulinCores.Proof.Lift.Basics

/-! # Open places, public values, claims, ties and terms on a true run -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame
  Frame.Order
namespace Values
open Wired Gates Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
  {h : (F.setting C C').Hand} {x : p.Party → F.Index → Vec 6 Fq} {named : F.Values} {r : ℕ} {s₁ : Vec 5 ℤ}

theorem twisted_cross (x s : Vec 5 ℤ) (c : Fin 256) : twisted (fun i => x i) (fun i => s i) c = (cross x s c : Short) := by
  rw [twisted, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, cross, Finset.sum_apply, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul, Int.cast_sum, ← (Equiv.subLeft c).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  simp only [divNat_pair, modNat_pair, Equiv.subLeft_apply, conj, elt, sub_sub_cancel_left]
  by_cases h0 : e = 0
  · subst h0; simp
  · have : e ≤ c ↔ ¬ c ≤ c - e := by
      have : e.val ≠ 0 := fun z => h0 (Fin.ext z)
      have := c.2; have := e.2
      simp only [Fin.le_def, Fin.sub_def]; omega
    by_cases h1 : e ≤ c
    · simp [h0, h1, this.1 h1]
    · simp [h0, h1, not_not.1 (mt this.2 h1)]
theorem keyAt_fair (hF : Fair (o.program' L) s₁ h) {s} : keyAt h s = fun i => (s₁ i : Short) := funext fun i => by
  rw [keyAt, hF.2, map_intCast]; exact rd_intCast _ _ _
theorem nonceBits_eq (a i) : (fun v => gateBits h.t 0 a i (.inl v)) = nonceBits o h.t a i := funext fun | none | some _ => rfl
theorem lifted_run (hc : F.nonce.gates.Layered) {a} (ha : o.Has .nonces a) (hr : F.nonce.gates.depth ≤ r) (i b) :
    (o.program' L).truth h x (run o L h x named r) (.lifted a i b) = shown o h.t s₁ (.lifted a i b) := by
  rw [truth_lifted h x _ ha, gateBits_prior (z := .lifted a i b) hc ha (show _ < _ + 1 by omega), gate_run hc ha hr, nonceBits_eq (o := o)]
  exact (if_pos ha).symm
/-- On a true run the wire of a nonce holds the value of its circuit. -/
theorem nonceValue_run (hc : F.nonce.gates.Layered) (hV : (o.program' L).Values h) {a} (ha : o.Has .nonces a)
    (hr : F.nonce.gates.depth + 1 ≤ r) (i) : nonceValue h.t (run o L h x named r) a i = (nonceX o h.t a i : Short) := by
  have sq (b) : run o L h x named r (.square a i b) = square (Wired.tot h.t (·.1.roots a i b)) :=
    (run_true (y := .square a i b) ha (.inr (.inl rfl)) le_rfl (show 1 ≤ r by omega)).trans (truth_square x _ hV ha)
  have sg : run o L h x named r (.sign a i) = square (Wired.tot h.t (·.1.sign a i)) :=
    (run_true (y := .sign a i) ha (.inr (.inl rfl)) le_rfl (show 1 ≤ r by omega)).trans (truth_sign x _ hV ha)
  have li (b) : run o L h x named r (.lifted a i b) = (F.nonce.out b).value () (F.nonce.gates.wires () (nonceBits o h.t a i)) +
      parity (Wired.tot h.t (·.1.roots a i b)) :=
    (run_true (y := .lifted a i b) ha (.inr (.inr rfl)) (show 1 ≤ _ + 1 by omega) hr).trans
      ((lifted_run (s₁ := 0) hc ha (by omega) i b).trans (if_pos ha))
  have two (u v : Bit) : u + v + v = u := by revert u v; decide
  rw [nonceValue, sg, lifted_true, nonceX, NonceCircuit.value, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← weighed_bits (n := 16)]
  refine congrArg₂ (· - ·) (congrArg _ (funext fun b => ?_)) rfl
  rw [sq, li, lifted_true, Proof.xor_val, two]
theorem nonceValue_prior {a} (ha : o.Has .nonces a) (c e) : nonceValue h.t (prior o L (.cover a c) e) a = nonceValue h.t e a := by
  funext i
  have l (b) : prior o L (.cover a c) e (.lifted a i b) = e (.lifted a i b) := before_uses (x := .lifted a i b) ha (show _ + 1 < _ + 2 by omega) e
  have s (b) : prior o L (.cover a c) e (.square a i b) = e (.square a i b) := before_uses (x := .square a i b) ha (show 1 < _ + 2 by omega) e
  have g : prior o L (.cover a c) e (.sign a i) = e (.sign a i) := before_uses (x := .sign a i) ha (show 1 < _ + 2 by omega) e
  simp only [nonceValue, l, s, g]
theorem opened_run (hc : F.nonce.gates.Layered) (hF : Fair (o.program' L) s₁ h) {y how} (hy : (o.program' L).Opens y how)
    (hr : (o.program' L).round y ≤ r + 1) : (o.program' L).truth h x (run o L h x named r) y = shown o h.t s₁ y := by
  obtain ⟨u, k⟩ := opens_iff.1 hy
  rw [round_uses u] at hr
  cases y
  case square => exact (truth_square x _ hF.1 u).trans (if_pos u).symm
  case sign => exact (truth_sign x _ hF.1 u).trans (if_pos u).symm
  case root => exact (truth_root x _ hF.1 u).trans (if_pos u).symm
  case lifted a i b => exact lifted_run hc u (by change _ + 1 ≤ _ at hr; omega) i b
  case cover a c =>
    rw [truth_cover x _ hF.1 u, nonceValue_prior u, keyAt_fair hF,
      show nonceValue h.t _ a = _ from funext (nonceValue_run hc hF.1 u (by change _ + 2 ≤ _ at hr; omega)), twisted_cross]
    exact (if_pos u).symm
  case difference a =>
    have sq (b) : run o L h x named r (.root a b) = square (Wired.tot h.t (·.1.beta a b)) :=
      (run_true (y := .root a b) u (.inr (.inl rfl)) le_rfl (by change 2 ≤ _ at hr; change 1 ≤ r; omega)).trans (truth_root x _ hF.1 u)
    rw [truth_difference x _ hF.1 u, Circuits.difference]
    refine Eq.trans ?_ (if_pos u).symm
    refine congrArg₂ (· - ·) (Nat.cast_sum _ _).symm (Eq.trans (congrArg _ (funext fun b => ?_)) (weighed_bits (n := 40) _))
    rw [sq, lifted_true]; rfl
  all_goals simp [cls] at k

theorem one_le_round {y} (u : Uses o y) (k : cls y ≠ .kept) : 1 ≤ o.round y := by
  cases y <;> first | exact absurd rfl k | exact sends_pos | (simp only [Order.round]; omega) | exact le_rfl
theorem pub_zero {G : Setting} {P : G.Program} {y : G.Place} {c} (hc : roleClass (P.role y) = some c) (k : c = .input ∨ c = .kept ∨ c = .loose) (e) :
    P.pub e y = 0 := by
  unfold Program.pub
  rcases h : P.role y with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [h] at hc <;> cases hc <;>
    first | rfl | simp at k
theorem pub_idle {y} (u : ¬ Uses o y) (e) : (o.program' L).pub e y = 0 := by unfold Program.pub; rw [role_idle u]
theorem run_unformed {G : Setting} [G.Chosen] (P : G.Program) (h x named r y) (hy : ¬ P.Formed y) :
    P.run h x named r y = if 1 ≤ P.round y ∧ P.round y ≤ r then named y else 0 := by
  split_ifs with c
  · exact run_named P h x named c.1 c.2 hy
  · by_cases z : P.round y = 0
    exacts [run_of_zero P h x named z r, run_of_lt P h x named (by omega)]
theorem pub_run (hc : F.nonce.gates.Layered) (hF : Fair (o.program' L) s₁ h) (y) : (o.program' L).pub (run o L h x named r) y =
    if (o.program' L).round y ≤ r then (if ∃ how, (o.program' L).Opens y how then shown o h.t s₁ y else (o.program' L).pub named y) else 0 := by
  by_cases u : Uses o y
  swap
  · rw [pub_idle u, pub_idle u, if_neg (c := ∃ _, _) fun ⟨_, z⟩ => u (opens_iff.1 z).1, ite_self]
  by_cases k : cls y = .input ∨ cls y = .kept ∨ cls y = .loose
  · have n : ¬ ∃ how, (o.program' L).Opens y how := fun ⟨_, z⟩ => by
      rcases (opens_iff.1 z).2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at k <;> simp at k
    rw [pub_zero (class_role u) k, pub_zero (class_role u) k, if_neg n, ite_self]
  have k' := (not_or.1 k).imp id not_or.1
  rw [pub_uses u k', pub_uses u k']
  split_ifs with hr ho
  · obtain ⟨how, z⟩ := ho
    refine (run_true u (.inr ((opens_iff.1 z).2.imp (·.2) (·.2))) (one_le_round u k'.2.1) (round_uses (L := L) u ▸ hr)).trans ?_
    exact opened_run hc hF z (by omega)
  · refine run_named' u (fun f => ?_) (one_le_round u k'.2.1) (round_uses (L := L) u ▸ hr)
    rcases ((formed_iff k'.1).1 f).2 with e | e | e
    exacts [k'.2.1 e, ho ⟨_, opens_fixed.2 ⟨u, e⟩⟩, ho ⟨_, opens_covered.2 ⟨u, e⟩⟩]
  · exact run_of_lt _ h x named (by omega)

theorem loose_tagging (y) : (o.program' L).Loose y ↔ Tagging o y :=
  loose_iff.trans (by cases y <;> first | exact and_iff_left rfl | exact iff_of_false (nomatch ·.2) id)

/-! ## Words, claims and ties -/
theorem gamma_spell (B : Word) : ∑ i, gammaWeight i * (spell B (.inl i)).val = tie B := by
  have := Proof.gamma_eq fun i => spell B (.inl i) = 1
  have v (b : Bit) : (decide (b = 1)).toNat = b.val := by revert b; decide
  simp only [v] at this
  have n : ∑ i : Fin 23, 2 ^ i.val * (spell B (.inl i)).val = B := number_bitAt B.2
  rw [this, n, tie]
theorem word_spell (B : Word) : Fin.ofNat (2 ^ 23) (number fun i => spell B (.inl i)) = B :=
  Fin.ext ((congrArg (· % 2 ^ 23) (number_bitAt B.2)).trans (Nat.mod_eq_of_lt B.2))
theorem tie_larger (ξ : Fq) : (tie (larger ξ) : Fq) = ξ := by rw [(encodes.1 ξ).1, ZMod.natCast_zmod_val]
theorem tie_val {B : Word} {ξ : Fq} (e : (tie B : Fq) = ξ) : tie B = ξ.val := by rw [← e, ZMod.val_cast_of_lt (encodes.2 B).1]
theorem few (ok : F.Ok) (o : F.Order) (a g) : #{d | o.dealer (a, g, d) ∈ C'.1} ≤ F.e.f :=
  (card_le_card_of_injOn (fun d => o.dealer (a, g, d)) (fun _ hd => (mem_filter.1 hd).2) fun _ _ _ _ e => (F.dealer o.crew o.turn a g).injective e).trans
    (C'.2.le.trans ok.engine.2.1)
/-- The words, dealer by dealer. -/
theorem wordsOf_eq (ok : F.Ok) (t : F.Streams) (a g d) : wordsOf C' o t named a g d =
    let B := Fin.ofNat (2 ^ 23) (number fun i => inputBits C' o t named (a, g, d) (.inl i))
    if o.dealer (a, g, d) ∈ C'.1 ∧ tie B = ((Over.tot o t).xi (a, g, d)).val then B else larger ((Over.tot o t).xi (a, g, d)) := by
  simp only [wordsOf, dealt, dif_pos (few ok o a), Engine.Dealt.enter, mem_filter, mem_univ, true_and, inputBits]
  by_cases hd : o.dealer (a, g, d) ∈ C'.1
  · simp only [hd, if_true, true_and]; rfl
  · simp only [hd, if_false, false_and]
theorem tie_words (ok : F.Ok) (t : F.Streams) (a g d) : (tie (wordsOf C' o t named a g d) : Fq) = (Over.tot o t).xi (a, g, d) := by
  rw [wordsOf_eq ok]
  dsimp only
  split_ifs with c
  exacts [by rw [c.2, ZMod.natCast_zmod_val], tie_larger _]
theorem firstWords_eq (ok : F.Ok) (t : F.Streams) (a g d) : firstWords C' o t a g d = larger ((Over.tot o t).xi (a, g, d)) := by
  simp only [firstWords, dealt, dif_pos (few ok o a), Engine.Dealt.enter, Option.elim, ite_self]
  exact ite_self _
theorem tie_nat (ok : F.Ok) (t : F.Streams) (a g d) : tie (wordsOf C' o t named a g d) = tie (firstWords C' o t a g d) := by
  rw [firstWords_eq ok, tie_val (tie_words ok t a g d), (encodes.1 _).1]
/-- The words at the birth and those that stand have the same residues. -/
theorem residues_first (ok : F.Ok) (t : F.Streams) (a) : F.e.residues (firstWords C' o t a) = F.e.residues (wordsOf C' o t named a) :=
  funext fun i => by simp only [Engine.residues, Engine.residue, tie_nat (named := named) ok t a]
/-- The bits that stand, put into the words at the birth of a group, give the words that stand. -/
theorem amend_words (ok : F.Ok) (t : F.Streams) (a g) {v : F.e.Dealt} {ω : F.e.Words} (hω : ω g = firstWords C' o t a g)
    (hb : v.bad g = (o.dealt (C' := C') t a (some named)).bad g) (hv : ∀ d ∈ v.bad g, v.bits g d = (o.dealt (C' := C') t a (some named)).bits g d) :
    amend v ω g = wordsOf C' o t named a g := funext fun d => by
  have e := tie_nat (C' := C') (o := o) (named := named) ok t a g d
  unfold amend
  rw [hb] at hv
  rw [hb, hω]
  by_cases hd : d ∈ (o.dealt (C' := C') t a (some named)).bad g
  · have w : wordsOf C' o t named a g d = (o.dealt (C' := C') t a (some named)).bits g d := if_pos hd
    rw [hv d hd, if_pos ⟨hd, w ▸ e⟩, w]
  · rw [if_neg fun c => hd c.1, firstWords_eq ok]; exact (if_neg hd).symm
/-- Under true ties the entered bits spell the words. -/
theorem spell_words (ok : F.Ok) {t : F.Streams} (ht : Ties C' o t named) {a g} (ha : o.New a (F.home g)) (d) :
    inputBits C' o t named (a, g, d) = spell (wordsOf C' o t named a g d) := by
  rw [wordsOf_eq ok]
  dsimp only
  by_cases hd : o.dealer (a, g, d) ∈ C'.1
  · obtain ⟨B, e, e'⟩ := ht (a, g, d) ha hd
    rw [e, word_spell, if_pos ⟨hd, tie_val e'⟩]
  · rw [if_neg fun c => hd c.1]; exact funext fun i => if_neg hd
theorem words_residue (ok : F.Ok) (t : F.Streams) (car : (F.setting C C').Cars) (a i) : coreValue o t car a i =
    if o.New a (p.slot i) then F.e.residues (wordsOf C' o t named a) i else car .residue (a, i) := by
  unfold coreValue
  refine if_congr Iff.rfl (sum_congr rfl fun d _ => ?_) rfl
  exact congrArg (_ * ·) (tie_words (C' := C') (named := named) ok t a _ d).symm
theorem inputBit_run {c : F.Column} (hc : o.New c.1 (F.home c.2.1)) (hr : 1 ≤ r) :
    inputBit o h.t (run o L h x named r) c = inputBits C' o h.t named c := funext (input_run hc hr)
theorem ties_iff (ok : F.Ok) (hr : (o.program' L).depth ≤ r) : ((∀ c, (o.program' L).Holds h (run o L h x named r) c) ∧
    ((o.program' L).Linked → (o.program' L).gap h (run o L h x named r) = 0)) ↔ Ties C' o h.t named := by
  have bits {c : F.Column} (hc : o.New c.1 (F.home c.2.1)) {n} (hn : 1 < n) :
      inputBit o h.t ((o.program' L).before n (run o L h x named r)) c = inputBits C' o h.t named c :=
    (funext (inputBit_before hc hn _)).trans (inputBit_run hc (by have := Depth.five L hc; omega))
  refine ⟨fun ⟨H, g⟩ c hc _ => ?_, fun T => ?_⟩
  · obtain ⟨B, e⟩ := (ok.circuits.1.claims (inputBits C' o h.t named c)).1 fun i => by
      have := (holds_iff _ h (c, i)).1 (H _) hc
      rwa [bits hc (by have := Depth.five L hc; omega)] at this
    have := congrFun (g ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ c, hc⟩)⟩) ⟨(), c⟩
    rw [gap_eq, if_pos hc, bits hc Nat.one_lt_two, e, gamma_spell] at this
    exact ⟨B, e, sub_eq_zero.1 this⟩
  · refine ⟨fun c => (holds_iff _ h c).2 fun hc => ?_, fun _ => funext fun ⟨u, c⟩ => ?_⟩
    · rw [bits hc (by have := Depth.five L hc; omega)]
      exact (ok.circuits.1.claims _).2 ⟨_, spell_words ok T hc c.1.2.2⟩ _
    · rw [gap_eq]
      split_ifs with hc
      · rw [bits hc Nat.one_lt_two, show inputBits C' o h.t named c = _ from spell_words ok T hc c.2.2, gamma_spell, tie_words ok]
        exact sub_self _
      · rfl
end Values
open Values Wired

theorem valuesShown : ValuesShown := fun _ _ _ _ _ _ _ _ _ _ _ g _ hF =>
  ⟨fun _ _ hy hr => opened_run g.frame.circuits.2.1.1 hF hy hr, loose_tagging, pub_run g.frame.circuits.2.1.1 hF, run_unformed _ _ _ _ _⟩

theorem valuesTerms : ValuesTerms := by
  intro p F C C' X o s₁ h x named g _ P _
  refine ⟨fun r hr => ties_iff g.frame hr, fun a i e => (wire_coreWire _ h e a i).trans (words_residue g.frame _ _ a i),
    fun a e ha => (summed_terms e h ha).trans (funext fun i => by rw [wire_coreWire]), fun a j w e ha => ?_,
    fun c i e hc => truth_inputAt h x e hc⟩
  rw [privately_terms ha, ownTerm_own]
  refine congrArg (w a + ·) (funext fun i => congrArg (fun n : ℕ => (n : Fq) * 16⁻¹) (sum_congr rfl fun l hl => ?_))
  rw [← (mem_filter.1 hl).2]; rfl

end MoulinCores.Run
