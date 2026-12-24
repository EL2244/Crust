import Gyre.Async.Proof.Keys.MapInjOne
import Gyre.Async.Proof.Keys.MapInjPts
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}
variable {σ : State ℕ (V L)} {s : Sd L} {D : Stmts ℕ (V L)} {pub : Pub ℕ (V L)} {k j : ℕ}

set_option linter.unusedSectionVars false
attribute [local irreducible] Setup.game Blank.chunk Game.origin Raw.blank
theorem vec_inj {m : ℕ} (hm : m ≤ 3584) {x y : Fin m → Fq} (h : (vec x : V L) = vec y) : x = y := by
  funext i
  have := congrFun h ⟨i, by omega⟩
  simp only [vec, nth, i.2, dif_pos] at this
  exact (algebraMap Fq L).injective this
theorem bits_inj {x y : Vec 14 Bool} (h : bits x = bits y) : x = y := by
  funext i
  have := congrFun h i
  have h0 : (1 : Fq) ≠ 0 := one_ne_zero
  cases hx : x i <;> cases hy : y i <;> simp_all [bits]
omit [Algebra Fq L] in
theorem had_of_comsOf (h : comsOf σ s = some pub) : σ.Had (.used s .coms 1 pub) := by
  unfold comsOf at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec
omit [Algebra Fq L] in
theorem spec_of_keygenOf {κ z} (h : keygenOf σ κ = some z) : z.1.hd.kind = .keygen ∧ Game.origin z.1 = κ ∧ comsOf σ z.1 = some z.2 := by
  unfold keygenOf at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec
theorem held_of_used (hE : E.Fit) (hF : Fine E ω a n) {st} (h : (realAt E ω a n).st.Had (.used s st 1 pub)) :
    (realAt E ω a n).st.Had (.held (.deal s 1 pub.deal)) ∧ pub.deals = [pub.deal] := by
  have hp := Checks.used_presc (Env.good hE).1 (from_of_reach (inside (ω := ω) (a := a) hE n).reach) hF.luck h
  obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 hp.1
  have e1 : pub.deals = [pub.deal] := by simp [Pub.deal, hD]
  exact ⟨hp.2.1.1 0 _ (by rw [e1]; rfl), e1⟩
omit [Algebra Fq L] in
theorem held_one (h : σ.Had (.held (.deal s 1 D))) (hp : pub.deals = [D] := by rfl) :
    ∀ b D', pub.deals[b]? = some D' → σ.Had (.held (.deal s (b + 1) D')) := by
  rw [hp]
  rintro (_ | b) D' e
  · exact Option.some.inj e ▸ h
  · cases e

variable (h : Twins E a n ω ω₂)
include h
theorem Twins.same {β : Type} (F : Ctx Fq (V L) ℕ → β)
    (hF : ∀ c S Q, F { c with strm := S, pad := Q } = F c := by intros; rfl) : F (E.c ω) = F (E.c ω₂) := by
  obtain ⟨S, Q, e⟩ := h.ctx
  rw [e, hF]
theorem Twins.shape : (E.c ω).shape = (E.c ω₂).shape := h.same Ctx.shape
theorem Twins.shapeOn : (E.c ω).shapeOn = (E.c ω₂).shapeOn := h.same Ctx.shapeOn
theorem Twins.preVals : (E.c ω).preVals = (E.c ω₂).preVals := h.same Ctx.preVals
theorem Twins.new (hD : (realAt E ω a n).st.Had (.held (.deal s 1 D))) :
    E.new ω (E.chg a n ω) s D = E.new ω₂ (E.chg a n ω₂) s D := h.wires (pub := pub0 D) (held_one hD) 0
theorem Twins.used {st r} (hu : (realAt E ω a n).st.Had (.used s st r pub)) : (realAt E ω₂ a n).st.Had (.used s st r pub) :=
  h.alike.had (.used s st r pub) trivial ▸ hu
theorem Twins.opening {i : ℕ} (hi : (made E ω a n)[i]? = some (s, j, k)) (hc : comsOf (realAt E ω a n).st s = some pub) :
    ω.ρ i = ω₂.ρ i ∧ (E.chunk ω s pub k j).2 = (E.chunk ω₂ s pub k j).2 := by
  have u := had_of_comsOf hc
  have e1 := new_opening h.fit h.plain h.enough h.fine hi u
  have e2 := new_opening h.fit h.plain h.enough h.fine₂ (h.list ▸ hi) (h.used u)
  rw [h.new (held_of_used h.fit h.fine u).1, h.shapeOn, h.same Ctx.newChunk, e2] at e1
  refine ⟨(bits_inj (vec_inj le_rfl e1)).symm, ?_⟩
  rw [Env.chunk, Env.chunk, ← linked_opening h.fit h.plain h.enough h.fine i s j k pub hi u, h.image,
    linked_opening h.fit h.plain h.enough h.fine₂ i s j k pub (h.list ▸ hi) (h.used u)]
theorem Twins.both : Both E ω ω₂ (realAt E ω a n).st (realAt E ω₂ a n).st (made E ω a n) where
  coms := h.alike.coms
  fix := h.alike.fix
  keygen := h.alike.keygen
  raw κ hκ := by
    obtain ⟨⟨s, pub⟩, hz⟩ := Option.isSome_iff_exists.1 hκ
    obtain ⟨h1, rfl, h3⟩ := spec_of_keygenOf hz
    have u := had_of_comsOf h3
    refine raw_inj fun k hk => ?_
    have e1 := new_blank h.fit h.plain h.enough h.fine h1 u hk
    rw [h.new (held_of_used h.fit h.fine u).1, h.shapeOn, h.same Ctx.newVal,
      new_blank h.fit h.plain h.enough h.fine₂ h1 (h.used u) hk] at e1
    have e2 := vec_inj (by norm_num) e1
    rw [Ω.β, Ω.β] at e2
    exact e2.symm
  blank κ y hy := by
    rw [Env.blank, Env.blank, ← h.alike.keygen]
    cases hz : keygenOf (realAt E ω a n).st κ with
    | none => rw [Option.elim_none, Option.elim_none]
    | some z =>
      obtain ⟨h1, -, h3⟩ := spec_of_keygenOf hz
      have u := had_of_comsOf h3
      have e1 := linked_blank h.fit h.plain h.enough h.fine _ _ h1 u (y / 1280) (by omega)
      rw [h.image, linked_blank h.fit h.plain h.enough h.fine₂ _ _ h1 (h.used u) (y / 1280) (by omega)] at e1
      rw [Option.elim_some, Option.elim_some, e1]
  old z i pub hi hc := h.opening (List.idxOf?_eq_some_iff.1 hi |>.elim fun hl e => by
    rw [List.getElem?_eq_getElem hl, e.1]) hc
theorem Twins.out : (E.oneAt a n ω).out = (E.oneAt a n ω₂).out := by
  show E.out ω _ (made E ω a n) = E.out ω₂ _ (made E ω₂ a n)
  rw [← h.list, h.both.out]
end Gyre.Async.Coupling
