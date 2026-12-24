import Gyre.Async.Proof.Keys.MapOneShare
import Gyre.Async.Proof.Keys.MapTab
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ : One L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {a : Foe L} {n : ℕ} {s : Sd L} {pub : Pub ℕ (V L)} {k j : ℕ}

theorem blank_trits (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hk : s.hd.kind = .keygen)
    (hu : σ.Had (.used s .coms 1 pub)) :
    keygenOf σ (Game.origin s) = some (s, pub) ∧ comsOf σ s = some pub ∧ ∃ place, passing 5632 (fun x : Fin 5640 =>
      (E.p.scalars (valsAt pub.vals (.pre 1))).getD x 0 ≠ 0) = some place ∧
      (∀ m < 5632, let a := E.val ω s pub.deal (2 * place m); a * (a * a) ≠ 0) ∧
      (∀ c < 2816, E.blank ω σ (Game.origin s) c = 3 * Key.tritOf (E.val ω s pub.deal (2 * place (2 * c))) +
        Key.tritOf (E.val ω s pub.deal (2 * place (2 * c + 1)))) ∧
      ∀ g < 12, E.blank ω σ (Game.origin s) (2816 + g) = E.val ω s pub.deal (11280 + g) := by
  have ho := outAt hE h hn (.inr rfl) hu
  have hc := comsOf_eq hE h hn hu
  have he : keygenOf σ (Game.origin s) = some (s, pub) := by rw [keygenOf_eq hE h hn ho.held.joined hk, hc]; rfl
  obtain ⟨place, hp⟩ := ho.place hk
  refine ⟨he, hc, place, hp, fun m hm => ((ho.now hk hp).1 m hm).2, fun c h => ?_, fun g h => ?_⟩
  · rw [ho.blank hk hp he, keygenVal, if_pos h]
  · rw [ho.blank hk hp he, keygenVal, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem made_kept (h : (s, j, k) ∈ made E ω a n) : j ∈ s.positions' ∧ k < s.chunks' ∧ (s.party' j).any (!E.p.cor ·) := by
  obtain ⟨_, pub, -, hz⟩ := mem_pairs.1 (((made_mem n).2 _).1 h)
  obtain ⟨h1, h2⟩ := List.mem_product.1 hz
  obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
  exact ⟨h3, List.mem_range.1 h2, (of_decide_eq_true h4).2⟩
omit [Field L] [Algebra Fq L] in
theorem idxOf_of_get {α : Type} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup) {i : ℕ} {z : α} (h : l[i]? = some z) :
    l.idxOf? z = some i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine List.idxOf?_eq_some_iff.2 ⟨hi, by simp, fun j hj e => ?_⟩
  have := (List.Nodup.getElem_inj_iff hl).1 (show l[j]'(hj.trans hi) = l[i] by simpa using e)
  omega
variable (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n)
include hE hp hS hF
theorem linked_give : ∀ s st pub, st = .give ∨ st = .coms → (realAt E ω a n).st.Had (.used s st 1 pub) →
    let c := E.c ω; let η := c.shapeOn .none s pub; let Δ := E.chg a n ω
    ∀ j ∈ s.positions', (∀ k < s.chunks', c.newChunk s η pub.vals (E.new ω Δ s pub.deal) k j =
      c.newChunk s η pub.vals (E.now ω s pub.deal) k j + Δ.out s j k) ∧
      binaryOpenings (c.newShare s η pub.vals (E.new ω Δ s pub.deal) j) = true := by
  intro s st pub hst hu c η Δ j hj
  have hi := inside (ω := ω) (a := a) hE n
  have ho := outAt hE hi hF.luck hst hu
  have hm := moves_new (Θ := E.oneAt a n ω) ho.held
  have e : η = (E.c ω).shape .none s 1 pub.deal := ho.shape
  rw [e]
  exact ⟨fun k hk => Prod.ext (share_move hE hi hF.luck ho hm hk hj rfl)
    (opening_move hE hi hF.luck ho hm (fun _ _ => made_kept) hk hj),
    (Env.good hE).2 s _ _ _ ho.reads' (ho.moved hm) ho.runs j hj⟩
theorem linked_out : ∀ s pub, (realAt E ω a n).st.Had (.used s .coms 1 pub) →
    let c := E.c ω; let η := c.shapeOn .none s pub; let Δ := E.chg a n ω
    ∀ j ∈ s.positions', ∀ k < s.chunks', (Δ.out s j k).1 = E.p.lagOut s pub j •
      (c.newVal s η pub.vals (E.new ω Δ s pub.deal) k - c.newVal s η pub.vals (E.now ω s pub.deal) k) := by
  intro s pub hu c η Δ j hj k hk
  have hi := inside (ω := ω) (a := a) hE n
  have ho := outAt hE hi hF.luck (.inr rfl) hu
  have e : η = (E.c ω).shape .none s 1 pub.deal := ho.shape
  have e1 := newVal_move hE hi hF.luck ho (moves_new (Θ := E.oneAt a n ω) ho.held) hk
  rw [e]
  refine (out_share hE hi (ho.target hE hi) ho.kind hj).trans (congrArg₂ (· • ·) ?_ (eq_sub_of_add_eq' e1.symm))
  obtain ⟨acks, h1, h2⟩ := Output.presc_fix (presc_used hE hi hF.luck hu) rfl
  have hz : (s.positions'.filter fun h => ¬ ((fixOf (realAt E ω a n).st s).all (fun acks => (acks.lookup h).isSome) ∧
      (s.party' h).any (!E.p.cor ·))) = s.positions'.filter fun h => (h, 0) ∉ E.p.kept s pub :=
    List.filter_congr fun h hh => by
      have : 0 < s.chunks' := Nat.zero_lt_of_lt hk
      simp [fixOf_eq hE hi h2, Setup.kept, h1, hh, this]
  rw [Env.outZeros, hz]
  rfl
theorem linked_blank : ∀ s pub, s.hd.kind = .keygen → (realAt E ω a n).st.Had (.used s .coms 1 pub) → ∀ k < 3,
    vec (((Φ E a n ω).β (Game.origin s)).chunk k) =
      (E.c ω).newVal s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k := by
  intro s pub hk hu k h3
  have hi := inside (ω := ω) (a := a) hE n
  have ho := outAt hE hi hF.luck (.inr rfl) hu
  obtain ⟨he, -⟩ := blank_trits hE hi hF.luck hk hu
  obtain ⟨place, hl⟩ := ho.place hk
  obtain ⟨h1, h2⟩ := ho.now hk hl
  have hb := ho.blank hk hl he
  have hK : Game.origin s ∈ I.K := ((hS.2 ω n).2.1 s ho.held.joined).1
  generalize hB : E.blank ω (realAt E ω a n).st (Game.origin s) = B at hb
  have e : (Φ E a n ω).β (Game.origin s) = Raw.blank (fun i => .ofNat 9 (B i + 4).val,
      fun i => .ofNat 9 (B (1280 + i) + 4).val, fun i => B (2816 + i)) := by
    rw [← hB]
    exact congrArg Raw.blank ((dif_pos hK).trans (if_pos (by rw [he]; rfl)))
  have back (y : ℕ) (hy : y < 2816) : ((((Fin.ofNat 9 (B y + 4).val).val : ℤ) + -4 : ℤ) : Fq) = B y := by
    obtain ⟨t, ht⟩ := trit_range (h1 (2 * y) (by omega)).2
    obtain ⟨t', ht'⟩ := trit_range (h1 (2 * y + 1) (by omega)).2
    rw [hb, keygenVal, if_pos hy, ht, ht']
    exact undigits t t'
  rw [ho.shape, h2, e]
  refine congrArg vec (funext fun i => ?_)
  rw [chunk_eq, ← hb]
  dsimp only
  generalize 1280 * k + i.1 = y
  split_ifs with a1 a2
  · rw [nth, dif_pos (show y < 5 * 256 from a2)]
    exact back y a1
  · rw [nth, dif_pos (show y - 1280 < 6 * 256 by omega)]
    exact (back (1280 + (y - 1280)) (by omega)).trans (congrArg B (by omega))
  · rw [nth]
    split_ifs with a3
    · exact congrArg B (show 2816 + (y - 2816) = y by omega)
    · rw [hb, keygenVal, if_neg a1, if_neg (by omega)]
theorem linked_opening : ∀ i s j k pub, (made E ω a n)[i]? = some (s, j, k) → (realAt E ω a n).st.Had (.used s .coms 1 pub) →
    vec (bits ((Φ E a n ω).ρ i)) =
      ((E.c ω).newChunk s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k j).2 := by
  intro i s j k pub hg hu
  have hi := inside (ω := ω) (a := a) hE n
  have ho := outAt hE hi hF.luck (.inr rfl) hu
  have hc := comsOf_eq hE hi hF.luck hu
  obtain ⟨hj, hk, -⟩ := made_kept (List.mem_of_getElem? hg)
  have hC : i ∈ I.C := hS.1 i ((List.getElem?_eq_some_iff.1 hg).1.trans_le (made_spec hE n).2.1)
  have e : (Φ E a n ω).ρ i = fun y => decide (E.p.sc ((E.chunk ω s pub k j).2 y) = 1) := by
    refine (dif_pos hC).trans ?_
    simp only [Φ, Φtape, hg, hc, Option.elim_some]
  rw [ho.shape, opening_eq (c_circ E ω), e]
  refine congrArg vec (funext fun y => ?_)
  have hb := ho.bit hE hk hj y
  simp only [bits, chunk_of hE hi hF.luck ho hc, decide_eq_true_eq]
  change _ = bitAt E.p s pub.vals k j (E.val ω s pub.deal) y
  rcases hb with hb | hb <;> simp [hb]
theorem new_blank (hk : s.hd.kind = .keygen) (hu : (realAt E ω a n).st.Had (.used s .coms 1 pub)) (h3 : k < 3) :
    (E.c ω).newVal s ((E.c ω).shapeOn .none s pub) pub.vals (E.new ω (E.chg a n ω) s pub.deal) k =
      vec ((ω.β (Game.origin s)).chunk k) := by
  have hi := inside (ω := ω) (a := a) hE n
  have ho := outAt hE hi hF.luck (.inr rfl) hu
  rw [ho.shape]
  exact ho.new_keygen (moves_new ho.held) hk (comsOf_eq hE hi hF.luck hu) h3
theorem new_opening {i : ℕ} (hi : (made E ω a n)[i]? = some (s, j, k)) (hu : (realAt E ω a n).st.Had (.used s .coms 1 pub)) :
    ((E.c ω).newChunk s ((E.c ω).shapeOn .none s pub) pub.vals (E.new ω (E.chg a n ω) s pub.deal) k j).2 =
      vec (bits (ω.ρ i)) := by
  have hs := inside (ω := ω) (a := a) hE n
  have ho := outAt hE hs hF.luck (.inr rfl) hu
  obtain ⟨hj, hk, -⟩ := made_kept (List.mem_of_getElem? hi)
  rw [ho.shape, opening_eq (c_circ E ω)]
  refine congrArg vec (funext fun y => ?_)
  rw [bit_move hE hs hF.luck ho (moves_new (Θ := E.oneAt a n ω) ho.held) (fun _ _ => made_kept) hk hj y,
    idxOf_of_get (made_mem n).1 hi, comsOf_eq hE hs hF.luck hu]
end Gyre.Async.Coupling
