import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
import Sylvanite.Spec.WireGames
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Protocol.Bytes.Main
/-! A forger on byte strings is a forger on typed messages: it parses its own strings. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite

theorem Comp.sim_state {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ τ α : Type} (f : σ → τ)
    {h : ∀ q, σ → Comp Q' R' (R q × σ)} {h' : ∀ q, τ → Comp Q' R' (R q × τ)}
    (e : ∀ q s, (fun o => (o.1, f o.2)) <$> h q s = h' q (f s)) (c : Comp Q R α) (s : σ) :
    (fun o => (o.1, f o.2)) <$> c.sim h s = c.sim h' (f s) := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => simp only [Comp.sim_query, _root_.map_bind, ← e, bind_map_left, ih]
  | sample p k ih => exact congrArg _ (funext fun b => ih b s)

theorem partialInv_some {α β : Type} {f : α → β} {b a} (h : partialInv f b = some a) : f a = b := by
  unfold partialInv at h
  split_ifs at h with e
  cases h; exact e.choose_spec

theorem partialInv_none {α β : Type} {f : α → β} {b} : partialInv f b = none ↔ b ∉ Set.range f := by
  unfold partialInv; split_ifs with e
  · simpa using e
  · simpa using e

theorem subst_allC {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : ∀ q, Comp Q' R' (R q))
    (l : List (Comp Q R Bool)) : (Suite.allC l).subst g = Suite.allC (l.map (·.subst g)) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [Suite.allC, Comp.subst_bind, ih, List.map_cons]; rfl

/-- What the reductions need of the encodings. -/
structure Suite.Codec.Ok {S : Suite} (W : S.Codec) : Prop where
  tag : Injective W.tag
  input : Injective W.input
  someTag : Nonempty S.H.Tag
  main : 0 < S.P.nMain

namespace Seeding
open Suite Bridge _root_.Sylvanite.Comp
variable {S : Suite} {Z : Seeding S} (W : S.Codec) {Bq A : Type} [Fintype A] [Nonempty A]
  [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)

variable (Z) in
def askO (q : S.OQ) : Comp (Bq ⊕ (S.OQ ⊕ Z.XQ)) (SumR (RB Bq A) (SumR S.OR Z.XR)) (S.OR q) :=
  ask (Q := Bq ⊕ (S.OQ ⊕ Z.XQ)) (R := SumR (RB Bq A) (SumR S.OR Z.XR)) (.inr (.inl q))

variable (Z) in
noncomputable def parseO : ∀ q : Bq ⊕ WOQ S,
    Comp (Bq ⊕ (S.OQ ⊕ Z.XQ)) (SumR (RB Bq A) (SumR S.OR Z.XR)) (SumR (RB Bq A) WOR q)
  | .inl b => ask (Q := Bq ⊕ (S.OQ ⊕ Z.XQ)) (R := SumR (RB Bq A) (SumR S.OR Z.XR)) (.inl b)
  | .inr (.eval info req) =>
    match partialInv W.tag info, partialInv W.req req with
    | some t, some r => Option.map W.resp <$> Z.askO (.eval t r)
    | _, _ => .pure none
  | .inr (.check info input out) =>
    match partialInv W.tag info, partialInv W.input input with
    | some t, some x => Z.askO (.check t x out)
    | _, _ => .pure false

variable (Z) in
noncomputable def parseOmu (t₀ : S.H.Tag) (Adv : WireOmuAdv S Bq A) : ByteOmuAdv Z Bq A :=
  fun pk π => parseFg W t₀ <$> (Adv (W.pk (pk, π))).subst (Z.parseO W)

variable {W}

theorem parseO_cost {a : ℕ} {w : S.OQ ⊕ Z.XQ → ℕ} {v : WOQ S → ℕ}
    (h1 : ∀ t r i b, w (.inl (.eval t r)) ≤ v (.eval i b))
    (h2 : ∀ t x o i b, w (.inl (.check t x o)) ≤ v (.check i b o)) (q : Bq ⊕ WOQ S) :
    (Z.parseO (A := A) W q).Cost (str a w) (str a v q) := by
  rcases q with b | ⟨i, b⟩ | ⟨i, b, o⟩
  · exact Cost.ask _
  · simp only [parseO]; split
    · exact ((Cost.ask (w := str a w) _).mono (h1 ..)).map _
    · exact .pure _ _
  · simp only [parseO]; split
    · exact (Cost.ask (w := str a w) _).mono (h2 ..)
    · exact .pure _ _

theorem parseOmu_bounded {Adv : WireOmuAdv S Bq A} {qH qE qV} (h : Adv.Bounded qH qE qV) (t₀) :
    (Z.parseOmu W t₀ Adv).Bounded qH qE qV := fun _ _ =>
  ⟨(Cost.subst (parseO_cost (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ => le_rfl) (h _).1).map _,
    (Cost.subst (parseO_cost (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ => le_rfl) (h _).2.1).map _,
    (Cost.subst (parseO_cost (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ => le_rfl) (h _).2.2).map _⟩

theorem wServer_parse (hW : W.Ok) (sk : S.ServerKey) (q : Bq ⊕ WOQ S) (n : Bytes → ℕ) :
    (fun o => (o.1, o.2 ∘ W.tag)) <$> onStrings β (Z.wServer W sk) q n =
      (Z.parseO W q).sim (onStrings β (Z.omuOracle sk)) (n ∘ W.tag) := by
  rcases q with b | ⟨i, b⟩ | ⟨i, b, o⟩
  · rfl
  · simp only [onStrings, wServer, wEvaluate, parseO]
    rcases ht : partialInv W.tag i with _ | t
    · rfl
    rcases partialInv W.req b with _ | r
    · rfl
    · obtain rfl := partialInv_some ht
      simp only [askO, sim_map, sim_ask, onStrings, omuOracle, Suite.omuOracle, lift,
        bind_pure_comp, subst_map, Functor.map_map]
      congr 1; funext r
      cases r <;> simp [update_comp_eq_of_injective n hW.tag]
  · simp only [onStrings, wServer, wPrf, parseO]
    rcases partialInv W.tag i with _ | t
    · rfl
    rcases partialInv W.input b with _ | x
    · rfl
    · simp only [askO, sim_ask, onStrings, omuOracle, Suite.omuOracle, lift,
        bind_pure_comp, subst_map, Functor.map_map]
      rfl

open Classical in
theorem wFinal_parse (hW : W.Ok) (sk : S.ServerKey) (t₀) (fg : WForgery S) (n : Bytes → ℕ) :
    (if WOneMore W n fg then
      (allC (fg.2.map fun io =>
        (fun o => decide (o = some io.2)) <$> Z.wPrf W sk.kid sk.coins.k fg.1 io.1)).subst β.read
    else Pure.pure false) =
    if S.OneMore (n ∘ W.tag) (parseFg W t₀ fg) then
      (Z.lift (allC ((parseFg W t₀ fg).2.map fun io =>
        (fun o => decide (o = some io.2)) <$> S.direct sk (parseFg W t₀ fg).1 io.1))).subst β.read
    else Pure.pure false := by
  by_cases h : ∃ g : S.Forgery, fg = (W.tag g.1, g.2.map fun io => (W.input io.1, io.2))
  · rw [parseFg, dif_pos h]
    obtain ⟨g, e⟩ : ∃ g, g = h.choose := ⟨_, rfl⟩
    have hg := e ▸ h.choose_spec
    rw [← e, hg]
    have hm : (g.2.map fun io => (W.input io.1, io.2)).map Prod.fst = (g.2.map Prod.fst).map W.input := by
      simp [comp_def]
    refine if_congr ⟨fun h1 => ⟨by simpa using h1.1, List.Nodup.of_map W.input (hm ▸ h1.2.1)⟩,
      fun h1 => ⟨by simpa using h1.1, hm ▸ h1.2.map hW.input, ⟨_, rfl⟩, ?_⟩⟩ ?_ rfl
    · intro io hio
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hio
      exact ⟨_, rfl⟩
    · rw [lift, subst_allC Z.base]
      simp only [List.map_map, comp_def, wPrf, partialInv_left hW.tag _, partialInv_left hW.input _,
        subst_map, lift]
      rfl
  · rw [parseFg, dif_neg h, if_neg, if_neg (fun h3 => absurd h3.1 (by simp))]
    rintro ⟨-, -, ⟨t, ht⟩, h4⟩
    refine h ⟨(t, fg.2.pmap (fun io (p : io.1 ∈ Set.range W.input) => (p.choose, io.2)) h4),
      Prod.ext ht.symm ?_⟩
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_pmap]
    exact Prod.ext (Exists.choose_spec (h4 _ (List.getElem_mem h1))).symm rfl

/-- **One-more unforgeability on the wire.** -/
theorem wireOmuAdv_eq (hW : W.Ok) (t₀) (Adv : WireOmuAdv S Bq A) :
    wireOmuAdv W β Adv = byteOmuAdv β (Z.parseOmu W t₀ Adv) := by
  have : wireOmuGame W β Adv = byteOmuGame β (Z.parseOmu W t₀ Adv) := by
    unfold wireOmuGame byteOmuGame
    congr 1; funext seed; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩
    · rfl
    · have e := Comp.sim_state (· ∘ W.tag) (wServer_parse β hW sk) (Adv (W.pk (sk.pk, sk.π))) fun _ => 0
      simp only [parseOmu, sim_map, sim_subst, bind_map_left]
      rw [show (fun _ : S.H.Tag => 0) = (fun _ : Bytes => 0) ∘ W.tag from rfl, ← e, bind_map_left]
      congr 1; funext o
      exact wFinal_parse β hW sk t₀ o.1 o.2
  rw [wireOmuAdv, byteOmuAdv, this]

end Seeding
end Sylvanite
