import SpongeKem.RouteDef
/-! A wrapper whose table agrees with H changes nothing. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
variable {C R S N α β : Type} {g : Game C R S N}

abbrev setT (b : BK) (t : Table Bytes Y) : BK := ({ b.1 with τ := t }, b.2)
/-- The same calls and results, but for the table of H in the store. -/
inductive Tw : PP (α × BK) → PP (α × BK) → Prop
  | ret (a b t) : Tw (.ret (a, b)) (.ret (a, setT b t))
  | ask {p k k'} : (∀ y, Tw (k y) (k' y)) → Tw (.ask p k) (.ask p k')
  | coin {γ : Type} {d : Dist γ} {k k'} : (∀ y, Tw (k y) (k' y)) → Tw (.coin d k) (.coin d k')
theorem Tw.fail : Tw (α := α) Prog.fail Prog.fail := .coin nofun
theorem Tw.bind {x y : PP (α × BK)} (h : Tw x y) {f f' : α × BK → PP (β × BK)} (k : ∀ a b t, Tw (f (a, b)) (f' (a, setT b t))) :
    Tw (x.bind f) (y.bind f') := by
  induction h with
  | ret a b t => exact k a b t
  | ask _ ih => exact .ask ih
  | coin _ ih => exact .coin ih
theorem Tw.le (Ω : Pt → Big) {x y : PP (α × BK)} (h : Tw x y) {f f' : α × BK → Rat} (k : ∀ a b t, f (a, b) ≤ f' (a, setT b t)) :
    (under Ω x).E f ≤ (under Ω y).E f' := by
  induction h with
  | ret a b t => rw [under_ret, under_ret]; exact k a b t
  | ask _ ih => rw [under_ask, under_ask]; exact ih _
  | coin _ ih => rw [under_coin, under_coin]; exact E_mono _ ih
theorem tw_ro {b t c} {f f' : BK → Big → PP (α × BK)} (k : ∀ b t x, Tw (f b x) (f' (setT b t) x)) : Tw (roP b c f) (roP (setT b t) c f') :=
  .ask fun _ => k _ t _
theorem tw_tags {th i w} : ∀ (l : List (Place × Nat)) {b t} {f f' : BK → List Bytes → PP (α × BK)}, (∀ b t x, Tw (f b x) (f' (setT b t) x)) →
    Tw (tagsP th i w l b f) (tagsP th i w l (setT b t) f')
  | [], _, _, _, _, k => k ..
  | _ :: l, _, _, _, _, k => tw_ro fun _ _ _ => tw_tags l fun _ _ _ => k ..
theorem tw_ite {c : Prop} {d : Decidable c} {x y x' y' : PP (α × BK)} (h : Tw x x') (h' : Tw y y') : Tw (@ite _ c d x y) (@ite _ c d x' y') := by
  split
  · exact h
  · exact h'
theorem tw_give {b t v} : Tw (giveP b v) (giveP (setT b t) v) := .ret _ _ t
theorem bare_ask (q k z) : g.bare (.ask q k) z = (g.ctl z q).bind fun r => g.bare (k r.1) r.2 := bind_bind ..
theorem wrapped_ask (O q k n z) :
    g.bare (g.wrapped O (.ask q k) n) z = ((g.trn O n q).via g.ctl z).bind fun r => g.bare (g.wrapped O (k r.1.1) r.1.2) r.2 := by
  simp only [Game.bare, Game.wrapped, via, via_bind, bind_bind]
section
variable [Kit] (cd : Codec) (nk cm : Nat)
theorem tw_key {b t p} {f f' : BK → Bytes × Bytes → PP (α × BK)} (k : ∀ b t x, Tw (f b x) (f' (setT b t) x)) :
    Tw (keyP nk b p f) (keyP nk (setT b t) p f') := by
  unfold keyP
  dsimp only
  split
  · exact k ..
  · split
    · exact .fail
    · exact .ask fun _ => k (_, _) t _
theorem tw_enc {b t sv tk i j e} : Tw (encP' b sv tk i j e) (encP' (setT b t) sv tk i j e) := tw_ro fun _ t _ => .ret _ _ t
attribute [local irreducible] roP keyP in
theorem tw_box (b : BK) (t q) : Tw (boxP cd nk cm b q) (boxP cd nk cm (setT b t) q) := by
  cases q with
  | hash x => exact .ask fun y => .ret _ _ (keep t x y.y)
  | ek => exact tw_key nk fun _ t _ => .ret _ _ t
  | hedge => exact .ask fun _ => .ret _ _ t
  | derive => exact tw_ro fun _ _ _ => tw_give
  | enc => exact tw_key nk fun _ t _ => tw_ite tw_enc (tw_ite .fail (tw_enc (b := (_, _)) (t := t)))
  | encTo => exact tw_enc
  | dec => exact tw_key nk fun _ _ _ => tw_give
  | pair => exact tw_ro fun _ _ _ => tw_ro fun _ _ _ => tw_give
  | vkey => exact tw_tags _ fun _ _ _ => tw_give
  | sum | mention | tell => exact .ret _ _ t
  | _ => exact tw_ro fun _ t _ => .ret _ _ t
attribute [local irreducible] roP keyP boxP in
theorem tw_boxA (b : BK) (t) : ∀ q, Tw (boxPA cd nk cm b q) (boxPA cd nk cm (setT b t) q)
  | .q x => (tw_box cd nk cm b t x).bind fun _ _ t => .ret _ _ t
  | .adv _ => tw_ro fun _ t _ => .ret _ _ t
  | .corruption _ => tw_key nk fun _ t _ => .ask fun _ => .ret _ _ t
theorem tw_via (T : AP K α) : ∀ b t, Tw (T.via (boxPA cd nk cm) b) (T.via (boxPA cd nk cm) (setT b t)) := by
  induction T with
  | ret a => exact .ret a
  | ask q k ih => exact fun b t => (tw_boxA cd nk cm b t q).bind fun a => ih a
  | coin d k ih => exact fun b t => .coin fun y => ih y b t
variable (Ω : Pt → Big)
theorem hash_under (x k b) (f : α × BK → Rat) : (under Ω ((Prog.ask (.q (.hash x)) k).via (boxPA cd nk cm) b)).E f =
    (under Ω ((k (.a (.y (Ω (.h x)).y))).via (boxPA cd nk cm) (setT b (keep b.1.τ x (Ω (.h x)).y)))).E f := under_ask ..
theorem Pre.le {T T' : AP K α} (h : Pre T T') {f f' : α × BK → Rat} (k : ∀ a b t, f (a, b) ≤ f' (a, setT b t)) : ∀ b t,
    (under Ω (T.via (boxPA cd nk cm) b)).E f ≤ (under Ω (T'.via (boxPA cd nk cm) (setT b t))).E f' := by
  induction h with
  | refl T => exact fun b t => (tw_via cd nk cm T b t).le Ω k
  | more _ ih => intro b t; rw [hash_under]; exact ih _ b _
  | both _ ih => intro b t; rw [hash_under, hash_under]; exact ih _ _ _
theorem hit_tw (T : AP K Bool) (b t) :
    (under Ω (T.via (boxPA cd nk cm) b)).E hit ≤ (under Ω (T.via (boxPA cd nk cm) (setT b t))).E hit :=
  (tw_via cd nk cm T b t).le Ω fun _ _ _ => Rat.le_refl
attribute [local irreducible] Orc.under in
theorem bare_le' (h : g.Ok) (O : Tbl) (hO : ∀ x : J, O (pt x.1) = (Ω (.h x.1)).y) (B : Prog C R Out) : ∀ n z b t,
    (under Ω ((g.bare B z).via (boxPA cd nk cm) b)).E hit ≤ (under Ω ((g.bare (g.wrapped O B n) z).via (boxPA cd nk cm) (setT b t))).E hit := by
  induction B with
  | ret o => exact fun n z => (h.ends n z o).1.le cd nk cm Ω fun _ _ _ => Rat.le_refl
  | coin d k ih =>
    intro n z b t
    exact Rat.le_trans (le_of_eq' (under_coin ..)) (Rat.le_trans (E_mono _ fun y => ih y n z b t) (le_of_eq' (under_coin ..).symm))
  | ask q k ih =>
    intro n z b t
    rw [bare_ask, wrapped_ask]
    cases e : g.own n q with
    | some x =>
      obtain ⟨-, -, a, c⟩ := h.own n q x e
      obtain ⟨f, c1, c2⟩ := c z
      rw [a, c1, ask_bind, hash_under, c2, hO]
      exact ih _ n z _ t
    | none =>
      rw [via_bind, via_bind, under_bind, under_bind]
      refine Rat.le_trans (((h.other n q O e).2 z).1.le cd nk cm Ω
        (f' := fun r => (under Ω ((g.bare (k r.1.1) r.1.2).via (boxPA cd nk cm) r.2)).E hit)
        (fun a b t => hit_tw cd nk cm Ω (g.bare (k a.1) a.2) b t) b t) ?_
      rw [Prog.map, via_bind, under_bind]
      exact E_mono _ fun r => Rat.le_trans (le_of_eq' (under_ret ..)) (ih _ _ _ r.2 r.2.1.τ)
end

theorem bare_le [Kit] (h : g.Ok) (cd : Codec) (nk cm : Nat) (Ω : Pt → Big) (O : Tbl) (hO : ∀ x : J, O (pt x.1) = (Ω (.h x.1)).y) (B : Prog C R Out) (n z b) :
    (under Ω ((g.bare B z).via (boxPA cd nk cm) b)).E hit ≤ (under Ω ((g.bare (g.wrapped O B n) z).via (boxPA cd nk cm) b)).E hit :=
  bare_le' cd nk cm Ω h O hO B n z b b.1.τ
theorem up_boxed [Kit] (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (b : BK) : (AX.up T).via (boxPA cd nk cm) b = T.via (boxP cd nk cm) b := by
  induction T generalizing b with
  | ret a => rfl
  | coin d k ih => simp only [AX.up, via, ih]
  | ask q k ih => simp only [AX.up, via, boxPA, Orc.map_bind', ih]
end Threshold.Moulin.Ora.Rt
