import Frm.InvStep
import Frm.ConOffLem
namespace Frm.Con.Off
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (uY : List HY)

abbrev LS (Pt In X HX HY : Type) := List (Appr Pt In) × (X × Table HX HY × List (Appr Pt In) × List Pt)
abbrev St (Pt In X HX HY : Type) := X × Table HX HY × List (Appr Pt In) × List Pt
noncomputable def sL : Step (St Pt In X HX HY) (OQ Pt In Y HX) (OB Pt In X Y HY) := (offs S P uY).sys.step
theorem E_sL (x : X) (τ : Table HX HY) (ap : List (Appr Pt In)) (gv : List Pt) (q) (G : OB Pt In X Y HY × St Pt In X HX HY → Rat) :
    (sL S P uY (x, τ, ap, gv) q).E G = match q with
    | .inl (.hash w) => (lazy uY τ w).E fun r => G (.inl (.y r.1), (x, r.2, ap, gv))
    | .inl (.approve a) => G (.inl .unit, (x, τ, a :: ap, gv))
    | .inl (.key i) => G (.inl (.key (if i ∈ gv then some (.key (S.φ x)) else none)), (x, τ, ap, gv))
    | .inr (.hash w) => (lazy uY τ w).E fun r => G (.inr (.y r.1), (x, r.2, ap, gv))
    | .inr .appr => G (.inr (.appr ap), (x, τ, ap, gv))
    | .inr .pub => G (.inr (.pub (S.φ x)), (x, τ, ap, gv))
    | .inr (.give i) => G (.inr .unit, (x, τ, ap, i :: gv))
    | .inr (.sign m d) => if P.Signed true ap m then (unif S.uX).E fun k => (lazy uY τ (S.enc (S.φ x) (S.φ k + d) m)).E fun r =>
        G (.inr (.sig (S.φ k) (k + smul (S.chal r.1) x)), (x, r.2, ap, gv)) else 0 := by
  rcases q with (w | a | i) | (w | _ | _ | i | ⟨m, d⟩)
  · exact (E_map _ _ _).trans (E_map (fun r : HY × Table HX HY => ((SB.y r.1 : SB (Pub Pt Y) HY), ((x, r.2, ap, gv) : St Pt In X HX HY)))
      (lazy uY τ w) fun z => G (.inl z.1, z.2))
  · exact (E_map _ _ _).trans (E_pure _ _)
  · exact (E_map _ _ _).trans (E_pure _ _)
  · exact (E_map _ _ _).trans (E_map (fun r : HY × Table HX HY => ((OC.y r.1 : OC Pt In X Y HY), ((x, r.2, ap, gv) : St Pt In X HX HY)))
      (lazy uY τ w) fun z => G (.inr z.1, z.2))
  · exact (E_map _ _ _).trans (E_pure _ _)
  · exact (E_map _ _ _).trans (E_pure _ _)
  · exact (E_map _ _ _).trans (E_pure _ _)
  · refine (E_map _ _ _).trans ?_
    show (if P.Signed true ap m then (unif S.uX).bind fun k => (lazy uY τ (S.enc (S.φ x) (S.φ k + d) m)).map fun r =>
      ((OC.sig (S.φ k) (k + smul (S.chal r.1) x) : OC Pt In X Y HY), ((x, r.2, ap, gv) : St Pt In X HX HY)) else Dist.zero).E
        (fun z => G (.inr z.1, z.2)) = if _ then _ else _
    by_cases c : P.Signed true ap m
    · rw [if_pos c, if_pos c, E_bind]; exact E_congr _ fun k => E_map _ _ _
    · rw [if_neg c, if_neg c]; exact E_zero_dist _
noncomputable def wL : Step (LS Pt In X HX HY) (OQ Pt In Y HX) (OB Pt In X Y HY) := wrap note (sL S P uY)
noncomputable def wR (y : Y) : Step (OSt Pt In HX HY × Table HX HY) (OQ Pt In Y HX) (OB Pt In X Y HY) := wrap (implO S uY y) (lazy uY)
structure Tab (y : Y) (τ τe : Table HX HY) (ap : List (Appr Pt In)) : Prop where
  none : ∀ z, look τ z = none → look τe z = none
  some : ∀ z h, look τ z = some h → look τe z = some h ∨ ∃ r m, z = S.enc y r m ∧ P.Signed true ap m

theorem le_add {α : Type} (d : Dist α) {f g : α → Rat} {c : Rat} (hc : 0 ≤ c) (h : ∀ a, f a ≤ g a + c) : d.E f ≤ d.E g + c := by
  have a := E_mono d h
  rw [E_add] at a
  have := d.E_le_const (f := fun _ => c) hc fun _ _ => Rat.le_refl
  grind
theorem ar1 {a b c i : Rat} (h : a ≤ b + c) (hi : 0 ≤ i) : a ≤ b + i + c := by grind
theorem ar2 {a c : Rat} (h : a ≤ 1) (hc : 0 ≤ c) : a ≤ 0 + 1 + c := by grind
theorem ar3 {a b c i l : Rat} (h : a ≤ b + i + c) (hi : i ≤ l) : a ≤ b + c + l := by grind
variable {S P}
theorem Tab.both {y τ τe} {ap : List (Appr Pt In)} (h : Tab S P y τ τe ap) (x : HX) (a : HY) : Tab S P y ((x, a) :: τ) ((x, a) :: τe) ap := by
  constructor
  · intro z e; simp only [look] at e ⊢; split at e
    · cases e
    · next c => rw [if_neg c]; exact h.none z e
  · intro z b e; simp only [look] at e ⊢; split at e
    · next c => rw [if_pos c]; exact .inl e
    · next c => rw [if_neg c]; exact h.some z b e
theorem Tab.set {y τ τe} {ap : List (Appr Pt In)} (h : Tab S P y τ τe ap) (r : Y) {m : In} (g : P.Signed true ap m) (a : HY) :
    Tab S P y ((S.enc y r m, a) :: τ) τe ap := by
  constructor
  · intro z e; simp only [look] at e; split at e
    · cases e
    · exact h.none z e
  · intro z b e; simp only [look] at e; split at e
    · next c => exact .inr ⟨r, m, c.symm, g⟩
    · exact h.some z b e
theorem Tab.cons {y τ τe} {ap : List (Appr Pt In)} (h : Tab S P y τ τe ap) (a : Appr Pt In) : Tab S P y τ τe (a :: ap) :=
  ⟨h.none, fun z b e => (h.some z b e).imp id fun ⟨r, m, c, g⟩ => ⟨r, m, c, Inv.signed_cons P a g⟩⟩

theorem hash_le {y τ τe} {ap : List (Appr Pt In)} (h : Tab S P y τ τe ap) (x : HX) {c : Rat} (hc : 0 ≤ c) (f : HY × Table HX HY → Rat)
    (f' : (HY × Table HX HY) × Table HX HY → Rat)
    (hf : ∀ a τ' τe', Tab S P y τ' τe' ap → τ'.length ≤ τ.length + 1 → f (a, τ') ≤ f' ((a, τ'), τe') + c) :
    (lazy uY τ x).E f ≤ ((hashO τ x).run (lazy uY) τe).E f' + c := by
  unfold hashO
  cases e : look τ x with
  | some a => rw [E_lazy_some e]; simp only [E_ret]; exact hf _ _ _ h (Nat.le_succ _)
  | none =>
    rw [E_lazy_none e]; simp only [E_ask, E_ret]; rw [E_lazy_none (h.none x e)]
    exact le_add _ hc fun a => hf _ _ _ (h.both x a) (Nat.le_refl _)

theorem sign_le {p : Rat} (F : S.Fit p) (x : X) (τ : Table HX HY) (m : In) (d : Y) {c : Rat} (hc : 0 ≤ c)
    (f f' : Y → X → Table HX HY → Rat) (h1 : ∀ r z t, f r z t ≤ 1)
    (hf : ∀ r z a, f r z ((S.enc (S.φ x) (r + d) m, a) :: τ) ≤ f' r z ((S.enc (S.φ x) (r + d) m, a) :: τ) + c) :
    (unif S.uX).E (fun k => (lazy uY τ (S.enc (S.φ x) (S.φ k + d) m)).E fun r => f (S.φ k) (k + smul (S.chal r.1) x) r.2) ≤
      (unif uY).E (fun h => (unif S.uX).E fun z => if look τ (S.enc (S.φ x) (com S (S.φ x) (h, z) + d) m) = none then
        f' (com S (S.φ x) (h, z)) z ((S.enc (S.φ x) (com S (S.φ x) (h, z) + d) m, h) :: τ) else 0) + c + τ.length * p := by
  have e : (unif uY).E (fun h => (unif S.uX).E fun z => if look τ (S.enc (S.φ x) (com S (S.φ x) (h, z) + d) m) = none then
        f' (com S (S.φ x) (h, z)) z ((S.enc (S.φ x) (com S (S.φ x) (h, z) + d) m, h) :: τ) else 0) =
      (unif S.uX).E fun k => (unif uY).E fun h => if look τ (S.enc (S.φ x) (S.φ k + d) m) = none then
        f' (S.φ k) (k + smul (S.chal h) x) ((S.enc (S.φ x) (S.φ k + d) m, h) :: τ) else 0 := by
    rw [E_comm (unif S.uX)]
    refine E_congr _ fun h => ?_
    rw [← F.shift (smul (S.chal h) x)]
    exact E_congr _ fun k => by rw [Sig.com_eq]
  rw [e]
  have b := fresh_image F (S.φ x) d m τ
  have a := le_add (unif S.uX) hc (f := fun k => (lazy uY τ (S.enc (S.φ x) (S.φ k + d) m)).E fun r => f (S.φ k) (k + smul (S.chal r.1) x) r.2)
    (g := fun k => ((unif uY).E fun h => if look τ (S.enc (S.φ x) (S.φ k + d) m) = none then
        f' (S.φ k) (k + smul (S.chal h) x) ((S.enc (S.φ x) (S.φ k + d) m, h) :: τ) else 0) +
      ind (decide (look τ (S.enc (S.φ x) (S.φ k + d) m) ≠ none))) fun k => by
    cases g : look τ (S.enc (S.φ x) (S.φ k + d) m) with
    | none =>
      rw [E_lazy_none g]
      simp only [if_true]
      exact ar1 (le_add (unif uY) hc fun h => hf (S.φ k) (k + smul (S.chal h) x) h) (ind_nonneg _)
    | some v =>
      rw [E_lazy_some g]
      simp only [reduceCtorEq, if_false, E_zero, ne_eq, not_false_eq_true, decide_true, ind_true]
      exact ar2 (h1 _ _ _) hc
  rw [E_add] at a; exact ar3 a b

theorem step_le {p : Rat} (F : S.Fit p) (x : X) {τ τe : Table HX HY} {ap : List (Appr Pt In)} (gv : List Pt) (h : Tab S P (S.φ x) τ τe ap)
    (q : OQ Pt In Y HX) {c : Rat} (hc : 0 ≤ c) (f : OB Pt In X Y HY × LS Pt In X HX HY → Rat)
    (f' : OB Pt In X Y HY × (OSt Pt In HX HY × Table HX HY) → Rat) (h1 : ∀ r, f r ≤ 1) (h0 : ∀ r, 0 ≤ f' r)
    (hf : ∀ a τ' τe' ap' gv', Tab S P (S.φ x) τ' τe' ap' → τ'.length ≤ τ.length + (oH q + oS q) →
      f (a, (ap', (x, τ', ap', gv'))) ≤ f' (a, ((τ', ap', gv'), τe')) + c) :
    (wL S P uY (ap, (x, τ, ap, gv)) q).E f ≤ (wR S uY (S.φ x) ((τ, ap, gv), τe) q).E f' + c + oS q * (τ.length * p) := by
  have z : ∀ {u v : Rat}, u ≤ v + c → u ≤ v + c + ((0 : Nat) : Rat) * (τ.length * p) := fun h => by simpa using h
  unfold wL wR
  rw [E_wrap, E_wrap]
  rcases q with (w | a | i) | (w | _ | _ | i | ⟨m, d⟩)
  · simp only [note, implO, E_ask, E_ret, E_run_map, E_sL]
    exact z (hash_le uY h w hc _ _ fun a τ' τe' t l => hf _ _ _ _ _ t l)
  · simp only [note, implO, E_ask, E_ret, E_sL]; exact z (hf _ _ _ _ _ (h.cons a) (Nat.le_refl _))
  · simp only [note, implO, E_ask, E_ret, E_sL]; exact z (hf _ _ _ _ _ h (Nat.le_refl _))
  · simp only [note, implO, E_ask, E_ret, E_run_map, E_sL]
    exact z (hash_le uY h w hc _ _ fun a τ' τe' t l => hf _ _ _ _ _ t l)
  · simp only [note, implO, E_ask, E_ret, E_sL]; exact z (hf _ _ _ _ _ h (Nat.le_refl _))
  · simp only [note, implO, E_ask, E_ret, E_sL]; exact z (hf _ _ _ _ _ h (Nat.le_refl _))
  · simp only [note, implO, E_ask, E_ret, E_sL]; exact z (hf _ _ _ _ _ h (Nat.le_refl _))
  · have one : ((oS (.inr (.sign m d) : OQ Pt In Y HX) : Nat) : Rat) * (τ.length * p) = τ.length * p := by simp [oS]
    rw [one]
    simp only [note, implO, E_ask, E_ret, E_coin, E_sL]
    have r : ∀ (b : Prop) [Decidable b] (u : OB Pt In X Y HY × OSt Pt In HX HY) (G : (OB Pt In X Y HY × OSt Pt In HX HY) × Table HX HY → Rat),
        ((if b then Prog.ret u else Prog.fail).run (lazy uY) τe).E G = if b then G (u, τe) else 0 := fun b _ u G => by
      split
      · exact E_ret _ _ _ _
      · exact E_run_fail _ _ _
    simp only [r]
    split
    · next g =>
      exact sign_le uY F x τ m d hc (fun r z t => f (.inr (.sig r z), (ap, (x, t, ap, gv))))
        (fun r z t => f' (.inr (.sig r z), ((t, ap, gv), τe))) (fun _ _ _ => h1 _)
        fun r z a => hf _ _ _ _ _ (h.set _ g a) (Nat.le_refl _)
    · have a : (0 : Rat) ≤ τ.length * p := Rat.mul_nonneg (Rat.natCast_nonneg) (p_nonneg F)
      refine Rat.add_nonneg (Rat.add_nonneg (E_nonneg _ fun _ => E_nonneg _ fun _ => ?_) hc) a
      split
      · exact h0 _
      · exact Rat.le_refl

end Frm.Con.Off
