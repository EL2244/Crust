import Frm.SumTex
import Frm.SumCoin
namespace Frm.Sum
open Skel Skel.Dist Classical
variable {Pt Pb In Sl X X₀ U O HX HY A C α : Type} {emb : U → Nat → X₀ → X}

theorem pubs_lift (u : U) (c : Cache Pb X₀) : ∀ G, pubs (lift emb u c) G = pubs c G
  | [] => rfl
  | g :: l => by simp only [pubs, pubs_lift u c l, lift]; cases c g <;> rfl
theorem after_lift (u : U) (c : Cache Pb X₀) (g : Nat) (o : Option (Pb × X₀)) :
    after (lift emb u c) g (o.map fun x => (x.1, emb u g x.2)) = ((after c g o).1, lift emb u (after c g o).2) := by
  cases o with
  | none => rfl
  | some x =>
    have : (lift emb u c).keep g (x.1, emb u g x.2) = lift emb u (c.keep g x) := by
      unfold Cache.keep
      by_cases h : (c g).isSome
      · rw [if_pos h, if_pos (by simpa [lift] using h)]
      · rw [if_neg h, if_neg (by simpa [lift] using h)]
        funext y; by_cases e : y = g
        · subst e; simp [lift, put_self]
        · simp [lift, put_ne _ _ e]
    simp only [Option.map_some, after, this, lift]; cases c.keep g x g <;> rfl
theorem supp_yields {uY : List HY} {h : HP HX HY α} {τ r} (s : (h.prog.run (lazy uY) τ).Supp r) : Yields h r.1 := by
  induction h generalizing τ with
  | ret a => obtain rfl := supp_pure s; exact .ret _
  | ask x k ih => obtain ⟨y, _, z⟩ := supp_bind s; exact .ask _ (ih _ z)

structure MP (Pt Pb In Sl X X₀ O HX HY σ : Type) where
  e : ESt Pt Pb In Sl X₀ O
  ln : Sl → Option (Line In X O)
  s : σ
  τ : Table HX HY
variable (S : Src Pt Pb X₀ A C) (D : Dist U) (emb) (uY : List HY) (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind)
  (fr : Option (Dist O)) (P : Pol Pt) (x0 : X)
def mk (u : U) (p : MP Pt Pb In Sl X X₀ O HX HY S.σ) : TS Pt Pb In Sl X O HX HY (U × S.σ) :=
  (⟨⟨lift emb u p.e.c, p.e.appr, p.e.held, fun _ => none⟩, p.ln⟩, ((u, p.s), p.τ))
abbrev MQ (Pt In Sl O HX A : Type) := SH Pt In HX ⊕ TI Pt In Sl O HX A
abbrev MA (Pt Pb In O HY C : Type) := SB Pb HY ⊕ IC Pt Pb In O HY C
noncomputable def mst : Step (TS Pt Pb In Sl X O HX HY (U × S.σ)) (MQ Pt In Sl O HX A) (MA Pt Pb In O HY C) :=
  (steered Γ kind fr P x0 uY (withMask S D emb)).sys.step
def Rdy (e : ESt Pt Pb In Sl X₀ O) (a : Sl) (m : In) : Prop :=
  ∃ p W, pubs e.c (Γ.G a) = some p ∧ Γ.W a p = some W ∧ P.Signed Γ.once e.appr m ∧ ∃ i, P.cor i = false ∧ ∀ g ∈ Γ.G a, (i, g) ∈ e.held
noncomputable def ker (p : MP Pt Pb In Sl X X₀ O HX HY S.σ) (u : U) : MQ Pt In Sl O HX A → Dist (MA Pt Pb In O HY C × MP Pt Pb In Sl X X₀ O HX HY S.σ)
  | .inl (.hash x) => (lazy uY p.τ x).map fun r => (.inl (.y r.1), { p with τ := r.2 })
  | .inl (.approve x) => .pure (.inl .unit, { p with e := { p.e with appr := x :: p.e.appr } })
  | .inl (.key i) => (S.hon p.s (i, 0)).map fun r =>
      (.inl (.key (after p.e.c 0 r.1).1), { p with e := { p.e with c := (after p.e.c 0 r.1).2 }, s := r.2 })
  | .inr (.inl .appr) => .pure (.inr (.inl (.appr p.e.appr)), p)
  | .inr (.inl (.hold i g)) => (S.hon p.s (i, g)).map fun r =>
      (.inr (.inl (.pub (after p.e.c g r.1).1)), { p with e := heldE p.e i g r.1, s := r.2 })
  | .inr (.inl (.bind a m)) => match pubs p.e.c (Γ.G a) with
    | some l => if p.ln a = none ∧ Rdy Γ P p.e a m then ((Γ.next a l m []).prog.run (lazy uY) p.τ).map fun r =>
        (.inr (.inl (.bit true)), { p with ln := put p.ln a (some ⟨m, [], true, r.1, none⟩), τ := r.2 })
      else .pure (.inr (.inl (.bit false)), p)
    | none => .pure (.inr (.inl (.bit false)), p)
  | .inr (.inl (.opn a)) => match (p.ln a).bind fun l => l.cur.map (l, ·) with
    | some x => (shown kind fr x.1 (x.2 ((lift emb u p.e.c).val x0))).map fun o =>
        (.inr (.inl (.val o)), { p with ln := put p.ln a (some { x.1 with seen := o }) })
    | none => .pure (.inr (.inl (.val none)), p)
  | .inr (.inl (.ext a v)) => match (p.ln a).bind fun l => l.cur.map (l, ·), pubs p.e.c (Γ.G a) with
    | some x, some l => ((Γ.next a l x.1.m (vals x.1.cl ++ [v])).prog.run (lazy uY) p.τ).map fun r => (.inr (.inl (.bit true)),
        { p with ln := put p.ln a (some ⟨x.1.m, x.1.cl ++ [(x.2, v)], x.1.ok && decide (x.2 ((lift emb u p.e.c).val x0) = v), r.1, none⟩)
                 τ := r.2 })
    | _, _ => .pure (.inr (.inl (.bit false)), p)
  | .inr (.inr (.inl a)) => (S.adv p.s a).map fun r => (.inr (.inr (.inl r.1)), { p with s := r.2 })
  | .inr (.inr (.inr x)) => (lazy uY p.τ x).map fun r => (.inr (.inr (.inr r.1)), { p with τ := r.2 })
theorem bind_some {l : Option (Line In X O)} {x} (h : (l.bind fun l => l.cur.map (l, ·)) = some x) : l = some x.1 ∧ x.1.cur = some x.2 := by
  cases l with
  | none => cases h
  | some y =>
    cases z : y.cur with
    | none => simp [z] at h
    | some φ => simp only [Option.bind_some, z, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨rfl, z⟩
theorem bind_none {l : Option (Line In X O)} (h : (l.bind fun l => l.cur.map (l, ·)) = none) : ∀ y, l = some y → y.cur = none := by
  rintro y rfl; cases z : y.cur with
  | none => rfl
  | some φ => simp [z] at h
theorem mst_hon (z q G) : (mst emb S D uY Γ kind fr P x0 z (.inl q)).E G =
    (texH (withMask S D emb) uY Γ kind fr P x0 z q).E fun r => G (.inl r.1, r.2) := E_map _ _ _
theorem mst_adv (z q G) : (mst emb S D uY Γ kind fr P x0 z (.inr q)).E G =
    (texA (withMask S D emb) uY Γ kind fr P x0 z q).E fun r => G (.inr r.1, r.2) := E_map _ _ _
theorem mask_hon (u s q G) : ((withMask S D emb).hon (u, s) q).E G =
    (S.hon s q).E fun r => G (r.1.map fun x => (x.1, emb u q.2 x.2), (u, r.2)) := E_map _ _ _
theorem mask_adv (u s q G) : ((withMask S D emb).adv (u, s) q).E G = (S.adv s q).E fun r => G (r.1, (u, r.2)) := E_map _ _ _
theorem E_ker (p u q G) : (mst emb S D uY Γ kind fr P x0 (mk emb S u p) q).E G =
    (ker emb S uY Γ kind fr P x0 p u q).E fun r => G (r.1, mk emb S u r.2) := by
  rcases q with (x | x | i) | (_ | ⟨i, g⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | a | x
  · refine Eq.trans ?_ (E_map _ _ _).symm; exact (mst_hon ..).trans (texH_hash ..)
  · exact (mst_hon ..).trans ((texH_appr ..).trans (E_pure _ _).symm)
  · refine (mst_hon ..).trans ((texH_key ..).trans ((mask_hon ..).trans (Eq.trans ?_ (E_map _ _ _).symm)))
    exact E_congr _ fun r => by simp only [after_lift]; rfl
  · exact (mst_adv ..).trans ((tex_appr ..).trans (E_pure _ _).symm)
  · refine (mst_adv ..).trans ((tex_hold ..).trans ((mask_hon ..).trans (Eq.trans ?_ (E_map _ _ _).symm)))
    exact E_congr _ fun r => by simp only [heldE, after_lift]; rfl
  · refine (mst_adv ..).trans ((tex_bind ..).trans ?_)
    have : ESt.Ready Γ P ⟨lift emb u p.e.c, p.e.appr, p.e.held, fun _ => none⟩ a m ↔ Rdy Γ P p.e a m := by
      unfold ESt.Ready Rdy; simp only [pubs_lift]
    simp only [ker, pubs_lift, this]
    cases pubs p.e.c (Γ.G a) with
    | none => exact (E_pure _ _).symm
    | some l =>
      dsimp only; split
      · rw [E_map]; rfl
      · exact (E_pure _ _).symm
  · refine (mst_adv ..).trans ?_
    simp only [ker]; split
    · next x h => rw [E_map]; exact tex_opn (hl := (bind_some h).1) (hφ := (bind_some h).2) ..
    · next h => exact (tex_opn0 (h := bind_none h) ..).trans (E_pure _ _).symm
  · refine (mst_adv ..).trans ?_
    simp only [ker]; split
    · next x l h h' =>
      rw [E_map]; exact tex_ext (hl := (bind_some h).1) (hφ := (bind_some h).2) (hp := (pubs_lift ..).trans h') ..
    · next h =>
      refine (tex_ext0 (h := fun l e => ?_) ..).trans (E_pure _ _).symm
      cases y : l.cur with
      | none => exact .inl rfl
      | some φ =>
        refine .inr ((pubs_lift ..).trans (Option.eq_none_iff_forall_ne_some.2 fun q z => h (l, φ) q ?_ z))
        rw [show p.ln a = some l from e]; simp [y]
  · refine Eq.trans ?_ (E_map _ _ _).symm; exact (mst_adv ..).trans ((texA_low ..).trans ((lowA_src ..).trans (mask_adv ..)))
  · refine Eq.trans ?_ (E_map _ _ _).symm; exact (mst_adv ..).trans ((texA_low ..).trans (lowA_hash ..))

end Frm.Sum
