import Sylvanite.Proof.Math.Cost.Mid
import Sylvanite.Proof.Math.Protocol.Bytes.Full
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! Values of the reduction's handlers under fixed functions. -/
namespace Sylvanite
open _root_.Sylvanite.Comp
namespace Suite
open OwnM
variable {S : Suite} (H : ∀ q, S.R q) (G : S.SymQ → S.P.F) {α β : Type}

theorem val_at_hon (c : S.M α) : ((hon c).at G).val H = c.val H := by
  unfold OwnM.at hon; rw [subst_subst]; exact val_subst _ _ _ (fun _ => rfl) c

theorem val_at_sym (c : S.Sym α) : ((sym c).at G).val H = c.val G := by
  unfold OwnM.at sym; rw [subst_subst]; exact val_subst _ _ _ (fun _ => rfl) c

theorem val_at_bind (c : S.OwnM α) (f : α → S.OwnM β) :
    ((c >>= f).at G).val H = ((c.at G).val H).bind fun a => ((f a).at G).val H := by
  unfold OwnM.at; rw [subst_bind, val_bind]

theorem val_at_pure (a : α) : ((Pure.pure a : S.OwnM α).at G).val H = some a := rfl

theorem val_symbol (h μ γ) :
    (S.symbol h μ γ).val G = some (if μ = 0 then S.P.chi γ else S.P.chi μ * G (h, γ / μ)) := by
  unfold symbol; split_ifs <;> rfl

variable (X : S.OwnExt) (k : S.Pub) (Λ seen tag) (rq : S.Request)

theorem val_eval_rej (det : ∀ h, ((S.cl.verify ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val
      fun q => H (.inr (.inl q))).isSome)
    (rej : ¬ ∃ h, S.H.toH (H (.inl (.ht k.kid tag))) = some h ∧
      (S.cl.verify ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val (fun q => H (.inr (.inl q))) = some true) :
    ((X.eval k Λ seen tag rq).at G).val H = some (none, seen) := by
  unfold OwnExt.eval
  rw [val_at_bind, val_at_hon, val_hash, Option.bind_some]
  cases e : S.H.toH (H (.inl (.ht k.kid tag))) with
  | none => rfl
  | some h =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (det h)
    dsimp only
    rw [val_at_bind, val_at_hon, val_liftCl, hb, Option.bind_some]
    cases b
    · rfl
    · exact absurd ⟨h, e, hb⟩ rej

open Classical in
theorem val_eval_acc {h w p r} (e1 : S.H.toH (H (.inl (.ht k.kid tag))) = some h)
    (e2 : (S.cl.verify ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val (fun q => H (.inr (.inl q))) = some true)
    (e3 : (X.run Λ ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val (fun q => H (.inr (.inl q))) = some w)
    (e4 : p = (seen tag rq.ct).getD (w.mu, w.gamma k.full rq.ct))
    (e5 : (S.respondSym k.kid tag rq.ct fun j =>
      if p.1 j = 0 then S.P.chi (p.2 j) else S.P.chi (p.1 j) * G (h, p.2 j / p.1 j)).val H = some r) :
    ((X.eval k Λ seen tag rq).at G).val H =
      some (some r, fun t c => if t = tag ∧ c = rq.ct then some p else seen t c) := by
  subst e4
  unfold OwnExt.eval
  rw [val_at_bind, val_at_hon, val_hash, Option.bind_some, e1]
  dsimp only
  rw [val_at_bind, val_at_hon, val_liftCl, e2, Option.bind_some]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [val_at_bind, val_at_hon, val_liftCl, e3, Option.bind_some, val_at_bind, val_at_sym,
    val_forFin fun j => val_symbol G _ _ _, Option.bind_some, val_at_bind, val_at_hon, e5,
    Option.bind_some, val_at_pure]

open Classical in
theorem val_checkM (kid tag x out) : ((S.checkM kid tag x out).at G).val H = some
    (match S.H.toH (H (.inl (.ht kid tag))) with
    | none => false
    | some h =>
      let a := S.H.toX (H (.inl (.h1 kid tag x)))
      decide (a ≠ 0 ∧ G (h, a) ≠ 0 ∧ H (.inl (.h2 kid tag x (G (h, a)))) = out)) := by
  unfold checkM
  rw [val_at_bind, val_at_hon, val_hash, Option.bind_some]
  cases S.H.toH (H (.inl (.ht kid tag))) with
  | none => rfl
  | some h =>
    dsimp only
    rw [val_at_bind, val_at_hon, val_hash, Option.bind_some, val_at_bind, val_at_sym, val_ask,
      Option.bind_some]
    split_ifs with c
    · rw [val_at_pure]; simp only [not_and_or, not_not, Option.some.injEq, Bool.false_eq, decide_eq_false_iff_not]; tauto
    · rw [val_at_hon, val_map, val_hash]; push Not at c; simp [c.1, c.2]

end Suite

namespace Cost
open Suite Seeding
open Function (partialInv)
variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) (G : S.SymQ → S.P.F) {α : Type}

theorem runF_lower_val (c : S.OwnM α) (H : Fun2) {a} (h : (Z.lift (c.at G)).val (β.typedFn H.1) = some a) :
    (lower β c).run (semF G) H = PMF.pure (a, H) := by
  induction c with
  | pure b => cases h; rfl
  | sample p k _ => cases h
  | query q k ih =>
    rcases q with q | q
    · have e : (Z.lift (OwnM.at (.query (.inl q) k) G)) = Z.base q >>= fun r => Z.lift (OwnM.at (k r) G) := rfl
      rw [e, val_bind] at h
      obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      rw [← β.val_subst_read] at h1
      show Comp.run _ (onPub _ >>= _) _ = _
      rw [run_bind, runF_onPub, eval_of_val h1, PMF.pure_map, PMF.pure_bind]
      exact ih r h2
    · exact (PMF.pure_bind _ _).trans (ih _ h)

variable (W : S.Codec)

/-- The verdict of `check` under fixed functions. -/
noncomputable def checkVal (O : Bytes → Block) (kid : S.H.Kid) (info input : Bytes) (out : S.H.Out) : Bool :=
  match partialInv W.tag info, partialInv W.input input with
  | some t, some x => ((Z.lift ((S.checkM kid t x out).at G)).val (β.typedFn O)).getD false
  | _, _ => false

theorem run_check (H : Fun2) (kid info input out) : (check W β kid info input out).run (semF G) H =
    PMF.pure (checkVal β G W H.1 kid info input out, H) := by
  unfold check checkVal
  rcases partialInv W.tag info with _ | t
  · rfl
  rcases partialInv W.input input with _ | x
  · rfl
  have e := (Seeding.val_lift _ _).trans (val_checkM (Seeding.induced (β.typedFn H.1)) G kid t x out)
  exact runF_lower_val β G _ H (by dsimp only; rw [e]; rfl)

theorem checkVal_valid {O kid info input out} (h : checkVal β G W O kid info input out = true) :
    info ∈ Set.range W.tag ∧ input ∈ Set.range W.input := by
  unfold checkVal at h
  split at h
  · exact ⟨⟨_, partialInv_some ‹_›⟩, _, partialInv_some ‹_›⟩
  · cases h

/-- The forgery has `n` distinct inputs and passes every test. -/
def Wins (O : Bytes → Block) (kid : S.H.Kid) (n : ℕ) (fg : WForgery S) : Prop :=
  fg.2.length = n ∧ (fg.2.map Prod.fst).Nodup ∧
    ∀ io ∈ fg.2, checkVal β G W O kid fg.1 io.1 io.2 = true

open Classical in
theorem run_verdict (H : Fun2) (kid) (n : Bytes → ℕ) (fg : WForgery S) :
    (if WOneMore W n fg then allC (fg.2.map fun io => check W β kid fg.1 io.1 io.2) else Pure.pure false).run
      (semF G) H = PMF.pure (decide (Wins β G W H.1 kid (n fg.1 * S.P.nMain + 1) fg), H) := by
  have all : ∀ l : List (Bytes × S.H.Out), (allC (l.map fun io => check W β kid fg.1 io.1 io.2)).run (semF G) H =
      PMF.pure (l.all fun io => checkVal β G W H.1 kid fg.1 io.1 io.2, H) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, allC, run_bind, run_check, PMF.pure_bind, ih, List.all_cons]; rfl
  split_ifs with c
  · rw [all]; congr 2
    rw [Bool.eq_iff_iff]; simp [Wins, c.1, c.2.1]
  · refine congrArg (fun b => PMF.pure (b, H)) (@decide_eq_false _ (_) ?_).symm
    rintro ⟨a, b, d⟩
    refine c ⟨a, b, ?_, ?_⟩
    · obtain ⟨io, h⟩ := List.exists_mem_of_length_pos (l := fg.2) (by omega)
      exact (checkVal_valid β G W (d io h)).1
    · exact fun io h => (checkVal_valid β G W (d io h)).2

end Cost
end Sylvanite
