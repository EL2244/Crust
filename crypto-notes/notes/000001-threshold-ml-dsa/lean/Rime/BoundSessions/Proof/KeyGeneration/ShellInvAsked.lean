import Rime.BoundSessions.Proof.KeyGeneration.ShellInvStep
import Rime.Proof.KeyGeneration.ShellInvAsked
open Common.Hop
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (bind_test goods ite_ite mapM_ite mapM_of mapM_some mem_goods)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {o : (z : Ora T) → z.Ans} {W : List (Ora T)}
def Ran (o : (z : Ora T) → z.Ans) (W : List (Ora T)) (p : Y T α) : Prop := (Hop.eval o p.run).isSome ∧ asked o p.run ⊆ W
theorem Ran.of {p : Y T α} (h : (Hop.eval o p.run).isSome) : Ran o (asked o p.run) p := ⟨h, fun _ h => h⟩
theorem Ran.bind {p : Y T α} {f : α → Y T β} (h : Ran o W (p >>= f)) : Ran o W p ∧ ∃ a, Hop.eval o p.run = some a ∧ Ran o W (f a) := by
  obtain ⟨h, s⟩ := h
  rw [eval_optionBind] at h; rw [asked_optionBind] at s
  cases e : Hop.eval o p.run with
  | none => rw [e] at h; cases h
  | some a => rw [e] at h s; exact ⟨⟨by rw [e]; rfl, fun _ x => s (List.mem_append_right _ x)⟩, a, rfl, h, fun _ x => s (List.mem_append_left _ x)⟩
theorem Ran.peel {p : Y T α} {f : α → Y T β} {a} (h : Ran o W (p >>= f)) (e : Hop.eval o p.run = some a) : Ran o W (f a) := by
  obtain ⟨-, b, e', h⟩ := h.bind; rw [e] at e'; cases e'; exact h
theorem Ran.skip {p : Y T Unit} {f : Unit → Y T β} (h : Ran o W (p >>= f)) : Ran o W (f ()) := by obtain ⟨-, b, -, h⟩ := h.bind; exact h
theorem Ran.hash {x : Point G} {f : x.Ans → Y T β} (h : Ran o W (H x >>= f)) : .h x ∈ W ∧ Ran o W (f (o (.h x))) :=
  ⟨h.bind.1.2 (List.mem_singleton.2 rfl), h.peel rfl⟩
theorem Ran.map {p : Y T α} {f : α → β} (h : Ran o W (f <$> p)) : Ran o W p := by
  obtain ⟨h, s⟩ := h; rw [eval_optionMap, Option.isSome_map] at h; rw [asked_optionMap] at s; exact ⟨h, s⟩
theorem Ran.mapM {l : List ι} {f : ι → Y T α} (h : Ran o W (l.mapM f)) {i} (hi : i ∈ l) : Ran o W (f i) := by
  refine ⟨?_, fun _ x => h.2 (asked_mapM o h.1 hi x)⟩
  have := h.1; clear h
  induction l with
  | nil => cases hi
  | cons a l ih =>
    obtain ⟨h1, b, -, h2⟩ := (Ran.of (p := f a >>= fun b => l.mapM f >>= fun c => pure (b :: c)) (by rwa [List.mapM_cons] at this)).bind
    exact (List.mem_cons.1 hi).elim (fun e => e ▸ h1.1) fun hi => ih hi h2.bind.1.1
theorem Ran.all {l : List ι} {f : ι → Y T Unit} (h : Ran o W (BoundSessions.all l f)) {i} (hi : i ∈ l) : Ran o W (f i) := by
  have e := h.1; rw [eval_all] at e
  have e' : ∀ i ∈ l, Hop.eval o (f i).run = some () := by split_ifs at e with k; exact k; cases e
  exact ⟨by rw [e' i hi]; rfl, fun _ x => h.2 (asked_all o e' hi x)⟩
variable {p : Description G} {i : Party G}
theorem ran_one {sigma rs mine e} (h : Ran o W (plan p i (.one sigma rs mine) (.one e))) : .h (.description p) ∈ W ∧
    Ran o W (view (pidOf o p) 1 fun j => .one (e j)) ∧ .h (.entry (.two (secondOf o sigma rs (view₁ o p e)))) ∈ W ∧
    .h (.round (view₁ o p e) 2 (number i) (o (.h (.entry (.two (secondOf o sigma rs (view₁ o p e))))))) ∈ W := by
  obtain ⟨a, h⟩ := Ran.hash h
  have h := h.skip.skip
  obtain ⟨b, h⟩ := ((h.peel (eval_view ..)).hash.2.hash.2).hash
  exact ⟨a, ‹Ran o W (_ >>= _)›.bind.1, b, h.hash.1⟩
theorem ran_two {sigma rs V₁ e₁ mine e} (h : Ran o W (plan p i (.two sigma rs V₁ e₁ mine) (.two e))) :
    (∀ j, .h (.coin (pidOf o p) j (e j).1.coin) ∈ W) ∧ Ran o W (view V₁ 2 fun j => .two (e j).1) ∧
    (∀ j ∈ above i, let V₂ := view₂ o V₁ fun j => (e j).1; let c := encOf o sigma V₂ j (e j).1.ek
      .h (.pair c.2 V₂ (number i) (number j) c.1) ∈ W ∧ .h (.tag (pairAt o i sigma V₂ j (e j).1.ek) (outOf o i sigma rs V₂ j (e j).1.ek).1.2) ∈ W) ∧
    ∀ C ∈ dealtBy i, Ran o W (piece (o (.h (.dealDraw rs (.seed C)))) (o (.h (.rho V₁ fun j => (e j).1.coin))).2 C) := by
  have h := (Ran.hash (Ran.map h)).2.skip.skip.skip
  have h2 := h.skip
  have h3 := (h2.peel (eval_view ..)).hash.2.peel rfl
  refine ⟨fun j => (h.bind.1.all (List.mem_finRange j)).hash.1, h2.bind.1, fun j hj => ?_, fun C hC => ?_⟩
  · have := ((h3.bind.1.mapM hj).hash.2).hash
    exact ⟨this.1, ((this.2.peel (eval_payload ..)).hash.2).skip.hash.1⟩
  · obtain ⟨-, out, -, h4⟩ := h3.bind
    have h5 := h4.hash.2.hash.2
    by_cases k : G.pairs = true
    · simp only [k, if_true] at h5
      obtain ⟨-, _, -, h6⟩ := h5.bind
      exact (h6.bind.1.mapM hC).hash.2
    · simp only [k, if_false, Bool.false_eq_true] at h5
      exact ((h5.peel rfl).bind.1.mapM hC).hash.2
theorem ran_image {sigma rs V₁ e₁ mine e} (h : Ran o W (plan p i (.two sigma rs V₁ e₁ mine) (.two e))) (l : dealtBy i ≠ []) :
    let V₂ := view₂ o V₁ fun j => (e j).1; .h (.image V₂ i (o (.h (.dealDraw rs (.opening V₂))))) ∈ W := by
  have h3 := ((Ran.hash (Ran.map h)).2.skip.skip.skip.skip.peel (eval_view ..)).hash.2.peel rfl
  obtain ⟨-, out, -, h4⟩ := h3.bind
  have h5 := h4.hash.2.hash.2
  by_cases k : G.pairs = true
  · simp only [k, if_true, if_neg l] at h5
    obtain ⟨-, _, -, h6⟩ := h5.bind
    obtain ⟨-, _, -, h7⟩ := h6.bind
    exact h7.hash.2.hash.1
  · simp only [k, if_false, Bool.false_eq_true, if_neg l] at h5
    obtain ⟨-, _, -, h7⟩ := (h5.peel rfl).bind
    exact h7.hash.2.hash.1
theorem ran_flights {sigma rs V₁ e₁ mine e} (h : Ran o W (plan p i (.two sigma rs V₁ e₁ mine) (.two e))) {j} (hj : j ≠ i) :
    .h (.entry (.two (e j).1)) ∈ W ∧ .h (.round V₁ 2 (number j) (o (.h (.entry (.two (e j).1))))) ∈ W := by
  have h := ((Ran.hash (Ran.map h)).2.skip.bind.1.all (i := j) (by simp [others, hj])).hash
  exact ⟨h.1, h.2.hash.1⟩
theorem ran_three {sigma rs V₁ V₂ e₁ rho sid k mine e z} (h : Ran o W (plan p i (.three sigma rs V₁ V₂ e₁ rho sid k mine) (.three e z))) :
    (∀ j ∈ below i, .h (.pair (G.W.kem.dec (G.W.kem.gen (o (.h (.draw sigma V₁ .kem)))).2 (z j).1) V₂ (number j) (number i) (z j).1) ∈ W ∧
      .h (.tag (takeAt o i sigma V₁ V₂ j (z j).1) (z j).2) ∈ W) ∧ Ran o W (view V₂ 3 fun j => .three (e j)) := by
  have h := (Ran.hash (Ran.map h)).2.skip.hash.2
  obtain ⟨h1, _, -, h2⟩ := h.bind
  exact ⟨fun j hj => ⟨(h1.mapM hj).hash.1, (h1.mapM hj).hash.2.hash.1⟩, h2.skip.skip.bind.1⟩
theorem ran_reach {rs V₂ V₃ rho sid e₃ s got mine e} (h : Ran o W (reach p i rs V₂ V₃ rho sid e₃ s got mine e)) :
    Ran o W (view V₃ 4 fun j => .ofFour (e j)) ∧ .h (.description p) ∈ W ∧ .h (.publicValues (publicOf o V₂ rho sid e₃ (openingOf e))) ∈ W ∧
    .h (.group (pidOf o p) (view₄ o V₃ e) (o (.h (.publicValues (publicOf o V₂ rho sid e₃ (openingOf e)))))) ∈ W ∧
    ∀ j, ∀ si ∈ openingOf e j, .h (.image V₂ j si) ∈ W := by
  obtain ⟨h0, a, e', h⟩ := (Ran.skip h).bind
  obtain rfl : padsOf o V₂ (openingOf e) = a := by
    rw [eval_optionMapM, mapM_of (parties G) (fun _ => True) (fun j => (openingOf e j).elim [] fun si => List.ofFn (o (.h (.image V₂ j si))).2) fun j => ?_] at e'
    · simpa [padsOf] using e'
    · have := (h0.mapM (List.mem_finRange j)).1
      rw [if_pos trivial]; revert this
      cases openingOf e j with
      | none => exact fun _ => rfl
      | some si => simp only [Option.elim_some, eval_optionBind, eval_H, Option.bind_some, eval_test, bind_test, eval_optionPure]; split_ifs <;> simp
  have h := h.skip
  have h' := (h.peel (eval_view ..)).hash
  refine ⟨h.bind.1, h'.1, h'.2.hash.1, h'.2.hash.2.hash.1, fun j si hs => ?_⟩
  have := h0.mapM (List.mem_finRange j)
  rw [Option.mem_def.1 hs] at this
  exact (Ran.hash this).1
theorem ran_four {sigma rs V₂ V₃ rho sid e₃ s got mine e} (h : Ran o W (plan p i (.four sigma rs V₂ V₃ rho sid e₃ s got mine) (.four e))) :
    Ran o W (reach p i rs V₂ V₃ rho sid e₃ s got mine e) ∧ ∀ x, Hop.eval o (reach (T := T) p i rs V₂ V₃ rho sid e₃ s got mine e).run = some x →
    .h (.mac 0 x.2.2.1 (number i) x.2.2.2) ∈ W ∧ .h (.certify x.2.2.1 (number i) (boxOf o i 0 x.2.2.1 x.2.2.2)) ∈ W := by
  refine ⟨(Ran.bind h).1, fun x e => ?_⟩
  have h := (Ran.peel h e).hash
  obtain ⟨-, _, -, h'⟩ := h.2.hash.2.bind
  exact ⟨h.1, h'.skip.skip.hash.1⟩
theorem eval_seals (r : RecoveryData G) : Hop.eval o (seals (T := T) p r).run = some ((goods G).map fun j =>
    (j, (context "certify", B.bytes (o (.h (.certify (gidOf o p r.view r.publicValues) (number j.1) (r.certifications j.1).1)))), (r.certifications j.1).2)) := by
  simp only [seals, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign]; rfl
theorem asked_seals (r : RecoveryData G) : let W := asked o (seals (T := T) p r).run
    .h (.description p) ∈ W ∧ .h (.publicValues r.publicValues) ∈ W ∧ .h (.group (pidOf o p) r.view (o (.h (.publicValues r.publicValues)))) ∈ W ∧
    ∀ j, Honest j → .h (.certify (gidOf o p r.view r.publicValues) (number j) (r.certifications j).1) ∈ W := by
  have h := Ran.hash (Ran.of (o := o) (p := seals (T := T) p r) (by rw [eval_seals]; rfl))
  exact ⟨h.1, h.2.hash.1, h.2.hash.2.hash.1, fun j hj => (h.2.hash.2.hash.2.mapM (mem_goods ⟨j, hj⟩)).hash.1⟩
end Rime.BoundSessions.Keygen.Shell
