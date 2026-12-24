import Ogive.Proof.Adaptive.CellsBase
import Ogive.Proof.Adaptive.NoDraw
/-! # Three signers: kits that are dealt, and kits that are read from new cells -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {f : Form} {Γ : Setting} {α : Type}
attribute [local irreducible] Common.each

namespace Adaptive
/-- The pool and the number of the kit that a cell belongs to. -/
def kitAt : Keyed Γ → Option (Hash × ℕ) | .mask pid n _ | .number pid n | .piece pid n _ => some (pid, n) | _ => none
def cellOf : Ora f Γ → Option (Hash × ℕ) | .inr (.inr x) => kitAt x | _ => none
def cellsOf (f : Form) (Γ : Setting) : Set (Ora f Γ) := {z | cellOf z ≠ none}
theorem cellOf_recast (u : Γ.Party) (z : Ora f Γ) : cellOf (z.recast u) = cellOf z := by
  rcases z with _ | x | x
  exacts [rfl, rfl, by cases x <;> rfl]
theorem avoids_call {z : Ora f Γ} (h : cellOf z = none) : Avoids (cellsOf f Γ) (call (R := Ora.Ans) z) := ⟨fun c => c h, fun _ => trivial⟩
theorem avoids_recast (u : Γ.Party) {p : Code f Γ α} (h : Avoids (cellsOf f Γ) p) : Avoids (cellsOf f (Γ.beside u)) (recast u p) :=
  Avoids.route (fun z c => (avoids_call ((cellOf_recast u z).trans (not_not.1 c))).map _) h
theorem avoids_ite {c : Prop} [Decidable c] {p q : Code f Γ α} (h : c → Avoids (cellsOf f Γ) p) (h' : Avoids (cellsOf f Γ) q) :
    Avoids (cellsOf f Γ) (if c then p else q) := by
  split_ifs with m; exacts [h m, h']
theorem known_none {x : Keyed Γ} (h : x.Known) : kitAt x = none := by cases x <;> first | rfl | exact False.elim h
theorem avoids_answer (z : Ora f Γ) : Avoids (cellsOf f Γ) z.answer := by
  rcases z with y | x | x
  exacts [avoids_call rfl, avoids_call rfl, avoids_ite (fun h => (avoids_call (z := .inr (.inr x)) (known_none h)).map _) trivial]
theorem avoids_shown (bad : Option Γ.Party) (z : Ora f Γ) : Avoids (cellsOf f Γ) (Adaptive.shown bad z) := by
  rcases z with y | x | x
  exacts [avoids_call rfl, avoids_call rfl, avoids_ite (fun h => (avoids_call (z := .inr (.inr x)) (h.elim
    (fun ⟨v, _, h⟩ => (cellOf_recast (f := f) v (.inr (.inr x))).symm.trans (known_none h))
    fun h => (cellOf_recast (f := f) Γ.u (.inr (.inr x))).symm.trans (known_none (h _)))).map _) trivial]
theorem avoids_byParty (i : Γ.Party) (p : Code f (Γ.beside i) α) : Avoids (cellsOf f Γ) (byParty i p) :=
  avoids_recast (Γ := Γ.beside i) Γ.u (Avoids.via (fun z => (avoids_answer z).map _) p)
theorem avoids_wins (new : Goal f Γ) (pk log o) : Avoids (cellsOf f Γ) (wins new pk log o) :=
  have h (y) : Avoids (cellsOf f Γ) (fips y) := avoids_call rfl
  Avoids.map _ (Avoids.bind (Avoids.bind (Avoids.bind (Avoids.bind (h _) fun _ => Avoids.bind (h _) fun _ => trivial) fun _ =>
    Avoids.bind (h _) fun _ => trivial) fun _ => Avoids.bind (h _) fun _ => trivial) fun _ => trivial)
end Adaptive

namespace Three.Adaptive
open Ogive.Adaptive
variable (u : Γ.Party)
/-! ## The law of the kits -/
theorem kit_eq (hid : Fin 3 → Prop) (x : Kit Γ) : kit hid x = Γ.D.kit.bind fun E => (unif (Kit Γ)).bind fun y => .pure (kitOf hid x E y) := rfl
theorem kitOf_eq (hid : Fin 3 → Prop) (x : Kit Γ) (E y) : kitOf hid x E y =
    completed (fun r v => Γ.ρ.verdict E (∑ g, r g) v) (if hid 0 then 0 else if hid 1 then 1 else 2) (mix hid x y) := rfl
theorem kit_drawn (hid all : Fin 3 → Prop) (h : ∀ g, all g) (x : Kit Γ) : (unif (Kit Γ)).bind (kit hid) = kit all x := by
  have e (y : Kit Γ) : mix all x y = y := by simp only [mix, h, if_true]
  show ((unif (Kit Γ)).bind fun x => kit hid x) = _
  simp only [kit_eq, kitOf_eq, e, h, if_true]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun E => (law_mix hid fun w => .pure (completed _ _ w)).trans ?_)
  exact law_completed (fun b => funext fun v => CharTwo.add_self_eq_zero (b v)) _ _
theorem kits_drawn (S : Seats Γ) (x : Named Γ) : (((unif (Fin 4096 → Kit Γ)).map listed).bind fun y =>
    (each 4096 fun n => kit (u ∉ S.group ·) (y.mask n, y.piece n)).map listed) = kits none S x := by
  have e (y : Fin 4096 → Kit Γ) (n : Fin 4096) : ((listed y).mask n, (listed y).piece n) = y n := by simp only [listed, dif_pos n.is_lt]
  rw [PMF.bind_map]
  simp only [comp_def, e]
  rw [← PMF.map_bind, unif_pi, each_bind_each (fun _ => unif (Kit Γ)) fun _ => kit (u ∉ S.group ·)]
  exact congrArg (PMF.map listed) (congrArg _ (funext fun n => kit_drawn _ _ (fun _ _ h => nomatch h) _))
/-- The cells of a pool. -/
def cellsAt (pid : Hash) : Set (Ora .three Γ) := {z | ∃ n, cellOf z = some (pid, n)}
theorem reads_three {β : Type} {c : Fin 3 → Ora .three Γ} (hc : Injective c) {p : Fin 3 → Code Γ β} {q : PMF β} (h : ∀ g, Reads Ora.law {c g} (p g) q) :
    Reads Ora.law (Set.range c) (each 3 p) (each 3 fun _ => q) :=
  (Reads.each h fun _ _ e => Set.disjoint_singleton.2 (hc.ne e)).mono (by simp [Set.range_subset_iff])
theorem reads_kits (v pid) (S : Seats Γ) (x : Named Γ) : Reads Ora.law (cellsAt pid) (cellKits u v pid S x)
    ((each 4096 fun n => kit (v ∉ S.group ·) (x.mask n, x.piece n)).map listed) := by
  refine Reads.map ((Reads.each (Ks := fun n : Fin 4096 => {z | cellOf z = some (pid, n.val)}) (fun n => ?_) fun n m e => ?_).mono ?_) _
  · have hm := reads_three (Γ := Γ.beside u) (β := Γ.ρ.Circle) (c := fun g => .inr (.inr (.mask pid n g))) (fun _ _ e => by cases e; rfl)
      (q := unif _) fun g => Reads.call _
    have hp := reads_three (Γ := Γ.beside u) (β := Γ.ρ.Circle → ZMod 2) (c := fun g => .inr (.inr (.piece pid n g))) (fun _ _ e => by cases e; rfl)
      (q := unif _) fun g => Reads.call _
    rw [← unif_pi] at hm hp
    have one := (Reads.call (ν := Ora.law) (.inr (.inr (.number pid n)) : Ora .three (Γ.beside u))).bind (fun E => hm.bind (fun r =>
      hp.bind (K' := ∅) (fun b => Reads.pure (kitOf (v ∉ S.group ·) (x.mask n, x.piece n) E (r, b))) (by simp))
      (by rintro s a b z hz; obtain ⟨_, rfl⟩ := a hz; rcases b hz with ⟨_, e⟩ | e; cases e; exact e))
      (by rintro s a b z hz; cases a hz; rcases b hz with ⟨_, e⟩ | ⟨_, e⟩ | e; cases e; cases e; exact e)
    rw [kit_eq, unif_prod]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    refine one.mono ?_
    rintro z (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | e)
    exacts [rfl, rfl, rfl, e.elim]
  · refine Set.disjoint_left.2 fun z a b => e (Fin.ext ?_)
    exact (Prod.mk.inj (Option.some.inj ((show _ = _ from a).symm.trans b))).2
  · exact Set.iUnion_subset fun n z e => ⟨n, e⟩
theorem reads_toss (bad : Option Γ.Party) (pid) (S : Seats Γ) (named : Named Γ) : Reads Ora.law (cellsAt pid)
    ((if bad.isSome then pure named else listed <$> sample (unif _)) >>= fun x => cellKits u (bad.getD u) pid S x) (kits bad S named) := by
  cases bad with
  | none =>
    rw [← kits_drawn u, if_neg (by simp), Option.getD_none]
    exact (((Reads.sample (K := ∅) _).map _).bind (fun x => reads_kits u u pid S x) (by simp)).mono (by simp)
  | some v =>
    have e : (fun g => ∀ w ∈ some v, w ∉ S.group g) = (v ∉ S.group ·) := by funext g; simp
    unfold kits; rw [e, if_pos (by simp), LawfulMonad.pure_bind, Option.getD_some]
    exact reads_kits u v pid S named

/-! ## The two hosts -/
def Untossed (σ : State Γ) (pid : Hash) : Prop := ∀ P ∈ σ.making pid, P.tossed = none
theorem avoids_host (c) (w : World Γ) : Avoids (cellsOf .three Γ) (host c w) := by
  rcases c with z | rest | m | i
  · exact (avoids_shown _ z).map _
  · trivial
  · refine Avoids.map _ ?_
    cases m with
    | deal => trivial
    | keep => trivial
    | pool => exact avoids_ite (fun _ _ => trivial) trivial
    | toss pid named => simp only [answer]; cases (w.2.2.making pid).filter _; exacts [trivial, fun _ _ => trivial]
    | _ => exact (avoids_byParty _ _).map _
  · trivial
theorem untossed_update {σ σ' : State Γ} {pid P} (e : σ'.making = update σ.making pid P) (h : (∀ y ∈ P, y.tossed = none) → Untossed σ pid) (pid')
    (m : Untossed σ' pid') : Untossed σ pid' := by
  unfold Untossed at m; rw [e] at m
  by_cases c : pid' = pid
  · subst c; rw [update_self] at m; exact h m
  · rwa [update_of_ne c] at m
theorem untossed_answer (a x c) (σ : State Γ) : Leaves (fun r => ∀ pid, Untossed r.2 pid → Untossed σ pid) (answer a x c σ) := by
  rcases c with rest | m | i
  · show ∀ pid, Untossed (ite _ _ _ : _ × State Γ).2 pid → _; split_ifs <;> exact fun _ h => h
  · cases m with
    | deal => exact fun _ h => h
    | keep => show ∀ pid, Untossed (ite _ _ _ : State Γ) pid → _; split_ifs <;> exact fun _ h => h
    | pool S J J' =>
      simp only [answer]; split_ifs
      · exact leaves_map _ fun pid => untossed_update (pid := pid) (P := σ.making pid <|> some ⟨S, J, J', none⟩) (by dsimp only) fun h y e => h y (by rw [e]; rfl)
      · exact fun _ h => h
    | toss pid named =>
      simp only [answer]
      rcases (σ.making pid).filter _ with _ | P
      · exact fun _ h => h
      · exact fun y toss => untossed_update (σ' := { σ with making := update σ.making pid (some { P with tossed := some (toss, y) }), attempts := σ.attempts + P.J })
          (pid := pid) (P := some { P with tossed := some (toss, y) }) (by dsimp only) fun h => nomatch h _ rfl
    | _ => exact leaves_map _ fun _ _ h => h
  · show ∀ pid, Untossed (ite _ _ _ : _ × State Γ).2 pid → _; split_ifs <;> exact fun _ h => h
theorem untossed_host (c) (w : World Γ) : Leaves (fun r => ∀ pid, Untossed r.2.2.2 pid → Untossed w.2.2 pid) (host c w) := by
  rcases c with z | c
  · exact leaves_map _ fun _ _ h => h
  · refine leaves_bind (untossed_answer w.1 w.2.1 c w.2.2) fun r h => ?_
    exact h
theorem ite_bind {β γ : Type} (c : Prop) [Decidable c] (p q : Code Γ α) (k : α → Code Γ β) (j : β → Code Γ γ) :
    (if c then p >>= fun x => k x >>= j else q >>= fun x => k x >>= j) = ((if c then p else q) >>= k) >>= j := by
  split_ifs <;> exact (LawfulMonad.bind_assoc ..).symm
/-- The tables agree off the cells of kits, and the second lacks the cells of pools that are not tossed. -/
def Unread (w : World Γ) (T T' : Tab (Ora.Ans (f := .three) (Γ := Γ.beside u))) : Prop :=
  (∀ z ∉ cellsOf .three (Γ.beside u), T' z = T z) ∧ ∀ pid, Untossed w.2.2 pid → ∀ z ∈ cellsAt pid, T' z = none
theorem at_sub {pid : Hash} {z : Ora .three Γ} (h : z ∈ cellsAt pid) : z ∈ cellsOf .three Γ := fun e => by
  obtain ⟨n, h⟩ := h; rw [h] at e; cases e
theorem cells : Cells := fun Γ u 𝒜 new => by
  refine on_eq_tables (Unread u) (fun r hr => ⟨fun _ _ => rfl, fun pid _ z hz => ?_⟩) (fun c w T T' e => ?_) (fun o w T T' e => ?_) 𝒜
  · exact Avoids.keeps (K := cellsOf .three _) (p := first) (fun _ _ => trivial) _ r hr z (at_sub hz)
  swap
  · refine Avoids.lazy_eq (avoids_recast u ?_) e.1
    unfold verdict; cases w.2.2.key; exacts [trivial, avoids_wins _ _ _ _]
  have same : Both (fun r r' => r.1 = r'.1 ∧ Unread u r.1.2 r.2 r'.2) (lazyT Ora.law (recast u (host c w)) T) (lazyT Ora.law (recast u (host c w)) T') :=
    ((avoids_recast u (avoids_host c w)).both e.1 (leaves_via (untossed_host c w) _)).mono fun r r' h =>
      ⟨h.1, h.2.2.1, fun pid m z hz => (h.2.2.2 z (at_sub hz)).trans (e.2 pid (h.2.1 pid m) z hz)⟩
  rcases c with z | rest | m | i <;> try exact same
  cases m <;> try exact same
  rename_i pid named
  simp only [cellHost, host, answer] at same ⊢
  have sub (P) (h : (w.2.2.making pid).filter (fun P => P.tossed.isNone ∧ w.2.2.attempts + P.J ≤ Γ.Qa) = some P) : Untossed w.2.2 pid := fun y hy => by
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
    cases a.symm.trans hy
    exact Option.isNone_iff_eq_none.1 (of_decide_eq_true b).1
  generalize (w.2.2.making pid).filter _ = P at same sub ⊢
  rcases P with _ | P
  · exact same
  simp only [Option.elim_some]
  rw [ite_bind, lazyT_bind]
  refine (reads_toss u w.2.2.bad pid P.S named).both (e.2 pid (sub P rfl)) fun r off => Both.of_maps (unif Hash) _ _ fun toss => ⟨rfl, ?_, ?_⟩
  · exact fun z hz => (off z fun c => hz (at_sub c)).trans (e.1 z hz)
  · intro pid' m z hz
    unfold Untossed at m; dsimp only at m
    have ne : pid' ≠ pid := fun c => by rw [c, update_self] at m; exact nomatch m _ rfl
    rw [update_of_ne ne] at m
    refine (off z ?_).trans (e.2 pid' m z hz)
    rintro ⟨n, a⟩; obtain ⟨n', b⟩ := hz
    exact ne (Prod.mk.inj (Option.some.inj (b.symm.trans a))).1
end Three.Adaptive
end Ogive
