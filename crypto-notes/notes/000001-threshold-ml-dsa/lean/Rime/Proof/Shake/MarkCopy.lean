import Rime.Proof.Game.KeyA
import Rime.Proof.Shake.Game
open Rime.Model Rime.Model.Key
noncomputable section
namespace Rime.Shake.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))

def first (e : Party (setting ρ W) → FirstEntry) : Dig := g (.h (.view (g (.h (.description p))) 1 ((parties _).map fun j => g (.h (.entry (.one (e j))))) []))
def digest (vw : Dig) (j : Party (setting ρ W)) (m : SecondEntry (setting ρ W)) : Dig := g (.h (.round vw 2 (number j) (g (.h (.entry (.two m))))))
def gidOf (V : Dig) (pub : Public (setting ρ W)) : Dig := g (.h (.group (g (.h (.description p))) V (g (.h (.publicValues pub)))))
def NotTwo (a : _root_.Rime.Run (setting ρ W)) : Prop := ∀ b c d e f, a ≠ .two b c d e f
theorem val_view (V k) (e : Party (setting ρ W) → Entry (setting ρ W)) :
    Live.val g (view V k e) = some (g (.h (.view V k ((parties _).map fun j => g (.h (.entry (e j)))) []))) := by
  simp only [view, val_bind, val_mapM', val_H, mapM_some, Option.bind_some]
theorem val_round (vw j m) : Live.val g (roundDigest vw j m) = some (digest g vw j m) := by
  simp only [roundDigest, val_bind, val_H, Option.bind_some, digest]
theorem val_named (V pub) : Live.val g (named p V pub) = some (gidOf g p V pub) := by
  simp only [named, val_bind, val_H, Option.bind_some, gidOf]
theorem round_one (run rs mine e) : Live.val g (Model.round x p seed i (.one run rs mine) (.one e)) =
    (Live.val g (toTwo x p i run rs mine e)).bind fun y => (Live.val g (Model.identitySign seed "round" y.2.2.1 y.2.2.2)).map fun s =>
      (.two (y.2.1, s), some (.two run rs y.1 e (y.2.1, s))) := by
  simp only [Model.round, toTwo, roundDigest, val_bind, val_H, Option.bind_some, val_ite, val_pure, Option.bind_assoc, val_view]
  refine Key.bind_eq rfl fun _ => ?_
  split <;> simp only [Option.bind_some, Option.bind_assoc] <;> (try refine Key.bind_eq rfl fun _ => ?_) <;>
    cases Live.val g (Model.identitySign ..) <;> rfl
theorem two_of (run rs mine e y) (h : Live.val g (toTwo x p i run rs mine e) = some y) :
    y.1 = first g p e ∧ y.2.2.1 = digest g y.1 i y.2.1 := by
  simp only [toTwo, val_bind, val_H, Option.bind_some, val_ite, val_pure, val_view, val_round, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h <;> simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · subst h; exact ⟨rfl, rfl⟩
theorem round_two (run rs vw e₁ mine e) : Live.val g (Model.round x p seed i (.two run rs vw e₁ mine) (.two e)) =
    if e i = mine ∧ ∀ j, W.identity.verify (p.keys j) (context "round") (digest g vw j (e j).1).bytes (e j).2 then
      (Live.val g (toThree x p i run rs vw e₁ fun j => (e j).1)).map fun y => (.three y.1 y.2.1, some y.2.2) else none := by
  simp only [Model.round, toThree, val_bind, val_H, Option.bind_some, test_bind, all_bind, val_test_some, val_expand,
    apply_ite (Option.map _), Option.map_none, Option.map_bind, comp_def, digest]
  by_cases h : e i = mine
  swap
  · rw [if_neg h, if_neg fun c => h c.1]
  rw [if_pos h]
  by_cases h' : ∀ j, W.identity.verify (p.keys j) (context "round") (digest g vw j (e j).1).bytes (e j).2
  swap
  · rw [if_neg fun c => h' fun j => c j (List.mem_finRange j), if_neg fun c => h' c.2]
  refine (if_pos fun j _ => h' j).trans (Eq.trans ?_ (if_pos ⟨h, h'⟩).symm)
  refine ite_congr rfl (fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl) fun _ => rfl
  iterate 4 refine Key.bind_eq rfl fun _ => ?_
  split <;> simp only [val_bind, val_pure, val_H, Option.bind_some, Option.map_some, Option.map_bind, comp_def]
theorem three_of (run rs vw e₁ e y) (h : Live.val g (toThree x p i run rs vw e₁ e) = some y) : NotTwo y.2.2 := by
  simp only [toThree, val_bind, val_H, Option.bind_some, val_ite, val_pure, val_expand, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
  split at h <;> simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, -, rfl⟩ := h; exact nofun
  · obtain ⟨_, -, _, -, rfl⟩ := h; exact nofun
theorem round_three (a e l y) (h : Live.val g (Model.round x p seed i a (.three e l)) = some y) :
    ∃ op b, y = (.four op, some b) ∧ NotTwo b := by
  cases a <;> try (cases h; done)
  simp only [Model.round, val_bind, val_H, Option.bind_some, val_ite, val_pure, val_map, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  split at h <;> simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h <;> exact ⟨_, _, h.symm, nofun⟩
theorem round_four (run rs v₂ v₃ rho sid e₃ ps got mine e) :
    Live.val g (Model.round x p seed i (.four run rs v₂ v₃ rho sid e₃ ps got mine) (.four e)) =
    (Live.val g (toCert x p seed i run rs v₂ v₃ rho sid e₃ ps got mine e)).bind fun y =>
      (Live.val g (Model.identitySign seed "certify" y.2.2.2.1 y.2.2.2.2)).map fun s => (.certification y.1 y.2.1 (y.2.2.1, s), none) := by
  simp only [Model.round, toCert, val_bind, val_H, Option.bind_some, val_pure, Option.bind_assoc]
  iterate 5 refine Key.bind_eq rfl fun _ => ?_
  refine Key.bind_eq ?_ fun _ => ?_
  · congr 2
  iterate 3 refine Key.bind_eq rfl fun _ => ?_
  cases Live.val g (Model.identitySign ..) <;> rfl
attribute [local irreducible] Sure
theorem sure_round (vw j m) : Sure (roundDigest (W := W) vw j m) := (Sure.H _).bind fun _ => .H _
theorem sure_named (V pub) : Sure (named p V pub) := (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => .H _
theorem sure_toTwo (run rs mine e) : Sure (toTwo x p i run rs mine e) := by
  unfold toTwo
  repeat' first
    | exact Sure.H _ | exact Sure.test _ | exact Sure.pure _ | exact sure_view .. | exact sure_round ..
    | apply Sure.bind | apply Sure.all | apply Sure.ite | intro _
theorem sure_toThree (run rs vw e₁ e) : Sure (toThree x p i run rs vw e₁ e) := by
  unfold toThree
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact sure_keyId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view ..
    | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | intro _ | split
theorem sure_toCert (run rs v₂ v₃ rho sid e₃ ps got mine e) : Sure (toCert x p seed i run rs v₂ v₃ rho sid e₃ ps got mine e) := by
  unfold toCert
  repeat' first
    | exact Sure.H _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_view .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | intro _ | split
end Rime.Shake.Mk
