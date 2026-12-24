import Graupel.Proof.Resharing.Release.Clear
import Graupel.Witness.Release.Claims
/-! # Graupel across resharing at a true release: how the record reads, proved -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Finset Function Common Common.Threshold
theorem later : Later := fun E L kem F C A => by
  let play := (scheme F).setup >>= fun d => (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve
    (fun x (g : Config (scheme F) × List (Release.Entry L)) => (fun r => (r.1, r.2, Release.entries F (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$>
      (model F).answer x g.1) (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩, [])
  let p := play >>= fun y => (·, y) <$> (model F).valid y.2.1.log 4 y.1
  have e : (model F).play C A = (fun r => (r.1, r.2.1)) <$> play := by
    refine Eq.trans ?_ (_root_.map_bind ..).symm
    refine bind_congr fun d => Eq.trans ?_ (Graupel.Out.serve_onto (h := (model F).answer) Prod.fst (fun x s => (Functor.map_map ..).trans (id_map _)) _ _).symm
    congr!
  have a : (model F).game C (Reshare.goal F .answered) A = (fun x => x.1 ∧ Reshare.Unsigned F .answered x.2.2.1.log x.2.1) <$> p := by
    simp only [p, Model.game, e, goal, Model.forged, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  have b : (play >>= fun r => (model F).forged 4 (Release.Unsigned F r.2.2) r.1 r.2.1) =
      (fun x => x.1 ∧ Release.Unsigned F x.2.2.2 x.2.2.1.log x.2.1) <$> p := by
    simp only [p, Model.forged, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine le_of_eq_of_le (congrArg (Env.random _).Pr a) (le_of_le_of_eq ?_ (congrArg (Env.random _).Pr (b.symm.trans (LawfulMonad.bind_assoc ..))))
  exact Graupel.Control.pr_mono _ _ fun _ => .imp_right fun h y z k l ⟨r, own, enough, all, exact⟩ => h y k l ⟨r, own,
    enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left (·.1)))), fun c m u => (all c m u).1, exact⟩
open Graupel.Release in
theorem reads : Reads := fun E κ T T' c c' state state' S pos most pos' many e e' => by
  funext m ct
  rw [plaintext, plaintext, phase_sum pos' many fun j _ => e' j, phase_sum pos (Fin.card_filter_val_lt.trans (min_eq_right most)).ge fun j _ => e j]
open Graupel.Release in
theorem decrypts : Decrypts := fun E κ T c dealt p s right pos most hd table reach run t rid view live told a k m => by
  have own := reach.sound.secrets
  have now := reach.sound.run run
  rw [told] at now
  obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 a k m
  rw [table] at made
  refine ⟨passes, good, ⟨α₀, made⟩, fun α block => ?_⟩
  have test := right.test α a.position k.2.2 p.id (block ▸ passes) good
  have sum := phase_sum (state := dealt) (c := c) (ok := κ.ok) (S := {j | j.val < T}) pos
    (Fin.card_filter_val_lt.trans (min_eq_right most)).ge fun j _ => hd j
  intro r v'
  unfold Opens plaintext
  rw [sum, sum, own, table, block]
  exact reads_phase E κ test.1 (test.2 _)
theorem adds : Noted := fun E L kem F core i s r t rid view live v' y notes held told => by
  have key (test : Attempt → Graupel.Kept E × Pick → Fin P4 → Prop) (f : Attempt → Graupel.Kept E × Pick → Fin P4 → Entry L) (e : Entry L) :
      e ∈ ((List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l => if test a k l then some (f a k l) else none) ↔
      ∃ a k v, live a = some k ∧ v' a = some v ∧ test a k v ∧ e = f a k v := by
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨a, k, h, v, h', u, q⟩ => ⟨a, k, v, h, h', u, q.symm⟩, fun ⟨a, k, v, h, h', u, q⟩ => ⟨a, k, h, v, h', u, q.symm⟩⟩
  refine ⟨fun e => ?_, fun κ e => ?_⟩
  · unfold entries; dsimp only; rw [held]; dsimp only [Option.elim]; rw [told]; exact key _ _ e
  · unfold clearEntries; dsimp only; rw [held]; dsimp only [Option.elim]; rw [told]; exact key _ _ e
end Graupel.Reshare.Release
