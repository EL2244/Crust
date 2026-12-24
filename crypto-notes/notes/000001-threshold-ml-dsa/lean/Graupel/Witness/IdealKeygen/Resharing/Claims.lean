import Graupel.Witness.IdealKeygen.Resharing.Ideal
import Graupel.Witness.IdealKeygen.Resharing.Move
import Graupel.Witness.IdealKeygen.Resharing.Release
/-! # Graupel across resharing after the ideal key generation: the picked handle and keys reach the parties -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all sure_serve_bind)
open Graupel.Reshare.Control (Conf Acts DoesAt marked marked_pos acts_greet acts_join allows_any corrupt_add old_iff party_old)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {test : Test E}
  {g : (z : Oracles) → z.Ans} {κ : Keys} {S : Finset Party} {r : L.Place} {j : Party} {k : Rings L kem} {x : Party → RQ}
attribute [local irreducible] rings Short

theorem sure_tell {y h l f Q P} {w : Conf F} (good : ¬ w.log.Corrupt (0, j)) (few : (Reshare.Control.taken w.log).length < 2 ^ 30)
    (new : y.isLeft → ∀ t, ¬ w.log.Started (0, j) 0 t) (step : DoesAt g 0 (w.state (0, j)) y Q)
    (next : ∀ o (w' : Conf F) l' f', Q (o, w'.state (0, j)) → (∃ n, w'.log = w.log.add (.step (0, j) 0 y o n)) →
      P (some o, .running κ h w' l' f')) : Sure g ((tell F j y).serve (answer F C test k x) (.running κ h w l f)) P :=
  sure_bind.2 (sure_map.2 ((answer_exact ⟨good, allows_any few .., new⟩ step).mono (by
    rintro ⟨_, w'⟩ ⟨o, u, rfl, log⟩; exact next o w' _ _ u ⟨_, log⟩)))
/-- An old signer takes a request up exactly if it names the sharing that the signer holds. -/
theorem step_order {t name name'} (m : j ∈ S) (ok : (Request.mk 0 0 S r).Admits) : let c := machines F k.1 t name x (0, j)
    c.step (CT := kem.CT) 0 (.inl (order (kem := kem) t ⟨0, name', S, r⟩)) =
      if name' = name then Prod.map .inr id <$> greet c 0 ⟨0, name', S, r⟩ (oldNo j) else pure (.inr .refused, c) := by
  intro c
  have act : action (CT := kem.CT) c (.inl (order (kem := kem) t ⟨0, name', S, r⟩)) = some (.start ⟨0, name', S, r⟩) := by
    have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
    simp only [action, order, z]
    exact if_pos ⟨rfl, trivial⟩
  have held : c.held.map (·.secrets.handle) = some name := by simp only [c, machines, cores, if_true]; rfl
  simp only [Core.step, act]
  rw [if_pos (show (Request.mk 0 name' S r).Admits from ok), Core.role, held]
  by_cases e : name' = name
  · rw [if_pos ⟨rfl, m, congrArg some e.symm⟩, if_pos e]; rfl
  · rw [if_neg fun a => e (Option.some.inj a.2.2).symm, if_neg fun a => ok.2.2.ne a.1, if_neg e]; rfl
theorem names : Names := fun _ _ _ F C _ _ c d _ _ m good ok => ends_sure F C c d _ _ (M := fun _ => True)
  (fun _ => sure_all _ fun _ => trivial) fun _ k κ _ _ _ => by
    have sh := shape_changed (F := F) (C := C) d κ (Reshare.Control.shares κ ‹_›) k
    refine sure_tell (Q := fun z => z.1 = .inr .refused ↔ _) ((sh.corrupt _).not.2 good) (sh.short.trans_lt (by norm_num))
      (fun _ _ => sh.started _ _ _) ?_ fun o w l f u _ => ⟨w, l, f, rfl, Option.some_inj.trans u⟩
    refine (congrArg (Acts F _ _ _ · _ _) (step_order m ok)).mpr ?_
    split_ifs with e
    · exact Acts.next (acts_greet _ _) fun y ⟨_, u, _⟩ => iff_of_false (by rw [u]; exact nofun) (· e)
    · exact iff_of_true rfl e
theorem put_of {β : Type} {y : β × Core E L} {o z} {c : Core E L} (e : y = (o, c.put 0 z)) : y.2.runs 0 = z :=
  e ▸ Reshare.Control.Scene.put_run c z
theorem picks : Picks := fun _ L _ F C S r c d i mi j mj picked ok => ends_sure F C c d _ _ (M := fun _ => True)
  (fun _ => sure_all _ fun _ => trivial) fun _ k κ a _ _ => by
    have sh := shape_changed (F := F) (C := C) d κ (Reshare.Control.shares κ a) k
    let q : Request L := ⟨0, F.hash (title d.handle (d.moved κ).table), S, r⟩
    have good := (sh.corrupt _).not.2 picked.2.1
    refine sure_serve_bind.2 (sure_tell (Q := fun z => ∃ s tid u, ∃ own : Number → _ × Key,
        z.1 = .inr (.greeting u (marked (q.Keyed (oldNo i)) fun b => (own b).1)) ∧ z.2.1.runs 0 = .greeted ⟨q, oldNo i, s⟩ tid u ∧
        z.2.2.1.held j = d.keys (min i j, max i j) ∧ ∀ b, q.Keyed (oldNo i) b → z.2.2.1.sent 0 b = some (own b))
      good (sh.short.trans_lt (by norm_num)) (fun _ _ => sh.started _ _ _) ?_ ?_)
    · refine (congrArg (Acts F _ _ _ · _ _) ((step_order mi ok).trans (if_pos rfl))).mpr (Acts.next (acts_greet _ _) fun y ⟨s, u, l, sent⟩ => ?_)
      exact ⟨s, _, _, _, congrArg Sum.inr (congrArg Prod.fst u), (put_of u :), (congrFun l.2.2 j).trans (if_pos picked), sent⟩
    rintro _ w l f ⟨s, tid, u, own, rfl, run, key, sent⟩ ⟨n, log⟩
    refine sure_tell (Q := fun z => ∃ o rid, z.2.1.runs 0 = .joined o rid ∧ Reshare.Control.tagsIn (some z.1) (oldNo j) =
        some (F.prf (d.keys (min i j, max i j)) (.tag (o.tagIn rid .joined rid (oldNo j) (oldNo i))))) (log ▸ corrupt_add.not.2 good) (by
        rw [log]; exact (Nat.succ_le_succ sh.short).trans_lt (by norm_num)) nofun
      ?_ fun o w l f u _ => ⟨w, l, f, rfl, u⟩
    refine Acts.next (p := advance (w.state (0, i)).1 0 (.greetings (fun b => if q.Old b ∨ q.New b then some u else none)
      (marked (q.Keyed (oldNo i)) fun b => (own b).1))) (acts_join (F := F) run (fun b => by simp) (if_pos (.inl (old_iff.2 mi))) sent)
      fun y ⟨e, l, _⟩ => ?_
    have ne : oldNo j ≠ oldNo i := fun e => picked.2.1 (((party_old j).symm.trans ((congrArg _ e).trans (party_old i))) ▸ picked.2.2)
    refine ⟨_, _, (put_of e :), ?_⟩
    rw [e]
    show Reshare.Control.tagsAt F y.2 0 ⟨q, oldNo i, s⟩ _ _ _ _ _ _ = _
    rw [Reshare.Control.tagsAt, marked_pos ⟨old_iff.2 mj, ne⟩, Role.ref, if_neg fun u => u.2.elim (fun v => v.1.not_gt j.2) fun v => v.2.not_gt i.2, party_old]
    exact congrArg (fun K => some (F.prf K _)) ((congrFun l.2.2 j).trans key)
theorem met : Met := fun E => by
  let L : Line := ⟨1, fun r => if r = 0 then 2 else 3, fun r => if r = 0 then 3 else 5⟩
  let kem : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  let F (y : Digest) : Prims E L kem.CT := ⟨fun _ => y, fun _ x => match x with
    | .base x => (Live.silentPrimitives E).prf 0 x
    | .pair .. | .tag _ | .point .. | .capsule .. | .coinKey .. | .stored .. | .draw _ _ .nonce _ | .draw _ _ .blinds _
    | .draw _ _ .bytes _ => 0⟩
  obtain ⟨c, -, often⟩ := IdealKeygen.Control.often ⟨0, by simp⟩
  refine ⟨L, kem, {(0, 2)}, {0, 1}, 1, 2, c, rfl, ⟨(card_le_one.2 fun a ha b hb => ?_).trans_lt (by decide), fun r => ?_⟩, fun _ _ _ => rfl,
    ⟨by decide, by decide, by decide⟩, by decide, fun i m => ⟨rfl, by revert i; decide, mem_singleton_self _⟩,
    ⟨by decide, by decide, by decide⟩, fun i m => absurd (Prod.mk.inj (mem_singleton.1 m)).1 (by decide), fun whole h keys b => ⟨?_, ?_, F h, fun _ _ => rfl⟩⟩
  · obtain ⟨_, -, u⟩ := (mem_filter.1 ha).2; obtain ⟨_, -, v⟩ := (mem_filter.1 hb).2
    exact (congrArg (·.2) (mem_singleton.1 u)).trans (congrArg (·.2) (mem_singleton.1 v)).symm
  · simp only [L]; split_ifs <;> omega
  · obtain ⟨d, -, pass⟩ := often ⟨0, by simp⟩
    exact ⟨{ d with whole, handle := some h, keys, shares := offsets L b }, rfl, rfl, rfl, rfl, pass⟩
  · exact (exists_ne h).elim fun y ne => ⟨F y, fun _ _ => ne⟩
theorem holds : Holds := fun _ _ _ F C c d whole => ends_sure F C c d _ _ (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial)
  fun _ k κ a _ _ => ⟨_, _, _, rfl, fun i => by simp [changed, machines, cores, AfterKeygen.shares, Tamper.Change.share, whole, Tamper.Change.moved]⟩
theorem witnesses : Witnesses := ⟨won, moves, wonAfter, aborts, names, picks, excused, met, still, quantumWon, shows, idealWon, metIdeal⟩
end Graupel.Reshare.AfterKeygen.Control
