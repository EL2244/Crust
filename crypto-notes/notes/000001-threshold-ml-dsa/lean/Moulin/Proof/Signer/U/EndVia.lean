import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.U.Plan
open Common Common.Hop
noncomputable section
namespace Moulin.Proof.Firm.End
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (H : Bytes → Prog Q R Out)
  (fresh : Side → Prog Q R Out)

theorem via_via (p : Common.P α) : (p.via H).via r = p.via fun y => (H y).via r := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext ih))
theorem via_sample (p : PMF α) : (sample p : Prog Q R α).via r = sample p := rfl
theorem via_look (set y) : (look H set y).via r = look (fun y => (H y).via r) set y := by unfold look; cases set y <;> rfl
theorem via_digest (k m) : (digest H k m).via r = digest (fun y => (H y).via r) k m := by
  simp only [digest, Hop.via_bind, Hop.via_pure]
theorem via_recompute (k m s) : (recompute H k m s).via r = recompute (fun y => (H y).via r) k m s := by
  simp only [recompute, via_digest, Hop.via_bind, Hop.via_pure]
theorem via_verify (k m s) : (verify H k m s).via r = verify (fun y => (H y).via r) k m s :=
  (Hop.via_bind ..).trans (congrArg₂ _ (via_recompute ..) (funext fun ⟨_, _, _⟩ => Hop.via_bind ..))
theorem via_spots (k f) : (spots H k f).via r = spots (fun y => (H y).via r) k f := by
  simp only [spots, point, via_recompute, via_verify, Hop.via_bind, Hop.via_pure]
theorem via_elim {β : Type} (o : Option β) (p : PMF α) (f : β → α) :
    (o.elim (sample p) fun j => pure (f j) : Prog Q R α).via r = o.elim (sample p) fun j => pure (f j) := by cases o <;> rfl
theorem via_round (ρ A T τ aw sh set acc k) : (round H fresh ρ A T τ aw sh set acc k).via r =
    round (fun y => (H y).via r) (fun a => (fresh a).via r) ρ A T τ aw sh set acc k := by
  simp only [round, Hop.via_bind, Hop.via_map, Hop.via_pure, via_sample, via_look, via_elim, via_each]
theorem via_again (f : ℕ → Prog Q R (Option α)) (n k) : (again f n k).via r = again (fun j => (f j).via r) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact (Hop.via_bind ..).trans (congrArg _ (funext fun | some _ => rfl | none => ih _))
def Other : Ask → Prop | .use (.commit ..) => False | _ => True
theorem looping_other (C) {x} (h : Other x) (s : State × Marks) :
    looping C H fresh x s = (fun y => (y.1, y.2, s.2)) <$> (reply (early C) x s.1).via H := by
  rcases x with _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem other_keeps (C) {x} (h : Other x) (s : State) :
    Leaves (fun y => y.2.set = s.set ∧ y.2.tries.mus = s.tries.mus) (reply (early C) x s) := by
  rcases x with y | ⟨cls, rho⟩ | u
  · exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  · simp only [reply]; split_ifs <;> exact ⟨rfl, rfl⟩
  simp only [reply]; split
  swap; · exact ⟨rfl, rfl⟩
  refine leaves_bind (P := fun v : Option (u.Value × Attempts × Cover) => ∀ y ∈ v, y.2.2 = s.set ∧ y.2.1.mus = s.tries.mus) ?_ fun
    | none, _ => ⟨rfl, rfl⟩
    | some y, e => e y rfl
  cases u with
  | block no a =>
    simp only [early, Chain.simulate]
    exact Shared.Gauss.Core.leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩) fun _ => nofun
  | commit => exact h.elim
  | test no i c => simp only [early]; split; exacts [by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩, nofun]
  | release no i =>
    simp only [early]; split
    · split_ifs <;> rintro _ ⟨⟩ <;> exact ⟨rfl, rfl⟩
    · exact nofun
theorem via_looping (C x s) : (looping C H fresh x s).via r =
    looping C (fun y => (H y).via r) (fun a => (fresh a).via r) x s := by
  by_cases h : Other x
  · rw [looping_other _ _ C h, looping_other _ _ C h, Hop.via_map, via_via]
  rcases x with _ | _ | _ | ⟨no, i, m, aw, sh⟩ | _ | _ <;> try exact (h trivial).elim
  obtain ⟨s, marks⟩ := s
  simp only [looping]
  split
  · split_ifs
    · simp only [Hop.via_bind, Hop.via_pure, via_sample, via_digest, via_look, via_again, via_round]
    · rfl
  · rfl
theorem via_sampled {Q Q' : Type} (r : Q → Prog Q' (fun _ => Out) Out) (H : Bytes → Prog Q (fun _ => Out) Out) (o s) :
    (sampled H o s).via r = sampled (fun y => (H y).via r) o s := by
  unfold sampled
  cases s.1.named
  · rfl
  · cases o.1
    · rfl
    · simp only [Option.elim_some, Hop.via_map, via_spots, via_look]
end Moulin.Proof.Firm.End
