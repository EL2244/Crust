import Rime.Estimates.Repair.Proof.MoveClashFrame
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G}

section
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (w : Z → Bool)
def Vals (L : Seen V) : Prop := ∀ e ∈ L, e.2 = g e.1
theorem logged_support {p : Prog Z V α} {L : Seen V} {r : α × Seen V}
    (hr : r ∈ (fixed g (p.serve (logger w) L)).support) :
    r.1 ∈ (fixed g p).support ∧ ∃ new : Seen V, r.2 = new ++ L ∧ Vals g new := by
  induction p generalizing L with
  | ret a =>
    have e : r = (a, L) := (PMF.mem_support_pure_iff ..).1 hr
    subst e
    exact ⟨(PMF.mem_support_pure_iff ..).2 rfl, [], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | draw q k ih =>
    simp only [Prog.serve, fixed, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    obtain ⟨h1, new, e, v⟩ := ih b hr
    exact ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, h1⟩, new, e, v⟩
  | ask z k ih =>
    have hr' : r ∈ (fixed g ((k (g z)).serve (logger w) (if w z then ⟨z, g z⟩ :: L else L))).support := hr
    obtain ⟨h1, new, e, v⟩ := ih (g z) hr'
    refine ⟨h1, ?_⟩
    by_cases hz : w z
    · rw [if_pos hz] at e
      refine ⟨new ++ [⟨z, g z⟩], by simp [e], fun a ha => ?_⟩
      rcases List.mem_append.1 ha with h | h
      · exact v a h
      · rw [List.mem_singleton] at h; subst h; rfl
    · rw [if_neg hz] at e
      exact ⟨new, e, v⟩
theorem logged_eval {p : Prog Z V α} (h : NoDraw p) (L : Seen V) :
    fixed g (p.serve (logger w) L) = .pure (Hop.eval g p, ((asked g p).filter w).map (fun z => ⟨z, g z⟩) ++ L) := by
  rw [fixed_eval g (noDraw_serve (r := logger w) h (fun _ _ _ => trivial) L), eval_logger]
end

def Keep5 (o o' : Over G) : Prop :=
  o'.params = o.params ∧ o'.near = o.near ∧ o'.far = o.far ∧ o'.away = o.away ∧ o'.lost = o.lost
theorem apart_of_append {D : Type} {mark : (z : Z3 T) → V3 T z → D} {L new : Seen (V3 T)} (h : Hop.Apart mark (new ++ L)) :
    Hop.Apart mark L := fun a ha b hb e => h a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) e
theorem Inv.grow {g : Tab3 T} {o o' : Over G} {st st' : Still.State T} {L new : Seen (V3 T)} (i : Inv g ((o, st), L))
    (k : Keep5 o o') (v : Vals g new) : Inv g ((o', st'), new ++ L) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  have sub {z : Z3 T} (h : z ∈ L.map (·.1)) : z ∈ (new ++ L).map (·.1) := by
    rw [List.map_append]; exact List.mem_append_right _ h
  refine ⟨fun e he => ?_, fun h => ?_, fun y hy => ?_, fun gid hg => ?_, fun p hp => ?_, fun h => ?_⟩
  · rcases List.mem_append.1 he with h | h
    · exact v e h
    · exact i.vals e h
  · simp only at h ⊢; rw [k2]; exact i.none (by rw [← k1]; exact h)
  · simp only at hy ⊢; rw [k2] at hy
    obtain ⟨p, V, e1, e2, m1, m2, m3⟩ := i.near y hy
    exact ⟨p, V, by rw [k1]; exact e1, e2, sub m1, sub m2, sub m3⟩
  · simp only at hg ⊢; rw [k3] at hg
    obtain ⟨z, V, pub, e1, m1, m2, m3⟩ := i.far gid hg
    exact ⟨z, V, pub, e1, sub m1, sub m2, fun p' e => by rw [k4]; exact m3 p' e⟩
  · simp only at hp ⊢; rw [k4] at hp; rw [k1]; exact i.away p hp
  · simp only at h ⊢; rw [k5] at h; exact fun a => i.lost h (apart_of_append a)
end Rime.Estimates.Repair.Moves.Clash
