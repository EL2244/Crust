import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.JoinFrameWire
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Frame
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem vault_stop_runs (l : Link G) (b : Under G) (f : Feed) : let y := vaultAt k X ch (.abort l) b f
    y.2.1.1.1.runs = b.1.1.runs ∨ ∃ e a, b.1.1.runs[e]? = some a ∧ y.2.1.1.1.runs = b.1.1.runs.set e { a with wait := none } := by
  rw [vaultAt_low]
  rcases hat : l.runBelow with e | e
  · simp only [Vault.answer, hat]
    rw [Msg.runC_bind, show runC ch (lowAt k X ch) (bare (.move (.abort e))) b f =
      (let w := coreAt X ch (.move (.abort e)) b.1 f; (w.1, (w.2.1, b.2), w.2.2)) from rfl, coreAt_stop]
    cases hb : b.1.1.runs[e]? with
    | none => left; simp only [Option.elim]; rfl
    | some r =>
      right
      simp only [Option.elim]
      split_ifs
      · simp only [Link.discloseSeeds, Link.discloseKeys]
        rw [seq_eq_bind_map, Msg.runC_bind, map_eq_pure_bind, Msg.runC_bind, runC_shows]
        simp only []
        rw [map_eq_pure_bind, Msg.runC_bind, runC_shows]
        exact ⟨e, r, hb, rfl⟩
      · exact ⟨e, r, hb, rfl⟩
  · left; simp only [Vault.answer, hat]; rfl
end Refine.MoulinMajorityFull.Frame

namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G}

theorem wire_stop_runs (c : ℕ) (f : Feed) :
    let g := wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f
    g.2.1.2.1.1.runs = s.1.2.2.1.runs ∨
      ∃ e a, s.1.2.2.1.runs[e]? = some a ∧ g.2.1.2.1.1.runs = s.1.2.2.1.runs.set e { a with wait := none } := by
  show (let y := Msg.runW k X ch (act k (.abort c)) s.1.1 (s.1.2.2, s.2) f
    y.2.1.1.1.runs = _ ∨ ∃ e a, _ ∧ y.2.1.1.1.runs = _)
  simp only [act]
  rw [Msg.runW_bind, runW_get]
  dsimp only
  split
  · next l hl =>
    rw [Msg.runW_bind, runW_need]
    split_ifs with ho
    · dsimp only
      rw [Msg.runW_bind, runW_modify]
      dsimp only
      rw [Frame.run_down]
      have := Frame.vault_stop_runs (k := k) (X := X) (ch := ch) l (s.1.2.2, s.2) f
      split <;> exact this
    · left; rfl
  · left; rfl

theorem countP_set_of {α : Type} (p : α → Bool) : ∀ (l : List α) (e : ℕ) (a a' : α), l[e]? = some a → p a' = p a →
    (l.set e a').countP p = l.countP p
  | [], _, _, _, h, _ => by simp at h
  | x :: l, 0, a, a', h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.countP_cons, hp]
  | x :: l, e + 1, a, a', h, hp => by
    simp only [List.getElem?_cons_succ] at h
    simp [List.countP_cons, countP_set_of p l e a a' h hp]

theorem belowTied_stop {s : St G} {os os' : OnState G} {st : State G} {wpk : Party G → Bytes}
    (hB : BelowTied k s os st wpk)
    (hruns : os'.1.2.2.1.runs = os.1.2.2.1.runs ∨
      ∃ e a, os.1.2.2.1.runs[e]? = some a ∧ os'.1.2.2.1.runs = os.1.2.2.1.runs.set e { a with wait := none })
    (hrecs : os'.1.1.stored = os.1.1.stored) (hring : os'.2.2.2 = os.2.2.2) (hpk : os'.2.1.pk = os.2.1.pk) :
    BelowTied k s os' st wpk := by
  refine ⟨?_, fun c => ?_, by rw [hrecs]; exact hB.recs, by rw [hring]; exact hB.ring, by rw [hpk]; exact hB.pk⟩
  · rcases hruns with e | ⟨e, a, ha, e'⟩
    · rw [e]; exact hB.runs
    · rw [e', List.length_set]; exact hB.runs
  · rcases hruns with e | ⟨e, a, ha, e'⟩
    · rw [e]; exact hB.leads c
    · rw [e', countP_set_of _ _ e a { a with wait := none } ha rfl]; exact hB.leads c
end Refine.MoulinMajorityFull
