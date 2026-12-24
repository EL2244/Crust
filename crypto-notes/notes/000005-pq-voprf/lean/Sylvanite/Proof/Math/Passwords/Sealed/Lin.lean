import Sylvanite.Proof.Math.Passwords.Yard.Lin
import Sylvanite.Spec.Passwords.YardSealed
/-! The game with stand-ins uses each session once. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Account
variable [Raid.Channel] {K St SK : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)
  (tested : Bytes → Bool)

/-- What the veil reads. -/
def State.keyed (s : State K St SK) : List (Option (Option Bytes × Mark)) × List (Option (Renewal × Bool)) :=
  (s.jobs.map (·.map fun j => (match j.1 with | .set _ k _ => some k | _ => none, j.2.mark)), s.renewals)

omit [Raid.Channel] in
theorem drawn_keyed (s t : State K St SK) :
    s.drawn t = (t.keyed.1.drop s.keyed.1.length).filterMap (·.bind Prod.fst) := by
  simp only [State.drawn, State.keyed, List.length_map, ← List.map_drop, List.filterMap_map]
  congr 1; funext j
  rcases j with _ | ⟨_ | _, _⟩ <;> rfl

omit [Raid.Channel] in
theorem other_keyed (s : State K St SK) (j : ℕ) :
    s.jobs[j]?.join.any (·.2.mark = .other) = s.keyed.1[j]?.join.any (·.2 = .other) := by
  simp only [State.keyed, List.getElem?_map]
  rcases s.jobs[j]? with _ | _ | _ <;> rfl

theorem kept_linear {α} (real) (win : ∀ {K St SK}, α → State K St SK → Prop)
    (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a s, win a (s.map f g h) ↔ win a s) :
    (kept shape rates tenant tested real win).Linear := fun K St SK => by
  obtain ⟨R, i, st, -, ju⟩ := yard_linear shape rates tenant (α := α ⊕ _)
    (fun a s => a.elim (win · s) (s.keyed = ·)) (by
      rintro _ _ _ _ _ _ f g h (a | a) s
      · exact hw ..
      · refine Eq.congr_left (Prod.ext ?_ rfl)
        simp only [State.keyed, State.map, List.map_map]
        refine List.map_congr_left ?_
        rintro (_ | ⟨_ | _, _⟩) - <;> rfl) K St SK
  have ky {s s' T} (h : R s s' T) : State.keyed s = State.keyed s' := by
    classical exact (of_decide_eq_true ((ju (.inr (State.keyed s)) s s' T h).symm.trans (decide_eq_true rfl))).symm
  refine ⟨fun s s' T => R s.1 s'.1 T ∧ s.2 = s'.2, by cases i; exact .pure ⟨‹_›, rfl⟩, ?_, fun _ _ _ _ => id, ?_⟩
  · rintro q ⟨s, v⟩ ⟨s', _⟩ T ⟨h, rfl⟩
    have x := st q s s' T h
    have k : s.keyed = s'.keyed := ky h
    cases q
    case enrol =>
      refine .rand 32 fun r => x.bind ?_
      rintro ⟨o, t⟩ ⟨_, t'⟩ _ ⟨rfl, y⟩
      have e : s.drawn t = s'.drawn t' :=
        (drawn_keyed s t).trans ((congrArg₂ (fun a b : _ × _ => (b.1.drop a.1.length).filterMap (·.bind Prod.fst)) k (ky y)).trans
          (drawn_keyed s' t').symm)
      exact .pure ⟨rfl, y, by erw [e]⟩
    case renew => exact x.bind fun _ _ _ y => .pure ⟨y.1, y.2, by rw [show s.renewals = s'.renewals from congrArg Prod.snd k]⟩
    case answer =>
      refine x.bind ?_
      rintro ⟨o, t⟩ ⟨_, t'⟩ _ ⟨rfl, y⟩
      exact .pure ⟨rfl, y, by rw [other_keyed s, other_keyed s', k]⟩
    all_goals exact x.bind fun _ _ _ y => .pure ⟨y.1, y.2, rfl⟩
  · rintro a ⟨s, v⟩ ⟨s', _⟩ T ⟨h, rfl⟩
    classical exact decide_eq_decide.2 (and_congr_left' (decide_eq_decide.1 (ju (.inl a) s s' T h)))

theorem sealed_linear (g p real) : (sealed shape rates tenant tested g p real).Linear :=
  kept_linear shape rates tenant tested real _ fun _ _ _ _ _ =>
    and_congr .rfl (and_congr (Raid.Site.fair_map ..) Option.map_eq_none_iff)

end Sylvanite.Pw.Yard
