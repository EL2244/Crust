import Sylvanite.Spec.Code.Pw.YardSealedPlay
import Sylvanite.Proof.Impl.Pw.YardPlays
import Sylvanite.Proof.Math.Passwords.RaidLin
/-! The code game of YardSealedPlay follows the game of Spec/Passwords/YardSealed. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard
open AccountPlay (visitV)
variable [Pw.Raid.Channel]
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

omit [Raid.Channel] [Hashing 𝒪] in
theorem drawn_view (s t : State K St SK) : s.drawn t = s.view.drawn t.view := by
  simp only [State.drawn, Yard.State.drawn, State.view, List.length_map, ← List.map_drop, List.filterMap_map]
  congr 1; funext j
  rcases j with _ | ⟨_ | _, _⟩ <;> rfl

variable {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (T : Tame H.ans) (rates : Array quota.Rate 2#usize)
include ht T

omit T in
theorem enrol_agrees {s : State K St SK} {s'} (hs : YardOf s s') (c d a pw)
    (hq : (yard I H.ans rates tenant fun (_ : Unit) _ _ => false).small (.enrol c d a pw)) :
    ∃ r, s.step I H.ans rates tenant (.enrol c d a pw) = .pure r ∧
      Agrees H.ans (fun a b => a.1 = b.1 ∧ YardOf a.2 b.2) r (s'.step H.shape (ratesV rates) tenant (.enrol c d a pw)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [Yard.State.step, show s'.word pw = s.word pw by rw [hs.eq]; rfl]
  rcases g : s.word pw with _ | x
  · exact .pure ⟨rfl, hs⟩
  have e : bV (buf x) = x := by
    cases pw with
    | some y => cases g; exact bV_buf (hq.2.2 _ (by simp))
    | none =>
      obtain ⟨d, g', rfl⟩ := Option.map_eq_some_iff.1 g
      exact bV_buf (lt_trans (hs.site.pw d g') (by norm_num))
  have := visit_runs H (.Enrol (buf a) (buf x))
  simp only [visitV, bV_buf (hq.2.2 a (by simp)), e] at this
  exact start_agrees H ht hs hq.1 hq.2.1 this (mark := fun _ => _) (mark' := fun _ => _) (fun _ => rfl) _

theorem kept_follows {α} (tested real) (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) :
    Follows H.ans (kept I H.ans rates tenant tested real fun a b f v => by classical exact decide (win a b f ∧ v.Whole))
      (Yard.kept H.shape (ratesV rates) tenant tested real fun a s => win a s.book s.first)
      fun s s' => YardOf s.1 s'.1 ∧ s.2 = s'.2 :=
  have F := yard_follows H ht T rates fun (_ : Unit) _ _ => False
  { init := .pure ⟨⟨by simp only [State.view, RaidPlay.Site.view]; congr,
      ⟨rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp⟩, rfl⟩
    tick := fun _ _ _ h => h
    judge := by
      rintro _ ⟨s, v⟩ ⟨_, _⟩ ⟨h, rfl⟩
      cases h.eq; rfl
    step := by
      rintro q ⟨s, v⟩ ⟨s', _⟩ hq ⟨h, rfl⟩
      have x := F.step q s s' hq h
      cases q
      case enrol c d a pw =>
        obtain ⟨r, e, y⟩ := enrol_agrees H ht rates h c d a pw hq
        simp only [kept, veiled, e, PMF.pure_map]
        refine .det ((Agrees.rand_ask (.rand 32)).bind fun _ _ z => z ▸ y.bind ?_)
        rintro ⟨_, t⟩ ⟨_, _⟩ ⟨rfl, w⟩
        cases h.eq; cases w.eq
        exact .pure ⟨rfl, w, by rw [drawn_view]; rfl⟩
      case renew c d i =>
        refine x.map fun _ _ z => ⟨z.1, z.2, ?_⟩
        cases h.eq
        simp only [List.getElem?_map]
        rcases s.renewals[i]? with _ | _ | ⟨_, _ | _⟩ <;> rfl
      case answer d j src clash =>
        refine x.map ?_
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, z⟩
        refine ⟨rfl, z, ?_⟩
        cases h.eq
        simp only [List.getElem?_map]
        rcases s.jobs[j]? with _ | _ | _ <;> rfl
      all_goals exact x.map fun _ _ z => ⟨z.1, z.2, rfl⟩ }

end Sylvanite.Impl.Pw.YardPlay
