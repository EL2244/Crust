import Refine.Nunatak.Proof.Joined.MeanKept
/-! # The runs of key generation under the reads of the hand-over -/
noncomputable section
namespace Refine.Nunatak.Joined
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine (PairKey Sid)
open _root_.Nunatak.Whole (Raw)
open _root_.Nunatak.Whole.Bytes (RunCall RunReply realRuns)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen)

variable {B : Keygen.Hashes} (F : Prf B) (c : Party) (g : Keygen.Game.Coded)
abbrev real := realRuns (κ := kem B) c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
def linkAt (rs : Held B) (k : ℕ) (i : Party) : Option PairKey := ((rs[k]?).bind fun r => linkOf c r i).map Prod.snd
def recAt (rs : Held B) (k : ℕ) (i p : Party) (s : Sid) : Option (Raw padLen) := (rs[k]?).bind fun r =>
  if i = c ∨ p = i ∨ (r.party i).kept.isNone then none else some (F ((r.party i).keys p) (.inl s)).1.1
theorem serve_share {i : Party} (z : i ≠ c) (k) (rs : Held B) :
    ((Runs B).share k i).serve (real F c g) rs = pure (keptAt rs k i, rs) := by
  show (call _ : Above B _).serve _ _ = _
  rw [serve_call]
  simp only [real, realRuns, Wire.host, Nunatak.Engine.Keygen.host, if_neg z]
  rfl
theorem serve_link (k i) (rs : Held B) : ((Runs B).link k i).serve (real F c g) rs = pure (linkAt c rs k i, rs) := rfl
theorem set_same {α : Type} {l : List α} {k a} (h : l[k]? = some a) : l.set k a = l := by
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self b
theorem real_batch (k i p s) (rs : Held B) : real F c g (.inl (.inr (.batch k i p s))) rs = pure (recAt F c rs k i p s, rs) := by
  simp only [real, realRuns, Wire.host, Nunatak.Engine.Keygen.host, recAt]
  rcases e : rs[k]? with _ | r
  · rfl
  simp only [Option.bind_some]
  split
  · rfl
  split
  · exact congrArg (fun l => (pure (_, l) : Prog _ _ _)) (set_same e)
  · rfl
theorem serve_bytes (k i p s) (rs : Held B) :
    ((Runs B).bytes k i p s).serve (real F c g) rs = pure (recAt F c rs k i p s, rs) := by
  show (call _ : Above B _).serve _ _ = _
  rw [serve_call]; exact real_batch ..
theorem serve_askRun (x) (rs : Held B) : Prog.serve (Q := (Runs B).O) (R := (Runs B).RO) (real F c g) (Nunatak.Whole.Bytes.askRun x) rs =
    real F c g (.inl (.inr x)) rs := serve_call ..
theorem real_link (k i) (rs : Held B) : real F c g (.inl (.inr (.link k i))) rs = pure ((rs[k]?).bind fun r => linkOf c r i, rs) := rfl
theorem real_share {i : Party} (z : i ≠ c) (k) (rs : Held B) : real F c g (.inl (.inr (.share k i))) rs = pure (keptAt rs k i, rs) :=
  (serve_askRun F c g _ _).symm.trans (serve_share F c g z k rs)

/-- A party that kept its share has answered all rounds. -/
def Done (rs : Held B) : Prop := ∀ (k : ℕ), ∀ r ∈ rs[k]?, ∀ i, (r.party i).kept.isSome → 10 ≤ (r.party i).stage
def partyAt (rs : Held B) (k : ℕ) (i : Party) := (rs[k]?).map (·.party i)
/-- The parties that kept their shares in rs stand as they did. -/
def Stand (rs rs' : Held B) : Prop := Done rs' ∧ ∀ k i, (keptAt rs k i).isSome → partyAt rs' k i = partyAt rs k i
theorem Stand.set {rs : Held B} (d : Done rs) {k r r' i} (e : rs[k]? = some r) (n : (r.party i).kept = none)
    (o : ∀ j ≠ i, r'.party j = r.party j) (t : (r'.party i).kept = none ∨ (r'.party i).stage = 10) : Stand rs (rs.set k r') := by
  have l : k < rs.length := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨fun k' q hq j s => ?_, fun k' j s => ?_⟩
  · by_cases a : k = k'
    · subst a
      rw [List.getElem?_set_self l] at hq; cases hq
      by_cases b : j = i
      · subst b; rcases t with t | t
        · rw [t] at s; cases s
        · exact t.ge
      · rw [o j b] at s ⊢; exact d k r e j s
    · rw [List.getElem?_set_ne a] at hq; exact d k' q hq j s
  · unfold partyAt
    by_cases a : k = k'
    · subst a
      rw [List.getElem?_set_self l, e, Option.map_some, Option.map_some, o j]
      rintro rfl
      simp [keptAt, e, n] at s
    · rw [List.getElem?_set_ne a]
theorem stand_real (x) {rs : Held B} (d : Done rs) : Leaves (fun r => Stand rs r.2) (real F c g x rs) := by
  have same : Stand rs rs := ⟨d, fun _ _ _ => rfl⟩
  rcases x with (z | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, s⟩ | ⟨k, i⟩) | k
  · exact fun _ => same
  · refine fun _ _ _ => ⟨fun k q hq j s => ?_, fun k j s => ?_⟩
    · by_cases a : k < rs.length
      · rw [List.getElem?_append_left a] at hq; exact d k q hq j s
      · rw [List.getElem?_append_right (by omega)] at hq
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hq)
        cases s
    · have a : k < rs.length := by
        by_contra n; simp [keptAt, List.getElem?_eq_none (not_lt.1 n)] at s
      exact congrArg (Option.map _) (List.getElem?_append_left a)
  · refine _root_.Nunatak.Whole.leaves_via ?_ _
    simp only [Wire.host]
    split
    · exact same
    rename_i r e
    split
    · exact same
    rename_i n
    have none' : (r.party i).kept = none := by
      by_contra h; exact n (.inr (.inr (d k r e i (Option.isSome_iff_ne_none.2 h))))
    refine Code.leaves_map ?_
    unfold Wire.deliver
    refine Code.leaves_bind (P := fun y => y.2.party = r.party) ?_ fun y hy => ?_
    · unfold Nunatak.Engine.Keygen.Wire.receive; dsimp only; split
      · rfl
      · exact Code.leaves_bind (Code.leaves_true _) fun _ _ => Code.leaves_bind (Code.leaves_true _) fun _ _ => rfl
    refine Code.leaves_bind (P := fun w => w.2.party = r.party ∧ ∀ a, w.1 = some a → a.2.kept = none ∨ a.2.stage = 10) ?_ fun w hw => ?_
    · rcases y with ⟨_ | box, q⟩
      · exact ⟨hy, nofun⟩
      · refine Code.leaves_map (Code.leaves_mono (Code.leaves_serve (ends_step (st := q.party i) (by rw [show q.party = _ from hy]; exact none') _ _ _) _ _) fun _ h => ⟨hy, h⟩)
    rcases w with ⟨_ | a, q⟩
    · refine Stand.set d e none' (fun j b => ?_) (.inl ?_)
      · simp only [Run.after, update_of_ne b]; exact congrFun hw.1 j
      · simp only [Run.after, update_self, PState.stop]; rw [show q.party = _ from hw.1]; exact none'
    · refine Code.leaves_map ?_
      unfold Nunatak.Engine.Keygen.Wire.send
      refine Code.leaves_bind (Code.leaves_true _) fun _ _ => Code.leaves_bind (Code.leaves_true _) fun _ _ => Stand.set d e none' (fun j b => ?_) ?_
      · simp only [Run.after, update_of_ne b]; exact congrFun hw.1 j
      · simp only [Run.after, update_self]; exact hw.2 a rfl
  · exact same
  · rw [real_batch]; exact same
  · exact same
  · exact same

end Refine.Nunatak.Joined
