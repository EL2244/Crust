import Graupel.Proof.Delivery.TieRunShortB
import Graupel.Proof.Top.LiveFirst
/-! # Graupel: step W2 of the honest coordinator under fixed primitives, after the strings are drawn -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F F' : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  {I : Finset Attempt} {msg : Bytes} (D : Dealt)

variable (F' g T N) in
/-- The kept values of party j, as it holds them after step W1. -/
def keptAt (t : Task) (I : Finset Attempt) (rid : Digest) (blocks : List E.Block) (u : Party → Seed) (j : Party) : ByAttempt (Kept E) :=
  fun a => if a ∈ I then (Live.made F' T N g D t rid blocks u j a).map (·.1) else none
variable (F' g T N) in
/-- The state after step W2 and what the coordinator holds, with the values that the strings u give. -/
structure ToldAt (t : Task) (I : Finset Attempt) (msg : Bytes) (u : Party → Seed) (blocks : List E.Block) (r : Record)
    (w : Conf F T N) (view : Digest) : Prop where
  secrets : ∀ j ∈ t.signers, (w.state j).secrets = (D.state E T N j).secrets
  run : ∀ j ∈ t.signers, (w.state j).run 1 = .told t r.rid view fun a =>
    (keptAt F' T N g D t I r.rid blocks u j a).bind fun k => (r.picks a).map (k, ·.2.2)
  values : ∀ a, (r.values a).isSome = (r.picks a).isSome
  picks : ∀ a ∈ I, ∀ b ∈ blocks[a.val / 7]?,
    let y := ∑ j ∈ t.signers, maskedW F' (D.state E T N j).secrets t.signers (u j) r.rid a b
    r.picks a = (offsetOf g D.table.A (digestOf g D.table.pk msg) y).map (y, ·)

variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
  (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include few many good any has
theorem serves_tail {u : Party → Seed} {rid : Digest} {x : Bodies} {r : ByParty Output} {w : Conf F T N} {view : Digest}
    {blocks : List E.Block} (sh : Shape D.table C 768 (Asked T N D.table.pk t rid I msg t.signers) w.log)
    (no : ∀ j ∉ t.signers, r j = none) (batch : Live.Batch F' T N g D t rid x blocks u)
    (h : ∀ j ∈ t.signers, OpenedH F' T N g D t I msg rid view x j (keptAt F' T N g D t I rid blocks u j) (r j) w) :
    Serves F F' T N g (tailK F T N D.table.pk t I msg ((rid, x), r)) w fun y => ∃ view',
      ToldAt F' T N g D t I msg u blocks y.1 y.2 view' ∧ y.1.rid = rid := by
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  obtain ⟨k, ek⟩ : ∃ k : Party → ByAttempt (Kept E), k = keptAt F' T N g D t I rid blocks u := ⟨_, rfl⟩
  rw [← ek] at h
  unfold tailK
  dsimp only
  refine Serves.bind (serves_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmaskH D no h j a)) w) ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine Serves.bind (serves_asks (sure_code (sure_digest ..)) _) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y : Attempt → Rounded, y = fun a =>
    (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0 := ⟨_, rfl⟩
  refine Serves.bind (serves_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    (offsetOf g D.table.A (digestOf g D.table.pk msg) (y a)).map (y a, ·) else none) fun a => ?_)) _) ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      rw [ey]
      dsimp only
      rw [show D.table.pk.A = D.table.A from rfl]
      with_reducible exact Sure.image (sure_offset ..)
    · rfl
  rintro ⟨c, w⟩ ⟨ec, rfl⟩
  dsimp only at ec ⊢
  have live j (m : j ∈ t.signers) a : ((k j a).bind fun v => (chosen g (State.secrets (w.state j)).table.A
      (digestOf g D.table.pk msg) t.signers rid x o a).map (v, ·)) = (k j a).bind fun v => (c a).map (v, ·.2.2) := by
    by_cases n : a ∈ I
    · have e : chosen g (State.secrets (w.state j)).table.A (digestOf g D.table.pk msg) t.signers rid x o a =
          pickOf g D.table.A (digestOf g D.table.pk msg) (y a) := by rw [(h j m).secrets, ey]; rfl
      rw [e, pickOf_eq, ec]
      simp only [if_pos n, Option.map_map, Function.comp_def]
    · rw [Option.not_isSome_iff_eq_none.1 (mt ((h j m).has a).1 n)]; rfl
  refine Serves.bind (round_messageH sh (by omega) bad fun j m => ⟨_, rfl, step_values (h j m).run (h j m).alive (fun a => ⟨fun i => ?_,
    fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)⟩) ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨sh', yes, no', -⟩
  have one j (m : j ∈ t.signers) : w'.state j = State.put (w.state j) 1
      (.told t rid (F'.hash (.openers view o)) fun a => (k j a).bind fun v => (c a).map (v, ·.2.2)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    simp only [live j m] at e
    exact congrArg (·.2) e
  refine ⟨F'.hash (.openers view o), ⟨fun j m => ?_, fun j m => ?_, fun a => ?_, fun a n b mb => ?_⟩, rfl⟩
  · rw [one j m]; exact (h j m).secrets
  · rw [one j m, ek]; rfl
  · dsimp only
    cases c a <;> rfl
  · have mem := List.mem_of_getElem? mb
    have kept j : k j a = some (keptOf F' (D.state E T N j).secrets t.signers (u j) rid a b) := by
      rw [ek]; dsimp only [keptAt]; rw [if_pos n, made, mb, Option.map_some, Option.map_some, committed_kept]
    have : y a = ∑ j ∈ t.signers, maskedW F' (D.state E T N j).secrets t.signers (u j) rid a b := by
      rw [ey]
      dsimp only
      rw [batch.bodies a, ← sum_sub_distrib]
      refine sum_congr rfl fun j m => ?_
      rw [made, mb, Option.map_some, Option.map_some, Option.getD_some, committed_body, streamsOf, if_pos m, ho a j m, kept j]
      exact add_sub_cancel_left ..
    dsimp only
    rw [← this]
    exact (congrFun ec a).trans (if_pos n)
end Graupel.Luck.Tie
