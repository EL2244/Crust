import Graupel.Proof.Top.LiveBatch
open Common
/-! # Graupel: the honest run up to step W2 -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes} (D : Dealt)

theorem third {α β γ : Type} (a : α) (b : β) (c : γ) : (a, b, c).2.2 = c := rfl
theorem leading {α β : Type} (a : α) (b : β) : (a, b).1 = a := rfl
variable (F) in
def keptOf (p : Secrets) (S : Finset Party) (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) : Kept E :=
  ⟨string, b, modq (nonceShare F p S string rid a b).1, coin F p string .wOpener ⟨rid, a, 0⟩⟩
variable (F) in
def maskedW (p : Secrets) (S : Finset Party) (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) : Rounded :=
  round14 (_root_.Common.image p.table.A (nonceShare F p S string rid a b) + padValue F p S .w ⟨rid, a, 0⟩)
theorem committed_kept (p S string rid a) (b : E.Block) : (committed F g p S string rid a b).1 = keptOf F p S string rid a b := by
  delta committed keptOf
  exact leading ..
theorem committed_body (p S string rid a) (b : E.Block) : (committed F g p S string rid a b).2.2 =
    (g (.wCommit rid a p.id (keptOf F p S string rid a b).opener)).2 + maskedW F p S string rid a b := by
  delta committed maskedW
  exact third ..
variable (F g T N) in
/-- The state after W2, and what the coordinator holds. -/
structure Told (t : Task) (I : Finset Attempt) (msg : Bytes) (r : Record) (w : Conf F T N) (view : Digest)
    (kept : Party → ByAttempt (Kept E)) : Prop where
  shape : ∃ cmd, Shape D.table C 896 cmd w.log
  secrets : ∀ j ∈ t.signers, (w.state j).secrets = (D.state E T N j).secrets
  alive : ∀ j ∈ t.signers, State.Alive (w.state j) r.rid
  run : ∀ j ∈ t.signers, (w.state j).run 1 = .told t r.rid view fun a => (kept j a).bind fun k => (r.picks a).map (k, ·.2.2)
  values : ∀ a, r.values a = (r.picks a).map fun y => Fin.ofNat P4 (((∑ j ∈ t.signers,
    ((kept j a).map fun k => valueOf F (D.state E T N j).secrets t.signers view a (k, y.2.2)).getD 0).val + 2 ^ 7) / 2 ^ 8)
  out : ∀ a ∉ I, r.picks a = none
  made : ∀ a ∈ I, ∃ b, ∃ u : Party → Seed, E.passes b ∧ (∃ id, b = E.eval D.table (g (.streams id))) ∧
    (∀ j ∈ t.signers, kept j a = some (keptOf F (D.state E T N j).secrets t.signers (u j) r.rid a b)) ∧
    let y := ∑ j ∈ t.signers, maskedW F (D.state E T N j).secrets t.signers (u j) r.rid a b
    r.picks a = (offsetOf g D.table.A (digestOf g D.table.pk msg) y).map (y, ·)
variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
  (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include few many good any has
theorem plays_first : Plays g (firstRounds F T N D.table.pk t I msg) (D.start F C) fun r =>
    Failed g D t r.2 ∨ ∃ view kept, Told F T N g (C := C) D t I msg r.1 r.2 view kept := by
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  unfold firstRounds
  refine (plays_request D few many good any has).bind ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ (failed | ⟨sh, no, view, blocks, u, batch, h⟩)
  · refine (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) _).bind ?_
    rintro ⟨o, _⟩ ⟨-, rfl⟩
    refine (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) _).bind ?_
    rintro ⟨μ, _⟩ ⟨-, rfl⟩
    refine (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) _).bind ?_
    rintro ⟨c, _⟩ ⟨-, rfl⟩
    exact Plays.bind (round_stuck (.inr rfl) (fun _ _ e => by cases Option.some.inj e) _ _) fun v stuck =>
      .inl ⟨failed.1, fun j m => stuck j (failed.2 j m)⟩
  dsimp only at sh no h batch ⊢
  obtain ⟨k, ek⟩ : ∃ k : Party → ByAttempt (Kept E),
    k = fun j a => if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none := ⟨_, rfl⟩
  have h j (m : j ∈ t.signers) : Opened F T N g D t I msg rid view x j (k j) (r j) w := by rw [ek]; exact h j m
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).bind ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine (plays_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y : Attempt → Rounded, y = fun a =>
    (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0 := ⟨_, rfl⟩
  refine (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    (offsetOf g D.table.A (digestOf g D.table.pk msg) (y a)).map (y a, ·) else none) fun a => ?_)) _).bind ?_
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
  refine (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_values (h j m).run (h j m).alive (fun a => ⟨fun i => ?_,
    fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)⟩).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨sh', yes, no', -⟩
  have one j (m : j ∈ t.signers) : r' j = some (.valueShares fun a => ((k j a).bind fun v => (c a).map (v, ·.2.2)).map
      (valueOf F (D.state E T N j).secrets t.signers (F.hash (.openers view o)) a)) ∧ w'.state j = State.put (w.state j) 1
      (.told t rid (F.hash (.openers view o)) fun a => (k j a).bind fun v => (c a).map (v, ·.2.2)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    simp only [live j m] at e
    rw [(h j m).secrets] at e
    exact ⟨e'.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  refine .inr ⟨F.hash (.openers view o), k, ⟨_, sh'⟩, fun j m => ?_, fun j m => ?_, fun j m => ?_, fun a => ?_, fun a n => ?_,
    fun a n => ?_⟩
  · rw [(one j m).2]; exact (h j m).secrets
  · rw [(one j m).2]; exact (h j m).alive
  · rw [(one j m).2]; rfl
  · dsimp only
    cases e : c a with
    | none => simp only [Option.map_none]
    | some p =>
      simp only [Option.map_some]
      refine congrArg (fun s : ValueShare => some (Fin.ofNat P4 ((s.val + 2 ^ 7) / 2 ^ 8))) ?_
      refine (sum_subset (subset_univ t.signers) fun i _ n => ?_).symm.trans (sum_congr rfl fun i n => ?_)
      · rw [show r' i = none from no' i n]; rfl
      · rw [(one i n).1]
        dsimp only [sharesIn]
        rw [e]
        cases k i a <;> rfl
  · exact (congrFun ec a).trans (if_neg n)
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j₀ m₀).has a).2 n)
    obtain ⟨b, eb⟩ : ∃ b, blocks[a.val / 7]? = some b := by
      rw [ek] at e
      simp only [if_pos n, made] at e
      cases e' : blocks[a.val / 7]? with
      | none => rw [e'] at e; cases e
      | some b => exact ⟨b, rfl⟩
    have mem := List.mem_of_getElem? eb
    have kept j : k j a = some (keptOf F (D.state E T N j).secrets t.signers (u j) rid a b) := by
      rw [ek]; dsimp only; rw [if_pos n, made, eb, Option.map_some, Option.map_some, committed_kept]
    refine ⟨b, u, batch.passes b mem, batch.streams b mem, fun j _ => kept j, ?_⟩
    have : y a = ∑ j ∈ t.signers, maskedW F (D.state E T N j).secrets t.signers (u j) rid a b := by
      rw [ey]
      dsimp only
      rw [batch.bodies a, ← sum_sub_distrib]
      refine sum_congr rfl fun j m => ?_
      rw [made, eb, Option.map_some, Option.map_some, Option.getD_some, committed_body, streamsOf, if_pos m, ho a j m, kept j]
      exact add_sub_cancel_left ..
    rw [← this]
    exact (congrFun ec a).trans (if_pos n)
end Graupel.Live
