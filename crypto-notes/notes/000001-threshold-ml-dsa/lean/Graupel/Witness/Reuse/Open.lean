import Graupel.Proof.Top.LiveFirst
import Graupel.Witness.Reuse.Game
import Graupel.Witness.Reuse.Steps
/-! # Graupel: steps W1 and W2 of one signing run in the variant -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {keys : Party → Key} {s : State E} {r : ℕ} {t : Task} {rid view : Digest} {x : Bodies}

theorem put_put (s : State E) (r : ℕ) (a b : Run E) : (s.put r a).put r b = s.put r b := by
  simp only [State.put, update_idem]
/-- Step W1 of the variant: as step, but the batch stays as it was. -/
theorem cut_sign {kept I msg μ view'} (run : s.run r = .idle) (batch : s.batch rid = some (.ready t view x kept))
    (ok : I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome) (e : μ = digestOf g s.secrets.table.pk msg)
    (e' : view' = F.hash (.request view I μ)) :
    Sure (answers F g keys) (stepCut s r (.sign t.signers rid I msg)) (· = (.openers view' (fun a =>
        ((if a ∈ I then kept a else none).map (·.opener)).map (xor · (maskOf F g keys s.secrets.id t.signers view' a)))
        (gates F keys s.secrets.id t.signers view' id),
      s.put r (.opened t rid view' μ x fun a => if a ∈ I then kept a else none))) := by
  rw [stepCut_sign run]
  exact Sure.image (step_sign run batch ok e e')

variable (g T N) in
/-- Party j holds the batch, and its run number run is idle. -/
structure Holds (D : Dealt) (run : ℕ) (t : Task) (rid view : Digest) (x : Bodies) (j : Party) (kept : ByAttempt (Kept E))
    (s : State E) : Prop where
  (secrets : s.secrets = (D.state E T N j).secrets) (idle : s.run run = .idle) (batch : s.batch rid = some (.ready t view x kept))
  (has : ∀ a, (kept a).isSome ↔ t.Has a) (fit : ∀ a, ∀ v ∈ kept a, (x a).2 j = some (g (.wCommit rid a j v.opener)).1)
theorem Holds.put {D : Dealt} {run run' j kept} (h : Holds T N g D run t rid view x j kept s) (ne : run' ≠ run) (y : Run E) :
    Holds T N g D run t rid view x j kept (s.put run' y) :=
  ⟨h.secrets, (update_of_ne (Ne.symm ne) ..).trans h.idle, h.batch, h.has, h.fit⟩
/-- The coordinator recovers the openers of all signers, as sure_unmask. -/
theorem sure_unmaskOf {D : Dealt} {view' : Digest} {r : ByParty Output} {k : Party → ByAttempt (Kept E)}
    (no : ∀ j ∉ t.signers, r j = none)
    (reply : ∀ j ∈ t.signers, let keys := (D.state E T N j).secrets.keys
      r j = some (.openers view' (fun a => ((k j a).map (·.opener)).map (xor · (maskOf F g keys j t.signers view' a)))
        (gates F keys j t.signers view' id))) (j a) :
    Sure (answers F g keys) (unmask r j a) (· = if j ∈ t.signers then (k j a).map (·.opener) else none) := by
  unfold unmask
  split_ifs with m
  · have key : (fun i => (openersIn (r i)).2.2 j) = gates F (D.state E T N j).secrets.keys j t.signers view' fun _ => j := by
      funext i
      by_cases n : i ∈ t.signers
      · rw [reply i n]
        dsimp only [openersIn, gates, Dealt.state, id]
        rw [min_comm i j, max_comm i j]
        simp [m, n, eq_comm]
      · simp [no i n, openersIn, gates, n]
    rw [key, reply j m]
    dsimp only [openersIn]
    cases k j a
    exacts [rfl, congrArg some (xor_xor ..)]
  · rw [no j m]; rfl

/-- The commands so far, and the request q to the parties of S in run number run. -/
def Plus (cmd : Party → ℕ → Command types → Prop) (run : ℕ) (q : Request types) (S : Finset Party) (i : Party) (r : ℕ)
    (c : Command types) : Prop := cmd i r c ∨ i ∈ S ∧ r = run ∧ c = .sign q

variable (D : Dealt) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
include few many good
/-- Steps W1 and W2 in the variant, from signers that hold the batch. Each signer's run moves to told, and its batch stays
as it was. -/
theorem plays_openCut {w : ConfOf F T N stepCut} {n cmd} {ρ : ℕ} {I : Finset Attempt} {msg : Bytes} {blocks u}
    (sh : ShapeOf D.table C n cmd w.log) (small : n ≤ 2 ^ 29) (fresh : ∀ j c, ¬ cmd j ρ c)
    (batch : Live.Batch F T N g D t rid x blocks u)
    (h : ∀ j ∈ t.signers, Holds T N g D ρ t rid view x j (fun a => (made F T N g D t rid blocks u j a).map (·.1)) (w.state j))
    (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    PlaysOf g (openRun F T N stepCut ρ D.table.pk t t.signers rid x I msg) w fun r =>
      ShapeOf D.table C (n + 256) (Plus cmd ρ (request T N D.table.pk t rid I msg) t.signers) r.2.log ∧
      Answered t.signers r.1.1 ∧ r.1.2.rid = rid ∧ (∀ j ∉ t.signers, r.2.state j = w.state j) ∧ ∃ view',
      (∀ j ∈ t.signers, r.2.state j = (w.state j).put ρ (.told t rid view' fun a =>
        ((if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none).bind fun k => (r.1.2.picks a).map (k, ·.2.2)))) ∧
      (∀ a, r.1.2.values a = (r.1.2.picks a).map fun y => Fin.ofNat P4 (((∑ j ∈ t.signers,
        (((if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none).map fun k =>
          valueOf F (D.state E T N j).secrets t.signers view' a (k, y.2.2)).getD 0)).val + 2 ^ 7) / 2 ^ 8)) ∧
      (∀ a ∉ I, r.1.2.picks a = none) ∧
      ∀ a ∈ I, ∀ b ∈ blocks[a.val / 7]?, let y := ∑ j ∈ t.signers, maskedW F (D.state E T N j).secrets t.signers (u j) rid a b
        r.1.2.picks a = (offsetOf g D.table.A (digestOf g D.table.pk msg) y).map (y, ·) := by
  have bad j m := (good j m).2
  obtain ⟨k, ek⟩ : ∃ k : Party → ByAttempt (Kept E),
    k = fun j a => if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none := ⟨_, rfl⟩
  unfold openRun
  refine PlaysOf.bind (round_allOf (cmd' := Plus cmd ρ (request T N D.table.pk t rid I msg) t.signers) sh (by omega) bad
    (fun _ j c => fresh j c) (fun _ _ _ => .inl) (fun j m c e => .inr ⟨m, rfl, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign t.signers rid I msg, by rw [(h j m).secrets]; exact if_pos rfl, cut_sign (μ := digestOf g D.table.pk msg)
      (h j m).idle (h j m).batch ⟨any, fun a u => ((h j m).has a).2 (has a u)⟩ (by rw [(h j m).secrets]; rfl) rfl⟩) ?_
  rintro ⟨r, w1⟩ ⟨sh, yes, no, -⟩
  generalize ev : F.hash (.request view I (digestOf g D.table.pk msg)) = view1
  have one j (m : j ∈ t.signers) : let keys := (D.state E T N j).secrets.keys
      r j = some (.openers view1 (fun a => ((k j a).map (·.opener)).map (xor · (maskOf F g keys j t.signers view1 a)))
        (gates F keys j t.signers view1 id)) ∧
      w1.state j = (w.state j).put ρ (.opened t rid view1 (digestOf g D.table.pk msg) x (k j)) := by
    obtain ⟨_, e, q, -⟩ := yes j m
    obtain ⟨rfl, q'⟩ := Prod.mk.inj q
    rw [(h j m).secrets, ev] at e
    rw [ev] at q'
    refine ⟨e.trans ?_, q'.trans ?_⟩ <;> rw [ek] <;> rfl
  have answered : Answered t.signers r := fun j m => ⟨_, _, _, (one j m).1⟩
  refine (playsOf_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j =>
    sure_unmaskOf (D := D) (view' := view1) (k := k) (fun j m => (no j m).1) (fun j m => (one j m).1) j a)) w1).bind ?_
  rintro ⟨o, w1⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have hk j (m : j ∈ t.signers) a : (k j a).isSome ↔ a ∈ I := by
    rw [ek]; dsimp only
    by_cases n : a ∈ I
    · rw [if_pos n, Option.isSome_map]
      exact iff_of_true (by simpa [Option.isSome_map] using ((h j m).has a).2 (has a n)) n
    · simp [n]
  have fit a (v : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((hk j m a).2 v)
    rw [ho a j m, e]
    refine (h j m).fit a y ?_
    rw [ek] at e; dsimp only at e; rw [if_pos v] at e; exact e
  clear eo
  refine (playsOf_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, w1⟩ ⟨rfl, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y : Attempt → Rounded, y = fun a =>
    (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0 := ⟨_, rfl⟩
  refine (playsOf_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    (offsetOf g D.table.A (digestOf g D.table.pk msg) (y a)).map (y a, ·) else none) fun a => ?_)) _).bind ?_
  · split_ifs with v
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a v)) ?_
      rw [ey]
      dsimp only
      rw [show D.table.pk.A = D.table.A from rfl]
      with_reducible exact Sure.image (sure_offset ..)
    · rfl
  rintro ⟨c, w1⟩ ⟨ec, rfl⟩
  dsimp only at ec ⊢
  have live j (m : j ∈ t.signers) a : ((k j a).bind fun v => (chosen g (State.secrets (w1.state j)).table.A
      (digestOf g D.table.pk msg) t.signers rid x o a).map (v, ·)) = (k j a).bind fun v => (c a).map (v, ·.2.2) := by
    by_cases n : a ∈ I
    · have e : chosen g (State.secrets (w1.state j)).table.A (digestOf g D.table.pk msg) t.signers rid x o a =
          pickOf g D.table.A (digestOf g D.table.pk msg) (y a) := by
        rw [(one j m).2]
        show chosen g (State.secrets (w.state j)).table.A _ _ _ _ _ _ = _
        rw [(h j m).secrets, ey]; rfl
      rw [e, pickOf_eq, ec]
      simp only [if_pos n, Option.map_map, Function.comp_def]
    · rw [Option.not_isSome_iff_eq_none.1 (mt (hk j m a).1 n)]; rfl
  have secrets1 j (m : j ∈ t.signers) : (w1.state j).secrets = (D.state E T N j).secrets := by
    rw [(one j m).2]; exact (h j m).secrets
  have run1 j (m : j ∈ t.signers) : (w1.state j).run ρ = .opened t rid view1 (digestOf g D.table.pk msg) x (k j) := by
    rw [(one j m).2]; exact update_self ..
  have alive1 j (m : j ∈ t.signers) : State.Alive (w1.state j) rid := by
    rw [(one j m).2]; exact ⟨_, _, _, _, (h j m).batch⟩
  refine (round_messageOf sh (by omega) bad fun j m => ⟨_, rfl, agrees_cut.sure (step_values (run1 j m) (alive1 j m)
    (fun a => ⟨fun i => ?_, fun v e => ?_⟩) fun a v => fit a ((hk j m a).1 v)) fun _ _ _ _ => nofun⟩).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, hk i n, hk j m, n]
    · simp [ho' a i n, n]
  · rw [secrets1 j m]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨sh', yes', no', -⟩
  have two j (m : j ∈ t.signers) : r' j = some (.valueShares fun a => ((k j a).bind fun v => (c a).map (v, ·.2.2)).map
      (valueOf F (D.state E T N j).secrets t.signers (F.hash (.openers view1 o)) a)) ∧ w'.state j = State.put (w.state j) ρ
      (.told t rid (F.hash (.openers view1 o)) fun a => (k j a).bind fun v => (c a).map (v, ·.2.2)) := by
    obtain ⟨_, e', e, -⟩ := yes' j m
    simp only [live j m] at e
    rw [secrets1 j m] at e
    refine ⟨e'.trans (congrArg (some ·.1) e), (congrArg (·.2) e).trans ?_⟩
    rw [(one j m).2]
    exact put_put (w.state j) ρ _ _
  refine ⟨sh'.more (by omega) fun _ _ _ => id, answered, rfl, fun j m => (no' j m).2.trans (no j m).2,
    F.hash (.openers view1 o), fun j m => ?_, fun a => ?_, fun a n => ?_, fun a n b mb => ?_⟩
  · rw [(two j m).2, ek]
  · dsimp only
    cases e : c a with
    | none => simp only [Option.map_none]
    | some p =>
      simp only [Option.map_some]
      refine congrArg (fun s : ValueShare => some (Fin.ofNat P4 ((s.val + 2 ^ 7) / 2 ^ 8))) ?_
      refine (sum_subset (subset_univ t.signers) fun i _ n => ?_).symm.trans (sum_congr rfl fun i n => ?_)
      · rw [show r' i = none from (no' i n).1]; rfl
      · rw [(two i n).1]
        dsimp only [sharesIn]
        rw [e, show (if a ∈ I then (made F T N g D t rid blocks u i a).map (·.1) else none) = k i a by rw [ek]]
        cases k i a <;> rfl
  · exact (congrFun ec a).trans (if_neg n)
  · have kept j : k j a = some (keptOf F (D.state E T N j).secrets t.signers (u j) rid a b) := by
      rw [ek]; dsimp only; rw [if_pos n, made, mb, Option.map_some, Option.map_some, committed_kept]
    have : y a = ∑ j ∈ t.signers, maskedW F (D.state E T N j).secrets t.signers (u j) rid a b := by
      rw [ey]
      dsimp only
      rw [batch.bodies a, ← sum_sub_distrib]
      refine sum_congr rfl fun j m => ?_
      rw [made, mb, Option.map_some, Option.map_some, Option.getD_some, committed_body, streamsOf, if_pos m, ho a j m, kept j]
      exact add_sub_cancel_left ..
    dsimp only
    rw [← this]
    exact (congrFun ec a).trans (if_pos n)
end Graupel.Reuse
