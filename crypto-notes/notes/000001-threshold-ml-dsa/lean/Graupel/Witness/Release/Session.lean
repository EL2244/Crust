import Graupel.Proof.Delivery.TieRun
import Graupel.Witness.Misname.Claims
import Graupel.Witness.Release.Few
import Graupel.Witness.Reuse.Close
open Graupel.Proof
/-! # Graupel: a batch with its blocks named, and signing runs on it -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Luck.Tie
open Graupel.Reuse (openRun Plus put_put sure_unmaskOf)
open Graupel.Release (Entry)
variable {E : Evaluator} {F : Primitives E} {T N n ρ : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task} {D : Dealt}
  {α β : Type} {w : Conf F T N} {rid view : Digest} {x : Bodies} {I : Finset Attempt} {msg : Bytes} {blocks : List E.Block}
  {u : Party → Seed} {cmd : Party → ℕ → Command types → Prop}

/-! ## The batch -/
theorem sure_of_support {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P : α → Prop}
    (h : ∀ a ∈ (fixed g p).support, P a) : Sure g p P := by
  induction p with
  | ret a => exact h a ((PMF.mem_support_pure_iff ..).2 rfl)
  | draw q k ih => exact fun b m => ih b fun a u => h a ((PMF.mem_support_bind_iff ..).2 ⟨b, m, u⟩)
  | ask z k ih => exact ih _ h
theorem plays_of_serves {p : Player F T N α} {P} (h : Serves F F T N g p w P) : Plays g p w P := by
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    refine sure_bind.2 (sure_of_support fun r m => ih r.1 (sure_support (sure_bind.1 h) (r.1, r.2, ()) ?_))
    rw [show fixed g (hostOf F F T N x (w, ())) = _ from Out.answer_eq F T N g x w]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩
theorem plays_kept (k : Kept' D w) (p : Player F T N α) : Plays g p w fun r => Kept' D r.2 := by
  induction p generalizing w with
  | ret a => exact k
  | draw q f ih => exact fun b _ => ih b k
  | ask x f ih => exact (k.move x).bind fun r u => ih r.1 u
/-- The string that a party drew in step B1. -/
def stringAt (s : State E) : Seed := match s.run 0 with | .coinCommitted _ u .. => u | _ => 0
variable (F T N g C) in
/-- The signers hold the batch b, with these blocks and strings, and no other run has begun. -/
structure Prepared (D : Dealt) (t : Task) (b : Digest × Bodies) (w : Conf F T N) (view : Digest) (blocks : List E.Block)
    (u : Party → Seed) : Prop where
  shape : Shape D.table C 640 (Began t) w.log
  batch : Live.Batch F T N g D t b.1 b.2 blocks u
  ready : ∀ j ∈ t.signers, Ready T N g D t b.1 view b.2 j (fun a => (made F T N g D t b.1 blocks u j a).map (·.1)) (w.state j)
  idle : ∀ j ∈ t.signers, ∀ run, run ≠ 0 → State.run (w.state j) run = .idle
  held : Kept' D w
variable (passes : ∀ b, E.passes b) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
include passes few many good in
theorem plays_began : Plays g (round F T N 0 (.inl (.other (.inl t))) t.signers.toList) (D.start F C) fun y =>
    let u j := stringAt (y.2.state j)
    Plays g (prepRest F T N t y.1) y.2 fun z => ∃ view, Prepared F T N C g D t z.1 z.2 view
      (Live.blocksOf g E D.table t (tidOf F D t) (listOf F T N g D t u) (openersOf F T N D t u)) u := by
  have idle : Plays g (prepare F T N t) (D.start F C) fun z => ∀ j ∈ t.signers, ∀ run, run ≠ 0 → State.run (z.2.state j) run = .idle := by
    have := Reuse.plays_batchOf (F := F) (g := g) D few many good Reuse.agrees_step
    rw [Reuse.PlaysOf, Reuse.modelOf_step, Misname.prepare_eq] at this
    exact Sure.mono this fun _ h j m => h.elim (fun ⟨⟨⟨_, fails⟩, _⟩, _⟩ => (fails (passes _)).elim) fun ⟨_, _, _, _, _, u⟩ => (u j m).2
  refine Sure.mono ((sure_serve_bind.1 (idle.and (plays_kept .start _))).and (round_all (cmd' := Began t) (Q := fun j y => ∃ s, let v := startOf F g (D.state E T N j).secrets t s
      y = (.coinCommitment v.2.2, (D.state E T N j).put 0 (.coinCommitted t s v.1 v.2.1 v.2.2))) (shape_start D) (by omega)
    (fun j m => (good j m).2) (fun _ _ _ => id) nofun (fun _ _ _ e => ⟨rfl, (Sum.inl.inj e).symm⟩) fun j m => ⟨.start t, rfl, ?_⟩)) ?_
  · show Sure _ (step (D.state E T N j) 0 (.start t)) _
    unfold step; simp only [show (D.state E T N j).run 0 = .idle from rfl]
    rw [if_pos ⟨m, many, fun j m => (good j m).1⟩]
    exact fun s _ => ⟨s, rfl⟩
  rintro ⟨r, w⟩ ⟨idle, sh, yes, no, -⟩ u
  refine Sure.mono (Sure.and idle (plays_of_serves (serves_prepRest (u := u) D few many good ⟨sh, fun j m => ?_, no⟩))) ?_
  · obtain ⟨_, e, ⟨s, q⟩, -⟩ := yes j m
    have state : w.state j = _ := congrArg (·.2) q
    obtain rfl : u j = s := by simp only [u, stringAt, state, State.put, update_self]
    exact ⟨e.trans (congrArg (some ·.1) q), state⟩
  rintro z ⟨idle, fails | ⟨sh, -, view, batch, ready⟩⟩
  exacts [(fails fun b _ => passes b).elim, ⟨view, sh, batch, ready, idle.1, idle.2⟩]
variable (F) in
/-- The rounded w of attempt a, from what the signers keep of the batch rid. -/
def roundedAt (t : Task) (s : Party → State E) (rid : Digest) (a : Attempt) : Rounded := ∑ j ∈ t.signers, match (s j).batch rid with
  | some (.ready _ _ _ kept) => ((kept a).map fun k => maskedW F (s j).secrets t.signers k.string rid a k.block).getD 0
  | _ => 0
theorem Prepared.rounded {b} (h : Prepared F T N C g D t b w view blocks u) {a : Attempt} {k} (e : blocks[a.val / 7]? = some k) :
    roundedAt F t w.state b.1 a = ∑ j ∈ t.signers, maskedW F (D.state E T N j).secrets t.signers (u j) b.1 a k :=
  sum_congr rfl fun j m => by
    rw [(h.ready j m).batch, (h.ready j m).secrets]
    dsimp only
    rw [made, e, Option.map_some, Option.map_some, committed_kept]
    rfl

/-! ## Steps W1 and W2 -/
variable (F T N g) in
/-- Party j holds the attempts of I unused, and its run ρ is idle. -/
structure Holding (D : Dealt) (ρ : ℕ) (t : Task) (rid view : Digest) (x : Bodies) (blocks : List E.Block) (u : Party → Seed)
    (I : Finset Attempt) (j : Party) (left : ByAttempt (Kept E)) (s : State E) : Prop where
  (secrets : s.secrets = (D.state E T N j).secrets) (idle : s.run ρ = .idle) (batch : s.batch rid = some (.ready t view x left))
  has : ∀ a ∈ I, ∃ k ∈ left a, (made F T N g D t rid blocks u j a).map (·.1) = some k ∧
    (x a).2 j = some (g (.wCommit rid a j k.opener)).1
include good in
theorem plays_open {left : Party → ByAttempt (Kept E)} (sh : Shape D.table C n cmd w.log) (small : n ≤ 2 ^ 29)
    (fresh : ∀ j c, ¬ cmd j ρ c) (batch : Live.Batch F T N g D t rid x blocks u)
    (h : ∀ j ∈ t.signers, Holding F T N g D ρ t rid view x blocks u I j (left j) (w.state j)) (any : I.Nonempty) :
    Plays g (openRun F T N step ρ D.table.pk t t.signers rid x I msg) w fun r =>
      Shape D.table C (n + 256) (Plus cmd ρ (request T N D.table.pk t rid I msg) t.signers) r.2.log ∧
      w.log.events ⊆ r.2.log.events ∧ ∃ view₁ o, Reuse.ToldAt F T N g D ρ t rid blocks u I msg
        (fun j => State.store (w.state j) rid (.ready t view x fun a => if a ∈ I then none else left j a)) r.1.2 r.2.state
        (F.hash (.openers view₁ o)) ∧ ∀ j ∈ t.signers, (∃ y, .step j ρ (.inl (.sign (request T N D.table.pk t rid I msg))) y
          [.release view₁] ∈ r.2.log.events) ∧ ∃ z, .step j ρ (.inr (.openers o)) (.valueShares z) [] ∈ r.2.log.events := by
  have bad j m := (good j m).2
  obtain ⟨k, ek⟩ : ∃ k : Party → ByAttempt (Kept E),
    k = fun j a => if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none := ⟨_, rfl⟩
  have taken j (m : j ∈ t.signers) : (fun a => if a ∈ I then left j a else none) = k j := funext fun a => by
    rw [ek]; dsimp only
    split_ifs with v
    · obtain ⟨_, e, e', -⟩ := (h j m).has a v
      exact e.trans e'.symm
    · rfl
  unfold openRun
  simp only [Misname.round_eq]
  refine Plays.bind (round_all (cmd' := Plus cmd ρ (request T N D.table.pk t rid I msg) t.signers) sh (by omega) bad
    (fun _ j c => fresh j c) (fun _ _ _ => .inl) (fun j m c e => .inr ⟨m, rfl, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign t.signers rid I msg, by rw [(h j m).secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      (h j m).idle (h j m).batch ⟨any, fun a v => let ⟨_, e, _⟩ := (h j m).has a v; Option.isSome_of_mem e⟩
      (by rw [(h j m).secrets]; rfl) rfl⟩) ?_
  rintro ⟨r, w1⟩ ⟨sh, yes, no, sub⟩
  generalize ev : F.hash (.request view I (digestOf g D.table.pk msg)) = view1 at yes
  have one j (m : j ∈ t.signers) : let keys := (D.state E T N j).secrets.keys
      r j = some (.openers view1 (fun a => ((k j a).map (·.opener)).map (xor · (maskOf F g keys j t.signers view1 a)))
        (gates F keys j t.signers view1 id)) ∧
      w1.state j = (State.store (w.state j) rid (.ready t view x fun a => if a ∈ I then none else left j a)).put ρ
        (.opened t rid view1 (digestOf g D.table.pk msg) x (k j)) ∧
      ∃ y, .step j ρ (.inl (.sign (request T N D.table.pk t rid I msg))) y [.release view1] ∈ w1.log.events := by
    obtain ⟨_, e, q, ev⟩ := yes j m
    obtain ⟨rfl, q'⟩ := Prod.mk.inj q
    rw [(h j m).secrets] at e
    rw [← taken j m]
    exact ⟨e, q', _, ev⟩
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j =>
    sure_unmaskOf (D := D) (view' := view1) (k := k) no (fun j m => (one j m).1) j a)) w1).bind ?_
  rintro ⟨o, w1⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have hk j (m : j ∈ t.signers) a : (k j a).isSome ↔ a ∈ I := by
    rw [← taken j m]; dsimp only
    split_ifs with v
    · exact iff_of_true (let ⟨_, e, _⟩ := (h j m).has a v; Option.isSome_of_mem e) v
    · simp [v]
  have fit a (v : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨y, -, e, fit⟩ := (h j m).has a v
    rw [ho a j m, ek]
    dsimp only
    rw [if_pos v, e]
    exact fit
  clear eo
  refine (plays_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, w1⟩ ⟨rfl, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y : Attempt → Rounded, y = fun a =>
    (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0 := ⟨_, rfl⟩
  refine (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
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
  have secrets1 j (m : j ∈ t.signers) : (w1.state j).secrets = (D.state E T N j).secrets := by
    rw [(one j m).2.1]; exact (h j m).secrets
  have live j (m : j ∈ t.signers) a : ((k j a).bind fun v => (chosen g (State.secrets (w1.state j)).table.A
      (digestOf g D.table.pk msg) t.signers rid x o a).map (v, ·)) = (k j a).bind fun v => (c a).map (v, ·.2.2) := by
    by_cases n : a ∈ I
    · have e : chosen g (State.secrets (w1.state j)).table.A (digestOf g D.table.pk msg) t.signers rid x o a =
          pickOf g D.table.A (digestOf g D.table.pk msg) (y a) := by rw [secrets1 j m, ey]; rfl
      rw [e, pickOf_eq, ec]
      simp only [if_pos n, Option.map_map, Function.comp_def]
    · rw [Option.not_isSome_iff_eq_none.1 (mt (hk j m a).1 n)]; rfl
  refine (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_values (by rw [(one j m).2.1]; exact update_self ..)
    (by rw [(one j m).2.1]; exact ⟨_, _, _, _, update_self ..⟩)
    (fun a => ⟨fun i => ?_, fun v e => ?_⟩) fun a v => fit a ((hk j m a).1 v)⟩).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, hk i n, hk j m, n]
    · simp [ho' a i n, n]
  · rw [secrets1 j m]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨sh', yes', no', sub'⟩
  have two j (m : j ∈ t.signers) : r' j = some (.valueShares fun a => ((k j a).bind fun v => (c a).map (v, ·.2.2)).map
      (valueOf F (D.state E T N j).secrets t.signers (F.hash (.openers view1 o)) a)) ∧ w'.state j = State.put
      (State.store (w.state j) rid (.ready t view x fun a => if a ∈ I then none else left j a)) ρ
      (.told t rid (F.hash (.openers view1 o)) fun a => (k j a).bind fun v => (c a).map (v, ·.2.2)) ∧
      ∃ z, .step j ρ (.inr (.openers o)) (.valueShares z) [] ∈ w'.log.events := by
    obtain ⟨_, e', e, ev⟩ := yes' j m
    obtain ⟨rfl, q⟩ := Prod.mk.inj e
    simp only [live j m] at e' q
    rw [secrets1 j m] at e'
    refine ⟨e', q.trans ?_, _, ev⟩
    rw [(one j m).2.1]
    exact put_put ..
  refine ⟨sh'.more (by omega) fun _ _ _ => id, List.Subset.trans sub sub', view1, o,
    ⟨rfl, fun j m => ?_, fun a => ?_, fun a n => ?_, fun a n b mb => ?_⟩, fun j m => ⟨(one j m).2.2.imp fun _ e => sub' e, (two j m).2.2⟩⟩
  · rw [(two j m).2.1, ek]
  · dsimp only
    cases e : c a with
    | none => simp only [Option.map_none]
    | some p =>
      simp only [Option.map_some]
      refine congrArg (fun s : ValueShare => some (Fin.ofNat P4 ((s.val + 2 ^ 7) / 2 ^ 8))) ?_
      refine (sum_subset (subset_univ t.signers) fun i _ n => ?_).symm.trans (sum_congr rfl fun i n => ?_)
      · rw [show r' i = none from no' i n]; rfl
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
variable (F T N) in
/-- Steps W1 and W2 in run ρ, with the coordinator's record as the result. -/
def session (ρ : ℕ) (pk : PK) (t : Task) (b : Digest × Bodies) (I : Finset Attempt) (msg : Bytes) : Player F T N Record :=
  Prog.bind (openRun F T N step ρ pk t t.signers b.1 b.2 I msg) fun r => pure r.2
theorem first_session (pk) : firstRounds F T N pk t I msg = prepare F T N t >>= fun b => session F T N 1 pk t b I msg := by
  rw [← Misname.first_eq, Misname.prepare_eq]; rfl
theorem plays_session {pk b P} (h : Plays g (openRun F T N step ρ pk t t.signers b.1 b.2 I msg) w fun r => P (r.1.2, r.2)) :
    Plays g (session F T N ρ pk t b I msg) w P := Plays.bind h fun _ u => u
theorem Prepared.holding {b} (h : Prepared F T N C g D t b w view blocks u) (ne : ρ ≠ 0) (has : ∀ a ∈ I, t.Has a) {j} (m : j ∈ t.signers) :
    Holding F T N g D ρ t b.1 view b.2 blocks u I j (fun a => (made F T N g D t b.1 blocks u j a).map (·.1)) (w.state j) :=
  ⟨(h.ready j m).secrets, h.idle j m ρ ne, (h.ready j m).batch, fun a v =>
    let ⟨k, e⟩ := Option.isSome_iff_exists.1 (((h.ready j m).has a).2 (has a v)); ⟨k, e, e, (h.ready j m).fit a k e⟩⟩
end Graupel.Control
