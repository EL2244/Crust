import RobustTools.Witness.BatchName
/-! # Control: the term of locks

With one string for all locks, a preparer becomes ready while another has not locked. The simulation never lets this pass. So the claim on
batches fails without the term of locks. -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting Extra
open SeedEngine.Proof.Game (Ends.seq Ends.bind Ends.map Ends.map' Ends.via Ends.triv Plain.put_self Plain.put_ne)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {Q α β : Type} {R : Q → Type} {rid : G.Dg}

variable {up : (c : G.Both) → Prog Q R (Both.Ans G c)} {s : E.Sim}

/-- Each run lies on the name, holds the program, and holds the notes of the reply once it has taken a reply. -/
def Fair (rid : G.Dg) (P : G.Program) (e : G.Str) (u : Course G) : Prop := u.view.rid = rid ∧ u.req.prog = P ∧
  (u.phase = .joining → u.view.len = 0) ∧ (u.phase = .live → u.view.len = 0 ∨ u.notes = E.notes e) ∧
  (u.phase = .closing ∨ u.phase = .locked → u.notes = E.notes e)
/-- Holder j has not locked, and holds the note h if there is one. -/
structure Waits (rid : G.Dg) (P : G.Program) (e : G.Str) (j : G.H) (h : Option G.Dg) (a : E.Mem × E.Sim) : Prop where
  (runs : ∀ i n, ∀ u ∈ a.1.runs i n, Fair (E := E) rid P e u) (name : OnName rid a.2) (free : ∀ x, ¬ a.1.locks.locked x j)
  (note : ∀ d ∈ h, ∃ y, a.1.locks.noted (rid, true) j = some (y, d))
variable {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q R G.Dg} {P : G.Program} {e : G.Str} {j : G.H}
  {h : Option G.Dg} {m : E.Mem}
theorem Waits.put (k : Waits rid P e j h (m, s)) {i n u s' T} (hu : Fair (E := E) rid P e u) (hs : OnName rid s') :
    Waits rid P e j h ({ m.put i n u with tally := T }, s') :=
  ⟨put_all (P := fun a : Option (Course G) => ∀ u ∈ a, Fair (E := E) rid P e u) k.runs fun _ e => Option.some.inj e ▸ hu, hs, k.free, k.note⟩
theorem Waits.next (k : Waits rid P e j h (m, s)) {i n u} {s' : E.Sim} {T} {K : E.locks.State} {h' : Option G.Dg} (hu : Fair (E := E) rid P e u) (hs : OnName rid s')
    (free : ∀ x, ¬ K.locked x j) (note : ∀ d ∈ h', ∃ y, K.noted (rid, true) j = some (y, d)) :
    Waits rid P e j h' (⟨Setting.put m.runs i n (some u), T, K⟩, s') := ⟨(k.put (T := T) hu hs).runs, hs, free, note⟩
theorem leaves_and {A B : α → Prop} {p : Prog Q R α} (a : Common.Leaves A p) (b : Common.Leaves B p) : Common.Leaves (fun r => A r ∧ B r) p := by
  induction p with
  | ret _ => exact ⟨a, b⟩
  | draw l k ih => exact fun x => ih x (a x) (b x)
  | ask x k ih => exact fun r => ih r (a r) (b r)
theorem commits_waits (k : Waits rid P e j h (m, s)) (i n b) {u} (hu : Fair (E := E) rid P e u) :
    Common.Leaves (fun r => Waits rid P e j h r.2) (commits' X hash' (Extra.simulator X M up) m i n b u s) := by
  unfold commits'
  dsimp only
  split
  · exact Ends.bind (entry_name k.name ..) fun _ o => Ends.seq _ fun _ => k.put hu o
  · exact k.put (T := m.tally) ⟨hu.1, hu.2.1, nofun, nofun, nofun⟩ k.name

abbrev sim (X : G.Profile) (M : G.Program → G.Matching) (up : (c : G.Both) → Prog Q R (Both.Ans G c)) (hash' : E.Hash → Prog Q R G.Dg) :=
  Extra.front X (fun z => up (.inr (.hash z))) hash' (Extra.simulator X M up) True
theorem start_waits (k : Waits rid P e j h (m, s)) (i x y) (hP : ∀ z, X.parse x = some z → z.prog = P) :
    Common.Leaves (fun r => (∀ a b, r.1 = .started a b → a = rid) → Waits rid P e j h r.2) (sim X M up hash' (.inr (.start i x y)) (m, s)) := by
  simp only [sim, Extra.front]
  refine Ends.bind (leaves_and (start_name k.name i x y).1 (start_name k.name i x y).2) fun ⟨o, s'⟩ ho => ?_
  rcases o with _ | ⟨n, z, r⟩
  · exact fun _ => (show s' = s from ho.2 rfl) ▸ k
  · by_cases q : r = rid
    · have := ho.1 _ rfl
      have k' : Waits rid P e j h (m, s') := ⟨k.runs, this.2 q, k.free, k.note⟩
      exact Ends.map' (commits_waits k' i n false ⟨q, hP z this.1, fun _ => rfl, nofun, nofun⟩) fun _ k _ => k
    · exact Ends.map _ fun _ k => absurd (k _ _ rfl) q
theorem root_waits (k : Waits rid P e j h (m, s)) (i n ρ) :
    Common.Leaves (fun r => Waits rid P e j h r.2) (sim X M up hash' (.inr (.root i n ρ)) (m, s)) := by
  simp only [sim, Extra.front]
  rcases m.runs i n with _ | u
  · exact k
  · simp only [Option.elim]
    split
    exacts [⟨k.runs, k.name, k.free, k.note⟩, k]
theorem reply_waits (k : Waits rid P e j h (m, s)) (i n) :
    Common.Leaves (fun r => Waits rid P e j h r.2) (sim X M up hash' (.inr (.reply i n e)) (m, s)) := by
  simp only [sim, Extra.front]
  rcases q : m.runs i n with _ | u
  · exact k
  have hu := k.runs i n u q
  simp only [Option.elim]
  split
  · next live =>
    have notes : (if u.view.len = 0 then E.notes e else u.notes) = E.notes e := by
      split_ifs with z; exacts [rfl, (hu.2.2.2.1 live).resolve_left z]
    have fail {s'} (o : OnName rid s') : Waits rid P e j h (m.put i n { u with phase := .failed }, s') :=
      k.put (T := m.tally) ⟨hu.1, hu.2.1, nofun, nofun, nofun⟩ o
    rw [notes]
    split
    · exact fail k.name
    · refine Ends.bind (reply_name k.name i n e) fun ⟨o, s'⟩ ho => ?_
      rcases o with _ | ⟨v, _ | y⟩
      · exact fail ho.1
      · have k' : Waits rid P e j h (m, s') := ⟨k.runs, ho.1, k.free, k.note⟩
        exact Ends.map' (commits_waits k' i n true ⟨ho.2 _ rfl, hu.2.1, nofun, nofun, fun _ => rfl⟩) fun _ k => k
      · exact k.put (T := m.tally) ⟨ho.2 _ rfl, hu.2.1, fun z => by simp [live] at z, fun _ => .inr rfl, fun _ => rfl⟩ ho.1
  · exact k
/-- A list for another holder keeps all facts. A list for j that ends in a round and a note leaves it unlocked with this note. -/
theorem list_waits (k : Waits rid P e j h (m, s)) (i n l) : Common.Leaves (fun r => (i ≠ j → Waits rid P e j h r.2) ∧
    ∀ a d, i = j → r.1 = .round a (some d) → Waits rid P e j (some d) r.2) (sim X M up hash' (.inr (.list i n l)) (m, s)) := by
  simp only [sim, Extra.front]
  rcases q : m.runs i n with _ | u
  · exact ⟨fun _ => k, nofun⟩
  have hu := k.runs i n u q
  simp only [Option.elim]
  split
  · next ph =>
    refine Ends.seq _ fun r => ?_
    split
    · exact ⟨fun _ => ⟨k.runs, k.name, k.free, k.note⟩, nofun⟩
    split
    · refine ⟨fun _ => k.put (T := r.2) ⟨hu.1, hu.2.1, ?_, ?_, ?_⟩ k.name, nofun⟩ <;> split_ifs <;> simp
    split
    · next c =>
      refine ⟨fun ne => k.next (u := { u with phase := .locked }) ⟨hu.1, hu.2.1, nofun, nofun, fun _ => hu.2.2.2.2 (.inl c)⟩ k.name
        (fun x o => k.free x ?_) k.note, nofun⟩
      by_cases z : x = (u.view.rid, true)
      · simpa [z, ne.symm] using o
      · simpa [z] using o
    · next c =>
      have fair : Fair (E := E) rid P e { u with phase := .live, rounds := 1 } :=
        ⟨hu.1, hu.2.1, nofun, fun _ => .inl (hu.2.2.1 (ph.resolve_right c)), nofun⟩
      simp only [latches, Locking.steps]
      split <;> simp only [via_bind, via_sample, via_call, via_pure, map_bind, map_pure, bind_assoc, pure_bind]
      · refine Ends.seq _ fun y => Ends.seq _ fun d => Ends.bind (go_name k.name i n) fun o ho => ⟨fun ne => ?_, fun a d' z w => ?_⟩
        · exact k.next fair ho k.free fun d hd => by simpa [hu.1, ne.symm] using k.note d hd
        · cases w
          exact k.next fair ho k.free fun _ hd => ⟨y, by cases hd; simp [hu.1, z]⟩
      · exact Ends.bind (go_name k.name i n) fun o ho => ⟨fun _ => k.put fair ho, nofun⟩
  · exact ⟨fun _ => k, nofun⟩
theorem ready_waits {d} (k : Waits rid P e j (some d) (m, s)) (hj : j ∈ P.preparers) (hd : E.notes e j = d) (i n pre) :
    Common.Leaves (fun r => r.1 ≠ .done) (sim X M up hash' (.inr (.ready i n pre)) (m, s)) := by
  simp only [sim, Extra.front]
  rcases q : m.runs i n with _ | u
  · exact nofun
  have hu := k.runs i n u q
  simp only [Option.elim]
  split
  · next c =>
    simp only [latches, Locking.steps, via_map, bind_map_left]
    refine Ends.seq _ fun ok => ?_
    obtain ⟨y, hy⟩ := k.note d rfl
    rw [if_neg fun z => k.free _ (z.2 trivial j (hu.2.1 ▸ hj) y (by rw [hu.1, hu.2.2.2.2 (.inr c), hd]; exact hy))]
    exact nofun
  · exact nofun

theorem ideal_support {A : Prog E.Call (Call.Ans E) α} {T : α → Prop}
    (k : ∀ x : E.Mem × E.Sim, (∀ rid P e j, Waits rid P e j none x) → Common.Leaves (fun r => T r.1) (A.serve (sim X M
      (fun c => call (R := Two (Both.Ans G) fun _ : E.Hash => G.Dg) (.inl c)) fun z => call (R := Two (Both.Ans G) fun _ => G.Dg) (.inr z)) x)) :
    ∀ a ∈ (E.ideal X M A).support, T a := fun r hr => by
  obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (Ends.map' (k _ fun _ _ _ _ => ⟨fun _ _ _ q => by simp [Mem.start] at q,
    ⟨fun _ _ _ q => by simp [copied] at q, fun _ _ _ q => by simp at q⟩, fun _ => id, nofun⟩) fun _ k => k) s y hy

/-! ## The run in the simulation -/

section Run
open SeedEngine.Witness
variable {S : Type} [Fintype S] [Inhabited S] {up : (c : W.Both) → Prog Q R (Both.Ans W c)} {hash' : (more S).Hash → Prog Q R W.Dg}
  {rid : W.Dg} {e : W.Str} {h : Option W.Dg}
theorem roots_waits {x} (k : Waits rid prog e 2 h x) (κ a b) :
    Common.Leaves (fun r => Waits rid prog e 2 h r.2) ((roots κ a b).serve (sim profile matching up hash') x) := by
  simp only [roots, serve_seq, asks, hashes, serve_call, serve_pure]
  refine Ends.bind (P := (·.2 = x)) (Ends.map _ fun _ => rfl) fun _ q => q ▸ Ends.bind (P := (·.2 = x)) (Ends.map _ fun _ => rfl) fun _ q => ?_
  exact q ▸ Ends.bind (root_waits k ..) fun _ k => Ends.bind (root_waits k ..) fun _ k => k

theorem guess_never (x : (more S).Mem × (more S).Sim) (k : ∀ rid e, Waits rid prog e 2 none x) :
    Common.Leaves (fun r => ¬ r.1) (guesses.serve (sim profile matching up hash') x) := by
  have joined : Common.Leaves (fun r => ∀ e a d, r.1.2.2 = .round a (some d) → Waits r.1.1 prog e 2 (some d) r.2)
      (joins.serve (sim profile matching up hash') x) := leaves_all fun e => by
    simp only [joins, serve_seq, asks, serve_call, serve_ite, serve_pure]
    refine Ends.bind (P := fun r => ∀ rid, Waits rid prog e 2 none r.2) (Ends.map' (P := fun s => s.base.runs = x.2.base.runs ∧ s.runs = x.2.runs)
      (Ends.map' (P := fun o => o.2.runs = x.2.base.runs) (Ends.via (by exact Ends.map _ fun _ => by rfl) _) fun _ q => ⟨q, rfl⟩) fun _ q rid =>
        ⟨(k rid e).runs, ⟨fun j n => q.1 ▸ (k rid e).name.1 j n, q.2 ▸ (k rid e).name.2⟩, (k rid e).free, nofun⟩) fun y k => ?_
    refine Ends.bind (P := (·.2 = y.2)) (Ends.map' (Ends.map (P' := (·.2 = y.2.2)) _ fun _ => rfl) fun _ q => Prod.ext rfl q) fun _ q => q ▸ ?_
    refine Ends.bind (P := (·.2 = y.2)) (Ends.map' (Ends.map (P' := (·.2 = y.2.2)) _ fun _ => rfl) fun _ q => Prod.ext rfl q) fun _ q => q ▸ ?_
    have same (z) (y : W.Request) (q : profile.parse z = some y) : y.prog = prog := by cases q; rfl
    refine Ends.bind (leaves_all fun rid => start_waits (k rid) 1 _ _ (same _)) fun a ka => ?_
    refine Ends.bind (start_waits (ka (named a.1) fun _ _ q => by rw [q]; rfl) 2 _ _ (same _)) fun b kb => ?_
    split
    · next q =>
      refine Ends.bind (roots_waits (kb fun _ _ z => by rw [← q, z]; rfl) ..) fun l k => Ends.bind (list_waits k 1 1 _) fun _ k => ?_
      exact Ends.bind (list_waits (k.1 (by decide)) 2 1 _) fun _ k a d q => k.2 a d rfl q
    · exact nofun
  simp only [guesses, serve_seq]
  refine Ends.bind joined fun ⟨⟨rid, a, b⟩, y⟩ k => ?_
  by_cases q : ∃ m d, b = .round m (some d)
  · obtain ⟨m, d, rfl⟩ := q
    simp only [checks, serve_seq, asks, hashes, serve_call, serve_pure, bind_assoc, pure_bind]
    refine Ends.bind (P := (·.2 = y)) (Ends.map _ fun _ => rfl) fun n q => q ▸ ?_
    refine Ends.bind (reply_waits (k _ m d rfl) 1 1) fun _ k => Ends.bind (reply_waits k 2 1) fun z k => ?_
    refine Ends.bind (P := (·.2 = z.2)) (Ends.map _ fun _ => rfl) fun _ q => q ▸ Ends.bind (roots_waits k ..) fun _ k => ?_
    exact Ends.bind (list_waits k 1 1 _) fun _ k => Ends.bind (ready_waits (k.1 (by decide)) honest.2.1 rfl ..) fun _ k z => k z.2
  · simp only [serve_seq, serve_pure]
    exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ z => q z.1

theorem guess_ideal : ∀ r ∈ ((more S).ideal profile matching guesses).support, ¬ r := ideal_support fun x k => guess_never x fun _ _ => k _ _ _ _

/-- The counts of the run. -/
def few : Extra.Counts := ⟨30, 30, 30, 30, 30, 30, 4, 3, 2, 1, 30⟩

/-- **Control: with one string for all locks the claim on batches fails without the term of locks.** The environment keeps the counts, the
distance is one, and the terms of the engine and of tallies sum to less. -/
theorem oneString : few.Bound (guesses (S := Unit)) ∧
    Setting.bound profile (few.engine W) 16 0 + ((more Unit).commits.bound ⟨30, 30, 32, 4, 3⟩).toReal <
      statDist ((more Unit).real profile guesses) ((more Unit).ideal profile matching guesses) := by
  constructor
  · have all : (guesses (S := Unit)).Calls (fun _ => true) 30 := by
      unfold guesses joins
      simp only [bind_assoc]
      iterate 5 refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_
      show Prog.Calls _ (ite _ _ _ >>= _) _
      split <;> repeat first | exact trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_
    refine ⟨all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl,
      all.of_le fun _ _ => rfl, ?_, ?_, ?_, ?_, by simpa [few] using Few.of_calls (f := Extra.Call.taken) (fun _ _ _ => rfl) all ∅⟩
    all_goals
      unfold guesses joins
      simp only [bind_assoc]
      iterate 5 refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_
      show Prog.Calls _ (ite _ _ _ >>= _) _
      split <;> repeat first | exact trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_
  · have a := abs_apply_sub_le ((more Unit).real profile guesses) ((more Unit).ideal profile matching guesses) True
    rw [(PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun r k => eq_true (guess_real r k)⟩),
      (PMF.apply_eq_zero_iff _ _).2 fun k => guess_ideal _ k trivial] at a
    refine lt_of_lt_of_le ?_ a
    simp only [Setting.bound, few, Extra.Counts.engine, Setting.Counts.all, Setting.Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin,
      Small.card_Dg, ZMod.card, parts, Committing.bound, Committing.tries, Committing.all]
    rw [show residues (W.ring (.odd ())).Λ = SeedEngine.q from Small.residues_Z, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    norm_num

/-- **The simulation plays both runs.** By the claim on batches, with strings of eight bytes, both preparers get results in the first run and
one opens in the second, each with chance one half or more. -/
theorem idealPlays (h : Batches) :
    1 ≤ mean ((more Small.Dg).ideal profile matching passes) (fun r => ind (∃ a b, r.2 = (.result (some a), .result (some b)))) + .ofReal (1 / 2) ∧
    1 ≤ mean ((more Small.Dg).ideal profile matching opens) (fun r => ind (∃ o, r.2 = .opened o ∧ o.src W.plus = some r.1)) + .ofReal (1 / 2) := by
  obtain ⟨ok, hX, rb, one, least⟩ := smallMet Small.Dg
  have key {α : Type} (A : Env' Small.Dg α) (T : α → Prop) (hN : Extra.Counts.Bound ⟨30, 30, 30, 30, 30, 30, 4, 30, 30, 30, 30⟩ A)
      (real : ∀ a ∈ ((more Small.Dg).real profile A).support, T a) :
      1 ≤ mean ((more Small.Dg).ideal profile matching A) (fun r => ind (T r)) + .ofReal (1 / 2) := by
    have d := h W (more Small.Dg) ok profile matching hX (fun x y e => (rb x y e).1) one least 0 (.inr fun x y e => (rb x y e).2) α A _ hN
    refine (le_mean _ fun a ha => (ind_pos (real a ha)).ge).trans ((mean_le_add_excess _ _ fun _ => ind_le_one _).trans
      (add_le_add le_rfl (excess_le_ofReal (d.trans ?_))))
    simp only [Extra.bound, Setting.bound, Extra.Counts.engine, Setting.Counts.all, Setting.Counts.calls, Profile.perCall, sum_singleton,
      Fintype.card_fin, Small.card_Dg, ZMod.card, parts, Committing.bound, Committing.tries, Committing.all, Locking.bound]
    rw [show residues (W.ring (.odd ())).Λ = SeedEngine.q from Small.residues_Z, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    norm_num
  have bound {α : Type} {A : Env' Small.Dg α} (all : A.Calls (fun _ => true) 30) (roots) :
      Extra.Counts.Bound ⟨30, 30, 30, 30, 30, 30, 4, 30, 30, 30, 30⟩ A :=
    ⟨all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl,
      all.of_le fun _ _ => rfl, roots, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl,
      by simpa using Few.of_calls (f := Extra.Call.taken) (fun _ _ _ => rfl) all ∅⟩
  refine ⟨key _ _ (bound ?_ ?_) fun r k => (batchPasses r k).imp fun _ k => k.imp fun _ k => k.1, key _ _ (bound ?_ ?_) batchOpens⟩
  all_goals
    simp only [passes, opens, joins, bind_assoc]
    iterate 5 refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_
    show Prog.Calls _ (ite _ _ _ >>= _) _
    split <;> repeat first | exact trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_
end Run

end RobustTools.Witness.Batch
