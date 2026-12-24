import ExactSeeds.Robust.Witness.IdealRuns
/-! # Runs on the values 0, from the start to Release

All places show 0 up to the last Mark, and the replies are true. Replies may come before their places run, and here they equal the
values that show later. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
namespace Drive
variable {Γ : Profile} {K : Knobs} {C : Finset (Fin Γ.N)} {k : ℕ} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ}
  {st : State Γ Unit} {i : Fin Γ.N} {O P : Finset (Fin Γ.N)} {m : Bytes} {a : ℕ} {r : Request Γ} {v : List Reply} {x : Reply}
  {p₀ : Fin Γ.N → Local Γ} {s : Lock} {more : List (Refusal Γ)}

/-- The replies up to the last Mark, all 0. -/
def zeros : List Reply := [.tops 0, .shifts 0, .marks 0, .shifts 0, .marks 0]
/-- The view on which a party commits in check 1. -/
def toCommit (r : Request Γ) : List Reply := zeros.take 4 ++ if r.short then [] else [.marks 0, .tick]
/-- The view on which it reveals. -/
def toReveal (r : Request Γ) : List Reply := toCommit r ++ [if r.short then .marks 0 else .tick]
/-- The view on which it enters the round of Low. -/
def toLow (r : Request Γ) : List Reply := toReveal r ++ [.pass]
theorem unmarked_zero (l) (h : ∀ φ ∈ l, φ = 0) : (one O m a).unmarked l = [0] := by
  simpa [Request.unmarked, one, List.range_succ] using fun φ e => by rw [h φ e]; rfl
theorem step_tail (v) : stepAt E (one O m a) (zeros ++ v) =
    (one O m a).tail 0 (E (one O m a) (some (.tops 0))) [0] [0] v := by
  show (one O m a).tail _ _ ((one O m a).unmarked [0, 0]) _ _ = _
  rw [unmarked_zero _ (by simp)]; rfl
theorem step_three : stepAt E (one O m a) (zeros.take 3) = .shift true := if_neg (by rw [unmarked_zero _ (by simp)]; simp)
theorem step_four : stepAt E (one O m a) (zeros.take 4) = .mark true := if_neg (by rw [unmarked_zero _ (by simp)]; simp)
theorem step_reveal : stepAt E (one O m a) (toReveal (one O m a)) =
    .reveal (if (one O m a).short then .early else .first) 0 0 := by
  cases h : (one O m a).short
  · exact (congrArg _ (by simp [toReveal, toCommit, h, zeros])).trans ((step_tail [.tick, .tick]).trans (by simp [Request.tail, h]; simp [one]))
  · exact (congrArg _ (by simp [toReveal, toCommit, h, zeros])).trans ((step_tail []).trans (by simp [Request.tail, h]; simp [one]))
theorem step_low : stepAt E (one O m a) (toLow (one O m a)) = .low 0 0 := by
  cases h : (one O m a).short
  · exact (congrArg _ (by simp [toLow, toReveal, toCommit, h, zeros])).trans
      ((step_tail [.tick, .tick, .pass]).trans (by simp [Request.tail, h]; simp [one]))
  · exact (congrArg _ (by simp [toLow, toReveal, toCommit, h, zeros])).trans
      ((step_tail [.pass]).trans (by simp [Request.tail, h]; simp [one]))
/-- The steps after Low, on a value at which the count is decided. -/
theorem step_after {V : Vec 6 Fq} (h : ¬ Shut Γ.setting.B 0 (E (one O m a) (some (.tops 0)) 0) (lift V))
    (d : Decided Γ.setting.B 0 (E (one O m a) (some (.tops 0)) 0) (lift V)) :
    stepAt E (one O m a) (toLow (one O m a) ++ [.low V]) = .commit .second 0 0 ∧
    stepAt E (one O m a) (toLow (one O m a) ++ [.low V] ++ [.tick]) = .reveal .second 0 0 ∧
    stepAt E (one O m a) (toLow (one O m a) ++ [.low V] ++ [.tick] ++ [.pass]) = .release 0 := by
  have e (u) : stepAt E (one O m a) (toLow (one O m a) ++ .low V :: u) = (one O m a).tail 0 (E (one O m a) (some (.tops 0))) [0] [0]
      ((if (one O m a).short then [] else [.tick, .tick]) ++ .pass :: .low V :: u) := by
    rw [← step_tail]; cases h : (one O m a).short <;> simp [toLow, toReveal, toCommit, h, zeros]
  simp only [List.append_assoc, List.cons_append, List.nil_append, e]
  cases t : (one O m a).short <;> simp [Request.tail, t, h, d] <;> simp [one] <;> simp [h, d]
/-- A last mark that is not 0 stops the run. -/
theorem step_marked : stepAt E (one O m a) (zeros.take 4 ++ [.marks 1]) = .stop := by
  show (one O m a).tail _ _ ((one O m a).unmarked [0, 1]) _ _ = _
  rw [show (one O m a).unmarked [0, 1] = [] by
    simpa [Request.unmarked, one, List.range_succ] using fun h => absurd (congrFun (congrFun h .low) 0) (by decide)]; rfl

variable (K C k E) in
/-- From `st` only the parties of `P` have acted, and their memories meet `A`. -/
structure Then (st : State Γ Unit) (P : Finset (Fin Γ.N)) (A : Fin Γ.N → Local Γ → Prop) (s : State Γ Unit) : Prop where
  good : Good K C k E s
  grow : Grow st s
  inside : ∀ j ∈ P, A j (s.party j)
  outside : ∀ j ∉ P, s.party j = st.party j
theorem Then.trans {A A' s s'} (h : Then K C k E st P A s) (h' : Then K C k E s P A' s') : Then K C k E st P A' s' :=
  ⟨h'.good, h.grow.trans h'.grow, h'.inside, fun j n => (h'.outside j n).trans (h.outside j n)⟩
variable (K) in
/-- The memory passes the tests of a start on the attempt `a`, the gate and the message `m`. -/
def Can (m : Bytes) (a : ℕ) (p : Local Γ) : Prop :=
  (K.anyAttempt = false → p.ready (0, a) = true) ∧ (K.anyGate = false → p.hold .gate (0, 0) = .free) ∧ m ∈ p.approves
theorem Stocked.can {p : Local Γ} (h : Stocked k m p) (l : a < k) : Can K m a p :=
  ⟨fun _ => h.ready a l, fun _ => h.gate, by simp [h.approves]⟩
theorem grow_runs {p : Local Γ} {s : State Γ Unit} (e : s.party = update st.party i p)
    (h : ∀ y ∈ (st.party i).runs, ∃ z ∈ p.runs, z.req = y.req ∧ y.view <+: z.view) (j r v) (t : HasSent st j r v) : HasSent s j r v := by
  unfold HasSent; rw [e]
  by_cases n : j = i
  · obtain ⟨y, hy, rfl, q⟩ := t
    obtain ⟨z, hz, e, q'⟩ := h y (n ▸ hy)
    exact ⟨z, by simpa [n] using hz, e, q.trans q'⟩
  · rwa [update_of_ne n]
theorem starts (h : Good K C k E st) (hi : i ∉ C) (o : i ∈ O) (c : Can K m a (st.party i)) (big : K.online ≤ #O) (ad : Γ.admits m) :
    ∃ s, Then K C k E st {i} (fun j => Ran (st.party j) (one O m a) [] true .held []) s ∧
      (K.Quorum C s (one O m a) → st.settled (0, a) = none → s.settled (0, a) = some m ∧ m ∈ s.signed) := by
  have may : K.MayStart st i (one O m a) := ⟨o, big, by simp [one], by simp [one], by simp [one], ⟨by simp [one], Subset.rfl⟩, by simpa [one] using c.1,
    by simpa [one] using c.2.1, by simp [one, h.prep], ad, c.2.2⟩
  have R : ∀ j ∈ ({i} : Finset _), Ran (st.party j) (one O m a) [] true .held []
      (update st.party i (startAt (st.party i) (one O m a)) j) := fun j e => by
    rw [mem_singleton.1 e, update_self]
    exact ⟨rfl, rfl, fun b n => if_neg n, by simp [startAt, one, Lock.hold], rfl, rfl⟩
  have g := fun s => grow_runs (st := st) (i := i) (p := startAt (st.party i) (one O m a)) (s := s)
  have g' := fun s e => g s e fun y hy => ⟨y, List.mem_append_left _ hy, rfl, List.prefix_rfl⟩
  by_cases f : K.Quorum C (put st i (startAt (st.party i) (one O m a))) (one O m a)
  · refine ⟨_, ⟨⟨h.walk.step (.fire i _ (if st.settled (0, a) = none then m :: st.signed else st.signed) hi may f fun x => ?_),
      h.prep, h.owner, h.clean⟩, ⟨fun _ => id, g' _ rfl, fun _ _ => id, fun b n e => by simp [settleAll, put, e]⟩, R,
      fun j n => update_of_ne (notMem_singleton.1 n) ..⟩, fun _ e => by simp [settleAll, put, one, e]⟩
    split_ifs with e <;> simp [one, e, or_comm]
  · exact ⟨_, ⟨⟨h.walk.step (.start i _ hi may f), h.prep, h.owner, h.clean⟩, ⟨fun _ => id, g' _ rfl, fun _ _ => id, fun _ _ => id⟩, R,
      fun j n => update_of_ne (notMem_singleton.1 n) ..⟩, fun q => (f q).elim⟩
theorem allStart (h : Good K C k E st) (hP : ∀ j ∈ P, j ∉ C ∧ j ∈ O ∧ Can K m a (st.party j)) (big : K.online ≤ #O)
    (ad : Γ.admits m) : ∃ s, Then K C k E st P (fun j => Ran (st.party j) (one O m a) [] true .held []) s := by
  obtain ⟨s, ⟨g, w⟩, b, c⟩ := sweep (I := fun s => Good K C k E s ∧ Grow st s)
    (A := fun j s => Ran (st.party j) (one O m a) [] true .held [] (s.party j)) P (fun s j hj ⟨g, w⟩ e => by
      obtain ⟨s', t, -⟩ := starts g (hP j hj).1 (hP j hj).2.1 (e ▸ (hP j hj).2.2) big ad
      exact ⟨s', ⟨t.good, w.trans t.grow⟩, e ▸ t.inside j (mem_singleton_self j), fun i n =>
        ⟨t.outside i (notMem_singleton.2 n), fun R => t.outside i (notMem_singleton.2 n) ▸ R⟩⟩) ⟨h, .rfl⟩
  exact ⟨s, g, w, b, c⟩
/-- The parties of `P` take a reply. Their next step shows `l`. -/
theorem allTake (h : Good K C k E st) (hP : ∀ j ∈ P, j ∉ C) (R : ∀ j ∈ P, Ran (p₀ j) (one O m a) v true s more (st.party j))
    (ok : K.Allowed C E st (one O m a) v x) {t} (e : stepAt E (one O m a) (v ++ [x]) = t) {l} (ad : Adds E (one O m a) (v ++ [x]) l) :
    ∃ s', Then K C k E st P (fun j => Ran (p₀ j) (one O m a) (v ++ [x]) (goesOn t) (s.after K t)
      (refusals E (one O m a) v x ++ more)) s' ∧ (P.Nonempty → ∀ y ∈ l, y ∈ s'.seen) := by
  obtain ⟨s', ⟨g, w⟩, b, c⟩ := sweep (I := fun s => Good K C k E s ∧ Grow st s)
    (A := fun j s' => Ran (p₀ j) (one O m a) (v ++ [x]) (goesOn t) (s.after K t) (refusals E (one O m a) v x ++ more) (s'.party j) ∧
      ∀ y ∈ l, y ∈ s'.seen) P (fun z j hj ⟨g, w⟩ q => by
      have R := q ▸ R j hj
      have R' := R.act (K := K) (v ++ [x]) t
      refine ⟨_, ⟨⟨g.walk.step (.reply j (p₀ j).runs.length _ v x l z.given (by simp [R.runs]) (hP j hj) (w.allowed ok) ad),
        g.prep, g.owner, g.clean⟩, w.trans ⟨fun _ => List.mem_append_right _, grow_runs rfl fun y hy => ?_, fun _ _ => id, fun _ _ => id⟩⟩,
        ⟨?_, fun _ => List.mem_append_left _⟩, fun i n => ⟨update_of_ne n .., fun A =>
          ⟨by simpa only [put, update_of_ne n] using A.1, fun y hy => List.mem_append_right _ (A.2 y hy)⟩⟩⟩
      · rw [← e] at R'
        show ∃ u ∈ (K.act ..).runs, _
        erw [R'.runs]; rw [R.runs, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact ⟨y, List.mem_append_left _ hy, rfl, List.prefix_rfl⟩
        · exact ⟨_, List.mem_append_right _ (.head _), rfl, List.prefix_append ..⟩
      · subst e
        simp only [put, update_self]
        exact ⟨R'.runs, R'.approves, R'.ready, R'.gate, (congrArg (_ ++ ·) R'.refused).trans (List.append_assoc ..).symm, R'.audits⟩)
    ⟨h, .rfl⟩
  exact ⟨s', ⟨g, w, fun j hj => (b j hj).1, c⟩, fun ⟨j, hj⟩ => (b j hj).2⟩
/-- They take a reply that is no pass, shows nothing and closes nothing for an audit. -/
theorem Then.take {z} (h : Then K C k E st P (fun j => Ran (p₀ j) (one O m a) v true s more) z) (hP : ∀ j ∈ P, j ∉ C)
    (hx : x ≠ .pass) {t} (e : stepAt E (one O m a) (v ++ [x]) = t) (n : ¬ (one O m a).Refuses (E (one O m a) (v ++ [x]).head?) v x 0) :
    ∃ z', Then K C k E st P (fun j => Ran (p₀ j) (one O m a) (v ++ [x]) (goesOn t) (s.after K t) more) z' := by
  obtain ⟨z', t', -⟩ := allTake h.good hP h.inside (fun _ _ _ _ q => (hx q).elim) e (.inl rfl)
  rw [show refusals E (one O m a) v x = [] by simpa [refusals, one, List.range_succ] using n] at t'
  exact ⟨z', h.trans t'⟩
/-- They close the run. -/
theorem allClose (h : Good K C k E st) (R : ∀ j ∈ P, Ran (p₀ j) r v true s more (st.party j)) :
    ∃ z, Then K C k E st P (fun j => Ran (p₀ j) r v false s.closed more) z := by
  obtain ⟨z, ⟨g, w⟩, b, c⟩ := sweep (I := fun s => Good K C k E s ∧ Grow st s)
    (A := fun j z => Ran (p₀ j) r v false s.closed more (z.party j)) P (fun z j hj ⟨g, w⟩ q => by
      have R := q ▸ R j hj
      have R' := R.close rfl
      refine ⟨_, ⟨⟨g.walk.step (.closeRun j (p₀ j).runs.length ⟨r, v, true⟩ (by simp [R.runs]) rfl), g.prep, g.owner, g.clean⟩,
        w.trans ⟨fun _ => id, grow_runs rfl fun y hy => ?_, fun _ _ => id, fun _ _ => id⟩⟩, by simpa only [put, update_self] using R',
        fun i n => ⟨update_of_ne n .., fun A => by simpa only [put, update_of_ne n] using A⟩⟩
      rw [R'.runs]; rw [R.runs, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ⟨y, List.mem_append_left _ hy, rfl, List.prefix_rfl⟩
      · exact ⟨_, List.mem_append_right _ (.head _), rfl, List.prefix_rfl⟩) ⟨h, .rfl⟩
  exact ⟨z, g, w, b, c⟩
end Drive
end ExactSeeds.Robust.Witness
