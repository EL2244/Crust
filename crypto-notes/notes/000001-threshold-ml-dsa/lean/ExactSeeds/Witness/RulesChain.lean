import ExactSeeds.Witness.Rules
/-! # Controls: one chain of views and one reader of a gate need the bounds of the profile

The steps of the bookkeeping are taken with all values 0. Replies may come before their places run, and here they equal the values
that show later. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Function Common Protocol Proof
namespace Book
variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {st st' st'' : State Γ.N Unit} {i : Fin Γ.N} {r : RunReq Γ.N}
variable (C cap) in
/-- The states that the steps reach when all values are 0. -/
abbrev Zero (st : State Γ.N Unit) : Prop := Reach Γ C cap (fun _ _ => 0) (fun _ _ => 0) st
theorem Zero.next (h : Zero C cap st) (n : Next Γ C cap (fun _ _ => 0) (fun _ _ => 0) st st') : Zero C cap st' :=
  h.step n fun _ _ => rfl
theorem sweep {I : State Γ.N Unit → Prop} {A A' : Local Γ.N → Prop} (P : Finset (Fin Γ.N))
    (step : ∀ st, ∀ j ∈ P, Zero C cap st → I st → A (st.party j) →
      ∃ st', Zero C cap st' ∧ I st' ∧ ∃ p, A' p ∧ st'.party = update st.party j p)
    (h : Zero C cap st) (hI : I st) (hA : ∀ j ∈ P, A (st.party j)) :
    ∃ st', Zero C cap st' ∧ I st' ∧ (∀ j ∈ P, A' (st'.party j)) ∧ ∀ j ∉ P, st'.party j = st.party j := by
  induction P using Finset.induction_on with
  | empty => exact ⟨st, h, hI, by simp, fun _ _ => rfl⟩
  | insert j P n ih =>
    obtain ⟨s, a, b, c, d⟩ := ih (fun st k hk => step st k (mem_insert_of_mem hk)) fun k hk => hA k (mem_insert_of_mem hk)
    obtain ⟨s', a', b', p, c', d'⟩ := step s j (mem_insert_self ..) a b (d j n ▸ hA j (mem_insert_self ..))
    refine ⟨s', a', b', fun k hk => ?_, fun k hk => ?_⟩ <;> rw [d']
    · by_cases e : k = j
      · rwa [e, update_self]
      · rw [update_of_ne e]; exact c k ((mem_insert.1 hk).resolve_left e)
    · rw [mem_insert, not_or] at hk; rw [update_of_ne hk.1, d k hk.2]
/-- The party approves `m`, has no run, and holds the attempts and gates of the first batch. -/
def Stocked (b : BatchReq Γ.N) (m : Bytes) (p : Local Γ.N) : Prop := m ∈ p.approves ∧ p.runs = [] ∧
  (∀ k < b.attempts.length, p.ready (0, k) = true) ∧ ∀ g < b.gates, p.hold .gate (0, g) = .free
/-- The first batch is `b` and went on, and Fetch has not run. -/
def Made (b : BatchReq Γ.N) (st : State Γ.N Unit) : Prop := reqOf st 0 = some b ∧ (∀ a s, st.errors a s = none) ∧
  ∀ x ∈ partsOf b .kept, st.owner x = some (0, (partsOf b .kept).idxOf x)
theorem prepared (b : BatchReq Γ.N) (m : Bytes) (c : b.attempts.length ≤ cap) (M : #b.prep = Γ.M)
    (may : ∀ (st : State Γ.N Unit) j, (st.party j).joined 0 = none → MayJoin Γ st j 0 b) :
    ∃ st, Zero C cap st ∧ Made b st ∧ ∀ j ∉ C, Stocked b m (st.party j) := by
  let I (s : State Γ.N Unit) : Prop := s.batches = [⟨b, false, false, false⟩] ∧ s.count = 0 ∧ ∀ a k, s.errors a k = none
  obtain ⟨s, h, hI, a, -⟩ := sweep (C := C) (cap := cap) (I := I) (A := fun p => p.runs = [] ∧ p.joined 0 = none)
    (A' := fun p => m ∈ p.approves ∧ p.runs = [] ∧ p.joined 0 = none) Cᶜ
    (fun s j _ h hI a => ⟨_, h.next (.approve j m), hI, { s.party j with approves := m :: (s.party j).approves }, ⟨.head _, a⟩, rfl⟩)
    (Zero.next (.start ()) (.name b)) ⟨rfl, rfl, fun _ _ => rfl⟩ fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨s, h, hI, a, -⟩ := sweep (I := I) (A := fun p => m ∈ p.approves ∧ p.runs = [] ∧ p.joined 0 = none)
    (A' := fun p => m ∈ p.approves ∧ p.runs = [] ∧ p.joined 0 = some true) Cᶜ
    (fun s j hj h hI a => ⟨_, h.next (.join j 0 ⟨b, false, false, false⟩ (by rw [hI.1]; rfl) (mem_compl.1 hj) (may s j a.2.2)),
      hI, joinAt (s.party j) 0 b, ⟨a.1, a.2.1, rfl⟩, rfl⟩) h hI a
  have h := h.next (.go 0 ⟨b, false, false, false⟩ () ⟨by rw [hI.1]; rfl, rfl, M,
    fun j _ k => by simp [(a j (mem_compl.2 k)).2.2], by simpa [hI.2.1] using c⟩)
  obtain ⟨s, h, hI, a, -⟩ := sweep (I := fun s => (∃ p, s.batches = [⟨b, true, false, p⟩]) ∧ (∀ a k, s.errors a k = none) ∧
      ∀ x ∈ partsOf b .kept, s.owner x = some (0, (partsOf b .kept).idxOf x)) (A' := Stocked b m)
    (A := fun p => m ∈ p.approves ∧ p.runs = [] ∧ p.joined 0 = some true) Cᶜ
    (fun s j hj h ⟨⟨p, e⟩, hI⟩ a => ⟨_, h.next (.verdict j 0 ⟨b, true, false, p⟩ true (by rw [e]; rfl) (mem_compl.1 hj) a.2.2
      (by simp)), ⟨⟨_, by simp only [e]; rfl⟩, hI⟩, (s.party j).verdict 0 b true,
      ⟨a.1, a.2.1, fun k l => if_pos ⟨rfl, rfl, l⟩, fun g l => verdict_gate _ (x := (0, g)) l⟩, rfl⟩)
    h ⟨⟨_, by simp only [hI.1]; rfl⟩, hI.2.2, fun x hx => if_pos hx⟩ a
  obtain ⟨⟨p, e⟩, hI⟩ := hI
  exact ⟨s, h, ⟨by simp [reqOf, e], hI⟩, fun j k => a j (mem_compl.2 k)⟩
theorem started {b} (h : Zero C cap st) (M : Made b st) (hi : i ∉ C) (m : MayStart Γ st i r) :
    ∃ st', Zero C cap st' ∧ Made b st' ∧ st'.party = update st.party i (startAt Γ (st.party i) r) := by
  by_cases f : Fires Γ C (put st i (startAt Γ (st.party i) r)) r
  · refine ⟨_, h.next (.fire i r (if ∃ a ∈ r.attempts, st.settled a = none then r.msg :: st.signed else st.signed) () hi m f
      fun x => ?_), M, rfl⟩
    split_ifs with k
    · simp only [k, List.mem_cons, and_true, or_comm]
    · simp only [k, and_false, or_false]
  · exact ⟨_, h.next (.start i r hi m f), M, rfl⟩

/-! ## Two online sets for one attempt -/

/-- Five holders, of which one may be corrupt. All prepare, and any three are online. -/
abbrev five : Profile := ⟨5, 1, 5, 3, 2, design, false, true, false, false, false, fun O _ P => O ⊆ P⟩
def fiveBatch : BatchReq 5 := ⟨univ, none, 1, 1, 1, [((0, 0), (0, 0))]⟩
def fiveRun (j k : Fin 5) : RunReq 5 := ⟨[], {0, j, k}, {0, j}, [(0, 0)], [(0, 0)], false⟩
theorem five_split : ∃ st : State 5 Unit, Zero (Γ := five) ({0} : Finset (Fin 5)) 1 st ∧
    Sent five ({0} : Finset (Fin 5)) st (fiveRun 1 2) [] ∧ Sent five ({0} : Finset (Fin 5)) st (fiveRun 3 4) [] := by
  obtain ⟨s, h, M, a⟩ := prepared (Γ := five) (C := ({0} : Finset (Fin 5))) (cap := 1) fiveBatch [] le_rfl rfl fun st j e =>
    ⟨mem_univ _, rfl, e, rfl, fun k => by cases k <;> simp [partsOf, newOf, fiveBatch]⟩
  have go (j k : Fin 5) (c : #({0, j, k} : Finset (Fin 5)) = 3) (c' : #({0, j} : Finset (Fin 5)) = 2) (s : State 5 Unit) :
      ∀ i ∈ ({0, j, k} \ {0} : Finset (Fin 5)), Zero (Γ := five) ({0} : Finset (Fin 5)) 1 s → Made (Γ := five) fiveBatch s →
        Stocked (Γ := five) fiveBatch [] (s.party i) → ∃ s', Zero (Γ := five) ({0} : Finset (Fin 5)) 1 s' ∧
          Made (Γ := five) fiveBatch s' ∧ ∃ p : Local 5, ⟨fiveRun j k, true, [], true⟩ ∈ p.runs ∧ s'.party = update s.party i p := by
    intro i hi h M a
    obtain ⟨s', h', M', e⟩ := started (r := fiveRun j k) h M (mem_sdiff.1 hi).2 ⟨(mem_sdiff.1 hi).1, c,
      insert_subset_insert _ (singleton_subset_iff.2 (mem_insert_self ..)), c', by simp [fiveRun], by simp [fiveRun], by simp [fiveRun], by simp [fiveRun],
      by simpa [fiveRun] using a.2.2.1 0 Nat.one_pos, by simpa [fiveRun] using a.2.2.2 0 Nat.one_pos,
      ⟨univ, subset_univ _, fun x hx => by
        obtain rfl : x = (0, 0) := by simpa [fiveRun] using hx
        exact from_iff.2 ⟨_, M.1, rfl, rfl⟩⟩, fun _ => a.1, by simp [fiveRun]⟩
    exact ⟨s', h', M', _, mem_startAt (Γ := five) _ _ rfl, e⟩
  obtain ⟨s₁, h, M, b, e⟩ := sweep _ (go 1 2 rfl rfl) h M fun j hj => a j (mem_sdiff.1 hj).2
  have out : ∀ j ∈ ({0, 3, 4} \ {0} : Finset (Fin 5)), j ∉ ({0, 1, 2} \ {0} : Finset (Fin 5)) := by decide
  obtain ⟨s₂, h, M, b', e'⟩ := sweep _ (go 3 4 rfl rfl) h M fun j hj => e j (out j hj) ▸ a j (mem_sdiff.1 hj).2
  refine ⟨s₂, h, fun j hj k => ⟨⟨fiveRun 1 2, true, [], true⟩, ?_, rfl, rfl, List.prefix_rfl⟩,
    fun j hj k => ⟨_, b' j (mem_sdiff.2 ⟨hj, k⟩), rfl, rfl, List.prefix_rfl⟩⟩
  rw [e' j fun o => out j o (mem_sdiff.2 ⟨hj, k⟩)]
  exact b j (mem_sdiff.2 ⟨hj, k⟩)

/-! ## One gate under two attempts -/

/-- The replies up to the last Mark, all 0. -/
def zeros : List Reply := [.tops 0, .shifts 0, .marks 0, .shifts 0, .marks 0]
theorem fed {b n v x} (h : Zero C cap st) (M : Made b st) (hi : i ∉ C) (e : (st.party i).runs[n]? = some ⟨r, true, v, true⟩)
    (hx : x ≠ .pass) : ∃ st', Zero C cap st' ∧ Made b st' ∧ st'.party = update st.party i
      ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ (step Γ r 0 (v ++ [x]))) :=
  ⟨_, h.next (.reply i n r v x [] st.given () e hi (fun _ _ _ _ k => (hx k).elim) (.inl rfl)), M, rfl⟩
/-- The memory `p` holds the runs `l` and then a live run with the view `v`, and keeps what `p₀` had but for `a` and `y`. -/
def Running (p₀ : Local Γ.N) (r : RunReq Γ.N) (a y : Name) (v : List Reply) (p : Local Γ.N) : Prop :=
  p.runs = p₀.runs ++ [⟨r, true, v, true⟩] ∧ p.approves = p₀.approves ∧ (∀ a' ≠ a, p.ready a' = p₀.ready a') ∧
    p.hold .gate y = .locked p₀.runs.length
theorem ran {b a y} (h : Zero C cap st) (M : Made b st) (hi : i ∉ C) (m : MayStart Γ st i r) (ha : r.attempts = [a])
    (hy : r.gates = [y]) (ap : Γ.approval = false) (fast : Γ.fast = true) (late : Γ.late = true) :
    ∃ st', Zero C cap st' ∧ Made b st' ∧ ∃ p, Running (st.party i) r a y zeros p ∧ st'.party = update st.party i p := by
  have un (l) (k : ∀ φ ∈ l, φ = 0) : unmarked r l = [0] := by
    simpa [unmarked, ha, List.range_succ] using fun φ e => by rw [k φ e]; rfl
  have one {v x s} (hx : x ≠ .pass) (e : step Γ r 0 (v ++ [x]) = s)
      (k : ∀ p n, (∀ a' ≠ a, (Local.act Γ p n ⟨r, true, v ++ [x], true⟩ s).ready a' = p.ready a') ∧
        (Local.act Γ p n ⟨r, true, v ++ [x], true⟩ s).runs = p.runs.set n ⟨r, true, v ++ [x], true⟩ ∧
        (p.hold .gate y = .locked n → (Local.act Γ p n ⟨r, true, v ++ [x], true⟩ s).hold .gate y = .locked n)) :
      (∃ s, Zero C cap s ∧ Made b s ∧ ∃ p, Running (st.party i) r a y v p ∧ s.party = update st.party i p) →
      ∃ s, Zero C cap s ∧ Made b s ∧ ∃ p, Running (st.party i) r a y (v ++ [x]) p ∧ s.party = update st.party i p := by
    rintro ⟨s, h, M, p, R, q⟩
    obtain ⟨s', h', M', q'⟩ := fed (n := (st.party i).runs.length) (r := r) (v := v) h M hi (by simp [q, R.1]) hx
    rw [q, update_self, update_idem, e] at q'
    obtain ⟨k1, k2, k3⟩ := k p (st.party i).runs.length
    exact ⟨s', h', M', _, ⟨by simp [k2, R.1], (act_approves ..).trans R.2.1, fun a' n => (k1 a' n).trans (R.2.2.1 a' n),
      k3 R.2.2.2⟩, q'⟩
  refine one (v := [_, _, _, _]) (s := .verdict .early 0 0) (by simp) ?_ (fun _ _ => ⟨fun _ _ => rfl, rfl, id⟩)
    (one (v := [_, _, _]) (s := .mark true) (by simp) ?_ (fun p n => ?_)
    (one (v := [_, _]) (s := .shift true) (by simp) ?_ (fun p n => ⟨fun a' e => ?_, rfl, fun k => ?_⟩)
    (one (v := [_]) (s := .mark false) (by simp) rfl (fun _ _ => ⟨fun _ _ => rfl, rfl, id⟩)
    (one (v := []) (s := .shift false) (by simp) rfl (fun _ _ => ⟨fun _ _ => rfl, rfl, id⟩) ?_))))
  · show tail Γ r.gates.length (Γ.short r) _ _ (unmarked r [0, 0]) 0 [] = _
    rw [un _ (by simp), tail_eq]; simp [hy, Profile.short, fast, ha, bodyShort]
  · exact step_mark_true.2 ⟨_, _, _, _, rfl, 0, by simp [ha], rfl⟩
  · simp [Local.act, late]
  · exact step_shift_true.2 ⟨_, _, _, rfl, 0, by simp [ha], rfl⟩
  · simp [Local.act, Local.close, ha, e]
  · simp [Local.act, Local.close, k]
  · obtain ⟨s, h, M, q⟩ := started h M hi m
    exact ⟨s, h, M, startAt Γ (st.party i) r, ⟨by simp [startAt, ap], rfl, fun a' e => by simp [startAt, ha, e], by simp [startAt, hy]⟩, q⟩
/-- The four places up to the last Mark run, with no error and with the values 0. -/
theorem looked {a y} (h : Zero C cap st) (c : #r.O = Γ.T) (s : Sent Γ C st r zeros) (ha : r.attempts = [a])
    (o : st.owner y = some a) (e : st.errors a false = none) : ∃ st', Zero C cap st' ∧ st'.party = st.party ∧
      st'.owner = st.owner ∧ (∀ a' ≠ a, st'.errors a' = st.errors a') ∧ (∀ x ∈ st.seen, x ∈ st'.seen) ∧
      MayPass Γ C st' r zeros .early 0 0 := by
  have ml (n) : #r.O = Γ.T ∧ Sent Γ C st r (zeros.take n) ∧ 0 < r.attempts.length ∧ ∃ y, st.owner y = r.attempts[0]? :=
    ⟨c, Sent.take s (List.take_prefix ..), by simp [ha], y, by simp [ha, o]⟩
  have h := h.next (.shift r _ 0 false 0 0 () (ml 1) ⟨_, rfl⟩)
  have h := h.next (.mark r _ 0 false 0 () (ml 2) ⟨_, _, rfl⟩ (by simp))
  have h := h.next (.shift r _ 0 true 0 0 () (ml 3) ⟨_, _, _, rfl, rfl, _, .head _⟩)
  have h := h.next (.mark r _ 0 true 0 () (ml 4) ⟨_, _, _, _, rfl, rfl⟩ (by simp))
  exact ⟨_, h, rfl, rfl, fun a' n => by simp [ha, n], fun x k => by simp [k], (ml 4).2.1,
    ⟨rfl, by simp [ha, e], by simp [zeros], by simp [zeros]⟩, _, .head _⟩
theorem passes {x v k a g} (h : Zero C cap st) (hi : i ∉ C) (e : (st.party i).runs = [x, ⟨r, true, v, true⟩])
    (s : step Γ r 0 v = .verdict k a g) (m : MayPass Γ C st r v k a 0) : ∃ st', Zero C cap st' ∧ Keeps st st' ∧
      HasSent Γ st' i r (v ++ [.pass]) ∧ st'.owner = st.owner ∧ st'.errors = st.errors ∧ ∀ j ≠ i, st'.party j = st.party j := by
  have n := Next.reply (cap := cap) (E := fun _ _ => 0) (T := fun _ _ => 0) i 1 r v .pass [] st.given () (by rw [e]; rfl) hi
    (fun k a g e _ => by cases s.symm.trans e; exact m) (.inl rfl)
  obtain ⟨b, -, q⟩ := act_runs Γ (st.party i) 1 ⟨r, true, v ++ [.pass], true⟩ (stepAt Γ (fun _ _ => 0) r (v ++ [.pass]))
  exact ⟨_, h.next n, n.keeps, ⟨⟨r, true, v ++ [.pass], b⟩, by simp [put, q, e], rfl, rfl, List.prefix_rfl⟩, rfl, rfl,
    fun j k => update_of_ne k ..⟩
/-- Four holders, of which one may be corrupt, under the late mark. Any two senders open a place of Low. -/
abbrev four : Profile := ⟨4, 1, 4, 4, 2, design, true, true, true, false, true, fun _ _ P => 2 ≤ #P⟩
def fourBatch : BatchReq 4 := ⟨univ, some univ, 2, 2, 1, [((0, 0), (0, 0)), ((0, 1), (0, 1))]⟩
def fourRun (k : ℕ) : RunReq 4 := ⟨[], univ, {0, 3}, [(0, k)], [(0, 0)], false⟩
theorem four_low (k : ℕ) : step four (fourRun k) 0 (zeros ++ [.pass]) = .low 0 0 := by
  show tail four 1 true _ _ (unmarked (fourRun k) [0, 0]) 0 [.pass] = _
  rw [show unmarked (fourRun k) [0, 0] = [0] by simp [unmarked, fourRun, List.range_succ], tail_eq]; rfl
theorem four_early (k : ℕ) : step four (fourRun k) 0 zeros = .verdict .early 0 0 := by
  show tail four 1 true _ _ (unmarked (fourRun k) [0, 0]) 0 [] = _
  rw [show unmarked (fourRun k) [0, 0] = [0] by simp [unmarked, fourRun, List.range_succ], tail_eq]; rfl
theorem four_twice : ∃ st : State 4 Unit, Zero (Γ := four) ({3} : Finset (Fin 4)) 2 st ∧
    HasSent four st (0 : Fin 4) (fourRun 0) (zeros ++ [.pass]) ∧ HasSent four st (1 : Fin 4) (fourRun 1) (zeros ++ [.pass]) := by
  obtain ⟨s, h, M, a⟩ := prepared (Γ := four) (C := ({3} : Finset (Fin 4))) (cap := 2) fourBatch [] le_rfl rfl fun st j e =>
    ⟨mem_univ _, rfl, e, ⟨univ, rfl, subset_univ _, rfl⟩, fun k => by cases k <;> simp [partsOf, newOf, fourBatch]⟩
  have may {s : State 4 Unit} {i : Fin 4} {k} (M : Made (Γ := four) fourBatch s) (a : [] ∈ (s.party i).approves)
      (r : (s.party i).ready (0, k) = true) (f : (s.party i).hold .gate (0, 0) = .free) : MayStart four s i (fourRun k) :=
    ⟨mem_univ _, rfl, subset_univ _, rfl, by simp [fourRun], by simp [fourRun], by simp [fourRun], by simp [fourRun],
      by simpa [fourRun] using r, by simpa [fourRun] using f, ⟨univ, subset_univ _, fun x hx => by
        have : x.1 = 0 := by simp only [fourRun, List.cons_append, List.nil_append, List.mem_cons] at hx; grind
        exact from_iff.2 ⟨_, this ▸ M.1, rfl, rfl⟩⟩, fun _ => a, by simp [fourRun]⟩
  have both (k k' : ℕ) (l : k < 2) (l' : k' < 2) (ne : k' ≠ k) (P : Finset (Fin 4)) (hP : ∀ i ∈ P, i ∉ ({3} : Finset (Fin 4)))
      (s : State 4 Unit) : ∀ i ∈ P, Zero (Γ := four) ({3} : Finset (Fin 4)) 2 s → Made (Γ := four) fourBatch s →
        Stocked (Γ := four) fourBatch [] (s.party i) → ∃ s', Zero (Γ := four) ({3} : Finset (Fin 4)) 2 s' ∧
          Made (Γ := four) fourBatch s' ∧ ∃ p : Local 4, p.runs = [⟨fourRun k, true, zeros, false⟩, ⟨fourRun k', true, zeros, true⟩] ∧
            s'.party = update s.party i p := by
    intro i hi h M a
    obtain ⟨s₁, h, M, p, R, q⟩ := ran h M (hP i hi) (may M a.1 (a.2.2.1 k l) (a.2.2.2 0 Nat.one_pos)) rfl rfl rfl rfl rfl
    have e : s₁.party i = p := by rw [q, update_self]
    unfold Running at R; rw [a.2.1] at R
    have h := h.next (.closeRun i 0 ⟨fourRun k, true, zeros, true⟩ (by rw [e, R.1]; rfl) rfl)
    obtain ⟨s₂, h, M, p', R', q'⟩ := ran (i := i) (r := fourRun k') h M (hP i hi) (may (s := put ..) (i := i) (k := k') M
      (by simpa [put, Local.closeRun, Local.close, e, R.2.1] using a.1)
      (by simpa [put, Local.closeRun, Local.close, e, fourRun, ne, R.2.2.1] using a.2.2.1 k' l')
      (by simp [put, Local.closeRun, Local.close, e, R.2.2.2])) rfl rfl rfl rfl rfl
    exact ⟨s₂, h, M, p', by simpa [put, Local.closeRun, Local.close, e, R.1] using R'.1, by simp [q', put, q]⟩
  obtain ⟨s₁, h, M, b, e⟩ := sweep _ (both 1 0 (by decide) (by decide) (by decide) {0} (by decide)) h M
    fun j hj => a j ((by decide : ∀ i ∈ ({0} : Finset (Fin 4)), i ∉ ({3} : Finset (Fin 4))) j hj)
  have out : ∀ j ∈ ({1, 2} : Finset (Fin 4)), j ∉ ({0} : Finset (Fin 4)) ∧ j ∉ ({3} : Finset (Fin 4)) := by decide
  obtain ⟨s₂, h, M, b', e'⟩ := sweep _ (both 0 1 (by decide) (by decide) (by decide) {1, 2} (by decide)) h M
    fun j hj => e j (out j hj).1 ▸ a j (out j hj).2
  have r0 := (congrArg Local.runs (e' (0 : Fin 4) (by decide))).trans (b _ (mem_singleton_self _))
  have sent (k) (l : k = 0 ∨ k = 1) : Sent four ({3} : Finset (Fin 4)) s₂ (fourRun k) zeros := fun j _ hj => by
    rcases (by decide : ∀ j : Fin 4, j ∉ ({3} : Finset (Fin 4)) → j = 0 ∨ j ∈ ({1, 2} : Finset (Fin 4))) j hj with rfl | o
    · rw [r0]; rcases l with rfl | rfl <;> simp
    · rw [b' j o]; rcases l with rfl | rfl <;> simp
  obtain ⟨s₃, h, p, o, er, -, m⟩ := looked (a := (0, 0)) h rfl (sent 0 (.inl rfl)) rfl (M.2.2 (0, 0) (by decide)) (M.2.1 ..)
  obtain ⟨s₄, h, g, k₄, o₄, e₄, q₄⟩ := passes (i := 0) h (by decide) (by rw [p]; exact r0) (four_early 0) m
  obtain ⟨s₅, h, p', -, -, -, m'⟩ := looked (a := (0, 1)) (y := (0, 1)) h rfl
    (g.sent (by unfold Sent; rw [p]; exact sent 1 (.inr rfl))) rfl (by rw [o₄, o]; exact M.2.2 (0, 1) (by decide))
    (by rw [e₄, er _ (by decide)]; exact M.2.1 ..)
  obtain ⟨s₆, h, g, k₆, -⟩ := passes (i := 1) h (by decide) (by rw [p', q₄ 1 (by decide), p]; exact b' 1 (by decide))
    (four_early 1) m'
  obtain ⟨x, hx, e⟩ := k₄
  obtain ⟨x', hx', e'⟩ := g.mem_runs (p' ▸ hx)
  exact ⟨s₆, h, ⟨x', hx', e'.1.trans e.1, e'.2.1 e.2.1, e.2.2.trans e'.2.2.1⟩, k₆⟩
end Book
open Book

/-- Control: if two online sets need not share more than `f` parties, all honest online parties of two requests can run on one
attempt. The profile of five holders with three online meets all other bounds. -/
theorem chain_needs_meeting : ∃ (Γ : Profile) (C : Finset (Fin Γ.N)) (st : State Γ.N Unit) (r r' : RunReq Γ.N),
    ({ Γ with fixed := true } : Profile).Valid ∧ #C ≤ Γ.f ∧ Zero C 1 st ∧ #r.O = Γ.T ∧ #r'.O = Γ.T ∧ Sent Γ C st r [] ∧
      Sent Γ C st r' [] ∧ r.attempts = r'.attempts ∧ r ≠ r' := by
  obtain ⟨st, h, a, b⟩ := five_split
  refine ⟨five, _, st, _, _, ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun O k =>
    ⟨Subset.refl O, fun P _ P' _ c h h' => lt_of_lt_of_le (by rw [c]; decide) (card_le_card (subset_inter h h'))⟩, by decide⟩,
    le_rfl, h, rfl, rfl, a, b, rfl, fun e => ?_⟩
  exact absurd (congrArg RunReq.O e) (by decide : ({0, 1, 2} : Finset (Fin 5)) ≠ {0, 3, 4})
/-- Control: under the late mark, if any `f + 1` senders open a place of Low, each place of one gate can show for two attempts. The
profile of four holders meets all other bounds. -/
theorem gate_needs_panels : ∃ (Γ : Profile) (C : Finset (Fin Γ.N)) (st : State Γ.N Unit) (r r' : RunReq Γ.N) (v : List Reply),
    ({ Γ with Opens := fun O _ P => O ⊆ P } : Profile).Valid ∧ #C ≤ Γ.f ∧ Zero C 2 st ∧
      (∀ k, Showed Γ C st r v k ∧ Showed Γ C st r' v k) ∧ step Γ r 0 v = .low 0 0 ∧ step Γ r' 0 v = .low 0 0 ∧
      r.gates = r'.gates ∧ r.attempts[0]? ≠ r'.attempts[0]? := by
  obtain ⟨st, h, a, b⟩ := four_twice
  have show' {i : Fin 4} {k} (hi : i ∉ ({3} : Finset (Fin 4))) (c : 2 ≤ #({i, 3} : Finset (Fin 4)))
      (a : HasSent four st i (fourRun k) (zeros ++ [.pass])) (p) : Showed four ({3} : Finset (Fin 4)) st (fourRun k) (zeros ++ [.pass]) p :=
    ⟨⟨i, hi, a⟩, fun _ => ⟨({i, 3} : Finset (Fin 4)), subset_univ _, c, fun j hj hc => by
      obtain rfl := (mem_insert.1 hj).resolve_right hc; exact a⟩⟩
  exact ⟨four, _, st, fourRun 0, fourRun 1, _, ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun O k =>
    ⟨Subset.refl O, fun P _ P' _ c h h' => lt_of_lt_of_le (by rw [c]; decide) (card_le_card (subset_inter h h'))⟩, by decide⟩,
    le_rfl, h, fun k => ⟨show' (by decide) (by decide) a k, show' (by decide) (by decide) b k⟩, four_low 0, four_low 1, rfl, by decide⟩
/-- Witness: 25 holders with 8 corrupt, all online, under the short schedule, a round of approval and the late mark, form a valid
profile. A place of Low may open from a panel of 9 that the online set and the place fix, or from any 17 senders. -/
theorem late_valid (panel : Finset (Fin 25) → Fin (6 * 256) → Finset (Fin 25)) (sub : ∀ O k, panel O k ⊆ O)
    (nine : ∀ O k, #O = 25 → #(panel O k) = 9) :
    (⟨25, 8, 25, 25, 9, design, true, true, true, true, true, fun O k P => panel O k ⊆ P⟩ : Profile).Valid ∧
    (⟨25, 8, 25, 25, 9, design, true, true, true, true, true, fun O _ P => O ⊆ P ∨ 17 ≤ #P⟩ : Profile).Valid := by
  refine ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, fun O k => ⟨sub O k, fun P _ P' _ c h h' => ?_⟩,
    by simp⟩, ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      fun O k => ⟨.inl Subset.rfl, fun P s P' s' c h h' => ?_⟩, by decide⟩⟩
  · exact lt_of_lt_of_le (by rw [nine O k c]; simp) (card_le_card (subset_inter h h'))
  · have c : #O = 25 := c
    have big {P : Finset (Fin 25)} (h : O ⊆ P ∨ 17 ≤ #P) : 17 ≤ #P := h.elim (fun h => by have := card_le_card h; omega) id
    have := big h; have := big h'; have := card_union_add_card_inter P P'; have := card_le_card (union_subset s s')
    show 8 < #(P ∩ P'); omega
/-- Witness: such panels exist. -/
theorem panels_exist : ∃ panel : Finset (Fin 25) → Fin (6 * 256) → Finset (Fin 25), (∀ O k, panel O k ⊆ O) ∧
    ∀ O k, #O = 25 → #(panel O k) = 9 := by
  have (O : Finset (Fin 25)) : ∃ P ⊆ O, #O = 25 → #P = 9 := by
    by_cases c : #O = 25
    · exact (exists_subset_card_eq (n := 9) (by omega)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨O, Subset.rfl, fun k => (c k).elim⟩
  choose f h using this
  exact ⟨fun O _ => f O, fun O _ => (h O).1, fun O _ => (h O).2⟩
end ExactSeeds.Witness
