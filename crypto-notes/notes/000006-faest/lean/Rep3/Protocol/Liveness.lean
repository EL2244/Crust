import Rep3.Protocol.Lockstep
import Rep3.Protocol.Histories
import Rep3.Spec.Completeness
/-! Three honest processes that keep in step come to their end if messages keep being delivered. -/
namespace Faest.Rep3.Three.Live

theorem receive_more {w q a r} (e : receive w q = some (a, r)) (t) : receive w (q ++ t) = some (a, r ++ t) := by
  cases w <;> cases q <;> cases e <;> rfl

theorem run_more (p : Proc Result) (a b s t) :
    (p.run a b).toPrev <+: (p.run (a ++ s) (b ++ t)).toPrev ∧ (p.run a b).toNext <+: (p.run (a ++ s) (b ++ t)).toNext := by
  induction p generalizing a b with
  | done | stop => exact ⟨List.nil_prefix, List.nil_prefix⟩
  | round x y u v k ih =>
    simp only [Proc.run, List.prefix_append_right_inj]
    rcases ea : receive u a with _ | ⟨m, a'⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
    rcases eb : receive v b with _ | ⟨n, b'⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
    rw [receive_more ea, receive_more eb]; exact ih ..

variable {code : Party → Bits → Bits → Proc Result} {h : List Action}

theorem arrived_step (a i j) : (netAfter none code (h ++ [a])).arrived i j = (netAfter none code h).arrived i j ∧ a ≠ .deliver i j ∨
    (netAfter none code (h ++ [a])).arrived i j =
      (netAfter none code h).arrived i j ++ ((netAfter none code h).sent i j)[((netAfter none code h).arrived i j).length]?.toList := by
  cases a with
  | join => rw [Nw.after_join]; exact .inl ⟨rfl, nofun⟩
  | send => rw [Nw.after_send]; exact .inl ⟨rfl, nofun⟩
  | deliver i' j' =>
    rw [Nw.after_deliver, Net.deliver]
    generalize netAfter none code h = N
    by_cases e : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := e
      right; cases (N.sent i j)[(N.arrived i j).length]? <;> simp [Net.push]
    · refine .inl ⟨?_, fun x => by cases x; exact e ⟨rfl, rfl⟩⟩
      cases (N.sent i' j')[(N.arrived i' j').length]?
      · rfl
      · exact ite_eq_right e

theorem arrived_more (g i j) : (netAfter none code h).arrived i j <+: (netAfter none code (h ++ g)).arrived i j := by
  induction g using Paths.snoc_induction with
  | nil => simp
  | snoc g a ih =>
    rw [← List.append_assoc]
    rcases arrived_step (code := code) (h := h ++ g) a i j with ⟨e, _⟩ | e <;> rw [e]
    · exact ih
    · exact ih.trans (List.prefix_append ..)

theorem proc_more {i p} (e : (netAfter none code h).proc i = some p) (g) : (netAfter none code (h ++ g)).proc i = some p := by
  rw [Nw.proc_after] at e ⊢
  rw [Nw.joined_append]
  cases x : joined h i <;> simp_all

theorem sent_more (g i j) : (netAfter none code h).sent i j <+: (netAfter none code (h ++ g)).sent i j := by
  unfold Net.sent Net.trace
  rcases e : (netAfter none code h).proc i with _ | p
  · simp
  obtain ⟨s, hs⟩ := arrived_more (code := code) (h := h) g (i + 2) i
  obtain ⟨t, ht⟩ := arrived_more (code := code) (h := h) g (i + 1) i
  rw [proc_more e, ← hs, ← ht]
  split
  · exact (run_more p ..).1
  split
  · exact (run_more p ..).2
  · exact List.nil_prefix

theorem arrived_sent (i j) : (netAfter none code h).arrived i j <+: (netAfter none code h).sent i j := by
  induction h using Paths.snoc_induction with
  | nil => exact List.nil_prefix
  | snoc h a ih =>
    refine List.IsPrefix.trans ?_ (sent_more [a] i j)
    rcases arrived_step (code := code) (h := h) a i j with ⟨e, _⟩ | e <;> rw [e]
    · exact ih
    · obtain ⟨t, x⟩ := ih
      rw [← x]; cases t <;> simp

theorem progress {m g i j} {o : Option Bits} (a : m <+: (netAfter none code h).arrived i j) (s : m ++ o.toList <+: (netAfter none code h).sent i j)
    (d : .deliver i j ∈ g) : m ++ o.toList <+: (netAfter none code (h ++ g)).arrived i j := by
  refine List.prefix_of_prefix_length_le (s.trans (sent_more g i j)) (arrived_sent i j) ?_
  obtain ⟨u, v, rfl⟩ := List.append_of_mem d
  have a := (a.trans (arrived_more u i j)).length_le
  have s := (s.trans (sent_more u i j)).length_le
  rw [show h ++ (u ++ .deliver i j :: v) = h ++ u ++ [.deliver i j] ++ v by simp]
  refine Nat.le_trans ?_ (arrived_more v i j).length_le
  rw [(arrived_step _ i j).resolve_left (·.2 rfl)]
  generalize (netAfter none code (h ++ u)).arrived i j = A at *
  generalize (netAfter none code (h ++ u)).sent i j = S at *
  have : o.toList.length ≤ 1 := by cases o <;> simp
  rw [List.length_append] at s
  rw [List.length_append, List.length_append]
  by_cases l : A.length < S.length
  · rw [List.getElem?_eq_getElem l, Option.toList_some, List.length_singleton]; omega
  · omega

/-- The processes run in step for at most `n` rounds, and all end with the status `st`. -/
inductive Lock (st : Status Result) : Nat → (Party → Proc Result) → Prop where
  | last {n p} : (∀ i a b, ((p i).run a b).status = st) → Lock st n p
  | round {n p} (out : Party → Party → Option Bits) (q : Party → Proc Result) :
    (∀ i, ∃ x y u v k, p i = .round x y u v k ∧ x = out i (i + 2) ∧ y = out i (i + 1) ∧ u = (out (i + 2) i).isSome ∧ v = (out (i + 1) i).isSome ∧
      k ((out (i + 2) i).getD []) ((out (i + 1) i).getD []) = q i) → Lock st n q → Lock st (n + 1) p

theorem receive_own (o : Option Bits) (q) : receive o.isSome (o.toList ++ q) = some (o.getD [], q) := by cases o <;> rfl

theorem Lock.ends {st n p} (l : Lock st n p) {p₀ : Party → Proc Result} (m : Party → Party → List Bits) (periods : List (List Action))
    (hp : ∀ i, (netAfter none code h).proc i = some (p₀ i)) (hn : n ≤ periods.length) (hd : ∀ g ∈ periods, ∀ i j, i ≠ j → .deliver i j ∈ g)
    (ha : ∀ i j, i ≠ j → m i j <+: (netAfter none code h).arrived i j)
    (hr : ∀ i a b, (p₀ i).run (m (i + 2) i ++ a) (m (i + 1) i ++ b) =
      ⟨m i (i + 2) ++ ((p i).run a b).toPrev, m i (i + 1) ++ ((p i).run a b).toNext, ((p i).run a b).status⟩) (i) :
    ((netAfter none code (h ++ periods.flatten)).trace i).status = st := by
  induction l generalizing h m periods with
  | last e =>
    obtain ⟨a, ea⟩ := (ha (i + 2) i (ne20 i)).trans (arrived_more periods.flatten ..)
    obtain ⟨b, eb⟩ := (ha (i + 1) i (ne10 i)).trans (arrived_more periods.flatten ..)
    rw [Net.trace, proc_more (hp i), Option.elim_some, ← ea, ← eb, hr]; exact e ..
  | round out q step _ ih =>
    rcases periods with _ | ⟨g, periods⟩
    · cases hn
    rw [List.flatten_cons, ← List.append_assoc]
    refine ih (fun i j => m i j ++ (out i j).toList) periods (fun i => proc_more (hp i) g) (Nat.le_of_succ_le_succ hn) (fun g x => hd g (.tail _ x))
      (fun i j ne => progress (ha i j ne) ?_ (hd g (.head _) i j ne)) fun i a b => ?_ <;> obtain ⟨_, _, _, _, k, e, rfl, rfl, rfl, rfl, ek⟩ := step i
    · obtain ⟨a, ea⟩ := ha (i + 2) i (ne20 i)
      obtain ⟨b, eb⟩ := ha (i + 1) i (ne10 i)
      rw [Net.sent, Net.trace, hp i, Option.elim_some, ← ea, ← eb, hr, e]
      rcases party_cases i j with rfl | rfl | rfl
      · exact absurd rfl ne
      all_goals simp [Proc.run]
    · simp only [List.append_assoc, hr, e, Proc.run, receive_own, ek]

theorem lock_scripted (line : Nat → Line) (same : ∀ r x, (line r).accepts x = (line r).accepts []) (ops : List Op) (r) :
    Lock (if (List.range' r ops.length).all fun s => (line s).accepts [] then .output ([], []) else .stopped) ops.length
      fun i => scripted none i line ops r := by
  induction ops generalizing r with
  | nil => exact .last fun _ _ _ => rfl
  | cons op ops ih =>
    have len (o : Option Nat) : ((o.map fun _ => fit (o.getD 0) (line r).message).getD []).length = o.getD 0 := by cases o <;> simp
    refine .round (fun i j => (op.size i j).map fun _ => fit ((op.size i j).getD 0) (line r).message)
      (fun i => if (line r).accepts [] then scripted none i line ops (r + 1) else .stop) (fun i => ⟨_, _, _, _, _, rfl, ?_⟩) ?_
    · rw [Len.size_prev, Len.size_next, Len.size_fromPrev, Len.size_fromNext]
      refine ⟨rfl, rfl, by simp, by simp, ?_⟩
      rw [ite_eq_left ⟨len _, len _⟩]
      show (if _ then _ else _) = _
      rw [same]
    · rw [List.length_cons, List.range'_succ, List.all_cons]
      cases (line r).accepts []
      · exact .last fun _ _ _ => rfl
      · exact ih _

theorem play_ends {E : Setting} (hc : E.corrupt = none) {st n N body ident input} (l : Lock st n body) (f : Fair ident input N h) (hn : n + 2 ≤ N) (i) :
    (play E body h).status i = st := by
  obtain ⟨start, periods, rfl, j, len, d⟩ := f
  have l : Lock st (n + 2) fun i => Protocol.start (fun i _ _ _ _ => body i) E.expand (E.fresh i) i ident (input i) := by
    refine .round (fun i j => some (toBits (if j = i + 2 then (E.fresh i).1 else (E.fresh i).2)))
      (fun i => .round (some ident) (some ident) true true fun a b => if a ≠ ident ∨ b ≠ ident then .stop else body i)
      (fun i => ⟨_, _, _, _, _, rfl, by simp⟩) (.round (fun _ _ => some ident) body (fun i => ⟨_, _, _, _, _, rfl, by simp⟩) l)
  rw [play, hc]
  exact l.ends (p₀ := fun i => Protocol.start (fun i _ _ _ _ => body i) E.expand (E.fresh i) i ident (input i)) (fun _ _ => []) periods
    (fun i => by rw [Nw.proc_after, j]; rfl) (by omega) d (fun _ _ _ => List.nil_prefix) (fun _ _ _ => rfl) i

theorem bounded_bits (n : Nat) (f : Bits → Nat) : ∃ N, ∀ v : Bits, v.length = n → f v ≤ N := by
  induction n generalizing f with
  | zero => exact ⟨f [], fun v e => by rw [List.eq_nil_of_length_eq_zero e]; exact Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨N, k⟩ := ih fun v => f (true :: v) + f (false :: v)
    refine ⟨N, fun v e => ?_⟩
    rcases v with _ | ⟨b, v⟩
    · cases e
    have := k v (Nat.succ.inj e)
    cases b <;> omega

theorem bounded_path (C : Choice) (inputs) : ∃ N, ∀ o, (C.path inputs o).length + 2 ≤ N := by
  suffices ∀ (L : Listing) before, ∃ N, ∀ o, (C.settings.opsFrom before (follow L o)).length ≤ N from
    (this C.listing []).elim fun N k => ⟨N + 3, fun o => Nat.add_le_add_right (k o) 3⟩
  intro L
  induction L with
  | done => exact fun _ => ⟨0, fun _ => Nat.le_refl _⟩
  | step i next ih =>
    intro before
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun v => ih v (before ++ [i])
    obtain ⟨N, k⟩ := bounded_bits i.opens.length f
    refine ⟨(C.settings.ops before i).length + N, fun o => ?_⟩
    rw [follow, Settings.opsFrom, List.length_append]
    exact Nat.add_le_add_left (Nat.le_trans (hf _ _) (k _ (length_fit ..))) _

end Faest.Rep3.Three.Live
