import Shamir.Protocol.CompleteDefs
/-! Honest processes that keep in step come to their end if messages keep being delivered. -/
namespace Faest.Shamir.Live
open Rep3 (Status Output)
open List (finRange range)
variable {n : Nat} {α : Type}

theorem snoc_ind {β : Type} {Q : List β → Prop} (nil : Q []) (snoc : ∀ l a, Q l → Q (l ++ [a])) (l) : Q l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem run_more (p : Proc n α) (q t : Fin n → List Msg) (j) : (p.run q).sent j <+: (p.run fun i => q i ++ t i).sent j := by
  induction p generalizing q with
  | done | stop => exact List.nil_prefix
  | round send wait k ih =>
    simp only [Proc.run, List.prefix_append_right_inj]
    by_cases e : (finRange n).all (fun j => !wait j || !(q j).isEmpty) = true
    · have a (i) (w : wait i = true) : q i ≠ [] := by
        have := List.all_eq_true.1 e i (List.mem_finRange i); simpa [w] using this
      rw [ite_eq_left e, ite_eq_left (List.all_eq_true.2 fun i _ => by
        cases w : wait i
        · rfl
        · simp [a i w])]
      have e1 : (fun j => if wait j = true then (q j ++ t j).headD [] else []) = fun j => if wait j = true then (q j).headD [] else [] := by
        funext i; split
        · rename_i w; rcases x : q i with _ | _
          · exact absurd x (a i w)
          · rfl
        · rfl
      have e2 : (fun j => if wait j = true then (q j ++ t j).tail else q j ++ t j) =
          fun j => (if wait j = true then (q j).tail else q j) ++ t j := by
        funext i; split
        · rename_i w; rcases x : q i with _ | _
          · exact absurd x (a i w)
          · rfl
        · rfl
      rw [e1, e2]; exact ih ..
    · rw [ite_eq_right e]; exact List.nil_prefix

def after (C : Members n) (code : Fin n → Bits → Input → Proc n α) (h : List (Action n)) : Net n α :=
  h.foldl (fun (N : Net n α) a => N.act C code a) {}

def out (N : Net n α) (i j : Fin n) : List Msg := (N.trace i).sent j

variable {C : Members n} {code : Fin n → Bits → Input → Proc n α} {h : List (Action n)}

theorem after_snoc (a) : after C code (h ++ [a]) = (after C code h).act C code a := by simp [after]

theorem joined_append (h g : List (Action n)) (i) : joined (h ++ g) i = (joined h i).or (joined g i) := by
  simp [joined, List.findSome?_append]

theorem proc_after (hc : ∀ i, C i = false) (i) : (after C code h).proc i = (joined h i).map fun x => code i x.1 x.2 := by
  induction h using snoc_ind with
  | nil => rfl
  | snoc h a ih =>
    rw [after_snoc, joined_append]
    cases a with
    | join j ident input =>
      by_cases e : i = j
      · subst e; simp only [Net.act, hc, and_self, ite_true, ih]; cases joined h i <;> simp [joined]
      · simp only [Net.act, e, false_and, ite_false, ih]; simp [joined, Ne.symm e]
    | send c j m => simp only [Net.act, hc]; simp [joined] at ih ⊢; simpa [joined] using ih
    | deliver a b =>
      have : ((after C code h).act C code (.deliver a b)).proc = (after C code h).proc := by
        simp only [Net.act]; cases (((after C code h).trace a).sent b)[((after C code h).arrived a b).length]? <;> rfl
      rw [this, ih]; simp [joined]

theorem arrived_step (hc : ∀ i, C i = false) (a i j) :
    (after C code (h ++ [a])).arrived i j = (after C code h).arrived i j ∧ a ≠ .deliver i j ∨
    (after C code (h ++ [a])).arrived i j =
      (after C code h).arrived i j ++ (out (after C code h) i j)[((after C code h).arrived i j).length]?.toList := by
  rw [after_snoc]
  cases a with
  | join => exact .inl ⟨rfl, nofun⟩
  | send => simp only [Net.act, hc]; exact .inl ⟨rfl, nofun⟩
  | deliver i' j' =>
    simp only [Net.act, out]
    generalize after C code h = N
    by_cases e : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := e
      right; cases ((N.trace i).sent j)[(N.arrived i j).length]? <;> simp [Net.push]
    · refine .inl ⟨?_, fun x => by cases x; exact e ⟨rfl, rfl⟩⟩
      cases ((N.trace i').sent j')[(N.arrived i' j').length]?
      · rfl
      · exact ite_eq_right e

theorem arrived_more (hc : ∀ i, C i = false) (g i j) : (after C code h).arrived i j <+: (after C code (h ++ g)).arrived i j := by
  induction g using snoc_ind with
  | nil => simp
  | snoc g a ih =>
    rw [← List.append_assoc]
    rcases arrived_step (code := code) (h := h ++ g) hc a i j with ⟨e, _⟩ | e <;> rw [e]
    · exact ih
    · exact ih.trans (List.prefix_append ..)

theorem proc_more (hc : ∀ i, C i = false) {i p} (e : (after C code h).proc i = some p) (g) : (after C code (h ++ g)).proc i = some p := by
  rw [proc_after hc] at e ⊢
  rw [joined_append]
  cases x : joined h i <;> simp_all

theorem sent_more (hc : ∀ i, C i = false) (g i j) : out (after C code h) i j <+: out (after C code (h ++ g)) i j := by
  unfold out Net.trace
  rcases e : (after C code h).proc i with _ | p
  · simp
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice fun k => arrived_more (code := code) (h := h) hc g k i
  rw [proc_more hc e, Option.elim_some, Option.elim_some, ← funext ht]
  exact run_more ..

theorem arrived_sent (hc : ∀ i, C i = false) (i j) : (after C code h).arrived i j <+: out (after C code h) i j := by
  induction h using snoc_ind with
  | nil => exact List.nil_prefix
  | snoc h a ih =>
    refine List.IsPrefix.trans ?_ (sent_more hc [a] i j)
    rcases arrived_step (code := code) (h := h) hc a i j with ⟨e, _⟩ | e <;> rw [e]
    · exact ih
    · obtain ⟨t, x⟩ := ih
      rw [← x]; cases t <;> simp

theorem progress (hc : ∀ i, C i = false) {m g i j} {o : Option Msg} (a : m <+: (after C code h).arrived i j)
    (s : m ++ o.toList <+: out (after C code h) i j) (d : .deliver i j ∈ g) : m ++ o.toList <+: (after C code (h ++ g)).arrived i j := by
  refine List.prefix_of_prefix_length_le (s.trans (sent_more hc g i j)) (arrived_sent hc i j) ?_
  obtain ⟨u, v, rfl⟩ := List.append_of_mem d
  have a := (a.trans (arrived_more hc u i j)).length_le
  have s := (s.trans (sent_more hc u i j)).length_le
  rw [show h ++ (u ++ .deliver i j :: v) = h ++ u ++ [.deliver i j] ++ v by simp]
  refine Nat.le_trans ?_ (arrived_more hc v i j).length_le
  rw [(arrived_step hc _ i j).resolve_left (·.2 rfl)]
  generalize (after C code (h ++ u)).arrived i j = A at *
  generalize out (after C code (h ++ u)) i j = S at *
  have : o.toList.length ≤ 1 := by cases o <;> simp
  rw [List.length_append] at s
  rw [List.length_append, List.length_append]
  by_cases l : A.length < S.length
  · rw [List.getElem?_eq_getElem l, Option.toList_some, List.length_singleton]; omega
  · omega

/-- The processes run in step for at most N rounds, and all end with the status st. -/
inductive Lock (st : Status α) : Nat → (Fin n → Proc n α) → Prop where
  | last {N p} : (∀ i q, ((p i).run q).status = st) → Lock st N p
  | round {N p} (send : Fin n → Fin n → Option Msg) (q : Fin n → Proc n α) : (∀ i, send i i = none) →
    (∀ i, ∃ wait k, p i = .round (send i) wait k ∧ (∀ j, wait j = (send j i).isSome) ∧ k (fun j => (send j i).getD []) = q i) →
    Lock st N q → Lock st (N + 1) p

theorem run_own {send : Fin n → Option Msg} {wait k} (o : Fin n → Option Msg) (w : ∀ j, wait j = (o j).isSome) (a : Fin n → List Msg) :
    (Proc.round (α := α) send wait k).run (fun j => (o j).toList ++ a j) =
      ⟨fun j => (send j).toList ++ ((k fun j => (o j).getD []).run a).sent j, ((k fun j => (o j).getD []).run a).status⟩ := by
  have e1 : (fun j => if wait j = true then ((o j).toList ++ a j).headD [] else []) = fun j => (o j).getD [] := by
    funext j; rw [w]; cases o j <;> rfl
  have e2 : (fun j => if wait j = true then ((o j).toList ++ a j).tail else (o j).toList ++ a j) = a := by
    funext j; rw [w]; cases o j <;> rfl
  simp only [Proc.run]
  rw [ite_eq_left (List.all_eq_true.2 fun j _ => by rw [w]; cases o j <;> rfl), e1, e2]

theorem Lock.ends (hc : ∀ i, C i = false) {st : Status α} {N p} (l : Lock st N p) {p₀ : Fin n → Proc n α} (m : Fin n → Fin n → List Msg)
    (periods : List (List (Action n))) (hp : ∀ i, (after C code h).proc i = some (p₀ i)) (hn : N ≤ periods.length)
    (hd : ∀ g ∈ periods, ∀ i j, i ≠ j → .deliver i j ∈ g) (ha : ∀ i j, m i j <+: (after C code h).arrived i j)
    (hr : ∀ i a, (p₀ i).run (fun j => m j i ++ a j) = ⟨fun j => m i j ++ ((p i).run a).sent j, ((p i).run a).status⟩) (i) :
    ((after C code (h ++ periods.flatten)).trace i).status = st := by
  induction l generalizing h m periods with
  | last e =>
    obtain ⟨a, ea⟩ := Classical.axiomOfChoice fun j => (ha j i).trans (arrived_more (code := code) hc periods.flatten j i)
    rw [Net.trace, proc_more hc (hp i), Option.elim_some, ← funext ea, hr]; exact e ..
  | round send q self step _ ih =>
    rcases periods with _ | ⟨g, periods⟩
    · cases hn
    rw [List.flatten_cons, ← List.append_assoc]
    refine ih (fun i j => m i j ++ (send i j).toList) periods (fun i => proc_more hc (hp i) g) (Nat.le_of_succ_le_succ hn)
      (fun g x => hd g (.tail _ x)) (fun i j => ?_) fun i a => ?_ <;> obtain ⟨wait, k, e, w, ek⟩ := step i
    · by_cases ne : i = j
      · subst ne; rw [self, Option.toList_none, List.append_nil]; exact (ha i i).trans (arrived_more hc ..)
      refine progress hc (ha i j) ?_ (hd g (.head _) i j ne)
      obtain ⟨a, ea⟩ := Classical.axiomOfChoice fun j => ha j i
      rw [out, Net.trace, hp i, Option.elim_some, ← funext ea, hr, e]
      simp [Proc.run]
    · simp only [List.append_assoc]
      rw [hr, e, run_own (fun j => send j i) w, ek]

theorem lock_script {G : Committee n} (F : Full G) (ok : Nat → Bool) (ops : List (Op n)) (r)
    (same : ∀ s, r ≤ s → (∀ t, r ≤ t → t < s → ok t = true) → ∀ i, F.passes s i = ok s) :
    Lock (if (List.range' r ops.length).all ok then .output ⟨[], fun _ => []⟩ else .stopped) ops.length fun i => F.script i ops r := by
  induction ops generalizing r with
  | nil => exact .last fun _ _ => rfl
  | cons op ops ih =>
    refine .round (fun i j => if G.link op i j then some (F.message r i j) else none)
      (fun i => if ok r then F.script i ops (r + 1) else .stop) (fun i => by simp [Committee.link])
      (fun i => ⟨_, _, rfl, fun j => by split <;> simp [*], ?_⟩) ?_
    · rw [same r (Nat.le_refl _) (by omega)]
    · rw [List.length_cons, List.range'_succ, List.all_cons]
      cases e : ok r
      · exact .last fun _ _ => rfl
      · exact ih _ fun s l x => same s (by omega) fun t a b => if y : t = r then y ▸ e else x t (by omega) b

theorem play_ends {E : Setting n} (hc : ∀ i, E.corrupt i = false) {ids st k N body ident input} (l : Lock st k body)
    (f : Fair ident input N h) (hn : k + 2 ≤ N) (i) : (play E ids body h).status i = st := by
  obtain ⟨start, periods, rfl, j, len, d⟩ := f
  have l : Lock st (k + 2) fun i => Protocol.start (fun i _ _ _ => body i) ids E.expand (E.fresh i) i ident (input i) := by
    refine .round (fun i j => if j = i then none else some (strings ids (E.fresh i) i j))
      (fun i => .round (fun j => if j = i then none else some (ident.map GF.ofBool)) (· ≠ i) fun b =>
        if (finRange n).all fun j => j = i ∨ b j = ident.map GF.ofBool then body i else .stop) (by simp)
      (fun i => ⟨_, _, rfl, fun j => by by_cases e : j = i <;> simp [e, Ne.symm], rfl⟩)
      (.round (fun i j => if j = i then none else some (ident.map GF.ofBool)) body (by simp)
        (fun i => ⟨_, _, rfl, fun j => by by_cases e : j = i <;> simp [e, Ne.symm], ite_eq_left (List.all_eq_true.2 fun j _ => ?_)⟩) l)
    by_cases e : j = i <;> simp [e, Ne.symm]
  exact l.ends hc (p₀ := fun i => Protocol.start (fun i _ _ _ => body i) ids E.expand (E.fresh i) i ident (input i)) (fun _ _ => []) periods
    (fun i => by rw [proc_after hc, j]; rfl) (by omega) d (fun _ _ => List.nil_prefix) (fun _ _ => rfl) i

end Faest.Shamir.Live
