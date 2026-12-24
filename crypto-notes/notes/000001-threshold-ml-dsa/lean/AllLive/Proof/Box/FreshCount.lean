import AllLive.Proof.Box.FreshBind
/-! # What a step of the code costs, and what it leaves -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Ask sets rd blank merge Fits run world isSet Cost tr)
variable {r : Row} (C : Finset r.Party) (qs : ℕ)

theorem calls_free_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} (h : Law.Calls (fun _ => true) p 0)
    (c : Q' → Bool) (f : (x : Q) → Prog Q' R' (R x)) : Law.Calls c (p.via f) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact absurd h.1 (by simp)
theorem leaves_via' {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (f : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (h r)
/-- What a step keeps: the count of complete sessions grows by `j` at least, and the rest of the state stays. -/
def Keeps (s : St r) (j : ℕ) (t : St r) : Prop := full C s.contents + j ≤ full C t.contents ∧ t.k = s.k ∧ t.set = s.set
theorem keeps_refl (s : St r) : Keeps C s 0 s := ⟨le_rfl, rfl, rfl⟩
theorem keeps_set {s : St r} {m : ℕ} {c : Held.Content r} (hc : s.contents[m]? = some c) {c' : Held.Content r}
    (e : Full C c → Full C c') : Keeps C s 0 { s with contents := s.contents.set m c' } := by
  refine ⟨?_, rfl, rfl⟩
  have := full_set C hc c'
  by_cases u : Full C c
  · rw [if_pos u, if_pos (e u)] at this; dsimp only; omega
  · rw [if_neg u] at this; dsimp only; split_ifs at this <;> omega
theorem other_keeps {x : Inner.Call r} (hx : Other x) (s : St r) : Leaves (fun y => Keeps C s 0 y.2) (Held.answer C qs false x s) := by
  rcases x with y | mu | ⟨m, i, off⟩ | ⟨m, i, streams⟩ | ⟨m, i, want⟩
  · exact hx.elim
  · exact ⟨by simp only [full, List.countP_append]; omega, rfl, rfl⟩
  · exact hx.elim
  · simp only [Held.answer]
    rcases hm : s.contents[m]? with _ | c
    · exact keeps_refl C s
    · dsimp only
      rcases c.y i with _ | y <;> rcases c.flags i with _ | f
      · exact keeps_refl C s
      · exact keeps_refl C s
      · exact leaves_bind (leaves_true _) fun u _ => keeps_set C hm fun h => h
      · exact keeps_refl C s
  · simp only [Held.answer]
    rcases hm : s.contents[m]? with _ | c
    · exact keeps_refl C s
    · dsimp only; split_ifs
      · exact keeps_set C hm fun h => h
      · exact keeps_refl C s

theorem cost_free {α : Type} {p : P α} (h : Law.Calls (fun _ => true) p 0) :
    Cost (p.via (R' := Rime.Core.Anew.Ask.Reply) fun y => call (Ask.ask (S := Pair) y)) 0 := by
  unfold Cost; rw [via_via]; exact calls_free_via h _ _
theorem full_grow {l : List (Held.Content r)} {m : ℕ} {c : Held.Content r} (hm : l[m]? = some c) (no : ¬ Full C c)
    (c' : Held.Content r) (yes : Full C c') : full C l + 1 ≤ full C (l.set m c') := by
  have := full_set C hm c'; rw [if_neg no, if_pos yes] at this; omega
/-- What `code_counts` states. -/
def Counts (x : Inner.Call r) (s : Wst r) : Prop := ∃ j ≤ 1, (Inner.Call.isOra x = false → Cost (host C qs x s) (j * r.K * 8)) ∧
    Law.Calls isSet (host C qs x s) (j * r.K) ∧ (j = 1 → full C s.2.contents < qs) ∧
    Leaves (fun y => Keeps C s.2 j y.2.2 ∧ y.2.1 = s.1) (host C qs x s)
theorem lift {x : Inner.Call r} {g : Table} {st : St r} {j : ℕ} {p : Code (x.Reply × St r)} (h : Leaves (fun y => Keeps C st j y.2) p) :
    Leaves (fun y => Keeps C st j y.2.2 ∧ y.2.1 = g) ((fun y => (y.1, g, y.2)) <$> p) :=
  leaves_bind h fun _ u => ⟨u, rfl⟩
theorem other_counts {x : Inner.Call r} (hx : Other x) (s : Wst r) : Counts C qs x s := by
  have e : code C qs s.1 x s.2 = (Held.answer C qs false x s.2).via fun y => call (Ask.ask y) := by
    rcases x with _ | _ | _ | _ | _ <;> first | exact hx.elim | rfl
  have free := (answer_other C qs hx false s.2 none blank).2
  refine ⟨0, Nat.zero_le _, fun _ => Rime.Core.Anew.cost_map _ (by rw [e, Nat.zero_mul, Nat.zero_mul]; exact cost_free free),
    Law.calls_map.2 (by rw [e, Nat.zero_mul]; exact calls_free_via free _ _), by simp, lift C ?_⟩
  rw [e]; exact leaves_via' (other_keeps C qs hx s.2) _
theorem code_counts (x : Inner.Call r) (s : Wst r) : Counts C qs x s := by
  obtain ⟨g, st⟩ := s
  rcases x with y | mu | ⟨m, i, off⟩ | ⟨m, i, streams⟩ | ⟨m, i, want⟩
  · exact ⟨0, Nat.zero_le _, fun h => absurd h (by simp [Inner.Call.isOra]),
      Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (Rime.Core.Anew.sets_rd ..) (Nat.zero_le _))), by simp,
      lift C (leaves_map _ fun _ => keeps_refl C st)⟩
  · exact other_counts C qs (x := .start mu) trivial _
  · simp only [Counts, host, code]
    rcases hm : st.contents[m]? with _ | c
    · exact ⟨0, Nat.zero_le _, fun _ => trivial, trivial, by simp, ⟨keeps_refl C st, rfl⟩⟩
    dsimp only
    by_cases h : ¬ st.k.lost ∧ i ∉ C ∧ c.y i = none ∧ Held.Room qs st.contents i
    swap
    · simp only [eq_false h, if_false]
      exact ⟨0, Nat.zero_le _, fun _ => trivial, trivial, by simp, ⟨keeps_refl C st, rfl⟩⟩
    have notFull : ¬ Full C c := fun u => by have := u i h.2.1; rw [h.2.2.1] at this; cases this
    simp only [eq_true h, if_true]
    by_cases l : ¬ c.spoilt ∧ Full C (joined c i 0)
    · simp only [eq_true l, if_true]
      refine ⟨1, le_rfl, fun _ => Rime.Core.Anew.cost_map _ (Rime.Core.Anew.cost_map _ (by simpa using Rime.Core.Anew.cost_sets)),
        Law.calls_map.2 (Law.calls_map.2 (by simpa using Rime.Core.Anew.count_sets)), fun _ => room_full C qs h.2.1 h.2.2.2,
        lift C (leaves_map _ fun d => ⟨full_grow C hm notFull _ ((full_joined C c i _).2 l.2), rfl, rfl⟩)⟩
    · rw [if_neg l]
      refine ⟨0, Nat.zero_le _, fun _ b _ => trivial, fun b _ => trivial, by simp, lift C (leaves_map _ fun y => ⟨?_, rfl, rfl⟩)⟩
      have := full_set C hm (joined c i y)
      rw [if_neg notFull] at this; dsimp only; split_ifs at this <;> omega
  · exact other_counts C qs (x := .flag m i streams) trivial _
  · exact other_counts C qs (x := .respond m i want) trivial _
end AllLive.Proof.Fresh
