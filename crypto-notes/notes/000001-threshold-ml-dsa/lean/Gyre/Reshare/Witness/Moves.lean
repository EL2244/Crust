import Gyre.Reshare.Proof.Change
import Gyre.Engine.Witness.Moves
/-! # Moves that the rules allow, with committees -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
open Gyre.Engine.Witness (returns_ask returns_seq returns_each)
open Gyre.Engine (Returns returns_pure)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p} {n : ℕ} {x : Proc p} {M : Members p}

abbrev realHook : Hook p Empty (fun _ => Unit) Unit := fun _ _ _ _ _ v z => pure (v, z)
theorem next_of (mv : Move p) {r s'} (h : Returns (answer Γ H E realHook ω mv (s, ())) (r, s', ())) : Next Γ H E ω s s' :=
  ⟨mv, r, h⟩
theorem answer_step (A : Acts s n x M) (mv : Move p) (hn : mv.proc = n)
    (hm : match mv with | .hash _ | .pad _ | .start .. | .deal .. | .receive .. => False | _ => True) :
    answer Γ H E realHook ω mv (s, ()) = step Γ H E realHook ω n x (x.task, M) mv s () := by
  subst hn
  cases mv <;> first | exact hm.elim | simp only [answer, A.proc, A.joined, Option.elim_some]
theorem next_start (i task) (hi : i ∉ p.C) (hl : s.procs.length < p.procs) (ok : task.Ok) (hm : i ∈ task.com.members)
    (hs : ∀ n ∈ task.name, (s.stored i n).isSome) :
    Next Γ H E ω s { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] } := by
  refine next_of (.start i task) (r := []) (returns_pure.2 ?_)
  rw [if_pos ⟨hi, hl, ok, hm, hs⟩]
theorem next_deal (γ) (hx : s.procs[n]? = some x) (h1 : x.members = none) (h2 : M x.party = some n)
    (h0 : ∀ i, (M i).isSome → i ∈ x.task.com.members)
    (h3 : x.task.com.T ≤ #{i | (M i).isSome}) (h4 : #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f)
    (h5 : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) :
    Next Γ H E ω s ({ s with procs := s.procs.set n ({ x with members := some M, own := some (header (rowsOf (x.task, M)) (dealt ω x.task.com n) γ) } : Proc p) } : State p) := by
  refine next_of (.deal n M) (r := (p.C ∩ x.task.com.members).toList.flatMap (fun i => List.ofFn fun t =>
    x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω x.task.com n) t) i) ++
    (List.ofFn (header (rowsOf (x.task, M)) (dealt ω x.task.com n) γ).sigma).flatMap List.ofFn) ?_
  simp only [answer, Move.proc, hx]
  rw [if_pos ⟨h1, h2, h0, h3, h4, h5⟩]
  exact returns_ask γ (returns_pure.2 rfl)
theorem next_receive {sid : Sid p} {old new j V J v} (hk : sid.1.kind = .reshare old new) (hr : Receives Γ H E ω s sid old new j V J v) :
    Next Γ H E ω s (s.keep j (.moved old new sid.1.rows sid.2 V) fun k => epsilon (Fitting Γ H E ω s sid old j V J v) k 0) := by
  have ok : old.com.Ok := by have := hr.ok.1; unfold Task.com at this; rwa [hk] at this
  refine next_of (.receive j sid V J v) (r := [1]) (returns_pure.2 ?_)
  simp only [answer, hk]
  rw [if_pos ⟨hr.honest, hr.member, hr.ok, hr.sub, hr.valid⟩,
    pick_unique ok hr.sub Subset.rfl hr.card (Nat.le_add_right _ _) (epsilon_spec hr.fit)]
  rfl
variable (A : Acts s n x M) (h0 : x.halted = false)
include A h0
theorem next_test (D h) (hv : x.view = []) (hj : x.party ∈ D) (hD : x.task.com.T ≤ #D) (hC : ∀ i ∈ D, i ∉ p.C)
    (hh : ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, Fine ω s (x.task, M) h x.party i k else h i = none) :
    Next Γ H E ω s (s.next n x (.dealt D h)) := by
  refine next_of (.test n D h) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, h0, hv, Bool.false_eq_true, ne_eq, not_true, or_self, if_false]
  refine returns_seq (returns_each (v := fun i => if i ∈ p.C ∩ x.task.com.members then ((h i).map (·.gamma)).getD 0 else 0)
    fun i => ?_) (returns_pure.2 ?_)
  · split
    · exact returns_ask (((h i).map (·.gamma)).getD 0) (returns_pure.2 rfl)
    · exact returns_pure.2 rfl
  rw [if_pos]
  · simp only [State.next, hv, h0]
  refine ⟨hj, hD, fun i => ?_⟩
  have := hh i
  split
  · rename_i hi
    rw [if_pos hi] at this
    obtain ⟨a, k, hk, b, c⟩ := this
    rw [if_neg (hC i hi)] at b
    exact ⟨a, k, hk, by rw [if_neg (hC i hi)]; exact b, c⟩
  · rename_i hi; rwa [if_neg hi] at this
theorem next_sums {v k b} (o) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.sum v k, b)) (ho : o.length = v.length) :
    Next Γ H E ω s (s.next n x (.sums o)) := by
  refine next_of (.sums n o) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, ho, Bool.false_eq_true, if_false, if_true]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem next_coin {k b} (r) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.coin k, b)) :
    Next Γ H E ω s (s.next n x (.coin r)) := by
  refine next_of (.coin n) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_ask r (returns_pure.2 (by simp only [State.next, h0]))
theorem next_vouch {k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.echo k, b)) :
    Next Γ H E ω s (s.say x.party (x.task, M) (.vouch x.view)) := by
  refine next_of (.vouch n) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_pure.2 rfl
theorem next_pass {k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.echo k, b))
    (h1 : (x.party, (x.task, M), .vouch x.view) ∈ s.said) (h2 : x.task.com.T ≤ s.count (x.task, M) (.vouch x.view)) :
    Next Γ H E ω s (s.next n x .echoed) := by
  refine next_of (.pass n) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, h1, h2, Bool.false_eq_true, if_false, and_self, if_true]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem next_message {k b} (msg) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.ask k, b)) :
    Next Γ H E ω s (s.next n x (.message msg)) := by
  refine next_of (.message n msg) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem next_show {v note k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, b)) :
    Next Γ H E ω s ((if b then s.mark (x.task, M) x.view note.length else s).say x.party (x.task, M) (.shares x.view v)) := by
  refine next_of (.release n) (r := v) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  cases b <;> exact returns_pure.2 rfl
/-- A resharing's release: the corrupt newcomers get their slices. -/
theorem next_gift {v k old new} (hk : x.task.kind = .reshare old new) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true)) :
    Next Γ H E ω s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view [])) := by
  refine next_of (.release n) (r := (p.C ∩ new.members).toList.flatMap (slice v)) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  simp only [hk]
  exact returns_pure.2 (by simp only [State.next, State.mark, State.say, h0])
theorem next_tell {v k} (hk : ∀ old new, x.task.kind ≠ .reshare old new) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true)) :
    Next Γ H E ω s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v)) := by
  refine next_of (.release n) (r := v) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  cases e : x.task.kind with
  | reshare old new => exact absurd e (hk old new)
  | _ => exact returns_pure.2 (by simp only [State.next, State.mark, State.say, h0]; rfl)
theorem next_take {v note k b} (P) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, b))
    (hT : Takes s (x.task, M) x.party x.view v P) :
    Next Γ H E ω s (match k (P.map (· 0)) with
      | .store rho t s1 => (s.next n x (.shown (P.map (· 0)))).keep x.party
          (.born x.task.com x.task.rows M (x.view ++ [.shown (P.map (· 0))]) rho t) s1
      | _ => s.next n x (.shown (P.map (· 0)))) := by
  refine next_of (.take n P) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  rw [if_pos ⟨hT.length, hT.cut, hT.own, hT.many⟩]
  refine returns_pure.2 ?_
  cases k (P.map (· 0)) <;> simp only [State.next, State.keep, h0]
end Gyre.Reshare.Witness
