import Refine.MoulinMajorityFull.RelayCost.Statement
import Refine.MoulinMajorityFull.Solvers.Proof.Shape
/-! # The relay draws nothing, and each move adds at most one entry to each of its lists -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.Cost
open Classical Common Common.Hop
variable {G : Setup} {Q β γ : Type} {R : Q → Type} {k : Kit G} {N n : ℕ} {s : St G} {h : Party G} {p : Proc G}

theorem noDraw_bind {a : Prog Q R β} {f : β → Prog Q R γ} (u : NoDraw a) (v : ∀ b, NoDraw (f b)) : NoDraw (a.bind f) := by
  induction a with
  | ret b => exact v b
  | draw _ _ _ => exact u.elim
  | ask x g ih => exact fun r => ih r (u r)
theorem reads_noDraw (p : Proc G) (m : Bytes) : NoDraw (p.withdrawReads m) := by
  refine noDraw_bind ?_ fun _ => trivial
  induction p.names with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact fun _ => noDraw_bind (a := List.mapM _ l) ih fun _ => trivial
theorem leaves_any {a : Prog Q R β} {f : β → Prog Q R γ} {P : γ → Prop} (v : ∀ b, Leaves P (f b)) : Leaves P (a.bind f) := by
  induction a with
  | ret b => exact v b
  | draw _ _ ih => exact ih
  | ask x g ih => exact ih
theorem noDraw_ask {x : Q} {g : R x → Prog Q R β} (u : ∀ r, NoDraw (g r)) : NoDraw (.ask x g) := u
theorem noDraw_ret {b : β} : NoDraw (.ret b : Prog Q R β) := trivial
set_option maxHeartbeats 1000000 in
theorem host_noDraw (x : Move G) (s : St G) : NoDraw (St.host k N x s) := by
  cases x <;>
  simp only [St.host, St.ask, St.start, St.sign, St.step, St.disclose, St.finish, Proc.word, Proc.approveKey, Proc.approve,
    Proc.vouch, Proc.reshare, passing, fileIn, RunOf.digest, keyHashing, certRead, approvalRead, real, below, saying, hashing,
    Law.map_eq, bind, pure, Prog.bind] <;>
  repeat (first
    | exact noDraw_ret
    | (refine noDraw_ask fun _ => ?_)
    | split
    | simp only [Prog.bind]
    | rw [prog_bind_assoc]
    | refine noDraw_bind (reads_noDraw _ _) fun _ => ?_)

theorem assoc_le {κ ν : Type} {l : List (κ × ν)} (u : l.length ≤ n) (a b) : (assoc l a b).length ≤ n + 1 :=
  Nat.succ_le_succ ((List.length_filter_le ..).trans u)
theorem up (u : p.Within n) : p.Within (n + 1) :=
  ⟨u.1.trans n.le_succ, u.2.1.trans n.le_succ, u.2.2.1.trans n.le_succ, u.2.2.2.1.trans n.le_succ, u.2.2.2.2.trans n.le_succ⟩
theorem up' (u : s.Within n) : s.Within (n + 1) := ⟨u.1.trans n.le_succ, u.2.1.trans n.le_succ, fun h p e => up (u.2.2 h p e)⟩
theorem put (u : s.Within n) (v : p.Within n) : (s.put h p).Within n := ⟨u.1, u.2.1, fun j q e => by
  by_cases c : j = h
  · subst c; simp only [St.put, Function.update_self, Option.mem_def, Option.some.injEq] at e; exact e ▸ v
  · exact u.2.2 j q (by simpa only [St.put, Function.update_of_ne c] using e)⟩
theorem dropOwner (u : p.Within n) (o) : (p.dropOwner o).Within n :=
  ⟨u.1, u.2.1, u.2.2.1, (List.length_filter_le ..).trans u.2.2.2.1, (List.length_filter_le ..).trans u.2.2.2.2⟩
theorem takeBack (u : p.Within n) (m) : (p.takeBack m).Within n :=
  ⟨(List.length_filter_le ..).trans u.1, u.2.1, u.2.2.1, (List.length_filter_le ..).trans u.2.2.2.1, u.2.2.2.2⟩
theorem runs (u : p.Within n) {l} (v : l.length ≤ n + 1) : ({ p with runs := l } : Proc G).Within (n + 1) :=
  ⟨(up u).1, (up u).2.1, (up u).2.2.1, v, (up u).2.2.2.2⟩
theorem spend (u : p.Within n) (new x r m) : ({ p.spend new x with runs := r :: p.runs, started := m } : Proc G).Within (n + 1) := by
  have v := up u; have w := Nat.succ_le_succ u.2.2.2.1
  unfold Proc.spend; split_ifs
  · exact ⟨v.1, v.2.1, v.2.2.1, w, v.2.2.2.2⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, w, v.2.2.2.2⟩
  · refine ⟨v.1, v.2.1, ?_, w, v.2.2.2.2⟩
    dsimp only; cases p.joining.lookup (x.keyShare, x.new); exacts [v.2.2.1, assoc_le u.2.2.1 _ _]
  · exact ⟨v.1, assoc_le u.2.1 _ _, v.2.2.1, w, v.2.2.2.2⟩
theorem ite_within {c : Prop} [Decidable c] {a b : Shown × St G} (u : a.2.Within n) (v : b.2.Within n) : (if c then a else b).2.Within n := by
  split_ifs <;> assumption
theorem after (u : s.Within n) (v : p.Within n) (f m r key c d y) : (s.after h p f m r key c d y).2.Within (n + 1) := by
  have a := put (h := h) (up' u) (up (dropOwner v r.owner))
  have b := put (h := h) (up' u) (runs v ((List.length_filter_le _ p.runs).trans (up v).2.2.2.1 : (drop' p.runs m).length ≤ _))
  have c (r') := put (h := h) (up' u) (runs v (assoc_le v.2.2.2.1 m r'))
  have u' (e) : ({ s with stored := e :: s.stored } : St G).Within (n + 1) := ⟨(up' u).1, Nat.succ_le_succ u.2.1, (up' u).2.2⟩
  cases y
  · exact a
  unfold St.after
  dsimp only
  repeat' first
    | exact a | exact b | exact c _ | exact put (u' _) (runs v (assoc_le v.2.2.2.1 _ _)) | exact put (u' _) (up (dropOwner v _))
    | exact put (up' u) ⟨(up v).1, (up v).2.1, (up v).2.2.1, Nat.zero_le _, Nat.zero_le _⟩
    | exact put (up' u) ⟨(up v).1, (up v).2.1, (up v).2.2.1, (List.length_filter_le ..).trans (up v).2.2.2.1, Nat.succ_le_succ v.2.2.2.2⟩
    | refine ite_within ?_ ?_
theorem leaves_ask {x : Q} {g : R x → Prog Q R β} {P} (u : ∀ r, Leaves P (g r)) : Leaves P (.ask x g) := u
theorem leaves_ret {b : β} {P : β → Prop} (u : P b) : Leaves P (.ret b : Prog Q R β) := u
theorem word (v : p.Within n) (f x) : Leaves (·.2.Within (n + 1)) (p.word k h f x) := by
  have a := up v
  have b (e) : ({ p with approved := e :: p.approved } : Proc G).Within (n + 1) := ⟨Nat.succ_le_succ v.1, a.2⟩
  cases x <;>
  simp only [Proc.word, Proc.approveKey, Proc.approve, Proc.vouch, Proc.reshare, passing, fileIn, keyHashing, certRead, approvalRead, real,
    below, saying, hashing, Law.map_eq, bind, pure, Prog.bind] <;>
  repeat (first
    | exact leaves_ret a | exact leaves_ret (b _) | exact leaves_ret (up (takeBack v _))
    | exact leaves_ret ⟨a.1, a.2.1, assoc_le v.2.2.1 _ _, a.2.2.2⟩ | exact leaves_ret ⟨a.1, assoc_le v.2.1 _ _, a.2.2⟩
    | (refine leaves_ask fun _ => ?_)
    | split
    | simp only [Prog.bind]
    | rw [prog_bind_assoc]
    | refine leaves_any fun _ => ?_)
theorem host_within (u : s.Within n) (x : Move G) : Leaves (·.2.Within (n + 1)) (St.host k N x s) := by
  have a := up' u
  cases x
  case ora | fn => exact fun _ => a
  case committee ρ d => exact fun | none => a | some _ => fun _ => ⟨Nat.succ_le_succ u.1, a.2⟩
  case spawn =>
    simp only [St.host]; split_ifs
    exacts [fun _ => put a ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, a]
  case ask h x f c =>
    simp only [St.host, St.ask]
    split
    · exact a
    next p e =>
    split_ifs
    swap; · exact a
    have v : ({ p with calls := p.calls + 1 } : Proc G).Within n := u.2.2 h p e
    have u := put (h := h) u v
    have a := up' u
    have w (x) := Approvals.Join.leaves_then (f := fun y : Bool × Proc G => .ret (Shown.word y.1, (s.put h { p with calls := p.calls + 1 }).put h y.2)) (P' := fun r : Shown × St G => r.2.Within (n + 1))
      (word (k := k) (h := h) v f x) fun _ z => put a z
    cases x <;>
    simp only [St.start, St.sign, St.step, St.disclose, St.finish, RunOf.digest, keyHashing, certRead, approvalRead, real, below, hashing,
      Law.map_eq, bind, pure, Prog.bind] <;>
    repeat (first
      | exact w _ | exact leaves_ret a | exact leaves_ret (put a (up (dropOwner v _))) | exact leaves_ret (after u v ..)
      | exact leaves_ret (put a (spend v ..)) | exact leaves_ret (put a (runs v (Nat.succ_le_succ v.2.2.2.1)))
      | (refine leaves_ask fun _ => ?_)
      | split
      | simp only [Prog.bind]
      | rw [prog_bind_assoc])
theorem reads_calls (v : p.Within n) (m : Bytes) : Law.Calls (fun _ => true) (p.withdrawReads m) n :=
  calls_le (m := 0) (calls_mapM (fun n => approvalRead_calls _ n m) _) (fun _ => trivial) (by
    have : p.names.length ≤ n := (List.length_take_le' ..).trans ((List.dedup_sublist _).length_le.trans (by simpa using v.1))
    omega)
set_option maxHeartbeats 1000000 in
theorem host_calls_within (u : s.Within n) (x : Move G) : Law.Calls (fun _ => true) (St.host k N x s) (n + 8) := by
  have v (h p) (e : s.procs h = some p) (m) := reads_calls (p := { p with calls := p.calls + 1 }) (u.2.2 h p e) m
  cases x <;>
  simp only [St.host, St.ask, St.start, St.sign, St.step, St.disclose, St.finish, Proc.word, Proc.approveKey, Proc.approve,
    Proc.vouch, Proc.reshare, passing, fileIn, RunOf.digest, keyHashing, certRead, approvalRead, real, below, saying, hashing,
    Law.map_eq, bind, pure, Prog.bind] <;>
  repeat (first
    | exact calls_ret
    | (apply calls_ask; intro _)
    | split
    | simp only [Prog.bind]
    | rw [prog_bind_assoc]
    | (refine calls_le (m := 7) (v _ _ ‹_› _) (fun _ => ?_) (by omega)))
theorem relay_cost : RelayCost := fun G k N => by
  refine ⟨fun α β fin => ⟨inferInstanceAs (IsEmpty Empty), fun _ => rfl, fun hf A M hA =>
      ⟨(tools.owns _ _ _ _ _ _ _ _ (relay k N fin) Move.isOra _ A M hA).2.2 _ _ (Nat.mul_le_mul_right _ (by norm_num))
        ((tools.owns _ _ _ _ _ _ _ _ (relay k N fin) Move.isOra _ A M hA).1 _ _ (Solvers.steps hf _)), ((relay_costs k N fin hf).2 A M hA).2⟩⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun x s => ⟨host_noDraw x s, host_calls k N x s, host_msgs k N x s, fun n u => ⟨host_calls_within u x, host_within u x⟩⟩,
    fun o s => by rcases o with ((_ | _ | _ | _) | c | t) <;> exact ⟨_, rfl⟩, fun k' a b c => ?_⟩
  obtain ⟨⟨_, _, _, key, _⟩, host, m⟩ := k
  obtain ⟨⟨_, _, _, key', _⟩, host', m'⟩ := k'
  cases a; cases b; cases c
  funext x s; cases x <;> rfl
end Refine.MoulinMajorityFull.Cost
