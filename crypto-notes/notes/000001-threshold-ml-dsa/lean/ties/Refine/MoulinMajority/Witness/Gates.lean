import Refine.MoulinMajority.Proof.Coordinator.Reply
import Refine.MoulinMajority.Witness.Room
import MoulinMajority.Witness.OnBytes.MachTSec
import MoulinMajority.Witness.SigningOnBytes.Here
open Refine.Moulin.Coordinator MoulinMajority MoulinMajority.Approvals
/-! # The relay passes the moves of an honest run -/
noncomputable section
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.ByteMove.Run.Gate moulin_majority
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign
open MoulinMajority.Approvals (Path path_bind)

/-- A reply as one string. -/
def framed (a b : Bytes) : Bytes := Rust.le 4 a.length ++ a ++ b
theorem served_zero : ∀ k m i, k ≤ m → Served 0 k m i
  | 0, _, _, _ => trivial
  | k + 1, m, i, u => by
    have e : ∃ l, Stream.kept 0 m i = (0, 0) :: l := by
      have z (a n) : integer (Stream.read 0 a n) = 0 := by
        rw [show Stream.read 0 a n = zeros n from mach_read_zero a n]
        induction n with
        | zero => rfl
        | succ n ih => simp only [zeros, List.replicate_succ, integer, List.foldr_cons] at ih ⊢; rw [ih]; rfl
      simp only [Stream.kept, z, Nat.zero_mod]
      rw [show 2 ^ 22 + 1024 = 2 ^ 22 + 1023 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simp; omega)]
      exact ⟨_, rfl⟩
    obtain ⟨l, e⟩ := e
    exact ⟨⟨_, by rw [e]; rfl, by decide⟩, served_zero k _ _ (by omega)⟩
theorem short_of_cut {l : Link Tri} (ok : RoundOk l) (sh : Coordinator.Short l) {a b x} (hc : l.cut a b = some x) :
    a.length < 2 ^ 32 ∧ b.length ≤ 2 ^ 56 := by
  obtain ⟨C, Q, -, -, rfl, rfl, f⟩ := split_cut ok hc
  have sz {φ : MoulinMajority.Field Tri → List (Form × ℕ)} {R : MoulinMajority.Field Tri → List Bytes} (h : ∀ f ∈ l.fields, List.Forall₂ FitsPiece (φ f) (R f)) :
      (l.fields.flatMap fun f => (R f).flatten).length = sizeOf' (l.fields.map φ).flatten := by
    rw [sizeOf_flatten, List.length_flatMap, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun f m => size_flatten (h f m))
  exact ⟨(sz fun x m => (f x m).1).trans_lt (List.flatMap_def ▸ sh), (sz fun x m => (f x m).2).trans_le (size_flat ok fun x m => size_private ok m _)⟩

theorem repliesTo_reply (log : Log Tri) (c c' a b y) (u : a.length < 2 ^ 32) :
    Log.repliesTo (⟨.reply c' (framed a b), y⟩ :: log) c = log.repliesTo c ++ if c' = c then [((a, b), y)] else [] := by
  have un : unframe (framed a b) = (a, b) := unframe_le u
  by_cases e : c' = c <;> simp [Log.repliesTo, e, un]

/-- The state of the relay, and the moves so far. -/
structure Rl where (t : Count × List (Seen Tri)) (log : Log Tri) (w : World Tri)
variable {o : Oracles} {h : Bytes → Dig} {L : Low2 Run.Below o h} (X : Tables) (Ready : sign.Batch → Here Tri → OutputShares → ReadyBatch → Prop)
  (Signs : Here Tri → OutputShares → ReadyBatch → sign.Signing → Stage Tri (Last Bool) → Prop)
/-- The code's world has made the moves of the log, and keeps step with the relay and the game on bytes. -/
def Rch (d : Rl) (z : Sign.Z) : Prop := ∃ n, Plays kit X d.log d.w ∧ Tied kit X Ready Signs n d.w d.t ((z.1, z.2.1), z.2.2)
/-- The move x leads from d to d'. -/
def Moved (d d' : Rl) (x : Call Tri) : Prop := ∃ u, d'.log = ⟨x, (World.move kit X u x d.w).1⟩ :: d.log ∧ d'.w = (World.move kit X u x d.w).2
/-- The log has at most n moves, and each request for an online phase meets R. -/
def Tally (R : Bytes → Prop) (n : ℕ) (log : Log Tri) : Prop := log.length ≤ n ∧ ∀ c r y, ⟨.sign c r, y⟩ ∈ log → R r
theorem Moved.tally {X d d' x R n m} (h : Moved X d d' x) (t : Tally R n d.log) (hx : ∀ c r, x = .sign c r → R r) (hm : n < m := by omega) :
    Tally R m d'.log := by
  obtain ⟨u, e, -⟩ := h
  rw [e]
  exact ⟨by have := t.1; simp only [List.length_cons]; omega, fun c r y m => (List.mem_cons.1 m).elim (fun v => hx c r (Sigma.mk.inj v).1.symm) (t.2 c r y)⟩
variable (L) in
structure Fit' : Prop where
  (env : Env kit X Ready Signs 0) (sd : Run.OnBytes.Sound (Fed.tab kit (fun _ _ => pure true) X) L.toLow) (core : ∀ m, L.core m = m.1.2)
variable {X Ready Signs} (F : Fit' L X Ready Signs) {d : Rl} {w : Wires Tri} {m : Run.Below}
theorem hedge_mk (z : Sign.Z) (y n) : ∃ m', Mk o h (Mv L) (.hedge y n) z (some []) (z.1, m') ∧ L.core m' = L.core z.2 ∧ L.Keeps 0 z.2 m' :=
  let ⟨_, m', a, b, c, e, _⟩ := L.sec (.hedge y n) rfl z.2 nofun; ⟨m', ⟨fun _ => trivial, _, _, a, rfl, rfl⟩, b, c, e⟩
theorem audit_mk (z : Sign.Z) (y) : ∃ m', Mk o h (Mv L) (.fn (.g (label "audit") y)) z 0 (z.1, m') ∧ L.core m' = L.core z.2 ∧ L.Keeps 0 z.2 m' := by
  obtain ⟨v, m', a, b, c, e, n⟩ := L.sec (.ask (.g (label "audit") y)) rfl z.2 nofun
  obtain rfl : v = 0 := n rfl
  have ne : label "audit" ≠ label "tie" := by decide +kernel
  have q : callFun (G := Tri) (.g (label "audit") y) = .ask (.sec (.ask (.g (label "audit") y))) .ret :=
    congrArg (Prog.ask _) (funext fun _ => dif_neg fun c => ne c.1)
  refine ⟨m', ⟨?_, ?_⟩, b, c, e⟩
  · show Run.OnBytes.Still ((·, z.1) <$> callFun _); rw [q]; exact fun _ => trivial
  · show Approvals.Path L.act ((·, z.1) <$> callFun _) _ _ _; rw [q]; exact ⟨_, _, a, rfl, rfl⟩
theorem keeps_trans {a b c} (u : L.Keeps 0 a b) (v : L.Keeps 0 b c) : L.Keeps 0 a c := ⟨u.1.trans v.1, u.2.trans v.2⟩
include F
theorem Rch.step {z z' : Sign.Z} (r : Rch X Ready Signs d z) (x : Call Tri) (room : Roomy X ((z.1, z.2.1), z.2.2) x) {y t'}
    (P : Approvals.Path (Mk o h (Mv L)) (relayed kit x d.t) z (y, t') z') :
    ∃ W, Rch X Ready Signs ⟨t', ⟨x, y⟩ :: d.log, W⟩ z' ∧ Moved X d ⟨t', ⟨x, y⟩ :: d.log, W⟩ x := by
  obtain ⟨n, p, T⟩ := r
  obtain ⟨u, n', rfl, T'⟩ := T.follows F.env x room (path_real F.sd P)
  exact ⟨_, ⟨n', p.step x u, T'⟩, u, rfl, rfl⟩
theorem gate_committee {data z'} (r : Rch X Ready Signs d (w, m)) (mv : L.Makes (.committee 0 data) (w, m) (some []) z') :
    ∃ d', Rch X Ready Signs d' z' ∧ Moved X d d' (.committee 0 data) ∧ d'.t = d.t ∧ ∀ c, d'.log.repliesTo c = d.log.repliesTo c :=
  let ⟨_, a, b⟩ := r.step F (.committee 0 data) trivial (y := some []) (t' := d.t) (by
    simp only [relayed]; rw [if_pos (by rw [Witness.trio_on_zero]; exact ⟨⟨0, by decide⟩, mem_univ _⟩)]; exact ⟨_, _, mv_of L mv, rfl, rfl⟩)
  ⟨_, a, b, rfl, fun _ => rfl⟩
theorem gate_start {j task} (r : Rch X Ready Signs d (w, m)) (room : Free X ((w, m.1), m.2) j task) (ad : d.t.1.Admits kit j task) :
    ∃ m₁, L.core m₁ = L.core m ∧ L.Keeps 0 m m₁ ∧ ∀ b z', L.Makes (.start j task) (w, m₁) (some b) z' → ∃ d', Rch X Ready Signs d' z' ∧ Moved X d d' (.start j task) ∧
      d'.t = (d.t.1.after j task, d.t.2 ++ [{ party := j, task := task, online := false }]) ∧ d'.log = ⟨.start j task, some b⟩ :: d.log := by
  obtain ⟨m₁, a, b, c⟩ := hedge_mk (L := L) (w, m) [] (if Keying task then 0 else 2)
  refine ⟨m₁, b, c, fun y z' mv => (r.step F (.start j task) room (y := some y) ?_).elim fun _ v => ⟨_, v.1, v.2, rfl, rfl⟩⟩
  obtain ⟨⟨n, l⟩, log, W⟩ := d
  simp only [relayed]; rw [if_pos ad]; exact ⟨_, _, a, _, _, mv_of L mv, rfl, rfl⟩
theorem gate_sign {c e request} (r : Rch X Ready Signs d (w, m)) (room : (L.core m).2.attemptsSpent + (part request 1).length ≤ 32) (he : d.t.2[c]? = some e) (nd : e.dropped = false)
    (len : request.length < 2 ^ 60) (first : (part request 2).take 1 ≠ [255]) :
    ∃ m₁, L.core m₁ = L.core m ∧ ∀ b z', L.Makes (.sign c request) (w, m₁) (some b) z' → ∃ d', Rch X Ready Signs d' z' ∧ Moved X d d' (.sign c request) ∧
      d'.t.2 = d.t.2 ++ [{ e with online := true }] ∧ d'.log = ⟨.sign c request, some b⟩ :: d.log := by
  obtain ⟨m₁, a, b, -⟩ := hedge_mk (L := L) (w, m) [] 3
  refine ⟨m₁, b, fun y z' mv => (r.step F (.sign c request) (by rw [F.core] at room; exact le_trans (Nat.add_le_add_left (min_le_right ..) _) room) (y := some y)
    (t' := (d.t.1, d.t.2 ++ [{ e with online := true }])) ?_).elim fun _ v => ⟨_, v.1, v.2, rfl, rfl⟩⟩
  obtain ⟨⟨n, l⟩, log, W⟩ := d
  simp only [relayed]; rw [if_pos ⟨len, by simp [show l[c]? = _ from he, nd], first⟩, show l[c]? = _ from he]
  exact ⟨_, _, a, _, _, ⟨still_wave .., mv⟩, rfl, rfl⟩
/-- A reply passes if the session has its identifier, or gets one that no other session of the party has. -/
theorem gate_reply {c e a b id} (r : Rch X Ready Signs d (w, m)) (he : d.t.2[c]? = some e) (nd : e.dropped = false)
    (len : a.length < 2 ^ 32 ∧ b.length ≤ 2 ^ 56) (hid : e.id.getD (List.ofFn (h (sessionInput e.task (framed a b)))) = id)
    (new : e.id = none → ∀ e' ∈ d.t.2, e'.party = e.party → e'.id ≠ some id) (plain : part e.task 1 ≠ [4]) :
    ∃ m₁, L.core m₁ = L.core m ∧ L.Keeps 0 m m₁ ∧ ∀ y z', L.Makes (.reply c a b) (w, m₁) (some y) z' → ∃ d', Rch X Ready Signs d' z' ∧ Moved X d d' (.reply c (framed a b)) ∧
      (d'.t.2 = d.t.2.set c { e with replies := e.replies + 1, id := id } ∧ d'.log = ⟨.reply c (framed a b), some y⟩ :: d.log ∨
        Keying e.task ∧ y.length = 1) := by
  have un : unframe (framed a b) = (a, b) := unframe_le len.1
  obtain ⟨m₀, s₀, c₀, k₀⟩ : ∃ m₀, Approvals.Path (Mk o h (Mv L)) (if e.replies = 2 ∧ ¬ e.online ∧ ¬ Keying e.task then
      (fun s => decide (Served s ((part e.task 2).headD 0).val (((part e.task 2).headD 0).val + ((part e.task 2).headD 0).val) 0)) <$>
        (call (ByteMove.fn (.g (label "audit") (encode [id, a.drop (a.length - 64)]))) : Prog (ByteMove Tri) ByteMove.Reply MoulinMajority.Stream) else pure true)
      (w, m) true (w, m₀) ∧ L.core m₀ = L.core m ∧ L.Keeps 0 m m₀ := by
    split_ifs
    · obtain ⟨m₀, u, v⟩ := audit_mk (L := L) (w, m) (encode [id, a.drop (a.length - 64)])
      exact ⟨m₀, ⟨_, _, u, (decide_eq_true (served_zero _ _ _ (by omega))).symm, rfl⟩, v⟩
    · exact ⟨m, ⟨rfl, rfl⟩, rfl, le_rfl, le_rfl⟩
  obtain ⟨m₁, s₁, c₁, k₁⟩ := hedge_mk (L := L) (w, m₀) [] 3
  refine ⟨m₁, c₁.trans c₀, keeps_trans k₀ k₁, fun y z' mv => ?_⟩
  let shown : Option Bytes := if Keying e.task ∧ y.length = 1 then none else some y
  have P : Approvals.Path (Mk o h (Mv L)) (relayed kit (.reply c (framed a b)) d.t) (w, m)
      (shown, d.t.1, if shown.isSome then d.t.2.set c { e with replies := e.replies + 1, id := id } else d.t.2) z' := by
    obtain ⟨⟨n, l⟩, log, W⟩ := d
    have ly : (framed a b).length < 2 ^ 60 := by simp [framed, Rust.le_length]; omega
    generalize framed a b = y' at *
    obtain ⟨rfl, rfl⟩ : a = (unframe y').1 ∧ b = (unframe y').2 := by rw [un]; exact ⟨rfl, rfl⟩
    simp only [relayed, show l[c]? = _ from he, if_neg plain]
    rw [if_pos ⟨ly, by simp [nd]⟩]
    refine path_bind.2 ⟨id, (w, m), ?_, ?_⟩
    · revert hid; cases e.id
      exacts [fun hid => ⟨_, _, mk_hash.2 ⟨rfl, rfl⟩, hid.symm, rfl⟩, fun hid => ⟨hid.symm, rfl⟩]
    rw [if_neg fun ⟨u, e', v, p, q⟩ => new u e' v p q]
    refine path_bind.2 ⟨true, _, s₀, path_bind.2 ⟨_, _, ⟨_, _, s₁, rfl, rfl⟩, path_bind.2 ⟨_, _, ⟨_, _, mv_of L mv, rfl, rfl⟩, ?_, rfl⟩⟩⟩
    simp only [shown, nd, Option.any_some, decide_eq_true_eq, not_true, false_and, if_false, Bool.not_true]
  obtain ⟨W, a', b'⟩ := r.step F (.reply ..) trivial P
  refine ⟨_, a', b', ?_⟩
  by_cases k : Keying e.task ∧ y.length = 1
  · exact .inr k
  · exact .inl ⟨by simp [shown, k], by simp only [shown, if_neg k]⟩
end Refine.Moulin.Honest
