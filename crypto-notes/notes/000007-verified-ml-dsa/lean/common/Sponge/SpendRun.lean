import Sponge.SpendStatic
import Sponge.Transfer
import Processor.JoinOpen
import Processor.JoinTime
/-! The calls of the permutation that a run of the machine needs, read from its events. -/
namespace MlDsa.Sponge
open Skel Lang Processor
variable {L : Nat}

theorem price_cons (x : Ev) (t : List Ev) : price (x :: t) = price [x] + price t := price_append [x] t
theorem price_feed (T : Tr) (t : List Ev) : price (T.feed t).1 ≤ price t := by
  induction T generalizing t with
  | done => rw [feed_done]; exact Nat.zero_le _
  | put l k ih => rw [feed_put, price_cons]; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (ih t)
  | get k ih =>
    cases t with
    | nil => exact Nat.le_refl _
    | cons x t =>
      rcases leak_or x with ⟨l, rfl⟩ | h
      · rw [feed_leak, price_cons]; exact Nat.le_trans (ih _ t) (Nat.le_add_left ..)
      · rw [feed_mark _ h, price_cons, price_cons x t]; exact Nat.add_le_add_left (ih _ t) _
theorem hash_feed (T : Tr) (t : List Ev) {d l n} (h : Ev.hash d l n ∈ (T.feed t).1) : Ev.hash d l n ∈ t := by
  induction T generalizing t with
  | done => rw [feed_done] at h; cases h
  | put u k ih =>
    rw [feed_put] at h
    exact (List.mem_cons.1 h).elim nofun (ih t)
  | get k ih =>
    cases t with
    | nil => exact h
    | cons x t =>
      rcases leak_or x with ⟨u, rfl⟩ | hx
      · rw [feed_leak] at h; exact List.mem_cons_of_mem _ (ih _ t h)
      · rw [feed_mark _ hx] at h
        exact (List.mem_cons.1 h).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih _ t m)
theorem brief_feed (T : Tr) {t : List Ev} (h : Brief L t) : Brief L (T.feed t).1 := h.sub fun _ _ _ => hash_feed T t
theorem read_bytes {c : Call} {s : State} {f g : Nat → Nat} : ∀ {l : List Nat} {ps : List Bytes},
    l.mapM (fun j => c.read s (f j) (g j)) = some ps → IsBytes ps.flatten
  | [], _, e => by cases e; exact nofun
  | j :: l, _, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨b, e1, bs, e2, e3⟩ := e
    cases e3
    unfold Call.read at e1
    split at e1 <;> cases e1
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact BitVec.isLt _
    · exact read_bytes e2 x h
theorem hash_eq {c : Call} {O : Oracle} {s : State} (d : Dom) (k : Nat) : Id.run (c.hash (m := Id) O d k s).run =
    let fp := val s c.T.fp
    let x (j : Nat) := load s.mem (fp + 8 + 8 * j) 8
    (do
      let parts ← (List.range k).mapM fun j => c.read s (x (2 * j)) (x (2 * j + 1))
      guard (inside [(c.P.work, c.work)] fp (24 + 16 * k) ∧ inside c.rights.write (x (2 * k)) (x (2 * k + 1)))
      let t ← c.leave s (c.T.sp :: c.T.fp :: c.T.kept) fun a => fp ≤ a ∧ a < c.P.work + c.work
      pure ([.leak (s.rip.toNat :: t.rip.toNat :: fp :: val s c.T.sp :: load s.mem fp 8 :: (List.range (2 * k + 2)).map x),
        .hash d (parts.map (·.length)) (x (2 * k + 1))],
        { t with mem := Machine.splice t.mem (x (2 * k)) (xof (m := Id) O d parts.flatten (x (2 * k + 1))) }) : Option _) := by
  unfold Call.hash
  dsimp only
  generalize ((List.range k).mapM fun j => c.read s _ _ : Option _) = A
  generalize c.leave s _ _ = B
  by_cases g : inside [(c.P.work, c.work)] (val s c.T.fp) (24 + 16 * k) = true ∧
      inside c.rights.write (load s.mem (val s c.T.fp + 8 + 8 * (2 * k)) 8) (load s.mem (val s c.T.fp + 8 + 8 * (2 * k + 1)) 8) = true
  · simp only [guard, if_pos g]; cases A <;> cases B <;> rfl
  · simp only [guard, if_neg g]; cases A <;> rfl
theorem hash_spends (c : Call) (O : Oracle) (d k s) {l t} (e : Id.run (c.hash (m := Id) O d k s).run = some (l, t)) (hb : Brief L l) :
    Spends (Within (depth L)) O (fun _ => True) (c.hash (fun q => (Prog.ask q .ret : Orc Chunk)) d k s).run [] (price l) := by
  simp only [hash_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨parts, e1, _, e2, u, e3, e4⟩ := e
  have g := e2
  unfold guard at g
  split at g
  case isFalse => cases g
  rename_i g'
  rw [← (Prod.mk.inj (Option.some.inj e4)).1] at hb ⊢
  have sh := hb _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← List.length_flatten] at sh
  unfold Call.hash
  simp only [e1, e3, guard, if_pos g']
  generalize load s.mem (val s c.T.fp + 8 + 8 * (2 * k + 1)) 8 = n at sh ⊢
  show Spends (Within (depth L)) O _ (Prog.bind (Prog.bind (hash d parts.flatten n) fun y => .ret (some y)) _) [] _
  refine Spends.mono (Spends.bind (m := 0) (P := fun _ => True) (Spends.bind (m := 0) ((spends_hash O d (short_of (read_bytes e1) sh.1) n).within ⟨_, Lang.hash_gives ..⟩ sh.2)
    fun _ _ => .ret trivial 0) fun o _ => ?_) ?_ fun _ h => h
  · cases o <;> exact .ret trivial 0
  · simp [price, List.length_flatten]
theorem run_spends (c : Call) (O : Oracle) (n : Nat) (s : State) (hn : Ev.fault ∉ Id.run (c.run (m := Id) O n s)) (hB : Brief L (Id.run (c.run (m := Id) O n s))) :
    Spends (Within (depth L)) O (· = Id.run (c.run (m := Id) O n s)) (c.run (fun q => (Prog.ask q .ret : Orc Chunk)) n s) [] (price (Id.run (c.run (m := Id) O n s))) := by
  refine Spends.gives (P := fun _ => True) (run_gives O c n s) ?_ rfl
  induction n generalizing s with
  | zero => exact .ret trivial _
  | succ n ih =>
    rw [show Id.run (c.run (m := Id) O (n + 1) s) = _ from Call.run_move n] at hn hB ⊢
    rw [Call.run.eq_2 (ask := fun q => (Prog.ask q .ret : Orc Chunk))]
    split
    · exact .ret trivial _
    · rename_i hb
      simp only [if_neg hb] at hn hB
      rcases e : c.move O s with _ | ⟨l, t⟩ <;> rw [e] at hn hB
      · exact absurd List.mem_cons_self hn
      have rest : Spends (Within (depth L)) O (fun _ => True) ((c.run (fun q => (Prog.ask q .ret : Orc Chunk)) n t).bind fun v => .ret (l ++ v)) []
          (price (Id.run (c.run (m := Id) O n t))) :=
        (ih t (fun m => hn (List.mem_append_right _ m)) (hB.sub fun _ _ _ => List.mem_append_right _)).bind (m := 0) fun _ _ => .ret trivial 0
      have rest' := rest.mono (Nat.le_add_left _ (price l)) fun _ h => h
      simp only [price_append]
      unfold Call.move at e
      split
      · rename_i h; simp only [h] at e; rw [e]; exact rest'
      · rename_i h h'
        simp only [h, h'] at e
        split
        · rename_i j
          rw [if_pos j] at e
          refine ((hash_spends c O _ _ s e (hB.sub fun _ _ _ => List.mem_append_left _)).gives (P' := (· = some (l, t))) (hash_gives O c ..) e).bind fun _ a => ?_
          subst a; exact rest
        · rename_i j; rw [if_neg j] at e; rw [e]; exact rest'
      · rename_i h h'; simp only [h, h'] at e; rw [e]; exact rest'
/-- One call of a binary that carries out its program. -/
theorem events_spends {ε : Type} {B : Binary ε} {code : ε → Proc} {F : Trs ε} (h : Ends.Implements B code F) {H : Shell ε} (hH : H.Ok B code)
    (O : Oracle) (e : ε) {ins : List Bytes} (hs : ∀ v ∈ ins, Small v) (hn : Ev.fault ∉ trace O (code e) ins)
    (hb : Brief L (trace O (code e) ins)) : Spends (Within (depth L)) O (fun u => noLeak u = marks O (code e) ins) ((H.call B code e ins).program (H.start e ins)) [] (price (trace O (code e) ins)) := by
  cases hf : (code e).head.fits 0 (ins.map (·.length))
  · exact absurd (by rw [trace_of_not_fits O _ _ hf]; exact List.mem_cons_self) hn
  obtain ⟨u, r, k⟩ := h e _ _ _ _ O (hH e _ hs hf) hn
  have g := run_spends (L := L) (H.call B code e ins) O (Classical.choose (enough (H.call B code e ins) (H.start e ins))) (H.start e ins)
  rw [Classical.choose_spec (enough (H.call B code e ins) (H.start e ins)) O u r] at g
  refine (g (fun m => hn ?_) (k.2 ▸ brief_feed _ hb)).mono (k.2 ▸ price_feed ..) fun _ a => a ▸ k.1
  have : Ev.fault ∈ marks O (code e) ins := k.1 ▸ List.mem_filter.2 ⟨m, rfl⟩
  exact (List.mem_filter.1 this).1
end MlDsa.Sponge
