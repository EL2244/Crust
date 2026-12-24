import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresInner
/-! # The steps of a machine in the run that stores -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {S : Plot} {j : Sit} {n : ℕ} {m : Memory Tri} {a : (x : Wish Tri) → x.Ans}

theorem Holds.shows (h : Holds S n j m) : m.batch.isSome ∧ (∀ p : Proc Tri, p.memory = m → p.waits) ∧ lastEntry j m = (S.B n j).entry j ∧
    (faceOf m 0).task = tK ∧ (faceOf m 0).past.length = n ∧ ∀ r ∈ (faceOf m 0).past, r.request.1 = [] := by
  unfold Holds at h
  split_ifs at h with c
  · obtain ⟨b, s, k, rfl, fl, -⟩ := h
    refine ⟨rfl, fun p e => by simp [Proc.waits, e, fl.wait], by simp [lastEntry, fl.head], ?_⟩
    simp only [faceOf, if_true, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
  · obtain ⟨b, s, k, bt, ph, fl, -⟩ := h
    rw [show 23 + (n - 23) = n by omega] at fl
    refine ⟨bt, fun p e => by simp [Proc.waits, e, ph, fl.wait], by simp [lastEntry, ph, fl.head], ?_⟩
    simp only [faceOf, ph, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
variable (S) in
/-- The seat of party j after n replies. -/
structure Sits (n : ℕ) (j : Sit) (x : Seat Tri) : Prop where
  (task : x.proc.t = tK) (live : x.proc.live = true) (rid : x.proc.rid = 0) (th : x.proc.th = 0) (age : x.proc.age = n)
  (fresh : n = 0 → x.proc.memory = {} ∧ x.proc.nonce = 0 ∧ x.proc.past = []) (later : 1 ≤ n → x.proc.past.length + 1 = n ∧ Holds S n j x.proc.memory)
theorem eval_old (κ : Ring Tri) (x : Want Tri) : eval a (old κ (want x)) = a (.old κ x) := rfl
theorem ev_ite {α β : Type} {c : Prop} {d : Decidable c} {p q : Acts Tri α} {f : α → Acts Tri β} {v} (h : eval a (@ite _ c d p q) = v) :
    eval a (@ite _ c d (p >>= f) (q >>= f)) = eval a (f v) := by subst h; split_ifs <;> exact eval_bind ..
theorem put_at {β : Type} {d : DecidableEq ℕ} (f : ℕ → Option β) (v : β) : v ∈ @update _ _ d f 0 (some v) 0 := @update_self _ _ d 0 (some v) f
theorem takes (ok : S.Ok) (form : FormPart) (q : Quiet S.g S.T j a) (hn : n < 27) {x : Seat Tri} (h : Sits S n j x) :
    ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo (S.B n) n j))))) = some (w, b, y) ∧ b.proc.depth ≠ 0 ∧
      Sits S (n + 1) j { b with proc.age := x.proc.age + 1 } ∧ (n = 26 → ∃ r ∈ y, r.1 = S.key) := by
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph⟩, ring, share, snt, ab⟩ := x
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst h₁ h₂ h₃ h₄ h₅
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl⟩ := h₆ rfl
    obtain ⟨cts, list, own, rd, c₁, c₂, c₃⟩ := form.first ⟨⟨tK, src, 0, ps, 0, fst, 0, [], 0, true, {}, ph⟩, ring, share, snt, ab⟩ j (S.B 0) rfl rfl
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, Bool.false_ne_true, c₁, c₃⟩, Seat.greet, eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, q.cts, if_neg (by simp [c₂]),
      eval_bind, eval_old, q.hash, eval_bind, eval_old, q.hash, eval_bind, eval_via]
    obtain ⟨y, m, e, early⟩ := dealt_at (g := fun z => eval a (Seat.needs j W ⟨⟨tK, src, 0, ps, 0, 0, 0, [], 0, true, {}, ph⟩,
      fun i => let x := W.sealed ab i (snt i); let n := (ps.getD 3 [], x.2)
        if i ∈ mates j tK then some (if j < i then (n, x.1, cts i) else (n, cts i, x.1)) else ring i, share, snt, ab⟩ 0 z)) ok fun i out => q.flow ..
    erw [e]
    have hd : Holds S 1 j m := (if_pos (by omega)).mpr early
    exact ⟨_, _, _, rfl, by simp [Proc.depth, hd.shows.1], ⟨rfl, rfl, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, hd⟩⟩, nofun⟩
  obtain ⟨len, hd⟩ := h₇ pos
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  let x : Seat Tri := ⟨⟨tK, src, nn, ps, 0, fst, 0, past, age, true, mem, ph⟩, ring, share, snt, ab⟩
  have dp : x.proc.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
  obtain ⟨r, list, own, rd, fit, rq, l₀⟩ := form.later x j (S.B age) age rfl dp pos hn le
  obtain ⟨b, y, m', z, e, hd', st⟩ := replied_at (g := fun z => eval a (x.needs j W 0 z)) ok (fun z => q.ora ..) pos hn hd fit rq (fun i e late past ne u => by
    obtain ⟨v, sv, v₁, v₂⟩ := form.said (faceOf mem 0) (S.B age) j i e f₁ (f₂ ▸ hn) f₃ ne (f₂ ▸ u)
    show a (.old ring (.check i 0 (W.said (faceOf mem 0) i e) 0)) = true
    rw [sv]; exact q.check _ _ _ _ v₁ v₂) share
  have wd (c : Prop) [Decidable c] : eval a (if c then wish (.wide src 0) else pure 0 : Acts Tri Vals) = 0 := by split_ifs; exacts [q.wide .., rfl]
  have sm : eval a (if x.proc.depth = 1 then pure (if age ≤ 1 then none else some (0 : Mark)).isNone else
      (if age ≤ 1 then none else some (0 : Mark)).elim (pure false) fun y => old ring (want (.due 0 (tagging tK x.proc.depth) y)) : Acts Tri Bool) = true := by
    rw [dp]
    by_cases u : age = 1
    · rw [if_pos u, if_pos u.le]; rfl
    · rw [if_neg u, if_neg (by omega)]; exact q.due ..
  show ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W _))) = _ ∧ _
  rw [rd, eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by exact Bool.false_ne_true), if_pos ⟨rfl, wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.hash, if_neg (not_not.2 l₀)]
  dsimp only
  erw [ev_ite sm]
  rw [if_neg (by simp), eval_bind, eval_old, q.hash]
  erw [ev_ite (wd _)]
  rw [eval_bind, eval_via]
  erw [e]
  dsimp only
  rw [eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, _, rfl, by simp [Proc.depth, hd'.shows.1], ⟨rfl, by simp, rfl, rfl, rfl, nofun, fun _ => ⟨congrArg (· + 1) len, hd'⟩⟩, fun u => ?_⟩
  obtain ⟨v, rfl⟩ := st u
  exact ⟨_, rfl, rfl⟩
variable (S) in
/-- The desk of party j before its start, or after its start and n - 1 replies. -/
def Desked (n : ℕ) (j : Sit) (d : Desk Tri) : Prop := d.armed = [] ∧ (n = 0 → d.procs 0 = none) ∧ (∀ k, n = k + 1 → ∃ x ∈ d.procs 0, Sits S k j x) ∧
  (n = 28 → ∃ r ∈ d.records, r.1 = S.key)
variable (S) in
/-- The bid for party j at level n. -/
def bid (n : ℕ) (j : Sit) : Bid := if n = 0 then .open 0 (encode parts) 0 0 about else .feed 0 (.reply (replyTo (S.B (n - 1)) (n - 1) j))
theorem steps (ok : S.Ok) (form : FormPart) (q : Quiet S.g S.T j a) (hn : n < 28) {d : Desk Tri} (h : Desked S n j d) :
    let y := eval a (d.step j W (.inr (orderOf (bid S n j))))
    Desked S (n + 1) j y.2 ∧ y.1.mark = (if n = 0 then none else some (tK, 0, n - 1)) ∧ (n = 27 → y.1.stored = some S.key) := by
  obtain ⟨ar, h₀, h₁, -⟩ := h
  rcases n with _ | n
  · have hold : d.holds W tK parts = some (0, fun _ => none) := by simp only [Desk.holds, form.shape, if_true]
    have mem : j ∈ everyone tK := mem_union_left _ (by rw [show tK.parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ j)
    simp only [bid, if_true, orderOf, Desk.step, hold]
    rw [if_pos ⟨h₀ rfl, MoulinMajority.Witness.mk0_ok, mem⟩, eval_bind, show eval a (wish (.cohort _)) = a (.cohort _) from rfl, q.cohort,
      if_neg (fun h => h.2 (List.ofFn_const 64 0).symm), eval_bind, show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.nonce, eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, fun k e => ?_, nofun⟩, rfl, nofun⟩
    obtain rfl : k = 0 := by omega
    refine ⟨_, put_at d.procs _, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩
  obtain ⟨x, hx, sit⟩ := h₁ n rfl
  obtain ⟨w, b, y, e, dp, sit', st⟩ := takes ok form q (by omega) sit
  simp only [bid, if_neg (Nat.succ_ne_zero n), orderOf, Desk.step, Nat.add_sub_cancel, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, ar, e, eval_pure, if_neg dp]
  refine ⟨⟨rfl, nofun, fun k u => ?_, fun u => ?_⟩, by rw [show b.proc.t = tK from sit'.task, show b.proc.rid = 0 from sit'.rid, sit.age], fun u => ?_⟩
  · obtain rfl : k = n + 1 := by omega
    exact ⟨_, put_at d.procs _, sit'⟩
  · obtain ⟨r, rfl, v⟩ := st (by omega)
    exact ⟨r, by simp [Desk.records], v⟩
  · obtain ⟨r, rfl, v⟩ := st (by omega)
    exact congrArg some v
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
