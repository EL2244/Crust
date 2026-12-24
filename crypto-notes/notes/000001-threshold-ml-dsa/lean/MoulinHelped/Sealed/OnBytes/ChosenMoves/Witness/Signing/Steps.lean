import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Forms
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Table
/-! # The steps of a machine in key generation -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
variable {S : Plot} {j : Sit} {n : ℕ} {m : Memory Tri} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {h : Oracles} {T T' : Table Tri}

variable (S) in
/-- The seat of party j after n replies. -/
structure Sits (n : ℕ) (j : Sit) (x : Seat Tri) : Prop where
  (task : x.proc.t = tK) (live : x.proc.live = true) (rid : x.proc.rid = 0) (th : x.proc.th = 0) (age : x.proc.age = n) (new : x.ring.new = ∅)
  (fresh : n = 0 → x.proc.memory = {} ∧ x.proc.nonce = 0 ∧ x.proc.past = []) (later : 1 ≤ n → x.proc.past.length + 1 = n ∧ Keys.Making.Seen.Holds S n j x.proc.memory)
theorem eval_old (κ : Ring Tri) (x : Want Tri) : eval a (old κ (want x)) = a (.old κ x) := rfl
theorem ev_ite {α β : Type} {c : Prop} {d : Decidable c} {p q : Acts Tri α} {f : α → Acts Tri β} {v} (h : eval a (@ite _ c d p q) = v) :
    eval a (@ite _ c d (p >>= f) (q >>= f)) = eval a (f v) := by subst h; split_ifs <;> exact eval_bind ..
theorem hash_zero (v : Valued γ h T T') (q : Calm γ T j a) {κ : Ring Tri} (n : κ.new = ∅) (x : Hashed Tri) (u : ∀ t y, x = .rid t y → y.parts = parts)
    (w : (x matches .rid .. | .view .. | .part ..) = true) : a (.old κ (.hash x)) = (0 : Dig) := by
  refine (q.old _ _ n).trans ((v.hash _).trans ?_)
  cases x with
  | rid t y => show (if y.parts = partsB then one else 0) = _; rw [u _ _ rfl, parts_eq, if_neg (by decide +kernel)]
  | view => rfl
  | part => rfl
  | _ => cases w
theorem nonce_zero (v : Valued γ h T T') (q : Calm γ T j a) {κ : Ring Tri} (n : κ.new = ∅) (s) : a (.old κ (.nonce s)) = (0 : Dig) := (q.old _ _ n).trans (v.nonce _ _ _ (Nat.mod_lt _ (by norm_num)))
theorem due_zero (v : Valued γ h T T') (q : Calm γ T j a) {κ : Ring Tri} (n : κ.new = ∅) (x s) : a (.old κ (.due x s 0)) = true := by
  refine (q.old _ _ n).trans ((eval_map ..).trans (decide_eq_true ?_))
  rw [Run.eval_mapM]
  exact (Run.total_zero _).symm.trans (congrArg total (List.map_congr_left fun i _ => (v.mark ..).symm))
theorem check_zero (v : Valued γ h T T') (q : Calm γ T j a) {κ : Ring Tri} (n : κ.new = ∅) (i x) (y : Bytes × Bytes) (u : y.1.length < 2 ^ 64) (w : y.2.length < 2 ^ 64) :
    a (.old κ (.check i x (.inl y) 0)) = true := (q.old _ _ n).trans ((eval_map ..).trans (decide_eq_true (v.echo _ _ _ _ y.1 y.2 u w).symm))
theorem takes (ok : S.Ok) (v : Valued γ S.g S.T T') (q : Calm γ S.T j a) (hn : n < 31) {x : Seat Tri} (h : Sits S n j x) (hp : x.proc.parts = parts) :
    ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo (S.B n) n j))))) = some (w, b, y) ∧ b.proc.depth ≠ 0 ∧
      Sits S (n + 1) j { b with proc.age := x.proc.age + 1 } ∧ b.proc.parts = parts ∧
      if n = 30 then ∃ ring, y = some (S.key, curve 1 S.c (Tri.point j), ring) else y = none := by
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph, qk⟩, ring, share, snt, ab⟩ := x
  obtain ⟨h₁, h₂, h₃, h₄, h₅, nw, h₆, h₇⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ nw h₆ h₇ hp
  subst h₁ h₂ h₃ h₄ h₅
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl⟩ := h₆ rfl
    obtain ⟨cts, list, own, rd, c₁, c₂, c₃⟩ := reads_first ⟨⟨tK, src, 0, ps, 0, fst, 0, [], 0, true, {}, ph, qk⟩, ring, share, snt, ab⟩ j (S.B 0) rfl rfl
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, Bool.false_ne_true, c₁, c₃⟩, Seat.greet, eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, q.cts, if_neg (by simp [c₂]),
      eval_bind, eval_old, hash_zero v q nw _ (fun _ _ e => by cases e; exact hp) rfl, eval_bind, eval_old, hash_zero v q nw _ (fun _ _ e => by cases e) rfl, eval_bind, eval_bind, eval_via]
    generalize eval a (contextOf tK ps) = cx
    obtain ⟨y, m, e, early⟩ := dealt_at (g := fun z => eval a (Seat.needs j W ⟨⟨tK, src, 0, ps, 0, 0, 0, [], 0, true, {}, ph, qk⟩,
      ⟨fun i => let z := W.sealed (listing tK ab i) i (snt i); let n : Made := ⟨cx, z.2, tK.committee, target tK⟩
        if i ∈ mates j tK then some (if j < i then (n, z.1, cts i) else (n, cts i, z.1)) else ring i, ring.new⟩, share, snt, ab⟩ 0 z)) ok fun i out => nw ▸ q.flow ..
    erw [e]
    have hd : Keys.Making.Seen.Holds S 1 j m := (if_pos (by omega)).mpr early
    exact ⟨_, _, _, rfl, by simp [Proc.depth, hd.shows.1], ⟨rfl, rfl, rfl, rfl, rfl, nw, nofun, fun _ => ⟨rfl, hd⟩⟩, hp, (if_neg (by omega)).mpr rfl⟩
  obtain ⟨len, hd⟩ := h₇ pos
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  let x : Seat Tri := ⟨⟨tK, src, nn, ps, 0, fst, 0, past, age, true, mem, ph, qk⟩, ring, share, snt, ab⟩
  have dp : x.proc.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
  obtain ⟨r, list, own, rd, fit, rq, l₀⟩ := reads_later x j (S.B age) age rfl dp pos hn le
  obtain ⟨b, y, m', z, e, hd', st⟩ := replied_at (g := fun z => eval a (x.needs j W 0 z)) ok (fun z => (q.old _ _ nw).trans (v.ora z)) pos hn hd fit rq (fun i e late past ne u => by
    obtain ⟨x, sv, v₁, v₂⟩ := formPart.said (faceOf mem 0) (S.B age) j i e f₁ (f₂ ▸ hn) f₃ ne (f₂ ▸ u)
    show a (.old ring (.check i 0 (W.said (faceOf mem 0) i e) 0)) = true
    erw [sv]; exact check_zero v q nw _ _ _ v₁ v₂) share
  have wd (c : Prop) [Decidable c] : eval a (if c then wish (.wide src 0) else pure 0 : Acts Tri Vals) = 0 := by split_ifs; exacts [q.wide .., rfl]
  have sm : eval a (if x.proc.depth = 1 then pure (if age ≤ 1 then none else some (0 : Mark)).isNone else
      (if age ≤ 1 then none else some (0 : Mark)).elim (pure false) fun y => old ring (want (.due 0 (tagging tK x.proc.depth) y)) : Acts Tri Bool) = true := by
    rw [dp]
    by_cases u : age = 1
    · rw [if_pos u, if_pos u.le]; rfl
    · rw [if_neg u, if_neg (by omega)]; exact due_zero v q nw ..
  show ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W _))) = _ ∧ _
  rw [rd, eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by exact Bool.false_ne_true), if_pos ⟨rfl, wt _ rfl⟩, Seat.reply, eval_bind, eval_old, hash_zero v q nw _ (fun _ _ e => by cases e) rfl, if_neg (not_not.2 l₀)]
  dsimp only
  erw [ev_ite sm]
  rw [if_neg (by simp), eval_bind, eval_old, hash_zero v q nw _ (fun _ _ e => by cases e) rfl]
  erw [ev_ite (wd _)]
  rw [eval_bind, eval_via, replied_eq]
  erw [e]
  dsimp only
  rw [eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, _, rfl, by simp [Proc.depth, hd'.shows.1], ⟨rfl, decide_eq_true fun u => (nomatch u.1.1), rfl, rfl, rfl, nw, nofun, fun _ => ⟨congrArg (· + 1) len, hd'⟩⟩, hp, ?_⟩
  subst st
  split_ifs with u v v
  · omega
  · subst u; rw [ok.share]; exact ⟨_, rfl⟩
  · rfl
  · rw [ok.bare _ (by omega)]; rfl
variable (S) in
/-- The desk of party j before its start, or after its start and n - 1 replies. -/
def Desked (n : ℕ) (j : Sit) (d : Desk Tri) : Prop := d.armed = [] ∧ (n = 0 → d.procs 0 = none) ∧ d.procs 1 = none ∧
  (∀ k, n = k + 1 → ∃ x ∈ d.procs 0, Sits S k j x ∧ x.proc.parts = parts) ∧
  if n < 32 then d.named = [] else ∃ ring, d.named = [(zeros 64, S.key, curve 1 S.c (Tri.point j), ring)]
variable (S) in
/-- The bid for party j at level n. -/
def bid (n : ℕ) (j : Sit) : Bid := if n = 0 then opening else .feed 0 (.reply (replyTo (S.B (n - 1)) (n - 1) j))
theorem admitted (q : Calm γ T j a) {t : Task Tri} {ab ps} (h : (ps.getD 3 []).drop 2 = zeros 62 ∧ ps.getD 1 [] ≠ [3]) (k : ∀ S key ρ, t ≠ .reshare S key ρ) : eval a (admits t ab ps) = true := by
  unfold admits
  rw [eval_bind, eval_bind, eval_pure, show eval a (wish (.cohort ab.1 t.committee)) = (0 : Rear) from q.cohort ..]
  cases t with
  | reshare => exact (k _ _ _ rfl).elim
  | _ => exact decide_eq_true ⟨h.1.trans (List.ofFn_const ..).symm, (if_neg Bool.false_ne_true).mpr h.2⟩
theorem stays {x : Seat Tri} (h : x.proc.t = tK) (y w) : x.falls j W (eval a (x.reads j W y)) w = false := by
  have : ∀ k e t, eval a (x.reads j W y) ≠ .layer (.online k e t) := fun k e t => by
    unfold Seat.reads; simp only [h]
    rw [if_neg (by simp), eval_pure]
    split
    · split_ifs <;> first | (split <;> exact fun u => by cases u) | exact fun u => by cases u
    · nofun
  generalize eval a (x.reads j W y) = z at this
  rcases z with z | _
  · cases z <;> first | rfl | exact (this _ _ _ rfl).elim
  · rfl
theorem steps (ok : S.Ok) (v : Valued γ S.g S.T T') (q : Calm γ S.T j a) (hn : n < 32) {d : Desk Tri} (h : Desked S n j d) :
    let y := eval a (d.step j W (.inr (orderOf (bid S n j))))
    Desked S (n + 1) j y.2 ∧ y.1.mark = (if n = 0 then none else some (tK, 0, n - 1)) ∧ (n = 31 → y.1.stored = some S.key) ∧ y.1.trusts = none := by
  obtain ⟨ar, h₀, h₁, mk, nm⟩ := h
  rw [if_pos hn] at nm
  rcases n with _ | n
  · have hold : d.holds j W tK parts = some (0, ⟨fun _ => none, ∅⟩) := by
      rw [Desk.holds, show W.shape parts tK.committee (target tK) = some (tK, []) from shape_make]; exact if_pos rfl
    have mem : j ∈ everyone tK := mem_union_left _ (by rw [show tK.parties = univ from trio_on0]; exact mem_univ j)
    simp only [bid, if_true, opening, orderOf, Desk.step, hold]
    rw [if_pos ⟨h₀ rfl, (MoulinHelped.ByteMove.Two.Script.Kind.ok (.inl rfl)), mem⟩, eval_bind, admitted q (by rw [parts_eq]; exact ⟨by decide +kernel, by decide⟩) (fun _ _ _ e => by cases e), if_neg (by simp), eval_bind,
      show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, nonce_zero v q rfl, eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, h₁, fun k e => ?_, nm⟩, rfl, nofun, if_pos (by rw [show tK.parties = univ from trio_on0]; exact mem_univ j)⟩
    obtain rfl : k = 0 := by omega
    refine ⟨_, put_at d.procs _, ?_⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩, rfl⟩
  obtain ⟨x, hx, sit, hp⟩ := mk n rfl
  obtain ⟨w, b, y, e, dp, sit', hp', st⟩ := takes ok v q (by omega) sit hp
  simp only [bid, if_neg (Nat.succ_ne_zero n), orderOf, Desk.step, Nat.add_sub_cancel, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, ar, e, eval_pure, if_neg dp, nm,
    Option.any_some, stays sit.task, Bool.false_eq_true, if_false]
  refine ⟨⟨rfl, nofun, h₁, fun k u => ?_, ?_⟩, by rw [show b.proc.t = tK from sit'.task, show b.proc.rid = 0 from sit'.rid, sit.age], fun u => ?_, trivial⟩
  · obtain rfl : k = n + 1 := by omega
    exact ⟨_, put_at d.procs _, sit', hp'⟩
  · by_cases u : n = 30
    · rw [if_pos u] at st; rw [if_neg (by omega)]
      obtain ⟨r, rfl⟩ := st
      exact ⟨r, by rw [show b.proc.th = 0 from sit'.th]; exact congrArg (fun z => [(z, S.key, curve 1 S.c (Tri.point j), r)]) (List.ofFn_const 64 0)⟩
    · rw [if_neg u] at st; rw [if_pos (by omega), st]; rfl
  · rw [if_pos (by omega)] at st
    obtain ⟨r, rfl⟩ := st; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
