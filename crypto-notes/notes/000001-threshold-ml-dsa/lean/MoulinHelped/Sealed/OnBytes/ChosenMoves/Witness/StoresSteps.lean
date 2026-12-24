import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresInner
/-! # The steps of a machine in the run that makes a key and moves it -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc)
variable {S : Sc} {v : Sit → Vals} {j : Sit} {n p : ℕ} {m : Memory Tri} {a : (x : Wish Tri) → x.Ans} {t : Task Tri}

theorem Holds.shows (h : Holds S n j m) : m.batch.isSome ∧ (∀ p : Proc Tri, p.memory = m → p.waits) ∧ lastEntry j m = (S.B n j).entry j ∧
    (faceOf m 0).task = S.t ∧ (faceOf m 0).past.length = n ∧ ∀ r ∈ (faceOf m 0).past, r.request.1 = [] := by
  unfold Holds at h
  split_ifs at h with c c'
  · obtain ⟨b, s, k, rfl, fl, -⟩ := h
    refine ⟨rfl, fun p e => by simp [Proc.waits, e, fl.wait], by simp [lastEntry, fl.head], ?_⟩
    simp only [faceOf, if_true, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
  · obtain ⟨b, k, bt, ph, fl⟩ := h
    refine ⟨bt, fun p e => by simp [Proc.waits, e, ph, fl.wait], by simp [lastEntry, ph, fl.head], ?_⟩
    simp only [faceOf, ph, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
  · obtain ⟨b, s, k, _, bt, ph, fl, -⟩ := h
    rw [show passAt S.t + (n - passAt S.t) = n by omega] at fl
    refine ⟨bt, fun p e => by simp [Proc.waits, e, ph, fl.wait], by simp [lastEntry, ph, fl.head], ?_⟩
    simp only [faceOf, ph, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
theorem all_seats (key) : everyone (tH key) = univ := MoulinHelped.Witness.trio2_union
theorem proper_of (k : Kind t) (hj : j ∈ seats t) {i} (hi : i ∈ seats t) {h : Option (Handle Tri)} (u : i ∈ mates j t → ∃ x ∈ h, x.1.new = target t) : Proper h t.receivers i j := by
  by_cases e : i = j
  · subst e; simp [Proper]
  by_cases c : Tri.committee i = Tri.committee j
  · have : Tri.point i ≠ Tri.point j := (by decide : ∀ i j : Sit, i ≠ j → Tri.committee i = Tri.committee j → Tri.point i ≠ Tri.point j) i j e c
    have w : i ∈ t.receivers ↔ j ∈ t.receivers := by obtain rfl | ⟨key, -, rfl⟩ := k <;> simp [Task.receivers, Setup.members, c]
    unfold Proper; tauto
  obtain rfl | ⟨key, -, rfl⟩ := k
  · rw [seats, MoulinHelped.ByteMove.Hand.Script.Kind.act rfl] at hi hj
    exact (c ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)).elim
  have m₁ : i ∈ mates j (tH key) := by
    unfold mates; dsimp only; rw [all_seats]
    exact (by decide : ∀ i j : Sit, Tri.committee i ≠ Tri.committee j → i ∈ if j ∈ Tri.members 1 then univ.erase j else Tri.members 1) i j c
  obtain ⟨x, x₁, x₂⟩ := u m₁
  have w : (i ∈ Tri.members 1 ↔ j ∉ Tri.members 1) ∧ number (Tri.members 1) i ≠ number (Tri.members 1) j := by
    unfold number
    exact (by decide : ∀ i j : Sit, Tri.committee i ≠ Tri.committee j → (i ∈ Tri.members 1 ↔ j ∉ Tri.members 1) ∧
      (Tri.point i + if i ∈ Tri.members 1 then 128 else 0) ≠ Tri.point j + if j ∈ Tri.members 1 then 128 else 0) i j c
  have z (i : Sit) : i ∈ (tH key).receivers ↔ Tri.committee i = x.1.new := by rw [x₂]; simp [Task.receivers, Setup.members, target]
  exact .inr ⟨c, w.1, w.2, x, x₁, z i, z j⟩
variable (S v) in
/-- The seat of party j after n replies. -/
structure Sits (n : ℕ) (j : Sit) (x : Seat Tri) : Prop where
  (task : x.proc.t = S.t) (live : n < takesOf S.t j ∨ j ∈ S.t.receivers → x.proc.live = true) (th : x.proc.th = 0) (age : x.proc.age = n) (parts : x.proc.parts = partsOf S.t)
  (share : x.share = v j) (new : x.ring.new = S.t.receivers) (fresh : n = 0 → x.proc.memory = {} ∧ x.proc.nonce = 0 ∧ x.proc.past = [])
  later : 1 ≤ n → x.proc.past.length + 1 = n ∧ Holds S n j x.proc.memory ∧ x.proc.rid = ridAt S.t ∧ ∀ i ∈ seats S.t, Proper (x.ring i) x.ring.new i j
theorem eval_old (κ : Ring Tri) (x : Want Tri) : eval a (old κ (want x)) = a (.old κ x) := rfl
theorem ev_ite {α β : Type} {c : Prop} {d : Decidable c} {p q : Acts Tri α} {f : α → Acts Tri β} {v} (h : eval a (@ite _ c d p q) = v) :
    eval a (@ite _ c d (p >>= f) (q >>= f)) = eval a (f v) := by subst h; split_ifs <;> exact eval_bind ..
theorem put_at {β : Type} {d : DecidableEq ℕ} (f : ℕ → Option β) (v : β) : v ∈ @update _ _ d f p (some v) p := @update_self _ _ d p (some v) f
theorem row_short : (placed t (everyone t)).length ≤ 6 := by
  rw [placed, List.length_append, length_sort, length_sort, card_sdiff_add_card_inter]; exact card_le_univ _
theorem takes (ok : Plot S v) (form : Forms S.t) {T} (q : Quiet S.g T j a) (hj : j ∈ seats S.t)
    (flows : ∀ i h out, a (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) (hn : n < takesOf S.t j) {x : Seat Tri} (h : Sits S v n j x) :
    ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo S.t (S.B n) n j))))) = some (w, b, y) ∧
      x.falls j W (eval a (x.reads j W (.reply (replyTo S.t (S.B n) n j)))) w = false ∧ b.proc.depth ≠ 0 ∧
      Sits S v (n + 1) j { b with proc.age := x.proc.age + 1 } ∧ y.map (fun r => (r.1, r.2.1)) = if n + 1 = passAt S.t + S.sto then some (S.key, S.v j) else none := by
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph, qk⟩, ring, share, snt, ab⟩ := x
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  replace h₂ := h₂ (.inl hn)
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  subst h₁ h₂ h₃ h₄ h₅ h₆
  have long := ok.ok.long
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl⟩ := h₈ rfl
    obtain ⟨cts, list, own, rd, c₁, c₂, c₃⟩ := form.first ⟨⟨S.t, src, 0, partsOf S.t, rid, fst, 0, [], 0, true, {}, ph, qk⟩, ring, v j, snt, ab⟩ (S.B 0) j hj rfl rfl
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, by rcases ok.kind with k | ⟨_, -, k⟩ <;> rw [k] <;> exact Bool.false_ne_true, c₁, c₃⟩, Seat.greet, eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, q.cts, if_neg (by simp [c₂]),
      eval_bind, eval_old, q.rid _ _ _ _ ok.kind rfl (by rw [List.length_map]; exact row_short), eval_bind, eval_old, q.view, eval_bind]
    dsimp only
    generalize eval a (contextOf S.t (partsOf S.t)) = cx
    rw [eval_bind, eval_via]
    obtain ⟨y, m, e, early⟩ := dealt_at (g := fun z => eval a (Seat.needs j W ⟨⟨S.t, src, 0, partsOf S.t, ridAt S.t, 0, 0, [], 0, true, {}, ph, qk⟩,
      ⟨fun i => let z := W.sealed (listing S.t ab i) i (snt i); let n : Made := ⟨cx, z.2, S.t.committee, target S.t⟩
        if i ∈ mates j S.t then some (if j < i then (n, z.1, cts i) else (n, cts i, z.1)) else ring i, ring.new⟩,
      v j, snt, ab⟩ 0 z)) ok hj (fun i out => by show a (.flow i _ _ out ring.new) = _; rw [h₇]; exact flows ..) (by rw [ok.got]; rfl)
    erw [e]
    have hd : Holds S 1 j m := (if_pos (by omega)).mpr early
    refine ⟨_, _, _, rfl, rfl, by simp [Proc.depth, hd.shows.1], ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, h₇, nofun, fun _ => ⟨rfl, hd, rfl, fun i hi => ?_⟩⟩, (if_neg (by omega)).symm⟩
    dsimp only; rw [h₇]
    exact proper_of ok.kind hj hi fun u => ⟨_, if_pos u, by split_ifs <;> rfl⟩
  obtain ⟨len, hd, rfl, pr⟩ := h₉ pos
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  let x : Seat Tri := ⟨⟨S.t, src, nn, partsOf S.t, ridAt S.t, fst, 0, past, age, true, mem, ph, qk⟩, ring, v j, snt, ab⟩
  have dp : x.proc.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
  obtain ⟨list, own, rd, l₀⟩ := form.later x (S.B age) age j hj rfl rfl dp pos (takes_reach hn) le
  obtain ⟨fit, rq⟩ := form.fits (S.B age) age
  rw [← ok.got] at rd fit rq
  obtain ⟨b, y, m', e, hd'⟩ := replied_at (g := fun z => eval a (x.needs j W 0 z)) ok hj (fun z => q.ora ..) pos hn hd fit.2.1 rq fun i z late past ne u u' => by
    obtain ⟨hi, w, sv, v₁, v₂⟩ := form.said (faceOf mem 0) (S.B age) i z j hj f₁ (f₂ ▸ takes_reach hn) f₃ ne (f₂ ▸ u) u'
    rw [f₂] at sv
    show a (.old ring (.check i 0 (W.said (faceOf mem 0) i _) 0)) = true
    cases z <;> exact (congrArg (fun e => a (.old ring (.check i 0 e 0))) sv).trans (q.check _ _ _ _ (pr i hi) v₁ v₂)
  have wd (c : Prop) [Decidable c] : eval a (if c then wish (.wide src 0) else pure 0 : Acts Tri Vals) = 0 := by split_ifs; exacts [q.wide .., rfl]
  have sm : eval a (if x.proc.depth = 1 then pure (if age ≤ 1 then none else some (0 : Mark)).isNone else
      (if age ≤ 1 then none else some (0 : Mark)).elim (pure false) fun y => old ring (want (.due 0 (tagging S.t x.proc.depth) y)) : Acts Tri Bool) = true := by
    rw [dp]
    by_cases u : age = 1
    · rw [if_pos u, if_pos u.le]; rfl
    · rw [if_neg u, if_neg (by omega)]; exact q.due ..
  show ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W _))) = _ ∧ _
  rw [rd, eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by dsimp only [x]; rcases ok.kind with k | ⟨_, -, k⟩ <;> rw [k] <;> exact Bool.false_ne_true), if_pos ⟨rfl, wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.part, if_neg (not_not.2 l₀)]
  dsimp only
  erw [ev_ite sm]
  rw [if_neg (by simp), eval_bind, eval_old, q.view]
  erw [ev_ite (wd _)]
  rw [eval_bind, eval_via]
  erw [e]
  dsimp only
  rw [eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, _, rfl, rfl, by simp [Proc.depth, hd'.shows.1], ⟨rfl, fun u => ?_, rfl, rfl, rfl, rfl, h₇, nofun, fun _ => ⟨congrArg (· + 1) len, hd', rfl, pr⟩⟩, by split_ifs <;> rfl⟩
  refine decide_eq_true fun ⟨⟨w₁, w₂⟩, w₃⟩ => ?_
  simp only [Proc.depth, hd'.shows.1, if_true, List.length_cons, x] at w₁ w₂ w₃
  obtain k | ⟨key, -, k⟩ := ok.kind <;> rw [k] at u w₁ w₂
  · cases w₁
  · have : j ∈ Tri.members 0 := (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j w₂
    simp only [takesOf, if_pos this] at u; exact u.elim (by omega) w₂
variable (S v) in
/-- The desk of party j before its start on process p, or after its start and n - 1 replies. N holds the shares that it had stored before. -/
structure Desked (p : ℕ) (N : List (Bytes × Record Tri)) (n : ℕ) (j : Sit) (d : Desk Tri) : Prop where
  (armed : d.armed = []) (free : ∀ q, p < q ∨ n = 0 ∧ q = p → d.procs q = none) (seat : ∀ k, n = k + 1 → ∃ x ∈ d.procs p, Sits S v k j x)
  named : ∃ κ, d.named = N ++ if passAt S.t + S.sto < n then [(zeros 64, S.key, S.v j, κ)] else []
theorem Desked.opens {N} (ok : Plot S v) (form : Forms S.t) {T} (q : Quiet S.g T j a) (hj : j ∈ seats S.t) {d : Desk Tri} (h : Desked S v p N 0 j d) {κ}
    (hold : d.holds j W S.t (partsOf S.t) = some (v j, κ)) (new : κ.new = S.t.receivers) (s) : let y := eval a (d.step j W (.inr (.start p S.t s (partsOf S.t) (aboutOf S.t))))
    Desked S v p N 1 j y.2 ∧ y.1.mark = none ∧ y.1.stored = none ∧ ∀ z ∈ y.1.trusts, z.1 = zeros 64 ∧ some z.2 = keyIn S.t := by
  have ad : eval a (admits S.t (aboutOf S.t) (partsOf S.t)) = true := by
    unfold admits
    rw [eval_bind, eval_bind, eval_pure, show ∀ y ρ, eval a (wish (.cohort y ρ)) = a (.cohort y ρ) from fun _ _ => rfl, show ∀ y ρ, eval a (wish (.cohort y ρ)) = a (.cohort y ρ) from fun _ _ => rfl]
    obtain k | ⟨key, u, k⟩ := ok.kind <;> rw [k]
    · rw [show tK.committee = 0 from rfl, show target tK = 0 from rfl, show aboutOf tK = (roster 0, roster 0) from rfl, q.cohort 0 (by omega)]
      exact decide_eq_true ⟨by decide +kernel, show (partsOf tK).getD 1 [] ≠ [3] by decide⟩
    · rw [show (tH key).committee = 0 from u, show target (tH key) = 1 from rfl, show aboutOf (tH key) = (roster 0, roster 1) from rfl, q.cohort 0 (by omega), q.cohort 1 le_rfl]
      exact decide_eq_true ⟨show (List.ofFn (hashAt 0)).drop 2 = _ by decide +kernel, rfl, show (List.ofFn (hashAt 1)).drop 2 = _ by decide +kernel⟩
  simp only [Desk.step, hold]
  rw [if_pos ⟨h.free p (.inr ⟨rfl, rfl⟩), kind_ok ok.kind, hj⟩, eval_bind, ad, if_neg (by simp), eval_bind, show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.nonce,
    eval_bind, eval_pure]
  refine ⟨⟨h.armed, fun r u => ?_, fun k e => ?_, h.named.imp fun _ e => e.trans (by rw [if_neg (by omega), if_neg (by have := ok.ok.long; omega)])⟩, rfl, rfl, fun z u => ?_⟩
  · obtain u | ⟨u, -⟩ := u
    exacts [(update_of_ne u.ne' ..).trans (h.free r (.inl u)), nomatch u]
  · obtain rfl : k = 0 := by omega
    exact ⟨_, put_at d.procs _, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, new, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩
  · dsimp only at u; rw [form.shape] at u
    split_ifs at u with c
    · cases u
    obtain k | ⟨key, -, k⟩ := ok.kind <;> rw [k] at u ⊢ <;> cases u
    exact ⟨rfl, rfl⟩
theorem Desked.feeds {N} (ok : Plot S v) (form : Forms S.t) {T} (q : Quiet S.g T j a) (hj : j ∈ seats S.t)
    (flows : ∀ i h out, a (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) (hn : n < takesOf S.t j) {d : Desk Tri} (h : Desked S v p N (n + 1) j d) :
    let y := eval a (d.step j W (.inr (.feed p (.reply (replyTo S.t (S.B n) n j)))))
    Desked S v p N (n + 2) j y.2 ∧ y.1.mark = some (S.t, ridAt S.t, n) ∧ y.1.trusts = none ∧ (n + 1 = passAt S.t + S.sto → y.1.stored = some S.key ∧ y.1.name = zeros 64) := by
  obtain ⟨x, hx, sit⟩ := h.seat n rfl
  obtain ⟨w, b, y, e, fl, dp, sit', st⟩ := takes ok form q hj flows hn sit
  have th : List.ofFn b.proc.th = zeros 64 := by rw [show b.proc.th = 0 from sit'.th]; exact List.ofFn_const ..
  have ln := ok.len j
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, h.armed, e, eval_pure, if_neg dp, th, Option.any_some, fl, Bool.false_eq_true, if_false]
  refine ⟨⟨rfl, fun r u => ?_, fun k u => ?_, ?_⟩, by rw [show b.proc.t = S.t from sit'.task, show b.proc.rid = _ from (sit'.later (by omega)).2.2.1, sit.age], trivial, fun u => ?_⟩
  · obtain u | ⟨u, -⟩ := u
    exacts [(update_of_ne u.ne' ..).trans (h.free r (.inl u)), nomatch u]
  · obtain rfl : k = n + 1 := by omega
    exact ⟨_, put_at d.procs _, sit'⟩
  · obtain ⟨κ, u⟩ := h.named
    dsimp only; rw [u]
    split_ifs at st with c
    · obtain ⟨r, rfl, w⟩ := Option.map_eq_some_iff.1 st
      obtain ⟨r₁, r₂, r₃⟩ := r; cases w
      exact ⟨r₃, by rw [if_neg (by omega), if_pos (by omega), List.append_nil]; rfl⟩
    · rw [Option.map_eq_none_iff.1 st]
      exact ⟨κ, by rw [if_congr (show passAt S.t + S.sto < n + 2 ↔ passAt S.t + S.sto < n + 1 by omega) rfl rfl]; exact List.append_nil _⟩
  · rw [if_pos u] at st
    obtain ⟨r, rfl, w⟩ := Option.map_eq_some_iff.1 st
    exact ⟨congrArg some (congrArg Prod.fst w), rfl⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
