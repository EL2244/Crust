import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsPlan
/-! # Key generation in the run that signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (ownOf outOf)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {S : Plot} {U : Sequel} {j : Sit} {n : ℕ} {m : Memory Tri} {g : (x : Need Tri) → x.Ans} {a : (x : Wish Tri) → x.Ans}

/-- A later reply, whose tags pass. -/
theorem replied_with (ok : S.Ok) (ora : ∀ z, g (.ora z) = S.g z) (h1 : 1 ≤ n) (hn : n < 27) (h : Holds S n j m) {r : Broadcast Tri} (fit : S.Fits n r) (rq : r.request = ([], []))
    (check : ∀ i e late past, i ≠ j → (e = listOf tK (F n) (S.B n) i ∧ (((F n).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 23 ≤ n) ∨
      e = handOf tK (F n) (S.B n) j false i ∧ 23 ≤ n) → g (.check tK i late past e 0) = true) (v) :
    ∃ b y m' z, eval g (replied j tK m v 0 0 r (handOf tK (F n) (S.B n) j) 0) = ((.sent b, y), m', z) ∧ Holds S (n + 1) j m' ∧
      z = if n < 22 then none else firstOf (S.own j) (S.A (n - 22) j) := by
  have go : (fun z => g (.ora z)) = S.g := funext ora
  have more {past : List (Broadcast Tri)} (q : ∀ x ∈ past, x.request.1 = []) : ∀ x ∈ r :: past, x.request.1 = [] := fun x u =>
    (List.mem_cons.1 u).elim (fun e => by rw [e, rq]) (q x)
  unfold Holds at h
  split_ifs at h with c
  · obtain ⟨b, s, k, rfl, fl, e, has, d0, sh⟩ := h
    obtain ⟨s', k', e', sp, -, ls, nx⟩ := ok.early n c j
    cases e.symm.trans e'
    have hr := eval_hear g tK false b (r := r) (handed := handOf tK (F n) (S.B n) j) (tags := 0) fl.wait fl.head r.list (by rw [sp]; rfl)
      (fun u => by rw [fl.party, fit.2.1, ls u]) fun i u => by
        rw [fl.party] at u
        refine check i _ _ _ (ne_of_mem_erase u) (.inl ⟨congrFun fit.2.1 i, .inl ?_⟩)
        by_contra w
        rw [sh.echo (by rw [fl.len]; simpa using w)] at u; simp at u
    let b' : Batch Tri := { b with transcript := ⟨tK, r :: b.transcript.past⟩, wait := none,
                                   own := ⟨b.own.streams, tK.receives b.transcript.past.length b.own.received (handOf tK (F n) (S.B n) j), b.own.dither⟩ }
    have own : b'.own = ownOf tK S.T 0 S.B j := by
      show PartyState.mk _ (if tK.slots = 0 then _ else _) _ = _
      rw [if_pos (show tK.slots = 0 from rfl), fl.len, has.1 h1, d0]
      split_ifs with u
      · subst u; rfl
      · rw [has.2 (by omega)]; rfl
    have z : eval g (replied j tK { batch := some b } v 0 0 r (handOf tK (F n) (S.B n) j) 0) = eval g (match k r r.list with
        | .done κ => entered j tK { batch := some b } v 0 0 b' κ
        | p => (fun y => (y.1, { batch := some y.2 }, none)) <$> send tK false b' p) := by
      simp only [replied]; rw [eval_bind, hr]; dsimp only; generalize k r r.list = p; cases p <;> rfl
    rw [z, nx r fit]
    by_cases last : n + 1 < 23
    · obtain ⟨s₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) last j
      have has' : ByteMove.Run.Has tK S.T 0 S.B (n + 1) j b'.own := ⟨fun _ => by rw [own], fun _ => own⟩
      rw [e₂]; dsimp only
      rw [eval_map, eval_send]
      refine ⟨_, _, _, _, rfl, ?_, (if_pos (by omega)).symm⟩
      rw [Holds, if_pos last]
      exact ⟨_, s₂, k₂, rfl, ⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, by rw [bd _ has']; rfl⟩, e₂, has', d0,
        e₂ ▸ nx r fit ▸ sh.next r r.list⟩
    · obtain rfl : n = 22 := by omega
      obtain ⟨s₂, k₂, e₂, bd⟩ := ok.flies 0 (by omega) j
      have cz : code 0 = 0 := by simp [code, Nat.ofDigits_eq_foldr]
      rw [ok.done]; dsimp only [entered]
      rw [cz, own]
      obtain ⟨y, ey⟩ := eval_onward g { batch := some b' } ⟨j, b'.transcript, S.own j, [], none, none⟩ (go ▸ (ok.enter j).trans (by rw [e₂]))
      refine ⟨_, _, _, _, ey, ?_, rfl⟩
      rw [Holds, if_neg (by omega)]
      refine ⟨_, s₂, k₂, rfl, MoulinMajority.Sealed.Seen.put_at .., ?_, e₂, ?_⟩
      exacts [⟨rfl, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) bd⟩, rfl]
  · obtain ⟨n, rfl⟩ : ∃ x, n = 23 + x := ⟨n - 23, by omega⟩
    rw [Nat.add_sub_cancel_left] at h
    obtain ⟨b, s, k, bt, ph, fl, e, own⟩ := h
    obtain ⟨ls, nx⟩ := ok.late n (by omega) j s k e
    obtain ⟨s₂, k₂, e₂, bd⟩ := ok.flies (n + 1) (by omega) j
    have hr := eval_hear g tK true b (r := r) (handed := handOf tK (F (23 + n)) (S.B (23 + n)) j) (tags := 0) fl.wait fl.head _ (by rw [fit.2.1])
      (fun u => by rw [fl.party]; exact ls u) fun i u => by
        rw [fl.party] at u
        refine check i _ _ _ (ne_of_mem_erase u) ?_
        split_ifs
        exacts [.inr ⟨rfl, by omega⟩, .inl ⟨rfl, .inr (by omega)⟩]
    obtain ⟨y, ey⟩ := eval_onward g m { b with transcript := ⟨tK, r :: b.transcript.past⟩, wait := none } (go ▸ (nx r fit).trans (by rw [e₂]))
    refine ⟨_, _, _, _, by simp only [replied, ph]; rw [eval_bind, hr]; exact ey, ?_, ?_⟩
    · rw [Holds, if_neg (by omega), show 23 + n + 1 - 23 = n + 1 by omega]
      refine ⟨_, s₂, k₂, bt, MoulinMajority.Sealed.Seen.put_at .., ?_, e₂, ?_⟩
      exacts [⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) (own ▸ bd)⟩, own]
    · rw [if_neg (by omega), show 23 + n - 22 = n + 1 by omega]; exact congrArg (firstOf · _) own
theorem takes_with (ok : S.Ok) (ok' : U.Ok S) (form : FormPart) (q : Calm S.g S.T U.T j a) (hn : n < 27) {x : Seat Tri} (h : Sits S n j x) (hp : x.proc.parts = parts) :
    ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo (S.B n) n j))))) = some (w, b, y) ∧ b.proc.depth ≠ 0 ∧
      Sits S (n + 1) j { b with proc.age := x.proc.age + 1 } ∧ b.proc.parts = parts ∧
      if n = 26 then ∃ ring, y = some (S.key, U.v j, ring) else y = none := by
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph⟩, ring, share, snt, ab⟩ := x
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ hp
  subst h₁ h₂ h₃ h₄ h₅
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl⟩ := h₆ rfl
    obtain ⟨cts, list, own, rd, c₁, c₂, c₃⟩ := form.first ⟨⟨tK, src, 0, ps, 0, fst, 0, [], 0, true, {}, ph⟩, ring, share, snt, ab⟩ j (S.B 0) rfl rfl
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, Bool.false_ne_true, c₁, c₃⟩, Seat.greet, eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, q.cts, if_neg (by simp [c₂]),
      eval_bind, eval_old, q.hash _ _ (fun _ _ e => by cases e; exact hp), eval_bind, eval_old, q.hash _ _ (fun _ _ e => by cases e), eval_bind, eval_via]
    obtain ⟨y, m, e, early⟩ := dealt_at (g := fun z => eval a (Seat.needs j W ⟨⟨tK, src, 0, ps, 0, 0, 0, [], 0, true, {}, ph⟩,
      fun i => let x := W.sealed ab i (snt i); let n := (ps.getD 3 [], x.2)
        if i ∈ mates j tK then some (if j < i then (n, x.1, cts i) else (n, cts i, x.1)) else ring i, share, snt, ab⟩ 0 z)) ok fun i out => q.flow ..
    erw [e]
    have hd : Holds S 1 j m := (if_pos (by omega)).mpr early
    exact ⟨_, _, _, rfl, by simp [Proc.depth, hd.shows.1], ⟨rfl, rfl, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, hd⟩⟩, hp, (if_neg (by omega)).mpr rfl⟩
  obtain ⟨len, hd⟩ := h₇ pos
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  let x : Seat Tri := ⟨⟨tK, src, nn, ps, 0, fst, 0, past, age, true, mem, ph⟩, ring, share, snt, ab⟩
  have dp : x.proc.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
  obtain ⟨r, list, own, rd, fit, rq, l₀⟩ := form.later x j (S.B age) age rfl dp pos hn le
  obtain ⟨b, y, m', z, e, hd', st⟩ := replied_with (g := fun z => eval a (x.needs j W 0 z)) ok (fun z => q.ora ..) pos hn hd fit rq (fun i e late past ne u => by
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
  rw [if_neg (by exact Bool.false_ne_true), if_pos ⟨rfl, wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.hash _ _ (fun _ _ e => by cases e), if_neg (not_not.2 l₀)]
  dsimp only
  erw [ev_ite sm]
  rw [if_neg (by simp), eval_bind, eval_old, q.hash _ _ (fun _ _ e => by cases e)]
  erw [ev_ite (wd _)]
  rw [eval_bind, eval_via]
  erw [e]
  dsimp only
  rw [eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, _, rfl, by simp [Proc.depth, hd'.shows.1], ⟨rfl, by simp, rfl, rfl, rfl, nofun, fun _ => ⟨congrArg (· + 1) len, hd'⟩⟩, hp, ?_⟩
  subst st
  split_ifs with u v v
  · omega
  · subst u; rw [ok'.share]; exact ⟨_, rfl⟩
  · rfl
  · rw [ok'.bare _ (by omega)]; rfl
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
