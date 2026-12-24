import MoulinMajority.Sealed.OnBytes.Moves.Witness.Signs
/-! # The static run that signs after a move, at its own table and party by party -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows passAt)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {U : Sequel}

open Next in
theorem table_step (T T' : Table Tri) : ∀ (c : Board) i x o, Clear c → Tells c i x o → let y := eval (Next.asks fineTable T T' 0 i) ((c.state i).1.1.2.step i W o)
    ∃ u v, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i ((((0, 0), y.2), u), v), c.shared⟩
      eval (Next.tbl fineTable T T' 0) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c' := fun c i x o h hb => by
  intro y
  obtain ⟨e, gd⟩ := Next.gives_via (Next.gives_wish (g := fineTable) (T := T) (T' := T') (m := 0) (i := i)) ((c.state i).1.1.2.step i W o) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  obtain ⟨l, sv, nt⟩ := Next.serve_all (g := fineTable) (T := T) (T' := T') (m := 0) ((((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)).serve (RealKem.Purse.use kem i) (c.state i).1.2) (h.tops i)
  refine ⟨(Next.did fineTable T T' 0 i (((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)) (c.state i).1.2).2, l, ?_, fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u),
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, fun l => by
      cases hb with
      | approve _ v => exact v
      | _ => cases l⟩, eval_bind, eval_bind]
    have : eval (Next.tbl fineTable T T' 0) (((onBytes site kem Tri).step i 0 x () (c.state i)).serve ((onBytes site kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (Next.did fineTable T T' 0 i (((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)) (c.state i).1.2).2), l), c.shared) := by
      refine (Next.eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i, Next.cohorts_at, eval_bind, tells_at hb, eval_map, h.zero i]
      erw [sv]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), l)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j, nt, h.tops j]
section
variable {S : Sc} {v : Sit → Vals} {j : Sit} {n p : ℕ} {a : (x : Wish Tri) → x.Ans}
/-- Each reply of the run gets a deal or a sealed word. -/
theorem takes_said (ok : Plot S v) (form : Forms S.t) {T} (q : Quiet S.g T j a) (hj : j ∈ seats S.t)
    (flows : ∀ i h out, a (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) (hn : n < takesOf S.t j) {x : Seat Tri} (h : Sits S v n j x) :
    ∃ w z, eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo S.t (S.B n) n j))))) = some (w, z) ∧ ((∃ b, w = .deal b [] []) ∨ ∃ y, w = .sealed y) := by
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph⟩, ring, share, snt⟩ := x
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  replace h₂ := h₂ (.inl hn)
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  subst h₁ h₂ h₃ h₄ h₅ h₆
  have long := ok.ok.long
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl⟩ := h₈ rfl
    obtain ⟨cts, list, own, rd, c₁, c₂, c₃⟩ := form.first ⟨⟨S.t, src, 0, partsOf S.t, rid, fst, 0, [], 0, true, {}, ph⟩, ring, v j, snt⟩ (S.B 0) j hj rfl rfl
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, by rcases ok.kind with k | ⟨_, -, k⟩ <;> rw [k] <;> exact Bool.false_ne_true, c₁, c₃⟩, Seat.greet, eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, q.cts, if_neg (by simp [c₂]),
      eval_bind, eval_old, q.rid _ _ _ _ ok.kind rfl (by rw [List.length_map]; exact row_short), eval_bind, eval_old, q.view, eval_bind]
    dsimp only
    generalize eval a (contextOf S.t (partsOf S.t)) = cx
    rw [eval_bind, eval_via]
    obtain ⟨y, m, e, -⟩ := dealt_at (g := fun z => eval a (Seat.needs j W ⟨⟨S.t, src, 0, partsOf S.t, ridAt S.t, 0, 0, [], 0, true, {}, ph⟩,
      ⟨fun i => if i ∈ mates j S.t then some (if j < i then (⟨cx, S.t.committee, target S.t⟩, snt i, cts i) else (⟨cx, S.t.committee, target S.t⟩, cts i, snt i)) else ring i, ring.new⟩,
      v j, snt⟩ 0 z)) ok hj (fun i out => by show a (.flow i _ _ out ring.new) = _; rw [h₇]; exact flows ..) (by rw [ok.got]; rfl)
    erw [e]
    exact ⟨_, _, rfl, .inl ⟨_, rfl⟩⟩
  obtain ⟨len, hd, rfl, pr⟩ := h₉ pos
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  let x : Seat Tri := ⟨⟨S.t, src, nn, partsOf S.t, ridAt S.t, fst, 0, past, age, true, mem, ph⟩, ring, v j, snt⟩
  have dp : x.proc.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
  obtain ⟨list, own, rd, l₀⟩ := form.later x (S.B age) age j hj rfl rfl dp pos (takes_reach hn) le
  obtain ⟨fit, rq⟩ := form.fits (S.B age) age
  rw [← ok.got] at rd fit rq
  obtain ⟨b, y, m', e, -⟩ := replied_at (g := fun z => eval a (x.needs j W 0 z)) ok hj (fun z => q.ora ..) pos hn hd fit.2.1 rq fun i z late past ne u u' => by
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
  show ∃ w z, eval a (x.take j W [] (eval a (x.reads j W _))) = _ ∧ _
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
  exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩
theorem Desked.said {N} (ok : Plot S v) (form : Forms S.t) {T} (q : Quiet S.g T j a) (hj : j ∈ seats S.t)
    (flows : ∀ i h out, a (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) (hn : n < takesOf S.t j) {d : Desk Tri} (h : Desked S v p N (n + 1) j d) :
    ∃ m, (eval a (d.step j W (.inr (.feed p (.reply (replyTo S.t (S.B n) n j)))))).1.word = .octets m := by
  obtain ⟨x, hx, sit⟩ := h.seat n rfl
  obtain ⟨w, ⟨b, y⟩, e, k⟩ := takes_said ok form q hj flows hn sit
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, h.armed, e, eval_pure]
  obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := k
  · exact ⟨_, rfl⟩
  · simp only [Desk.byPlace, update_self, Option.elim]
    split_ifs <;> exact ⟨_, rfl⟩
/-- Each step of a session says bytes. -/
def Loud (w : Log (layered W)) : Prop := ∀ i run x y l, .step i run x y l ∈ w.events → y.mark.isSome → ∃ m, y.word = .octets m
theorem loud_add {w : Log (layered W)} (h : Loud w) (i x) {y : Said Tri} (u : y.mark.isSome → ∃ m, y.word = .octets m) : Loud (w.add (.step i 0 x y [])) :=
  fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact u) (h _ _ _ _ _)
theorem wholeP {P : Sit × Bid → Prop} (ok : Plot S v) (form : Forms S.t) (p b₀) (H : Fine S) (h₀ : ∀ j, P (j, b₀ j)) (h₁ : ∀ n j, n < takesOf S.t j → P (j, .feed p (.reply (replyTo S.t (S.B n) n j)))) :
    ∃ l, (∀ x ∈ l, P x) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ sits S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → OpensN S v p b₀ c₀ →
    StandsN S v p c₀ M 0 ∅ c₀ → StandsN S v p c₀ M 28 ∅ (after o l c₀) ∧ (GatedAt 1 (seen c₀) ∧ Loud (seen c₀) → GatedAt 1 (seen (after o l c₀)) ∧ Loud (seen (after o l c₀))) := by
  refine all_rounds (N := 28) (X := fun n D => ∃ l, (∀ x ∈ l, P x) ∧ ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ sits S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → OpensN S v p b₀ c₀ →
    StandsN S v p c₀ M 0 ∅ c₀ → StandsN S v p c₀ M n D (after o l c₀) ∧ (GatedAt 1 (seen c₀) ∧ Loud (seen c₀) → GatedAt 1 (seen (after o l c₀)) ∧ Loud (seen (after o l c₀))))
    (fun n _ D j hD ⟨l, hl, h⟩ => ?_)
    (fun n _ ⟨l, hl, h⟩ => ⟨l, hl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).imp_left fun u => u.same fun j => by rw [levelN, levelN, lvl_next]⟩) ⟨[], nofun, fun _ _ _ _ _ _ _ _ _ _ z => ⟨z, id⟩⟩ 28 le_rfl
  by_cases u : j ∈ sits S.t ∧ n ≤ takesOf S.t j
  swap
  · refine ⟨l, hl, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).imp_left fun hs => hs.same fun i => ?_⟩
    by_cases e : i = j
    · subst e; unfold levelN; split_ifs with w
      · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
      · rfl
    · exact levelN_other e
  obtain ⟨hj, hn⟩ := u
  refine ⟨l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by
    rw [List.mem_singleton.1 m]; split_ifs; exacts [h₀ j, h₁ _ j (by omega)], fun o a T c₀ M s q f m op z => ?_⟩
  obtain ⟨h, gt⟩ := h o a T c₀ M s q f m op z
  rw [after_append, after_cons]
  generalize after o l c₀ = c at h gt ⊢
  have dk := h.desk j hj
  rw [levelN, if_pos hj, lvl_out hD, min_eq_left (by omega)] at dk
  show StandsN S v p c₀ M n _ (eval o (rule.answer (.step j 0 (.inr _)) c)).2 ∧
    (_ → GatedAt 1 (seen (eval o (rule.answer (.step j 0 (.inr _)) c)).2) ∧ Loud (seen (eval o (rule.answer (.step j 0 (.inr _)) c)).2))
  rcases n with _ | n
  · obtain ⟨κ₀, nm⟩ := dk.named
    obtain ⟨src, κ, g₁, g₂, g₃⟩ := op.2 j hj _ (nm.trans (by rw [if_neg (by omega), List.append_nil]))
    obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear g₁
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.opens ok form (q j) (mem_inter.1 hj).1 g₂ g₃ src
    rw [if_pos rfl, e]
    exact ⟨h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩,
      fun g => ⟨gated_add (gt g).1 _ _ fun k u => (by rw [d₃] at u; cases u), loud_add (gt g).2 _ _ fun u => by rw [d₂] at u; cases u⟩⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) (mem_inter.1 hj).1 (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    refine ⟨h.step hD hj hn m cl d₁ d₂ d₄ fun z u => (by rw [d₃] at u; cases u), fun g => ⟨gated_add (gt g).1 _ _ fun k u hk => ?_,
      loud_add (gt g).2 _ _ fun _ => dk.said ok form (q j) (mem_inter.1 hj).1 (f j hj) hn⟩⟩
    have st := dk.feeds' ok form (q j) (mem_inter.1 hj).1 (f j hj) hn
    rw [st] at u
    split_ifs at u with b
    swap; · cases u
    obtain rfl : S.key = k := Option.some.inj u
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, six, all⟩ := H j hj (b ▸ hn) hk
    refine ⟨S.t, ridAt S.t, n, d₂, p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun i hi k hk => h.took i k ?_⟩
    obtain ⟨a₁, a₂⟩ := all i (mem_sdiff.1 hi).1
    have : n + 1 ≤ lvl (n + 1) D i := by unfold lvl; split_ifs <;> omega
    rw [levelN, if_pos a₁]; omega
end
/-- Among the events l, party j said bytes in its step number k on t under rid. -/
def Voiced (l : List (Event (layered W))) (j : Sit) (t : Task Tri) (rid : Dig) (k : ℕ) : Prop := ∃ run x y n m, .step j run x y n ∈ l ∧ y.mark = some (t, rid, k) ∧ y.word = .octets m
/-- Each store for committee 1 is a step of the run on t that follows five steps of each party. -/
def StoredAfter (t : Task Tri) (rid : Dig) (w : Log (layered W)) : Prop := ∀ l i run x y n l', w.events = l ++ .step i run x y n :: l' → ∀ key ∈ y.stored, key.committee = 1 →
  (∃ k, y.mark = some (t, rid, k)) ∧ i ∈ new ∧ ∀ j, ∀ k < 5, Voiced l' j t rid k
theorem handedP {P : Sit × Bid → Prop} {S S' : Sc} (ok : Plot S 0) (ok' : Plot S' fun j => if j ∈ Tri.members 0 then S.v j else 0) (t₁ : S.t = tK) (t₂ : S'.t = tH S.key) (home : S.key.committee = 0)
    (g₂ : S'.g = S.g) (T₂ : S'.T = 0) (k₂ : S'.key = { S.key with runNo := 1, committee := 1 }) (s₁ : S.sto = 4) (s₂ : S'.sto = 3)
    (p₀ : ∀ j t p joins, MoulinMajority.ByteMove.Hand.Kind t → (Option.isSome joins → t ≠ tK) → P (j, .open p (encode (partsOf t)) 0 0 joins))
    (p₁ : ∀ t b n j p, MoulinMajority.ByteMove.Hand.Kind t → n < takesOf t j → P (j, .feed p (.reply (replyTo t b n j)))) :
    ∃ l₁ l₂ : List (Sit × Bid), (∀ x ∈ l₁ ++ l₂, P x) ∧ (∀ x ∈ l₁, joining (G := Tri) (.inr x.2) = none) ∧ (∀ x ∈ l₂, ∀ z ∈ joining (G := Tri) (.inr x.2), z = (zeros 64, S.key)) ∧
      ∀ o a, Steps o a → (∀ j, Quiet S.g S.T j (a j)) → (∀ j ∈ Tri.members 0, ∃ κ, ((after o l₁ start).state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)]) ∧
        (StoredAfter (tH S.key) one (seen (after o (l₁ ++ l₂) start)) ∧ ∀ j, ∀ k < 5, Voiced (seen (after o (l₁ ++ l₂) start)).events j (tH S.key) one k) ∧
        Handed' S.key S'.key S.v S'.v (after o (l₁ ++ l₂) start) := by
  obtain ⟨l₁, pl₁, h₁⟩ := wholeP (P := fun x => P x ∧ ((∃ y, x.2 = Bid.feed 0 y) ∨ x.2 = .open 0 (encode (partsOf tK)) 0 0 none)) ok (formPart _ ok.kind) 0 (fun _ => .open 0 (encode (partsOf tK)) 0 0 none)
    (fun _ _ _ u => by rw [home] at u; cases u) (fun j => ⟨p₀ j _ _ _ (.inl rfl) nofun, .inr rfl⟩) fun n j u => ⟨p₁ _ _ n j _ ok.kind u, .inl ⟨_, rfl⟩⟩
  have hl₁ := fun x m => (pl₁ x m).2
  have fine : Fine S' := fun j _ u _ => by
    have fit := kind_ok ok'.kind
    rw [sits, t₂, show seats (tH S.key) = univ from all_seats _] ; rw [t₂, s₂] at u; rw [t₂] at fit; rw [k₂, s₂]
    have hj : j ∈ Tri.members 1 := by
      by_contra x
      have x : j ∈ Tri.members 0 := (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j x
      have : takesOf (tH S.key) j = 5 := if_pos x
      have : MoulinMajority.Linking.passAt (tH S.key) = 3 := rfl
      omega
    refine ⟨nofun, hj, rfl, code_one.symm, rfl, fit, by rintro _ ⟨⟩; rfl, le_rfl, fun i _ => ⟨by simp, ?_⟩⟩
    show 5 ≤ if i ∈ Tri.members 0 then 5 else 6
    split_ifs <;> omega
  obtain ⟨l₂, pl₂, h₂⟩ := wholeP (P := fun x => P x ∧ ((∃ y, x.2 = Bid.feed 1 y) ∨ x.2 = .open 1 (encode (partsOf (tH S.key))) 0 0 (if x.1 ∈ Tri.members 0 then none else some S.key)))
    ok' (formPart _ ok'.kind) 1 (fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key))
    fine (fun j => ⟨p₀ j _ _ _ (t₂ ▸ ok'.kind) fun _ => nofun, .inr rfl⟩) fun n j u => ⟨p₁ _ _ n j _ ok'.kind u, .inl ⟨_, rfl⟩⟩
  have hl₂ := fun x m => (pl₂ x m).2
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : sits S.t = Tri.members 0 := by rw [sits, inter_univ]; exact t₁ ▸ MoulinMajority.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : sits S'.t = univ := by rw [sits, show seats S'.t = univ from t₂ ▸ all_seats _, univ_inter]
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  refine ⟨l₁, l₂, fun x m => (List.mem_append.1 m).elim (fun m => (pl₁ x m).1) fun m => (pl₂ x m).1, fun x m => by rcases hl₁ x m with ⟨_, e⟩ | e <;> rw [e] <;> rfl, fun x m z u => ?_, fun o a st q => ?_⟩
  · rcases hl₂ x m with ⟨y, e⟩ | e <;> rw [e] at u
    · cases u
    split_ifs at u
    · cases u
    have : some (((decodeParts (encode (partsOf (tH S.key)))).getD []).getD 5 [], S.key) = some z := u
    rw [(parts_fit (t₂ ▸ ok'.kind : MoulinMajority.ByteMove.Hand.Kind (tH S.key))).1] at this; exact (Option.some.inj this).symm
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  obtain ⟨z₁, g₁⟩ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, fun j u => by
      rw [levelN_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [levelN_none] at h; split_ifs at h <;> omega)⟩
  replace g₁ := g₁ ⟨fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => nomatch h⟩
  rw [after_append]
  generalize after o l₁ start = c at z₁ g₁ ⊢
  have lv (j) (u : j ∈ Tri.members 0) : levelN S 28 ∅ j = 28 := by rw [levelN_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  obtain ⟨z₂, g₃⟩ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₂]; rintro _ ⟨⟩; exact key₁, fun j _ d e => by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      by_cases u : j ∈ Tri.members 0
      · obtain ⟨κ, w⟩ := held j u
        have w : d.named.lookup (zeros 64) = some (S.key, S.v j, κ) := by rw [e, w]; exact List.lookup_cons_self
        beta_reduce
        rw [if_pos u, if_pos u]
        refine ⟨_, ⟨κ, Tri.members 1⟩, .hand _ _ u home w, (if_pos rfl).trans ((if_pos u).trans ?_), rfl⟩
        show (d.named.lookup (zeros 64)).bind _ = _
        rw [w]; exact if_pos rfl
      · beta_reduce
        rw [if_neg u, if_neg u]
        exact ⟨_, ⟨fun _ => none, Tri.members 1⟩, .join _ ((other j).1 u) home, (if_pos rfl).trans (if_neg u), rfl⟩⟩
    ⟨z₁.clear, fun j u => by
      rw [levelN_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ sits S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [levelN_none] at h; split_ifs at h <;> omega)⟩
  refine ⟨held, ?_⟩
  obtain ⟨gt, ld⟩ := g₃ g₁
  generalize after o l₂ c = c' at z₂ gt ld ⊢
  have lv' (j) (u : j ∈ Tri.members 1) : levelN S' 28 ∅ j = 7 := by rw [levelN_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) j = 6 from if_neg ((other j).2 u)]; rfl
  have voiced {l j k} (sub : l ⊆ (seen c').events) : TookStep l j (tH S.key) one k → Voiced l j (tH S.key) one k :=
    fun ⟨_, _, _, _, m, e⟩ => let ⟨_, w⟩ := ld _ _ _ _ _ (sub m) (by rw [e]; rfl); ⟨_, _, _, _, _, m, e, w⟩
  refine ⟨⟨fun l i run x y n l' e key mk hk => ?_, fun j k hk => voiced (fun _ => id) ?_⟩, ?_⟩
  · obtain ⟨t, rid, k, m, -, mi, mm, -, -, -, -, all⟩ := gt l i run x y n l' e key mk hk
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := (z₂.marks _ _ _ _ _ (e ▸ List.mem_append_right _ (.head _))).2 _ m
    · rw [hk] at mm; exact absurd (show Tri.members 1 = Tri.members 0 from mm) (by decide)
    · exact ⟨⟨k, m⟩, mi, fun j q hq => voiced (fun _ u => e ▸ List.mem_append_right _ (.tail _ u)) (all j (mem_sdiff.2 ⟨all_seats _ ▸ mem_univ j, notMem_empty _⟩) q hq)⟩
  · have := z₂.took j k (by
      rw [levelN_none, a₂, if_pos (mem_univ _), t₂]
      show k + 1 < min 28 ((if j ∈ Tri.members 0 then 5 else 6) + 1)
      split_ifs <;> omega)
    rwa [t₂] at this
  refine ⟨z₂.clear, z₂.trusted, fun j => (z₂.line j).1, let ⟨i, r, x, y, n, u, v⟩ := key₁; ⟨i, r, x, y, n, z₂.kept u, v⟩,
    z₂.stored ⟨j₁, by rw [lv' _ (by decide), t₂, s₂]; show 3 + 3 < 7; decide⟩, z₂.marks,
    by have := z₂.ran ⟨j₁, by rw [lv' _ (by decide)]; decide⟩; rwa [t₂] at this, fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨κ, w⟩ := held i u
    obtain ⟨_, w'⟩ := (z₂.desk i (a₂ ▸ mem_univ i)).named
    exact ⟨κ, by rw [w', w]; exact .head _⟩
  · have dk := z₂.desk i (a₂ ▸ mem_univ i)
    obtain ⟨κ, w⟩ := dk.named
    rw [lv' i u, if_pos (by rw [t₂, s₂]; show 3 + 3 < 7; decide), z₁.rest i (by rw [a₁]; exact (other i).2 u)] at w
    exact ⟨dk.armed, dk.free 2 (.inl (by omega)), κ, w⟩
abbrev Sent := List (Sit × (Command (types Tri Unit) ⊕ Bid))
/-- The game takes each command of the list. -/
def Accepts (o : Answers) : Sent → Board → Prop
  | [], _ => True
  | x :: l, c => (x.2.isLeft → ∀ t, ¬ c.log.Started x.1 0 t) ∧ Accepts o l (eval o (rule.answer (.step x.1 0 x.2) c)).2
theorem accepts_append {o} {l l' : Sent} {c} : Accepts o (l ++ l') c ↔ Accepts o l c ∧ Accepts o l' (told o l c) := by
  induction l generalizing c with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, (·.2)⟩
  | cons x l ih => rw [List.cons_append, Accepts, Accepts, ih, told_cons, and_assoc]
theorem accepts_bids {o} (l : List (Sit × Bid)) (c) : Accepts o (l.map fun x => (x.1, .inr x.2)) c := by
  induction l generalizing c with
  | nil => trivial
  | cons x l ih => exact ⟨nofun, ih _⟩
theorem seen_mem {c : Board} {i run x y n} : .step i run x y n ∈ (seen c).events ↔ ∃ x', .step i run x' y n ∈ c.log.events ∧ x = x'.map id fun _ => .copy 0 0 := by
  refine ⟨fun m => ?_, fun ⟨_, m, e⟩ => e ▸ List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩⟩
  obtain ⟨e₁, w₁, q₁⟩ := List.mem_map.1 m
  obtain ⟨e₂, w₂, rfl⟩ := List.mem_map.1 w₁
  cases e₂ <;> cases q₁
  exact ⟨_, w₂, rfl⟩
/-- The moves l₁ make the key, l₂ move it and reach the tenth turn of the batch, and l₃ end the batch and the phase. -/
structure Whole (o : Answers) (l₁ l₂ l₃ : Sent) (key key' : KeyInfo) (σ : Sig) (α α' : ℕ → Vals) (c : Board) : Prop where
  (ends : c = told o (l₁ ++ l₂ ++ l₃) start) (accepts : Accepts o (l₁ ++ l₂ ++ l₃) start) (first : ∀ x ∈ l₁, joining x.2 = none) (later : ∀ x ∈ l₂ ++ l₃, ∀ z ∈ joining x.2, z = (zeros 64, key))
  made : ∀ j ∈ Tri.members 0, ∃ y, (zeros 64, key, y) ∈ ((told o l₁ start).state j).1.1.2.named
  moved : (∃ a b, l₂ = a ++ b ∧ StoredAfter (tH key) one (seen (told o (l₁ ++ a) start)) ∧ ∀ j ∈ new, ∃ y, (zeros 64, key', y) ∈ ((told o (l₁ ++ a) start).state j).1.1.2.named) ∧
    ∀ j, ∀ k < 5, Voiced (seen c).events j (tH key) one k
  mid : l₃ ≠ [] ∧ ∀ j ∈ new, ∃ a ∈ ((told o (l₁ ++ l₂) start).state j).1.1.2.procs 2, a.proc.t = tB key' ∧ a.proc.live = true ∧ a.proc.age = 9
  (same : key.committee = 0 ∧ key' = { key with runNo := 1, committee := 1 } ∧ α 0 = α' 0) (clear : Clear c) (line : ∀ j r, (ages (seen c) j r).Nodup)
  marks : ∀ i run x y l, .step i run x y l ∈ c.log.events → (∀ r, x = .inl r → r = .sign (asked key')) ∧
    ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tH key ∧ z.2.1 = one ∨ z.1 = tB key' ∧ z.2.1 = two
  old : ∀ j ∈ Tri.members 0, ∃ κ, (zeros 64, key, curve 1 α (Tri.point j), κ) ∈ (c.state j).1.1.2.named
  fresh : ∀ j ∈ new, ∃ κ, (zeros 64, key', curve 1 α' (Tri.point j), κ) ∈ (c.state j).1.1.2.named
  approved : ∀ j ∈ new, c.log.Started j 0 (.sign (asked key'))
  spoke : ∃ w₂ w₆, (∀ j ∈ new, Spoke (seen c) j (tB key') two 20 (w₂ j) ∧ Spoke (seen c) j (tB key') two 24 (w₆ j)) ∧ fixed fineTable (finish (tB key') key' [] w₂ w₆) = .pure (some σ)
  valid : ∀ msg, fixed fineTable (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True
theorem whole_fits {Q : Sit × (Command (types Tri Unit) ⊕ Bid) → Prop}
    (p₀ : ∀ j t p joins, MoulinMajority.ByteMove.Hand.Kind t → (Option.isSome joins → t ≠ tK) → Q (j, .inr (.open p (encode (partsOf t)) 0 0 joins)))
    (p₁ : ∀ t b n j p, MoulinMajority.ByteMove.Hand.Kind t → n < takesOf t j → Q (j, .inr (.feed p (.reply (replyTo t b n j))))) (p₂ : ∀ U n j, n < 27 → Q (j, moveAt U n j)) :
    ∃ T T' l₁ l₂ l₃ key key' σ α α' c, (∀ x ∈ l₁ ++ l₂ ++ l₃, Q x) ∧ Whole (Next.tbl fineTable T T' 0) l₁ l₂ l₃ key key' σ α α' c := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  let U : Sequel := { U₀ with BW := BW, qW := qW, σ := σ }
  have bt : U.Batch := ⟨b₀.home, b₀.plain, b₀.first, b₀.done, b₀.early, b₀.enter, b₀.late, b₀.ready, b₀.echo⟩
  have uk : U.key = { S.key with runNo := 1, committee := 1 } := e₁.trans k₂
  obtain ⟨l₁, l₂, pq, j₁, j₂, h₀⟩ := handedP (P := fun x => Q (x.1, .inr x.2)) ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂ p₀ p₁
  let o := Next.tbl fineTable S.T U.T 0
  have q (i) : Quiet fineTable S.T i (Next.asks fineTable S.T U.T 0 i) ∧ Calm U.T i (Next.asks fineTable S.T U.T 0 i) := ⟨Next.quiet (t₁ ▸ ok.ok.plain), Next.calm bt.plain⟩
  have st := table_step S.T U.T
  obtain ⟨held, gate, first⟩ := h₀ o _ (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
  replace first : Handed' S.key U.key S.v U.v (after o (l₁ ++ l₂) start) := by rwa [← e₁, ← e₂] at first
  have tb : told o (l₁.map (fun x => (x.1, .inr x.2)) ++ l₂.map fun x => (x.1, .inr x.2)) start = after o (l₁ ++ l₂) start := by rw [← List.map_append, told_bids]
  generalize hc : after o (l₁ ++ l₂) start = c₀ at first tb gate
  have all := all_rounds (N := 27) (X := fun n D => ∃ l : Sent, (∀ x ∈ l, joining x.2 = none ∧ Q x) ∧ Accepts o l c₀ ∧ Runs U S.key c₀ n D (told o l c₀) ∧
      (10 ≤ n → ∃ k k', l = k ++ k' ∧ Runs U S.key c₀ 10 ∅ (told o k c₀)))
    (fun n hn D j hD ⟨l, hl, ac, h, pre⟩ => by
      by_cases hj : j ∈ new
      swap
      · exact ⟨l, hl, ac, h.same fun i => by by_cases e : i = j; exacts [by rw [e, lev, lev, if_neg hj, if_neg hj], lev_other e], pre⟩
      have tl := h.tells hD hj bt.home
      refine ⟨l ++ [(j, moveAt U n j)], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by
        rw [List.mem_singleton.1 m]; exact ⟨by dsimp only; unfold moveAt; split_ifs <;> rfl, p₂ U n j hn⟩, accepts_append.2 ⟨ac, fun u => ?_, trivial⟩, ?_,
        fun u => let ⟨k, k', e, r⟩ := pre u; ⟨k, k' ++ [_], by rw [e, List.append_assoc], r⟩⟩
      · dsimp only at u ⊢
        generalize moveAt U n j = x at tl u
        generalize givenAt U n j = x' at tl
        cases tl with
        | approve _ v => exact v
        | _ => cases u
      rw [told_append, told_cons]
      generalize told o l c₀ = c at h tl ⊢
      obtain ⟨u, w, e, cl⟩ := st c j _ _ h.clear tl
      have dk := h.desk j hj; rw [lev, if_pos hj, lvl_out hD] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves bt ph hj formNext (q j).1 (q j).2 hn dk
      show Runs U S.key c₀ n _ (eval _ (rule.answer (.step j 0 (moveAt U n j)) c)).2
      rw [e]
      exact h.step hD hj cl d₁ d₂ d₃ d₄ d₅)
    (fun n _ ⟨l, hl, ac, h, pre⟩ => by
      have h' : Runs U S.key c₀ (n + 1) ∅ (told o l c₀) := h.same fun j => by rw [lev, lev, lvl_next]
      exact ⟨l, hl, ac, h', fun u => (Nat.lt_or_eq_of_le u).elim (fun u => pre (by omega)) fun u => ⟨l, [], (List.append_nil _).symm, u ▸ h'⟩⟩) ⟨[], nofun, trivial, first.runs, nofun⟩ 27 le_rfl
  obtain ⟨l, hl, ac, h, pre⟩ := all
  obtain ⟨k, k', rfl, hk⟩ := pre (by decide)
  have lv (n j) (u : j ∈ new) : lev n ∅ j = n := by rw [lev, if_pos u, lvl_out (notMem_empty j)]
  have e₃ (m : Sent) : told o (l₁.map (fun x => (x.1, .inr x.2)) ++ (l₂.map (fun x => (x.1, .inr x.2)) ++ m)) start = told o m c₀ := by rw [← List.append_assoc, told_append, tb]
  have j₃ : (⟨3, by decide⟩ : Sit) ∈ new := by decide
  choose z hz using fun j (u : j ∈ new) => h.second j (by rw [lv _ j u]; omega)
  refine ⟨S.T, U.T, l₁.map fun x => (x.1, .inr x.2), l₂.map (fun x => (x.1, .inr x.2)) ++ k, k', S.key, U.key, σ, α, α', told o (k ++ k') c₀, fun x m => ?_,
    by rw [List.append_assoc, List.append_assoc, e₃], ?_, fun x m => ?_, fun x m => ?_, fun j u => ?_,
    ⟨⟨_, k, rfl, tb ▸ gate.1, fun j u => let ⟨κ, w⟩ := (first.desk j u).2.2; ⟨_, by rw [tb, w]; exact .head _⟩⟩, fun j n hn => let ⟨_, _, _, _, _, m, e⟩ := gate.2 j n hn; ⟨_, _, _, _, _, h.kept m, e⟩⟩,
    ⟨fun e => ?_, fun j u => ?_⟩, ⟨home, uk, α0.trans α0'.symm⟩, h.clear, fun j => (h.line j).1,
    fun i run x y n m => ?_, fun j u => ?_, fun j u => ?_, fun j u => ?_,
    ⟨fun j => if u : j ∈ new then _ ++ z j u else [], _, fun i u => ⟨by dsimp only; rw [dif_pos u]; exact hz i u, h.sixth i (by rw [lv _ i u]; omega)⟩,
      ph.signed _ _ (fun j u => ⟨_, dif_pos u⟩) fun _ _ => rfl⟩, fun msg => ?_⟩
  · rw [List.append_assoc, List.append_assoc, ← List.append_assoc, ← List.map_append] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact pq b mb
    · exact (hl x m).2
  · rw [List.append_assoc, List.append_assoc, ← List.append_assoc, accepts_append, tb, ← List.map_append]
    exact ⟨accepts_bids .., ac⟩
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact j₁ b mb
  · rw [List.append_assoc] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact j₂ b mb
    · rw [(hl x m).1]; nofun
  · obtain ⟨κ, w⟩ := held j u
    exact ⟨_, by rw [told_bids, w]; exact .head _⟩
  · subst e
    rw [List.append_nil] at h
    obtain ⟨a, ea, -, -, s⟩ := (h.desk _ j₃).batch (by rw [lv _ _ j₃]; decide)
    obtain ⟨a', ea', -, -, s'⟩ := (hk.desk _ j₃).batch (by rw [lv _ _ j₃]; decide)
    cases ea.symm.trans ea'
    have := s.age.symm.trans s'.age
    rw [lv _ _ j₃, lv _ _ j₃] at this; revert this; decide
  · obtain ⟨a, ea, -, -, s⟩ := (hk.desk j u).batch (by rw [lv _ _ u]; decide)
    exact ⟨a, by rw [e₃]; exact ea, s.task, s.live, s.age.trans (by rw [lv _ _ u]; rfl)⟩
  · have := h.marks _ _ _ _ _ (seen_mem.2 ⟨x, m, rfl⟩)
    exact ⟨fun r e => by subst e; exact this.1.elim nofun fun v => Sum.inl.inj v.1, this.2⟩
  · obtain ⟨κ, w⟩ := first.held j u
    exact ⟨κ, by rw [h.rest j ((by decide : ∀ i ∈ Tri.members 0, i ∉ new) j u), ← li j u]; exact w⟩
  · obtain ⟨κ, w⟩ := (h.desk j u).named
    exact ⟨κ, by rw [w, ← li' j u, ← e₂]; exact .head _⟩
  · obtain ⟨y, n, m⟩ := h.approved j (by rw [lv _ j u]; omega)
    obtain ⟨x, m, e⟩ := seen_mem.1 m
    cases x <;> cases e
    exact ⟨y, n, m⟩
  · have := ph.valid msg; rwa [show ({ U₀ with BW := BW, qW := qW, σ := σ } : Sequel).key = _ from uk] at this
end MoulinMajority.Sealed.OnBytes.Moves.Making.Seen
