import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.TestStatement
/-! # The tag test of a move decides the store: proofs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.Moved
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next ownOf)
open MoulinHelped.ByteMove.Hand.Walk (sort1)
open MoulinHelped.Witness (servedLog trio2_inj trio2_le)
variable {α β : Type}

/-- The list does not open the value 0. -/
def Bad (l : Sit → Vals) : Prop := ¬ ∃ y, fit Tri.point (Tri.members 1) 1 l = some y ∧ wide (y 0) = 0
/-- After n more messages comes one whose reply ends the run on a bad list. -/
inductive Gate (fin : β → ℕ → Prop) : PostCommit Tri β → ℕ → Prop
  | done {b n} : fin b n → Gate fin (.done b) n
  | fail {n} : Gate fin .fail n
  | ask {x k n} : (∀ y, Gate fin (k y) n) → Gate fin (.ask x k) n
  | fly {m k n} : (∀ r l, Gate fin (k r l) n) → Gate fin (.send m k) (n + 1)
  | last {m k} : m.spread = false ∧ m.lists = true → (∀ r l, Bad l → k r l = .fail) → Gate fin (.send m k) 0
variable {fin : β → ℕ → Prop} {n : ℕ}
theorem gate_bind {p : PostCommit Tri α} {f : α → PostCommit Tri β} (h : Gate (fun a n => Gate fin (f a) n) p n) : Gate fin (p >>= f) n := by
  show Gate fin (p.bind f) n
  induction h with
  | done u => exact u
  | fail => exact .fail
  | ask _ ih => exact .ask ih
  | fly _ ih => exact .fly ih
  | last u v => exact .last u fun r l b => by rw [v r l b]; rfl
theorem gate_require {c : Prop} {f : Unit → PostCommit Tri β} (h : Gate fin (f ()) n) : Gate fin (require c >>= f) n := by
  unfold require; split_ifs
  exacts [h, .fail]
theorem gate_fitted {s d l} {f : (ℕ → Vals) → PostCommit Tri β} (h : ∀ v, Gate fin (f v) n) : Gate fin (fitted s d l >>= f) n := by
  unfold fitted; cases fit Tri.point s d l
  exacts [.fail, h _]
theorem gate_listing {i s e x step} {f : (Sit → Vals) → PostCommit Tri β} (h : ∀ l, Gate fin (f l) n) : Gate fin (MoulinHelped.listing i s e x step >>= f) (n + 1) := .fly fun _ l => h l
theorem gate_list {i s e x step s' d} {f : Vals → PostCommit Tri β} (h : ∀ v, Gate fin (f v) n) :
    Gate fin ((do pure ((← fitted s' d (← MoulinHelped.listing i s e x step)) 0)) >>= f) (n + 1) := gate_bind (gate_listing fun _ => gate_fitted fun _ => .done (h _))
theorem testers (key) : (tH key).testers = Tri.members 1 := if_neg (show Tri.members 1 ≠ ∅ by decide)
theorem gate_moving (key no) {j : Sit} (hj : j ∈ Tri.members 1) : Gate (fun _ _ => False) ((fun _ => (none : Option ReadyBatch)) <$> resharing (tH key) j key 1 no) 4 := by
  refine gate_bind ?_
  unfold resharing
  refine .fly fun r _ => gate_require (gate_bind ?_)
  unfold tagTest
  dsimp only
  refine gate_list fun _ => gate_list fun _ => gate_list fun _ => .last ⟨rfl, decide_eq_true (testers key ▸ hj)⟩ fun r l b => ?_
  show ((fitted (tH key).testers ((tH key).degree true) l >>= fun y => pure (y 0) : PostCommit Tri Vals) >>= fun z => require (wide z = 0)) = .fail
  unfold fitted
  rw [testers]
  rcases e : fit Tri.point (Tri.members 1) ((tH key).degree true) l with _ | y
  · rfl
  · exact if_neg fun u => b ⟨y, e, u⟩
theorem Gate.served (g : Oracles) {p : PostCommit Tri β} (h : Gate fin p n) : Gate fin (servedLog g p).2 n := by
  induction h with
  | ask u ih => rename_i x _ _; cases x <;> first | exact ih _ | exact .ask u
  | done u => exact .done u
  | fail => exact .fail
  | fly u => exact .fly u
  | last u v => exact .last u v
variable {S : Sc} {v : Sit → Vals} {key : KeyInfo} {j : Sit} {a : (x : Wish Tri) → x.Ans}
theorem seated (ht : S.t = tH key) (j : Sit) : j ∈ seats S.t := by rw [ht, show seats (tH key) = univ from all_seats _]; exact mem_univ _
theorem first_q (ok : Plot S v) (ht : S.t = tH key) (j) : S.q 0 j = (fun _ => none) <$> resharing (tH key) j key 1 (code one) := by
  obtain ⟨q, q₁, q₂, -⟩ := ok.enter j (seated ht j) {} ⟨j, ⟨S.t, []⟩, ownOf S.t S.T 0 S.B j, [], none, none⟩ rfl
  obtain ⟨s, k, e, -⟩ := ok.ok.flies j (seated ht j) 0 (Nat.zero_le _)
  let g : (x : Need Tri) → x.Ans := fun | .ora z => S.g z | .stream .. => 0 | .tag .. => 0 | .check .. => true
  obtain ⟨y, ey⟩ := eval_onward g S.t { batch := some ⟨j, ⟨S.t, []⟩, ownOf S.t S.T 0 S.B j, [], none, none⟩ } ⟨j, ⟨S.t, []⟩, S.own j, [], none, none⟩ (q₂.trans (congrArg (Prod.mk _) e))
  rw [← q₁, ht] at ey
  obtain ⟨s', k', e'⟩ : ∃ s' k', ((fun _ => (none : Option ReadyBatch)) <$> resharing (tH key) j key 1 (code one)) = .send s' k' := ⟨_, _, rfl⟩
  dsimp only [entered, ridAt] at ey
  rw [e'] at ey
  obtain ⟨y', ey'⟩ := eval_onward g (tH key) _ _ (p := .send s' k') (A := []) rfl
  have := congrArg (fun z => (z.2.1.phases 0).map fun b => (b.wait, b.log.head?.map (·.1))) (ey.symm.trans ey')
  have z : (some k, some s) = (some k', some s') := Option.some.inj this
  cases z
  rw [e, e']
theorem lasts (ok : Plot S v) (ht : S.t = tH key) (hj : j ∈ Tri.members 1) : S.N j = 5 ∧ passAt S.t = 3 ∧ ¬ Departs j S.t := by
  have nd : ¬ Departs j S.t := fun u => u.2 (ht ▸ hj)
  have := ok.len j
  rw [if_neg nd, ht, show takesOf (tH key) j = 8 from if_neg ((by decide : ∀ j : Sit, j ∈ Tri.members 1 → j ∉ Tri.members 0) j hj), show passAt (tH key) = 3 from rfl] at this
  exact ⟨by omega, by rw [ht]; rfl, nd⟩
theorem gate_at (ok : Plot S v) (ht : S.t = tH key) (hj : j ∈ Tri.members 1) : ∀ n ≤ 4, Gate (fun _ _ => False) (S.q n j) (4 - n)
  | 0, _ => first_q ok ht j ▸ gate_moving key _ hj
  | n + 1, u => by
    have h := gate_at ok ht hj n (by omega)
    have N := (lasts ok ht hj).1
    obtain ⟨m, k, e, -⟩ := ok.ok.flies j (seated ht j) n (by omega)
    rw [e, show 4 - n = 4 - (n + 1) + 1 by omega] at h
    cases h with
    | fly w => exact (congrArg (fun y => Gate _ y.2 _) (ok.ok.late j (seated ht j) n (by omega) m k e).2).mp ((w _ _).served S.g)
theorem gate_last (ok : Plot S v) (ht : S.t = tH key) (hj : j ∈ Tri.members 1) {s k} (e : S.q 4 j = .send s k) : (s.spread = false ∧ s.lists = true) ∧ ∀ r l, Bad l → k r l = .fail := by
  have h := gate_at ok ht hj 4 le_rfl
  rw [e] at h
  cases h with | last u w => exact ⟨u, w⟩
/-- The list of the run is good, and holds the entry of the party. -/
theorem good_list (ok : Plot S v) (ht : S.t = tH key) (hj : j ∈ Tri.members 1) : ¬ Bad (S.r 7).list ∧ (S.r 7).list j = (S.B 7 j).entry j := by
  obtain ⟨N, pa, -⟩ := lasts ok ht hj
  obtain ⟨s, k, e, -⟩ := ok.ok.flies j (seated ht j) 4 (by omega)
  obtain ⟨s', k', e', -⟩ := ok.ok.flies j (seated ht j) 5 (by omega)
  have := ok.ok.late j (seated ht j) 4 (by omega) s k e
  rw [(gate_last ok ht hj e).1.1, pa] at this
  dsimp only at this
  rw [if_neg Bool.false_ne_true] at this
  refine ⟨fun b => ?_, this.1 (gate_last ok ht hj e).1.2⟩
  have z := this.2
  rw [(gate_last ok ht hj e).2 _ _ b, e'] at z
  cases (Prod.mk.inj z).2
/-- A reply on a bad list stores nothing. -/
theorem replied_bad (ok : Plot S v) (ht : S.t = tH key) (hj : j ∈ Tri.members 1) {m : Memory Tri} (h : Holds S 7 j m) (g : (x : Need Tri) → x.Ans) {r : Broadcast Tri} (b : Bad r.list) (x rid w handed tags) :
    (eval g (replied j S.t m x rid w r handed tags)).2.2 = none := by
  obtain ⟨-, pa, nd⟩ := lasts ok ht hj
  rw [Holds, if_neg (by omega), if_neg fun u => nd u.1, pa] at h
  obtain ⟨p, s, k, -, -, ph, fl, e, -⟩ := h
  obtain ⟨⟨sp, -⟩, no⟩ := gate_last ok ht hj e
  simp only [replied, ph]
  rw [eval_bind]
  have : ∀ q, eval g (hear S.t true p r handed tags) = some (.inr q) → q = .fail := fun q u => by
    unfold hear at u; rw [fl.wait, fl.head] at u; dsimp only at u
    rw [eval_bind, eval_pure, sp, if_neg Bool.false_ne_true, no r _ b] at u
    split_ifs at u
    · cases u
    · have all (z : Option Sit) : z.elim (Sum.inr PartySteps.fail) (fun i => Sum.inl (Response.complaint i)) = (.inr q : Response Tri ⊕ PostCommit Tri (Option ReadyBatch)) → q = .fail := by
        cases z <;> intro v <;> cases v; rfl
      exact all _ (Option.some.inj u)
  generalize eval g (hear S.t true p r handed tags) = z at this
  rcases z with _ | _ | q
  · rfl
  · rfl
  · obtain rfl := this q rfl
    dsimp only
    rw [if_neg nd]
    rfl
def entries (u : Sit → Vals) (j : Sit) : Message Tri := { entry := fun _ => u j }
theorem round_test (key) : F (tH key) 7 = [.echo "tag test" (tH key).receiverList (tH key).receiverList [(false, 8), (true, 16)] []] := rfl
theorem list_test (b : Sit → Message Tri) (hj : j ∈ Tri.members 1) : listOf (tH key) (F (tH key) 7) b j = cut (8, 16) ((b j).entry j) := by
  have o : j ∈ (tH key).receiverList := (mem_sort _).2 hj
  simp [round_test, listOf, ByteMove.Hand.listed, Field.senders, Field.entry, o, Form.span, span]
theorem reply_test (b : Sit → Message Tri) (hj : j ∈ Tri.members 1) : replyTo (tH key) b 7 j = movedTest (Tri.members 1) fun i => (b i).entry i := by
  have c : common (tH key) b 7 = ((Tri.members 1).sort (· ≤ ·)).flatMap fun i => MoulinHelped.pack [(false, 8), (true, 16)] ((b i).entry i) := by
    simp only [common, round_test, commonOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.entry, ite_self]; rfl
  have p : privateOf (tH key) (F (tH key) 7) b (fun _ _ => zeros 1568) j = zeros 64 := by
    simp only [round_test, privateOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, show (tH key).receiverList = _ from sort1,
      Field.sources, Field.senders, Field.targets]
    exact (by decide +kernel : ∀ j : Sit, j ∈ Tri.members 1 → List.flatMap (fun _ => zeros 32) (([ByteMove.Hand.Walk.st 3, ByteMove.Hand.Walk.st 4, ByteMove.Hand.Walk.st 5] : List Sit).filter
      fun x => decide (j ∈ [ByteMove.Hand.Walk.st 3, ByteMove.Hand.Walk.st 4, ByteMove.Hand.Walk.st 5].erase x)) = zeros 64) j hj
  rw [replyTo, c, p]; rfl
theorem tested_cut (u w : Sit → Vals) (h : ∀ i ∈ Tri.members 1, w i = cut (8, 16) (u i)) : movedTest (Tri.members 1) w = movedTest (Tri.members 1) u := by
  have : (((Tri.members 1).sort (· ≤ ·)).flatMap fun i => MoulinHelped.pack [(false, 8), (true, 16)] (w i)) =
      ((Tri.members 1).sort (· ≤ ·)).flatMap fun i => MoulinHelped.pack [(false, 8), (true, 16)] (u i) :=
    List.flatMap_congr fun i m => by rw [h i ((mem_sort _).1 m)]; exact Byte.pack_cut _ _
  simp only [movedTest, this]
theorem bad_of {u l : Sit → Vals} (h : OffLine (Tri.members 1) u) (e : ∀ i ∈ Tri.members 1, l i = cut (8, 16) (u i)) : Bad l := fun ⟨y, w, z⟩ => by
  obtain ⟨c, hc, ne⟩ := h
  exact ne (fit_unique (trio2_inj 1) (trio2_le 1) (by decide) w (fun j m => (e j m).trans (hc j m)) 0 (Nat.zero_le _) ▸ z)
theorem takes_bad (ok : Plot S v) (ht : S.t = tH key) (hj : j ∈ Tri.members 1) {x : Seat Tri} (h : Sits S v 7 j x) {u : Sit → Vals} (own : u j = (S.B 7 j).entry j)
    (b : OffLine (Tri.members 1) u) (ar) : ∀ z ∈ eval a (x.take j W ar (eval a (x.reads j W (.reply (movedTest (Tri.members 1) u))))), z.2.2 = none := by
  obtain ⟨len, hd, hr, -⟩ := h.later (by decide)
  obtain ⟨bt, wt, le, -⟩ := hd.shows
  have form := formPart _ ok.kind
  have dp : x.proc.depth = 7 := by simp only [Proc.depth, bt, if_true, len]
  obtain ⟨list, ow, rd, -⟩ := form.later x (entries u) 7 j (seated ht j) h.task hr dp (by decide) (by rw [ht]; exact (by decide : 7 < 9)) (le.trans own.symm)
  have bl : Bad (gotAt S.t (entries u) 7).list := bad_of b fun i m => by rw [(form.fits _ 7).1.2.1, ht, list_test _ m]; rfl
  rw [show replyTo S.t (entries u) 7 j = movedTest (Tri.members 1) u by rw [ht]; exact reply_test _ hj] at rd
  rw [rd, eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by rw [h.task, ht]; exact Bool.false_ne_true), if_pos ⟨h.live (.inr (ht ▸ hj)), wt _ rfl⟩, Seat.reply, eval_bind]
  dsimp only
  have drop : ∀ z ∈ eval a x.drop, z.2.2 = none := fun z u => by cases u; rfl
  have two {c : Prop} {d : Decidable c} {p q : Acts Tri (Result Tri)} (u : ∀ z ∈ eval a p, z.2.2 = none) (v : ∀ z ∈ eval a q, z.2.2 = none) :
      ∀ z ∈ eval a (@ite _ c d p q), z.2.2 = none := by split_ifs <;> assumption
  have one {α} {p : Acts Tri α} {f : α → Acts Tri (Result Tri)} (u : ∀ z ∈ eval a (f (eval a p)), z.2.2 = none) : ∀ z ∈ eval a (p >>= f), z.2.2 = none := by rw [eval_bind]; exact u
  refine two drop ?_
  refine two ?_ ?_
  all_goals refine one ?_
  all_goals refine two drop ?_
  all_goals refine one ?_
  all_goals refine two ?_ ?_
  all_goals refine one ?_
  all_goals
    refine one ?_
    rw [eval_via, h.task]
    have e := fun w => replied_bad ok ht hj hd (fun z => eval a (x.needs j W x.proc.th z)) bl x.share x.proc.rid w (handAt S.t (entries u) 7 j) 0
    generalize hy : eval _ (replied ..) = y
    obtain ⟨⟨o, _⟩, _, _⟩ := y
    obtain rfl := (congrArg (·.2.2) hy).symm.trans (e _)
    cases o <;> first | exact drop | (exact fun z u => by cases u; rfl) | exact one (one fun z u => by cases u; rfl)
theorem step_bad (ok : Plot S v) (ht : S.t = tH key) (s₂ : S.sto = 5) (hj : j ∈ Tri.members 1) {d : Desk Tri} (h : Desked S v 1 [] 8 j d) {u : Sit → Vals} (own : u j = (S.B 7 j).entry j)
    (b : OffLine (Tri.members 1) u) : (eval a (d.step j W (.inr (.feed 1 (.reply (movedTest (Tri.members 1) u)))))).2.named = [] := by
  obtain ⟨κ, nm⟩ := h.named
  rw [(lasts ok ht hj).2.1, s₂, if_neg (by omega)] at nm
  obtain ⟨x, hx, sit⟩ := h.seat 7 rfl
  have e := takes_bad (a := a) ok ht hj sit own b d.armed
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, eval_pure]
  generalize eval a (x.take ..) = z at e
  have er (d' : Desk Tri) (c : Prop) [Decidable c] : (if c then d'.erase 1 else d').named = d'.named := by split_ifs <;> rfl
  rw [er]
  rcases z with _ | ⟨w, c, y⟩
  · exact nm
  · obtain rfl : y = none := e _ rfl
    exact (List.append_nil _).trans nm
theorem off_some {l : Sit → Vals} (good : ¬ Bad l) (short : ∀ j ∈ Tri.members 1, cut (8, 16) (l j) = l j) (i : Sit) : ∃ u : Sit → Vals, u i = l i ∧ OffLine (Tri.members 1) u := by
  obtain ⟨y, e, z⟩ := not_not.1 good
  have line (j : Sit) (m : j ∈ Tri.members 1) : l j = curve 1 y (Tri.point j) := fit_spec e j m
  let δ : Vals := Pi.single 0 (1, 0)
  refine ⟨fun j => l j + ((Tri.point j : Twin) - Tri.point i) • δ, by simp, fun k => if k = 0 then y 0 - (Tri.point i : Twin) • δ else y 1 + δ, fun j m => ?_, fun w => ?_⟩
  · have c : cut (8, 16) (l j + ((Tri.point j : Twin) - Tri.point i) • δ) = l j + ((Tri.point j : Twin) - Tri.point i) • δ := by
      rw [← short j m]
      funext k
      by_cases u : k = 0
      · subst u; simp [cut]; rfl
      · simp [cut, δ, u]; omega
    rw [c, line j m]
    simp only [curve, sum_range_succ, range_zero, sum_empty, pow_zero, one_smul, zero_add, pow_one, if_true, one_ne_zero, if_false, smul_add, sub_smul]
    abel
  · have a := congrFun ((LinearEquiv.map_eq_zero_iff _).1 (congrArg Prod.fst w)) 0
    have a' := congrFun ((LinearEquiv.map_eq_zero_iff _).1 (congrArg Prod.fst z)) 0
    have p : ((Tri.point i : ℕ) : Moulin.Fp) = 0 := by simpa [δ, show (y 0 0).1 = 0 from a'] using a
    rw [ZMod.natCast_eq_zero_iff] at p
    have := Nat.le_of_dvd ((MoulinHelped.Witness.trio_ok 2).1 i).1 p
    have := ((MoulinHelped.Witness.trio_ok 2).1 i).2
    have : 128 < Moulin.P := by decide
    omega
theorem upTo (ok : Plot S v) (form : Forms S.t) (p b₀) (N) (hN : N ≤ 32) : ∃ l, ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ seats S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M N ∅ (after o l c₀) := by
  refine all_rounds (N := 32) (X := fun n D => ∃ l, ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ seats S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → Opens S v p b₀ c₀ →
    Stands S v p c₀ M 0 ∅ c₀ → Stands S v p c₀ M n D (after o l c₀)) (fun n _ D j hD ⟨l, h⟩ => ?_)
    (fun n _ ⟨l, h⟩ => ⟨l, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun j => by rw [level, level, lvl_next]⟩) ⟨[], fun _ _ _ _ _ _ _ _ _ _ z => z⟩ N hN
  by_cases u : j ∈ seats S.t ∧ n ≤ takesOf S.t j
  swap
  · refine ⟨l, fun o a T c₀ M s q f m op z => (h o a T c₀ M s q f m op z).same fun i => ?_⟩
    by_cases e : i = j
    · subst e; unfold level; split_ifs with w
      · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
      · rfl
    · exact level_other e
  obtain ⟨hj, hn⟩ := u
  refine ⟨l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun o a T c₀ M s q f m op z => ?_⟩
  have h := h o a T c₀ M s q f m op z
  rw [after_append, after_cons]
  generalize after o l c₀ = c at h ⊢
  have dk := h.desk j hj
  rw [level, if_pos hj, lvl_out hD, min_eq_left (by omega)] at dk
  show Stands S v p c₀ M n _ (eval o (rule.answer (.step j 0 (.inr _)) c)).2
  rcases n with _ | n
  · obtain ⟨κ₀, nm⟩ := dk.named
    obtain ⟨src, κ, g₁, g₂, g₃⟩ := op.2 j hj _ (nm.trans (by rw [if_neg (by omega), List.append_nil]))
    obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear g₁
    obtain ⟨d₁, d₂, -, d₄⟩ := dk.opens ok form (q j) hj g₂ g₃ src
    rw [if_pos rfl, e]
    exact h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) hj (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    exact h.step hD hj hn m cl d₁ d₂ d₄ fun z u => by rw [d₃] at u; cases u
theorem needsTest : MoveNeedsTest := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂⟩ := plots formPart
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  obtain ⟨l₁, h₁⟩ := whole ok (formPart _ ok.kind) 0 fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)
  obtain ⟨l₂, h₂⟩ := upTo ok' (formPart _ ok'.kind) 1 (fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)) 8 (by decide)
  let j₀ : Sit := ⟨0, by decide⟩
  have a₁ : seats S.t = Tri.members 0 := t₁ ▸ MoulinHelped.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : seats S'.t = univ := t₂ ▸ all_seats _
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  have short (j) (m : j ∈ Tri.members 1) : (S'.r 7).list j = cut (8, 16) ((S'.B 7 j).entry j) := by
    rw [ok'.got, ((formPart _ ok'.kind).fits _ 7).1.2.1, t₂, list_test _ m]
  refine ⟨Tri, kem, S.g, f, l₁ ++ l₂, (S'.r 7).list, S.key, 1, 1, start, MoulinHelped.Witness.trio_ok 2, rfl, rfl, rfl, by rw [home]; decide, by decide, fun m i hi => ?_⟩
  obtain ⟨a, q, -, st⟩ := tb m
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  have z₁ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  generalize hc : after (tableAt S.g f m) l₁ start = c at z₁
  have lv (j) (u : j ∈ Tri.members 0) : level S 32 ∅ j = 32 := by rw [level_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  have z₂ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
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
      rw [level_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ seats S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  have out : i ∉ seats S.t := a₁ ▸ (other i).2 hi
  have dk := z₂.desk i (a₂ ▸ mem_univ _)
  rw [level_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) i = 8 from if_neg ((other i).2 hi), z₁.rest i out] at dk
  have dk : Desked S' _ 1 [] 8 i _ := dk
  have ends (y : Bytes) : ∃ u w, after (tableAt S.g f m) (l₁ ++ l₂ ++ [(i, .feed 1 (.reply y))]) start =
      let c₀ := after (tableAt S.g f m) l₂ c; let z := eval (a i) ((c₀.state i).1.1.2.step i W (.inr (.feed 1 (.reply y))))
      ⟨c₀.log.add (.step i 0 (.inr (.feed 1 (.reply y))) z.1 []), update c₀.state i ((((0, 0), z.2), u), w), c₀.shared⟩ := by
    obtain ⟨u, w, e, -⟩ := st _ i _ _ z₂.clear (.feed 1 y)
    exact ⟨u, w, by rw [after_append, after_append, hc, after_cons, e]; rfl⟩
  refine ⟨?_, ⟨_, eval_mem _ _, ?_⟩, fun u own off => ⟨_, eval_mem _ _, ?_⟩, off_some (good_list ok' t₂ hi).1 (fun j m => by rw [short j m]; funext k; simp only [cut]; split_ifs <;> rfl) i⟩
  · refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · have t : movedTest (Tri.members 1) (S'.r 7).list = replyTo S'.t (S'.B 7) 7 i := by rw [tested_cut _ _ short, t₂, reply_test _ hi]
    obtain ⟨u, w, e⟩ := ends (movedTest (Tri.members 1) (S'.r 7).list)
    obtain ⟨⟨κ, nm⟩, -⟩ : (∃ κ, _) ∧ True := ⟨(dk.feeds ok' (formPart _ ok'.kind) (g₂ ▸ q i) (a₂ ▸ mem_univ i)
      (fun j h out => by rw [t₂, T₂]; exact ((q i).move ..).trans (by split_ifs <;> rfl)) (by rw [t₂, show takesOf (tH S.key) i = 8 from if_neg ((other i).2 hi)]; decide)).1.named, trivial⟩
    rw [(lasts ok' t₂ hi).2.1, s₂, if_pos (by omega), ← t] at nm
    show Stored (seen (after _ _ start)) _ ∧ ∃ r ∈ ((after _ _ start).state i).1.1.2.records, _
    rw [e]
    refine ⟨let ⟨i, r, x, y, n, u, v, _⟩ := key₁; ⟨i, r, x, y, n, .tail _ (z₂.kept u), v⟩, _, List.mem_map.2 ⟨(zeros 64, S'.key, S'.v i, κ), ?_, rfl⟩, k₂⟩
    dsimp only; rw [update_self]; dsimp only; rw [nm]; exact .head _
  · obtain ⟨u', w, e⟩ := ends (movedTest (Tri.members 1) u)
    show ((after _ _ start).state i).1.1.2.named = []
    rw [e]; dsimp only; rw [update_self]
    exact step_bad ok' t₂ s₂ hi dk (own.trans (good_list ok' t₂ hi).2) off
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.Moved
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem move_needs_test : MoveNeedsTest := Seen.Moved.needsTest
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
