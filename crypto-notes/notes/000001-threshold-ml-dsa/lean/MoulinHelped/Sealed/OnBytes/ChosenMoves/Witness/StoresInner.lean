import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresPlan
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresScript
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.LastScript
import MoulinHelped.Sealed.OnBytes.Witness.RunBase
import MoulinHelped.Witness.Runs.MoreHandAll
/-! # The inner steps of the run that makes a key and moves it -/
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
open MoulinHelped.ByteMove.Hand (ownOf outOf Sc Has)
open MoulinHelped.Witness (servedLog)
open MoulinHelped.Linking (Follows Fields Picks)
open MoulinHelped.Sealed.OnBytes.Run (eval_send)
variable {α β : Type}

theorem eval_hear {O Q : Type} {R : Q → Type} (n : (x : Need Tri) → x.Ans) (t late) (a : Run Tri O O Q R β) {r handed tags k s b} (hw : a.wait = some k)
    (hl : a.log.head? = some (s, b)) (l) (e : l = if s.spread then handed false else r.list) (own : s.lists → l a.party = b.entry a.party)
    (ok : ∀ j ∈ s.echo.erase a.party, n (.check t j late a.transcript.past (l j) (tags j)) = true) : eval n (hear t late a r handed tags) = some (.inr (k r l)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← e, if_neg (fun u => u.2 (own u.1)), filter_eq_empty_iff.2 fun j m u => by
    have := ok j m; simp only [eval_call] at u; rw [this] at u; cases u]
  rfl
/-- The first share that the steps l store. -/
def firstOf (own : OutputShares) (l : List Ask) : Option (KeyInfo × Vals) := (ByteMove.Hand.stores l).head?.map fun y => (y.1, y.2 own)
theorem eval_asking (n : (x : Need Tri) → x.Ans) (own) (p : PostCommit Tri β) {A s k} (h : servedLog (fun z => n (.ora z)) p = (A, .send s k)) :
    eval n ((asking own p).via fun z => call (Need.ora z)) = (.send s k, firstOf own A) := by
  rw [eval_via]
  induction p generalizing A with
  | ask x f ih =>
    cases x with
    | store key sh =>
      obtain ⟨rfl, e⟩ := Prod.mk.inj h
      rw [asking, eval_map, ih _ (Prod.ext rfl e)]; rfl
    | spend => cases (Prod.mk.inj h).2
    | offsets => cases (Prod.mk.inj h).2
    | matrix => obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact (eval_bind ..).trans (ih _ (A := (servedLog _ (f _)).1) (Prod.ext rfl e))
    | weights => obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact (eval_bind ..).trans (ih _ (A := (servedLog _ (f _)).1) (Prod.ext rfl e))
    | report => obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact (eval_bind ..).trans (ih _ (A := (servedLog _ (f _)).1) (Prod.ext rfl e))
  | send => cases h; rfl
  | done => cases (Prod.mk.inj h).2
  | fail => cases (Prod.mk.inj h).2
theorem eval_onward (n : (x : Need Tri) → x.Ans) (t) (m : Memory Tri) (a : Phase Tri) {p A s k} (h : servedLog (fun z => n (.ora z)) p = (A, .send s k)) :
    ∃ y, eval n (onward t m a p) = ((.sent (s.body a.own), y),
      { m with phases := update m.phases 0 (some { a with wait := some k, log := (s, s.body a.own) :: a.log }) }, firstOf a.own A) := by
  rw [onward, eval_bind, eval_asking n _ _ h, eval_bind]
  dsimp only
  rw [eval_send]; exact ⟨_, rfl⟩

theorem phase_at {d : DecidableEq ℕ} (z) (f : ℕ → Option (Phase Tri)) (y) : (Memory.mk z (@update _ _ d f 0 (some y))).phases 0 = some y := @update_self _ _ d 0 (some y) f
theorem follows_served {ok call fin g} {p : PostCommit Tri β} {past live A s k} (h : Follows ok call Picks fin p past live) (e : servedLog g p = (A, .send s k)) :
    Follows ok call Picks fin (.send s k) past live := by
  induction p generalizing A with
  | ask x f ih =>
    cases x with
    | spend => cases (Prod.mk.inj e).2
    | offsets => cases (Prod.mk.inj e).2
    | _ => exact ih _ (h.2 _ trivial) (Prod.ext rfl (Prod.mk.inj e).2)
  | send => cases e; exact h
  | done => cases (Prod.mk.inj e).2
  | fail => cases (Prod.mk.inj e).2
theorem follows_map {ok call} {p : PostCommit Tri α} {past live} (f : α → β) (h : Follows ok call Picks (fun _ _ => True) p past live) :
    Follows ok (fun _ => True) Picks (fun _ _ => True) (f <$> p) past live := by
  induction p generalizing past live with
  | ask x k ih => exact ⟨trivial, fun y u => ih y (h.2 y u)⟩
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | done => trivial
  | fail => trivial
theorem kind_ok {t : Task Tri} (k : Kind t) : t.Ok := by
  obtain rfl | ⟨key, h, rfl⟩ := k
  exacts [MoulinHelped.Witness.make_ok_trio2, MoulinHelped.Witness.More.th_ok h]
theorem code_zero : code 0 = 0 := by simp [code, Nat.ofDigits_eq_foldr]
theorem code_one : code one = 1 := by decide +kernel

/-- The values of a run fit the machines, where v holds the shares that the starts read. -/
structure Plot (S : Sc) (v : Sit → Vals) : Prop where
  (ok : S.Ok) (kind : Kind S.t) (got : ∀ n, S.r n = gotAt S.t (S.B n) n) (len : ∀ j, passAt S.t + S.N j + (if Departs j S.t then 2 else 0) = takesOf S.t j)
  idle : ∀ j, Departs j S.t → S.N j = 0 ∧ passAt S.t = 3 ∧ S.sto = 5 ∧ (∀ s k, S.q 0 j = .send s k → s.echo = ∅ ∧ ¬ s.lists) ∧ S.B 4 j = {} ∧ S.B 5 j = {}
  ends : ∀ key, S.t = tH key → ∀ j ∈ S.t.receivers, ∃ x, S.q 5 j = .send { echo := S.t.receivers } fun _ _ => .ask (.report x) fun _ => .done none
  enter : ∀ j ∈ seats S.t, ∀ m (a : Batch Tri), a.own = ownOf S.t S.T 0 S.B j → ∃ q, entered j S.t m (v j) (ridAt S.t) 0 a (S.κ j) =
    onward S.t { m with batch := some a } ⟨j, a.transcript, S.own j, [], none, none⟩ q ∧ servedLog S.g q = (S.A 0 j, S.q 0 j) ∧
    ∀ past : List _, past.length = passAt S.t → Follows (Fields S.t j) (fun _ => True) Picks (fun _ _ => True) q past 0
theorem plots (form : FormPart) : ∃ S S' : Sc, Plot S 0 ∧ Plot S' (fun j => if j ∈ Tri.members 0 then S.v j else 0) ∧ S.t = tK ∧ S'.t = tH S.key ∧ S.key.committee = 0 ∧
    S'.g = S.g ∧ S'.T = 0 ∧ S'.key = { S.key with runNo := 1, committee := 1 } ∧ S.sto = 8 ∧ S'.sto = 5 := by
  obtain ⟨g, T, B, key, v, K⟩ := MoulinHelped.ByteMove.Hand.keyRun_zero
  obtain ⟨κ, A, q, ⟨pl, p, p0, pd, pe⟩, wd, home, ll, st⟩ := K
  have k₂ : Kind (tH key) := .inr ⟨key, home, rfl⟩
  let v' (j : Sit) : Vals := if j ∈ Tri.members 0 then v j else 0
  let r (n) := gotAt tK (B n) n
  let r' (n) := gotAt (tH key) (MoulinHelped.ByteMove.Hand.handB key v' n) n
  let I : SessionId Tri := (tK, fun _ => none, 0)
  refine ⟨⟨g, tK, T, B, fun _ => 0, key, κ, fun j => outOf tK T 0 B κ j + Pi.single .wideMask 0, fun _ => 8, A, q, p, r, [], 3, 8,
      fun l => ∀ y ∈ l, y.2.1 = key ∧ y.2.2 = v y.1 ∧ y.1 ∈ seats tK, v⟩, MoulinHelped.ByteMove.Hand.handSc g key v' r' [(I, 0)], ⟨?_, .inl rfl, fun _ => rfl, fun _ => by rw [if_neg fun u => nomatch u.1]; rfl, fun _ u => (nomatch u.1), nofun, fun j hj m a e => ?_⟩,
    ⟨MoulinHelped.ByteMove.Hand.hand_ok g v' (fun n => ((form _ k₂).fits _ n).1) rfl (List.lookup_eq_none_iff.2 fun x m => by
      rw [List.mem_singleton.1 m]; exact bne_iff_ne.2 fun e => by have : tH key = tK := congrArg Prod.fst e; cases this), k₂, fun _ => rfl, fun j => ?_, fun j u => ?_,
      fun _ _ => MoulinHelped.ByteMove.Hand.hand_last g v' fun n => ((form _ k₂).fits _ n).1, fun j _ m a e => ?_⟩,
    rfl, rfl, home, rfl, rfl, rfl, rfl, rfl⟩
  · have fits (n) : MoulinHelped.ByteMove.Hand.Fits tK (F tK n) (B n) (r n) := ((form _ (.inl rfl)).fits _ n).1
    refine ⟨pl, p0, pd, show 3 ≤ 23 by decide, rfl, rfl, show 8 ≠ 0 by decide,
      fun j o e => by rwa [show tK.padSet j = tK.parties by simp [Task.padSet, Task.receivers, Task.holders]] at e, fun n hn j hj => ?_,
      fun j hj s f k of a _ c => ?_, fun j hj n hn => ?_, fun j hj n hn m k a => ?_, fun j hj n hn => ?_, fun j hj _ l u y m => ?_⟩
    · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j hj
      exact ⟨m, k, a, b, c, fun u => (congrFun (fits n).2.1 j).trans (d u), f _ (fits n)⟩
    · obtain rfl := c rfl
      refine MoulinHelped.ByteMove.Hand.OnBytes.sup_enter (ρ := 0) rfl ?_
      erw [Sc.past_first _ 22]
      exact (ll j hj).1.trans (congrArg (Prod.mk _) a)
    · obtain ⟨m, k, a, b, -⟩ := (ll j hj).2 n hn; exact ⟨m, k, a, b⟩
    · obtain ⟨m', k', a', -, c⟩ := (ll j hj).2 n hn.le
      cases a.symm.trans a'
      have : (r (passAt tK + n)).list = _ := (fits _).2.1
      show let l := if m.spread then handOf tK (F tK (passAt tK + n)) (B (passAt tK + n)) j false else (r (passAt tK + n)).list; _
      rw [this]
      exact ⟨(c hn).1, (c hn).2 _ (fits _)⟩
    · split_ifs with e
      · exact (show n = 8 from e) ▸ (st j hj).2
      · exact (st j hj).1 n (lt_of_le_of_ne hn e)
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, rfl, hj⟩, u y m]
  · refine ⟨(fun _ => none) <$> keygenFinish tK j 0 0 0, ?_, (ll j hj).1, fun past h => follows_map _ (MoulinHelped.Linking.Core.keying_shape h 0 0 0)⟩
    dsimp only [entered, ridAt] at e ⊢
    rw [code_zero, e, show tK.padSet j = tK.parties by simp [Task.padSet, Task.receivers, Task.holders]]; rfl
  · have d : Departs j (tH key) ↔ j ∈ Tri.members 0 := ⟨fun u => (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j u.2,
      fun u => ⟨rfl, (by decide : ∀ j : Sit, j ∈ Tri.members 0 → j ∉ Tri.members 1) j u⟩⟩
    show 3 + (if _ then 0 else 5) + (if Departs j (tH key) then 2 else 0) = if _ then 5 else 8
    rw [if_congr d rfl rfl]; split_ifs <;> rfl
  · have m : j ∈ Tri.members 0 := (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j u.2
    have te : j ∉ (tH key).testers := by rw [show (tH key).testers = Tri.members 1 from if_neg (show Tri.members 1 ≠ ∅ by decide)]; exact u.2
    refine ⟨if_pos m, rfl, rfl, fun s k e => ?_, rfl, ?_⟩
    · cases e; exact ⟨rfl, nofun⟩
    · show ({ entry := fun _ => if j ∈ (tH key).testers then _ else 0 } : Message Tri) = {}
      rw [if_neg te]; rfl
  · refine ⟨(fun _ => none) <$> resharing (tH key) j key 1 1, ?_, rfl, fun past h => follows_map _ (MoulinHelped.Linking.Core.handing_shape h 1)⟩
    have z := MoulinHelped.ByteMove.Hand.out_zero key v' j
    dsimp only [entered, ridAt, MoulinHelped.ByteMove.Hand.handSc] at e ⊢
    rw [code_one, e]
    refine congrArg (fun o => onward _ _ ⟨j, _, o, [], none, none⟩ _) (funext fun x => ?_)
    unfold outOf at z
    rw [show padOver j ((tH key).padSet j) (ownOf (tH key) 0 0 (MoulinHelped.ByteMove.Hand.handB key v') j).streams .online =
      padOver j (tH key).parties (ownOf (tH key) 0 0 (MoulinHelped.ByteMove.Hand.handB key v') j).streams .online from (MoulinHelped.Witness.padOver_zeroK ..).trans (MoulinHelped.Witness.padOver_zeroK ..).symm, z]
    by_cases u : j ∈ Tri.members 0 <;> cases x <;> simp [MoulinHelped.ByteMove.Hand.handOwn, u, v', MoulinHelped.Witness.cut_zero', MoulinHelped.Witness.skip_zero']
variable (S : Sc)
/-- The run b of party j has taken n replies and has sent its next message. -/
structure Flying {H O Q : Type} {R : Q → Type} (n : ℕ) (j : Sit) (b : Run Tri H O Q R β) (s : Outgoing Tri O) (k) : Prop where
  (party : b.party = j) (task : b.transcript.task = S.t) (len : b.transcript.past.length = n) (quiet : ∀ r ∈ b.transcript.past, r.request.1 = [])
  (wait : b.wait = some k) (head : b.log.head? = some (s, S.B n j))
def Shapes (j : Sit) (p : PreCommit Tri (PrepResult Tri)) (past : List (Broadcast Tri)) : Prop :=
  ∃ fin live, Follows (MoulinHelped.Linking.Keep.okEarly S.t j) (fun _ => True) (fun _ _ => True) fin p past live
def Early (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ b s k, m = { batch := some b } ∧ Flying S n j b s k ∧ S.p n j = .send s k ∧
  Has S.t S.T 0 S.B n j b.own ∧ b.own.dither = 0 ∧ Shapes S j (.send s k) b.transcript.past
def Late (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ b s k live, m.batch.isSome ∧ m.phases 0 = some b ∧ Flying S (passAt S.t + n) j b s k ∧ S.q n j = .send s k ∧ b.own = S.own j ∧
  Follows (Fields S.t j) (fun _ => True) Picks (fun _ _ => True) (.send s k) b.transcript.past live
/-- An old party has sent an empty message after its term. -/
def Idle (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ b k, m.batch.isSome ∧ m.phases 0 = some b ∧ Flying S n j b {} k
/-- The memory after n replies. -/
def Holds (n : ℕ) (j : Sit) (m : Memory Tri) : Prop :=
  if n < passAt S.t then Early S n j m else if Departs j S.t ∧ passAt S.t < n then Idle S n j m else Late S (n - passAt S.t) j m
variable {S} {v : Sit → Vals} {j : Sit} {n : ℕ} {m : Memory Tri} {g : (x : Need Tri) → x.Ans}
theorem Shapes.next {s k past} (h : Shapes S j (.send s k) past) (r l) : Shapes S j (k r l) (r :: past) := let ⟨f, _, h⟩ := h; ⟨f, _, h.2 r l⟩
theorem echo_of {O : Type} {t : Task Tri} {tidy} {s : Outgoing Tri O} (hk : t.slots = 0) (h : Linking.Shaped t j tidy (F t n) s) {i} (u : i ∈ s.echo) :
    ∃ x, (F t n).find? MoulinHelped.Linking.Field.Tags = some x ∧ i ∈ x.senders t ∧ s.spread = (x matches .batched ..) := by
  unfold Linking.Shaped at h
  split at h
  · rw [h] at u; cases u
  · rename_i x e
    rw [h.1, MoulinHelped.Linking.echoOf_plain hk, List.mem_toFinset] at u
    exact ⟨x, e, u, h.2.1.trans (by cases x <;> rfl)⟩
/-- Round 2. -/
theorem dealt_at (ok : Plot S v) (hj : j ∈ seats S.t) (hT : ∀ i out, g (.stream S.t i out) = if out then S.T j i else S.T i j) (fit : (S.r 0).list = 0) :
    ∃ y m, eval g (dealt j S.t) = ((.sent (S.B 1 j), y), m) ∧ Early S 1 j m := by
  have long := ok.ok.long
  obtain ⟨s₀, k₀, e₀, -, -, -, nx⟩ := ok.ok.early 0 (by omega) j hj
  obtain ⟨s, k, e, -, bd, -⟩ := ok.ok.early 1 (by omega) j hj
  have one : k₀ {} 0 = .send s k := by rw [fit, ok.got] at nx; exact nx.trans e
  have sh : Shapes S j (.send s k) [{}] := by
    have : Shapes S j (S.t.plan.party S.t j) [] := ⟨_, 0, (MoulinHelped.Linking.Core.member_shape (kind_ok ok.kind) hj).follows⟩
    rw [← ok.ok.first, e₀] at this; exact one ▸ this.next {} 0
  have has : Has S.t S.T 0 S.B 1 j ⟨fun i => (S.T j i, S.T i j), 0, 0⟩ := ⟨fun _ => rfl, fun u => by omega⟩
  unfold dealt
  rw [eval_bind, ← ok.ok.first, e₀]
  dsimp only
  generalize hk : eval g (each Tri.n _) = ks
  obtain rfl : ks = fun i => (S.T j i, S.T i j) := by
    rw [← hk, eval_each]; funext i; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, hT, hT]; rfl
  rw [one, eval_bind, eval_send, eval_pure]
  dsimp only
  rw [bd _ has]
  exact ⟨_, _, rfl, _, s, k, rfl, ⟨rfl, rfl, rfl, by simp, rfl, rfl⟩, e, has, rfl, sh⟩
theorem first_of {A : List Ask} {c : Prop} [Decidable c] {key own w} (h : if c then ∃ sh, ByteMove.Hand.stores A = [(key, sh)] ∧ sh own = w else ByteMove.Hand.stores A = []) :
    firstOf own A = if c then some (key, w) else none := by
  unfold firstOf; split_ifs at h ⊢
  · obtain ⟨sh, e, rfl⟩ := h; rw [e]; rfl
  · rw [h]; rfl
/-- A reply to an old party that has sent its term. -/
theorem idles {b : Phase Tri} {s k r x} (d : Departs j S.t) (hn : n ≤ 4) (bt : m.batch.isSome) (ph : m.phases 0 = some b) (fl : Flying S n j b s k) (e : s.echo = ∅) (l : ¬ s.lists)
    (rq : r.request = ([], [])) (z : S.B (n + 1) j = {}) : ∃ y m', eval g (replied j S.t m x (ridAt S.t) 0 r 0 0) = ((.sent {}, y), m', none) ∧ Idle S (n + 1) j m' := by
  have hr := eval_hear g S.t true b (r := r) (handed := 0) (tags := 0) fl.wait fl.head _ rfl (fun u => (l u).elim) fun i u => by rw [e] at u; simp at u
  obtain ⟨y, ey⟩ := eval_onward g S.t m { b with transcript := ⟨S.t, r :: b.transcript.past⟩, wait := none } (p := .send {} fun _ _ => .fail) (A := []) rfl
  have e' : eval g (replied j S.t m x (ridAt S.t) 0 r 0 0) = _ := (show _ = eval g (onward S.t m _ (.send {} fun _ _ => .fail)) by
    simp only [replied, ph]; rw [eval_bind, hr]; dsimp only; rw [if_pos d, lingers, fl.len, if_pos hn]).trans ey
  refine ⟨y, _, e', _, _, bt, phase_at .., fl.party, rfl, congrArg (· + 1) fl.len, fun x u => (List.mem_cons.1 u).elim (fun e => by rw [e, rq]) (fl.quiet x), rfl, ?_⟩
  rw [z]; rfl
/-- A later reply, whose tags pass. -/
theorem replied_at (ok : Plot S v) (hj : j ∈ seats S.t) (ora : ∀ z, g (.ora z) = S.g z) (h1 : 1 ≤ n) (hn : n < takesOf S.t j) (h : Holds S n j m)
    (fit : (S.r n).list = listOf S.t (F S.t n) (S.B n)) (rq : (S.r n).request = ([], []))
    (check : ∀ i x late past, i ≠ j → (F S.t n).find? MoulinHelped.Linking.Field.Tags = some x → i ∈ x.senders S.t →
      g (.check S.t i late past (if x matches .batched .. then handOf S.t (F S.t n) (S.B n) j false i else listOf S.t (F S.t n) (S.B n) i) 0) = true) :
    ∃ b y m', eval g (replied j S.t m (v j) (ridAt S.t) 0 (S.r n) (handAt S.t (S.B n) n j) 0) =
      ((.sent b, y), m', if n + 1 = passAt S.t + S.sto then some (S.key, S.v j) else none) ∧ Holds S (n + 1) j m' := by
  have go : (fun z => g (.ora z)) = S.g := funext ora
  have more {past : List (Broadcast Tri)} (q : ∀ x ∈ past, x.request.1 = []) : ∀ x ∈ S.r n :: past, x.request.1 = [] := fun x u =>
    (List.mem_cons.1 u).elim (fun e => by rw [e, rq]) (q x)
  have len := ok.len j; have sto := ok.ok.zero
  by_cases dp : Departs j S.t ∧ 3 ≤ n
  · obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := ok.idle j dp.1
    rw [if_pos dp.1] at len
    have z : S.B (n + 1) j = {} := by rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl <;> assumption
    have up {m'} (u : Idle S (n + 1) j m') : Holds S (n + 1) j m' := by rw [Holds, if_neg (by omega), if_pos ⟨dp.1, by omega⟩]; exact u
    rw [handAt, if_pos dp, if_neg (by omega)]
    rw [Holds, if_neg (by omega)] at h
    split_ifs at h with c
    · obtain ⟨b, k, bt, ph, fl⟩ := h
      exact (idles dp.1 (by omega) bt ph fl rfl nofun rq z).elim fun y ⟨_, u, w⟩ => ⟨_, y, _, u, up w⟩
    · obtain rfl : n = passAt S.t := by have := not_and.1 c dp.1; omega
      rw [Nat.sub_self] at h
      obtain ⟨b, s, k, _, bt, ph, fl, e, -⟩ := h
      exact (idles dp.1 (by omega) bt ph fl (i₄ s k e).1 (i₄ s k e).2 rq z).elim fun y ⟨_, u, w⟩ => ⟨_, y, _, u, up w⟩
  have stay (u : passAt S.t ≤ n) : ¬ Departs j S.t := fun d => dp ⟨d, (ok.idle j d).2.1 ▸ u⟩
  rw [handAt, if_neg dp]
  unfold Holds at h
  split_ifs at h with c c'
  rotate_left
  · exact (stay (by omega) c'.1).elim
  rotate_left
  · obtain ⟨b, s, k, rfl, fl, e, has, d0, sh⟩ := h
    obtain ⟨s', k', e', sp, -, ls, nx⟩ := ok.ok.early n c j hj
    cases e.symm.trans e'
    have hr := eval_hear g S.t false b (r := S.r n) (handed := handOf S.t (F S.t n) (S.B n) j) (tags := 0) fl.wait fl.head (S.r n).list (by rw [sp]; rfl)
      (fun u => by rw [fl.party, ls u]) fun i u => by
        rw [fl.party] at u
        obtain ⟨_, _, w⟩ := sh
        obtain ⟨x, x₁, x₂, x₃⟩ := echo_of (n := n) ok.ok.slots (fl.len ▸ w.1.2.1) (mem_of_mem_erase u)
        have := check i x false b.transcript.past (ne_of_mem_erase u) x₁ x₂
        rwa [← x₃, sp, if_neg (by simp), ← fit] at this
    let b' : Batch Tri := { b with transcript := ⟨S.t, S.r n :: b.transcript.past⟩, wait := none,
                                   own := ⟨b.own.streams, S.t.receives b.transcript.past.length b.own.received (handOf S.t (F S.t n) (S.B n) j), b.own.dither⟩ }
    have own : b'.own = ownOf S.t S.T 0 S.B j := by
      show PartyState.mk _ (if S.t.slots = 0 then _ else _) _ = _
      rw [if_pos ok.ok.slots, fl.len, has.1 h1, d0]
      split_ifs with u
      · subst u; rfl
      · rw [has.2 (by omega)]; rfl
    have z : eval g (replied j S.t { batch := some b } (v j) (ridAt S.t) 0 (S.r n) (handOf S.t (F S.t n) (S.B n) j) 0) = eval g (match k (S.r n) (S.r n).list with
        | .done κ => entered j S.t { batch := some b } (v j) (ridAt S.t) 0 b' κ
        | p => (fun y => (y.1, { batch := some y.2 }, none)) <$> send S.t false b' p) := by
      simp only [replied]; rw [eval_bind, hr]; dsimp only; generalize k (S.r n) (S.r n).list = p; cases p <;> rfl
    rw [z, nx, if_neg (by omega)]
    by_cases last : n + 1 < passAt S.t
    · obtain ⟨s₂, k₂, e₂, -, bd, -⟩ := ok.ok.early (n + 1) last j hj
      have has' : Has S.t S.T 0 S.B (n + 1) j b'.own := ⟨fun _ => by rw [own], fun _ => own⟩
      rw [e₂]; dsimp only
      rw [eval_map, eval_send]
      refine ⟨_, _, _, rfl, ?_⟩
      rw [Holds, if_pos last]
      exact ⟨_, s₂, k₂, rfl, ⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, by rw [bd _ has']; rfl⟩, e₂, has', d0, e₂ ▸ nx ▸ sh.next _ _⟩
    · have en : n + 1 = passAt S.t := by omega
      obtain ⟨s₂, k₂, e₂, bd⟩ := ok.ok.flies j hj 0 (Nat.zero_le _)
      obtain ⟨q, q₁, q₂, q₃⟩ := ok.enter j hj { batch := some b } b' own
      rw [en, ok.ok.done j hj]; dsimp only
      rw [q₁]
      have sv := q₂.trans (congrArg (Prod.mk _) e₂)
      obtain ⟨y, ey⟩ := eval_onward g S.t { batch := some b' } ⟨j, b'.transcript, S.own j, [], none, none⟩ (go ▸ sv)
      have st := first_of (ok.ok.stores j hj 0 (Nat.zero_le _))
      rw [if_neg sto.symm] at st
      refine ⟨_, _, _, ey.trans (by rw [st]), ?_⟩
      have ln : b'.transcript.past.length = passAt S.t := (congrArg (· + 1) fl.len).trans en
      rw [Holds, if_neg (lt_irrefl _), if_neg fun u => lt_irrefl _ u.2, Nat.sub_self]
      refine ⟨_, s₂, k₂, 0, rfl, phase_at .., ?_, e₂, ?_, ?_⟩
      exacts [⟨rfl, rfl, ln, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) bd⟩, rfl, follows_served (q₃ _ ln) sv]
  · obtain ⟨n, rfl⟩ : ∃ x, n = passAt S.t + x := ⟨n - passAt S.t, by omega⟩
    rw [Nat.add_sub_cancel_left] at h
    have nd := stay (Nat.le_add_right ..)
    rw [if_neg nd] at len
    obtain ⟨b, s, k, live, bt, ph, fl, e, own, fo⟩ := h
    obtain ⟨ls, nx⟩ := ok.ok.late j hj n (by omega) s k e
    obtain ⟨s₂, k₂, e₂, bd⟩ := ok.ok.flies j hj (n + 1) (by omega)
    have hr := eval_hear g S.t true b (r := S.r (passAt S.t + n)) (handed := handOf S.t (F S.t (passAt S.t + n)) (S.B (passAt S.t + n)) j) (tags := 0) fl.wait fl.head _ rfl
      (fun u => by rw [fl.party]; exact ls u) fun i u => by
        rw [fl.party] at u
        obtain ⟨x, x₁, x₂, x₃⟩ := echo_of (n := passAt S.t + n) ok.ok.slots (by have := fo.1; unfold Fields at this; rwa [fl.len] at this) (mem_of_mem_erase u)
        have := check i x true b.transcript.past (ne_of_mem_erase u) x₁ x₂
        rw [← x₃, ← fit] at this
        rwa [ite_apply]
    have sv := nx.trans (congrArg (Prod.mk _) e₂)
    obtain ⟨y, ey⟩ := eval_onward g S.t m { b with transcript := ⟨S.t, S.r (passAt S.t + n) :: b.transcript.past⟩, wait := none } (go ▸ sv)
    have st := first_of (ok.ok.stores j hj (n + 1) (by omega))
    refine ⟨_, _, _, by simp only [replied, ph]; rw [eval_bind, hr]; dsimp only; rw [if_neg nd]; exact ey.trans (by dsimp only; rw [own, st, if_congr (show n + 1 = S.sto ↔ passAt S.t + n + 1 = passAt S.t + S.sto by omega) rfl rfl]), ?_⟩
    rw [Holds, if_neg (by omega), if_neg fun u => nd u.1, show passAt S.t + n + 1 - passAt S.t = n + 1 by omega]
    refine ⟨_, s₂, k₂, Linking.liveAt s live, bt, phase_at .., ?_, e₂, ?_, ?_⟩
    exacts [⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) bd⟩, rfl, follows_served (fo.2 _ _) sv]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
