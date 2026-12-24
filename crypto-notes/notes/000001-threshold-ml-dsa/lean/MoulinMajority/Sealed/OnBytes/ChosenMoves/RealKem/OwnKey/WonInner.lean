import MoulinMajority.Sealed.OnBytes.Keys.Witness.WonProof
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Game
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.WonStatement
/-! # A run that wins the goal: the plan and the inner steps -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Won
section
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
abbrev tK : Task Tri := .keygen 0
abbrev kem : MoulinMajority.Kem := MoulinMajority.ByteMove.Wit.plainKem
abbrev W : Wire Tri := wire kem Tri
abbrev F (n : ℕ) : List (Field Tri) := MoulinMajority.ByteMove.Run.at' tK n
def parts : List Bytes := [text "moulin-m-1", [1], [0], zeros 64, counted [1, 2, 3], [], text "sealed"]
def replyTo (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf tK (F n) b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf tK (F n) b (fun _ _ => zeros 1568) i ++ (if n ≤ 1 then [] else zeros 48) ++ zeros 192
structure Quiet (g : Oracles) (T : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (ora : ∀ κ z, a (.old κ (.ora z)) = g z) (hash : ∀ κ x, a (.old κ (.hash x)) = (0 : Dig)) (cts : ∀ c, a (.cts c) = (0 : Dig)) (nonce : ∀ κ s, a (.old κ (.nonce s)) = (0 : Dig))
  due : ∀ κ v s, a (.old κ (.due v s 0)) = true
  check : ∀ κ j v x, a (.old κ (.check j v x 0)) = true
  flow : ∀ j h rid out, a (.flow j h rid out ∅) = if out then T i j else T j i
  wide : ∀ s th, a (.wide s th) = (0 : Vals)
  cohort : ∀ y ρ, a (.cohort y ρ) = (0 : Rear)
abbrev Board := Config (RealKem.real kem W)
abbrev rule : Model (RealKem.real kem W) := .static fun c => c.T - 1
def seed (i : Sit) : Dig := fun _ => .ofNat 256 i
structure Clear (c : Board) : Prop where
  (clean : ∀ i, ¬ c.log.Corrupt i) (zero : ∀ i, (c.state i).1.1 = (0, 0)) (pk : ∀ i, (c.state i).2.pk = RealKem.publicKeys kem seed) (made : ∀ i, ∀ y ∈ (c.state i).2.made, y.2 = 0)
def start : Board := ⟨⟨([], ()), []⟩, fun i => (((0, 0), {}), { seed := seed i, pk := RealKem.publicKeys kem seed }), RealKem.publicKeys kem seed⟩
structure FormPart : Prop where
  shape : W.shape parts 0 0 = some (tK, [])
  first : ∀ (a : Seat Tri) i b, a.proc.t = tK → a.proc.depth = 0 → ∃ cts list own, a.reads i W (.reply (replyTo b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts tK i own = some cts ∧ list i = 0 ∧ list.row.getD ((placed tK (everyone tK)).idxOf i) 0 = list i
  later : ∀ (a : Seat Tri) i b n, a.proc.t = tK → a.proc.depth = n → 1 ≤ n → n < 27 → lastEntry i a.proc.memory = (b i).entry i →
    ∃ r list own, a.reads i W (.reply (replyTo b n i)) = pure (.layer (.reply r (handOf tK (F n) b i) 0 (if n ≤ 1 then none else some 0) list own)) ∧
      MoulinMajority.ByteMove.Run.Fits tK (F n) b r ∧ r.request = ([], []) ∧ list i = 0
theorem placed_tK (s : Finset Sit) : placed tK s = s.sort (· ≤ ·) := by
  simp [placed, show tK.receivers = ∅ from rfl]
theorem bare_tK : bare tK = tK := rfl
end
section
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (ownOf outOf)
open MoulinMajority.Witness (servedLog)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send)
variable {α β : Type}

theorem eval_hear {O Q : Type} {R : Q → Type} (n : (x : Need Tri) → x.Ans) (t late) (a : Run Tri O O Q R β) {r handed tags k s b} (hw : a.wait = some k)
    (hl : a.log.head? = some (s, b)) (l) (e : l = if s.spread then handed false else r.list) (own : s.lists → l a.party = b.entry a.party)
    (ok : ∀ j ∈ s.echo.erase a.party, n (.check t j late a.transcript.past (l j) (tags j)) = true) : eval n (hear t late a r handed tags) = some (.inr (k r l)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← e, if_neg (fun u => u.2 (own u.1)), filter_eq_empty_iff.2 fun j m u => by
    have := ok j m; simp only [eval_call] at u; rw [this] at u; cases u]
  rfl
/-- The first share that the steps l store. -/
def firstOf (own : OutputShares) (l : List Ask) : Option (KeyInfo × Vals) := (ByteMove.Run.stores l).head?.map fun y => (y.1, y.2 own)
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
theorem eval_onward (n : (x : Need Tri) → x.Ans) (m : Memory Tri) (a : Phase Tri) {p A s k} (h : servedLog (fun z => n (.ora z)) p = (A, .send s k)) :
    ∃ y, eval n (onward tK m a p) = ((.sent (s.body a.own), y),
      { m with phases := update m.phases 0 (some { a with wait := some k, log := (s, s.body a.own) :: a.log }) }, firstOf a.own A) := by
  rw [onward, eval_bind, eval_asking n _ _ h, eval_bind]
  dsimp only
  rw [eval_send]; exact ⟨_, rfl⟩

/-- The values of the run. -/
structure Plot where
  (g : Oracles) (T : Table Tri) (B : ℕ → Sit → Message Tri) (key : KeyInfo) (κ : Sit → PrepResult Tri) (A : ℕ → Sit → List Ask)
  (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
variable (S : Plot)
def Plot.own (j : Sit) : OutputShares := outOf tK S.T 0 S.B S.κ j + Pi.single .wideMask 0
abbrev Plot.Fits (n : ℕ) (r : Broadcast Tri) : Prop := MoulinMajority.ByteMove.Run.Fits tK (F n) (S.B n) r
structure Plot.Ok : Prop where
  (plain : Plain S.T) (first : ∀ j, S.p 0 j = tK.plan.party tK j) (done : ∀ j, S.p 23 j = .done (S.κ j))
  early : ∀ n < 23, ∀ j, ∃ m k, S.p n j = .send m k ∧ m.spread = false ∧ (∀ o, ByteMove.Run.Has tK S.T 0 S.B n j o → m.body o = S.B n j) ∧
    (m.lists → listOf tK (F n) (S.B n) j = (S.B n j).entry j) ∧ ∀ r, S.Fits n r → k r r.list = S.p (n + 1) j
  enter : ∀ j, servedLog S.g ((fun _ => none) <$> keygenFinish tK j 0 0 0) = (S.A 0 j, S.q 0 j)
  flies : ∀ n ≤ 4, ∀ j, ∃ m k, S.q n j = .send m k ∧ m.body (S.own j) = S.B (23 + n) j
  late : ∀ n < 4, ∀ j m k, S.q n j = .send m k → let l := if m.spread then handOf tK (F (23 + n)) (S.B (23 + n)) j false else listOf tK (F (23 + n)) (S.B (23 + n))
    (m.lists → l j = (S.B (23 + n) j).entry j) ∧ ∀ r, S.Fits (23 + n) r → servedLog S.g (k r l) = (S.A (n + 1) j, S.q (n + 1) j)
  stores : ∀ j, ∃ sh, ByteMove.Run.stores (S.A 4 j) = [(S.key, sh)]
theorem plot : ∃ S : Plot, S.Ok := by
  obtain ⟨g, T, B, key, v, κ, A, q, ⟨pl, -, p, e, p0, pd, pe⟩, -, -, ⟨l0, e', ll⟩, st⟩ := MoulinMajority.ByteMove.Run.keyRun_zero
  refine ⟨⟨g, T, B, key, κ, A, q, p⟩, pl, p0, pd, fun n hn j => ?_, l0, fun n hn j => ?_, fun n hn j m k a => ?_, fun j => (st j).2.1.imp fun _ h => h.1⟩
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j
    exact ⟨m, k, a, b, c, d.2.1, f⟩
  · rcases hn.lt_or_eq with hn | rfl
    · obtain ⟨m, k, a, b, -⟩ := ll n hn j; exact ⟨m, k, a, b⟩
    · exact (st j).2.2
  · obtain ⟨m', k', a', -, c, d⟩ := ll n hn j
    cases a.symm.trans a'
    exact ⟨c.2.1, d⟩
/-- The run b of party j has taken n replies and has sent its next message. -/
structure Flying {H O Q : Type} {R : Q → Type} (n : ℕ) (j : Sit) (b : Run Tri H O Q R β) (s : Outgoing Tri O) (k) : Prop where
  (party : b.party = j) (task : b.transcript.task = tK) (len : b.transcript.past.length = n) (quiet : ∀ r ∈ b.transcript.past, r.request.1 = [])
  (wait : b.wait = some k) (head : b.log.head? = some (s, S.B n j))
def Shapes (j : Sit) (p : PreCommit Tri (PrepResult Tri)) (past : List (Broadcast Tri)) : Prop :=
  ∃ fin live, Follows (MoulinMajority.Linking.Keep.okEarly tK j) (fun _ => True) (fun _ _ => True) fin p past live
def Early (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ b s k, m = { batch := some b } ∧ Flying S n j b s k ∧ S.p n j = .send s k ∧
  ByteMove.Run.Has tK S.T 0 S.B n j b.own ∧ b.own.dither = 0 ∧ Shapes j (.send s k) b.transcript.past
def Late (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ b s k, m.batch.isSome ∧ m.phases 0 = some b ∧ Flying S (23 + n) j b s k ∧ S.q n j = .send s k ∧ b.own = S.own j
/-- The memory after n replies. -/
def Holds (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := if n < 23 then Early S n j m else Late S (n - 23) j m
variable {S} {j : Sit} {n : ℕ} {m : Memory Tri} {g : (x : Need Tri) → x.Ans}
theorem shapes_first (j : Sit) : Shapes j (tK.plan.party tK j) [] :=
  ⟨_, 0, (MoulinMajority.Linking.Core.member_shape (t := tK) (i := j) MoulinMajority.Witness.mk0_ok
    (mem_union_left _ (by rw [show tK.parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ j))).follows⟩
theorem Shapes.next {s k past} (h : Shapes j (.send s k) past) (r l) : Shapes j (k r l) (r :: past) := let ⟨f, _, h⟩ := h; ⟨f, _, h.2 r l⟩
theorem Shapes.echo {s k past} (h : Shapes j (.send s k) past) (e : ((F past.length).find? MoulinMajority.Linking.Field.Tags).isSome = false) : s.echo = ∅ := by
  obtain ⟨_, _, h⟩ := h
  have := h.1.2.1
  unfold MoulinMajority.Linking.Shaped at this
  rw [show (tK.rounds.getD past.length []).find? MoulinMajority.Linking.Field.Tags = none from Option.isSome_eq_false_iff.1 e |> Option.isNone_iff_eq_none.1] at this
  exact this
/-- Round 2. -/
theorem dealt_at (ok : S.Ok) (hT : ∀ i out, g (.stream tK i out) = if out then S.T j i else S.T i j) :
    ∃ y m, eval g (dealt j tK) = ((.sent (S.B 1 j), y), m) ∧ Early S 1 j m := by
  obtain ⟨s₀, k₀, e₀, -, -, -, nx⟩ := ok.early 0 (by omega) j
  obtain ⟨s, k, e, -, bd, -⟩ := ok.early 1 (by omega) j
  have fit : S.Fits 0 {} := ⟨rfl, funext fun i => by
    rw [listOf, (MoulinMajority.ByteMove.Run.Walk.listed_first (b := S.B 0) (ν := fun _ => []) (ct := fun _ _ => []) (MoulinMajority.ByteMove.Run.Walk.shape (.inl rfl)).first i i).2]; rfl,
    rfl, rfl, rfl⟩
  have one : k₀ {} 0 = .send s k := (nx {} fit).trans e
  have sh : Shapes j (.send s k) [{}] := by have := shapes_first j; rw [← ok.first, e₀] at this; exact one ▸ this.next {} 0
  have has : ByteMove.Run.Has tK S.T 0 S.B 1 j ⟨fun i => (S.T j i, S.T i j), 0, 0⟩ := ⟨fun _ => rfl, fun u => by omega⟩
  unfold dealt
  rw [eval_bind, ← ok.first, e₀]
  dsimp only
  generalize hk : eval g (each Tri.n _) = ks
  obtain rfl : ks = fun i => (S.T j i, S.T i j) := by
    rw [← hk, eval_each]; funext i; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, hT, hT]; rfl
  rw [one, eval_bind, eval_send, eval_pure]
  dsimp only
  rw [bd _ has]
  exact ⟨_, _, rfl, _, s, k, rfl, ⟨rfl, rfl, rfl, by simp, rfl, rfl⟩, e, has, rfl, sh⟩
/-- A later reply, whose tags pass. -/
theorem replied_at (ok : S.Ok) (ora : ∀ z, g (.ora z) = S.g z) (h1 : 1 ≤ n) (hn : n < 27) (h : Holds S n j m) {r : Broadcast Tri} (fit : S.Fits n r) (rq : r.request = ([], []))
    (check : ∀ i e late past, i ≠ j → (e = listOf tK (F n) (S.B n) i ∧ (((F n).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 23 ≤ n) ∨
      e = handOf tK (F n) (S.B n) j false i ∧ 23 ≤ n) → g (.check tK i late past e 0) = true) (v) :
    ∃ b y m' z, eval g (replied j tK m v 0 0 r (handOf tK (F n) (S.B n) j) 0) = ((.sent b, y), m', z) ∧ Holds S (n + 1) j m' ∧ (n = 26 → ∃ x, z = some (S.key, x)) := by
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
      refine ⟨_, _, _, _, rfl, ?_, by omega⟩
      rw [Holds, if_pos last]
      exact ⟨_, s₂, k₂, rfl, ⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, by rw [bd _ has']; rfl⟩, e₂, has', d0,
        e₂ ▸ nx r fit ▸ sh.next r r.list⟩
    · obtain rfl : n = 22 := by omega
      obtain ⟨s₂, k₂, e₂, bd⟩ := ok.flies 0 (by omega) j
      have cz : code 0 = 0 := by simp [code, Nat.ofDigits_eq_foldr]
      rw [ok.done]; dsimp only [entered]
      rw [cz, own]
      obtain ⟨y, ey⟩ := eval_onward g { batch := some b' } ⟨j, b'.transcript, S.own j, [], none, none⟩ (go ▸ (ok.enter j).trans (by rw [e₂]))
      refine ⟨_, _, _, _, ey, ?_, by omega⟩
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
    refine ⟨_, _, _, _, by simp only [replied, ph]; rw [eval_bind, hr]; exact ey, ?_, fun u => ?_⟩
    · rw [Holds, if_neg (by omega), show 23 + n + 1 - 23 = n + 1 by omega]
      refine ⟨_, s₂, k₂, bt, MoulinMajority.Sealed.Seen.put_at .., ?_, e₂, ?_⟩
      exacts [⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) (own ▸ bd)⟩, own]
    · obtain rfl : n = 3 := by omega
      obtain ⟨sh, st⟩ := ok.stores j
      exact ⟨_, by rw [firstOf, st]; rfl⟩
end
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Won
