import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Plan
import MoulinHelped.Proof.LinkCoreAll
import MoulinHelped.Proof.ByteEncode
/-! # The states of one process in the run after a move -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Linking (Follows Shaped passAt)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}

variable (N g j) in
def needed (rid old : Dig) (f : Face Tri) (x : Need Tri) : x.Ans := eval (asks g j) (needs j N.form rid old f x)
theorem ev_want (w : (x : Want Tri) → x.Ans) (x : Want Tri) : eval w (want x) = w x := rfl
theorem total_zero : ∀ l : List Sit, total (l.map fun _ => (0 : Mark)) = 0
  | [] => rfl
  | _ :: l => by rw [List.map_cons, total, List.foldr_cons, show List.foldr _ 0 _ = total _ from rfl, total_zero l]; rfl
/-- The pads of the run. -/
def unit : Vals := Pi.single 0 (1, 0)
def sgn (i : Sit) : Vals := (if i.val = 3 then 2 else -1 : ℤ) • unit
theorem signers_eq (key : KeyInfo) : (tb key).signers = S1 := by
  show ({j ∈ S1 | Tri.point j ∈ ({1, 2, 3} : Finset ℕ)} : Finset Sit) = _; decide
theorem card_new : #S1 = 3 := by decide
theorem nth_lane (p : Sit × Sit) : nth (lane p) = if p.1.val = 3 ∧ 3 < p.2.val then unit else 0 := by
  funext k; unfold nth lane unit
  by_cases u : p.1.val = 3 ∧ 3 < p.2.val <;> by_cases z : k = 0 <;> simp [u, z]
theorem block_zero (m k p : ℕ) : block m (zeros k) p = 0 := by
  funext i; simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem taggers_all (d) : taggers (tb key) d = S1 := by unfold taggers; split_ifs <;> rfl
variable (key j) in
def Ready (own : Sit → OutputShares) (p : ReadyBatch) (m : Memory Tri) : Prop := ∃ x₀ x, m.batch = some x₀ ∧ m.phases 0 = some x ∧ m.phases 1 = none ∧
  x.own = own j ∧ x.transcript.task = tb key ∧ x.result = some (some p)
/-- The bytes of reply n + 1. -/
def replyBytes (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (j : Sit) : Bytes :=
  framed (tb key) (rd key n) b j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192
def Bare (past : List (Broadcast Tri)) : Prop := ∀ r ∈ past, r.request.1 = [] ∧ r.word = 0
/-- The steps before the commit point fit the fields of their rounds. -/
def Fitting (key : KeyInfo) (j : Sit) (p : PreCommit Tri (PrepResult Tri)) (past : List (Broadcast Tri)) : Prop := ∃ live,
  Follows (fun past _ m => Linking.Shaped (tb key) j (fun _ => True) ((tb key).rounds.getD past.length []) m) (fun _ => True) (fun _ _ => True) (fun _ _ => True) p past live
theorem follows_mono {O Q : Type} {R : Q → Type} {ok ok' call ans} {fin : List (Broadcast Tri) → β → Prop} (u : ∀ a b c, ok a b c → ok' a b c) :
    ∀ {p : PartySteps Tri O Q R β} {past live}, Follows ok call ans fin p past live → Follows ok' call ans (fun _ _ => True) p past live
  | .done _, _, _, _ | .fail, _, _, _ => trivial
  | .send .., _, _, v => ⟨u _ _ _ v.1, fun r l => follows_mono u (v.2 r l)⟩
  | .ask .., _, _, v => ⟨v.1, fun y c => follows_mono u (v.2 y c)⟩
variable (key T B j) in
def Early (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (n : ℕ) (m : Memory Tri) : Prop := ∃ x s k, m = { batch := some x } ∧ x.party = j ∧
  x.transcript.task = tb key ∧ x.transcript.past.length = n ∧ Bare x.transcript.past ∧ ByteMove.Six.Has (tb key) T 0 B n j x.own ∧ (n = 1 → x.own.dither = 0) ∧ p n j = .send s k ∧
  x.wait = some k ∧ x.log.head? = some (s, B n j) ∧ Fitting key j (.send s k) x.transcript.past
variable (key B j) in
def Late (own : Sit → OutputShares) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (n : ℕ) (m : Memory Tri) : Prop := ∃ x₀ x s k, m.batch = some x₀ ∧
  m.phases 0 = some x ∧ m.phases 1 = none ∧ x.party = j ∧ x.own = own j ∧ x.transcript.task = tb key ∧ x.transcript.past.length = 17 + n ∧
  (∀ r ∈ x.transcript.past, r.request.1 = []) ∧ x.result = none ∧ q n j = .send s k ∧ x.wait = some k ∧ x.log.head? = some (s, B (17 + n) j) ∧
  (s.spread = decide (n = 0) ∧ s.echo = S1) ∧ (∃ P, EveryL P MoulinHelped.Witness.Served (.send s k)) ∧ (n = 0 → ∀ r v s' k', (servedLog h (k r v)).2 = .send s' k' → s'.spread = false ∧ s'.echo = S1)
theorem take_reply {w} {r handed tags sum list own} (lv : a.live = true) (wt : a.waits = true) :
    eval w (a.take j N.form l ar (.reply r handed tags sum list own)) = eval w (a.reply j N.form l r handed tags sum list own) := by
  unfold Proc.take; rw [if_neg (by simp [lv])]; exact congrArg _ (if_pos wt)
theorem fed_reply {y r handed tags sum list own} (e : eval (asks g j) (a.reads j N.form l y) = .reply r handed tags sum list own) (lv : a.live = true)
    (wt : a.waits = true) : fed N g j l ar a y = eval (asks g j) (a.reply j N.form l r handed tags sum list own) := by rw [fed, e, take_reply lv wt]
theorem Early.facts {p} (E : Early key T j B p n a.memory) : a.waits = true ∧ ¬ ready a.memory ∧ lastEntry j a.memory = (B n j).entry j ∧ ∃ x, a.memory.batch = some x := by
  obtain ⟨x, s, k, e, -, -, -, -, -, -, -, hw, hl, -⟩ := E
  exact ⟨by simp [Proc.waits, e, hw], by simp [ready, e], by simp [lastEntry, e, hl], x, by rw [e]⟩
theorem load_shape (h : Oracles) (key : KeyInfo) (j : Sit) (told) : ∃ s k, (some <$> openMaskedKey (tb key) j key 0 told : PostCommit Tri _) = .send s k ∧ (s.spread = true ∧ s.echo = S1) ∧
    ∀ r v s' k', (servedLog h (k r v)).2 = .send s' k' → s'.spread = false ∧ s'.echo = S1 := by
  refine ⟨_, _, rfl, ⟨rfl, rfl⟩, fun r v s' k' u => ?_⟩
  change (servedLog h (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted (tb key).parties (tb key).f v) _) _) _)).2 = _ at u
  rcases c : fit Tri.point (tb key).parties (tb key).f v with _ | y <;> rw [fitted, c] at u
  · cases u
  · cases u; exact ⟨rfl, rfl⟩
theorem tagged (u : n < 17) : ((rd key n).find? Linking.Field.Tags).map (·.senders (tb key)) = none ∨
    ((rd key n).find? Linking.Field.Tags).map (·.senders (tb key)) = some (tb key).partyList := by
  interval_cases n <;> first | exact .inl rfl | exact .inr rfl
theorem echo_new {O : Type} {s : Outgoing Tri O} {P} (u : n < 17) (hj : j ∈ S1) (sh : Linking.Shaped (tb key) j P (rd key n) s) {i} (m : i ∈ s.echo) :
    i ∈ S1 ∧ ((rd key n).find? Linking.Field.Tags).isSome := by
  have tg := tagged (key := key) u
  unfold Linking.Shaped at sh
  rcases e : (rd key n).find? Linking.Field.Tags with _ | f <;> rw [e] at sh tg
  · rw [show s.echo = ∅ from sh] at m; cases m
  · refine ⟨?_, rfl⟩
    rw [sh.1, Linking.echoOf] at m
    split_ifs at m
    · exact mem_singleton.1 m ▸ hj
    · rcases tg with tg | tg
      · cases tg
      · rw [show f.senders (tb key) = _ from Option.some.inj tg] at m
        exact (mem_sort _).1 (List.mem_toFinset.1 m)
set_option exponentiation.threshold 2100
variable {x : OutputShares}
/-- The count of challenges that a link reads from its step. -/
def liveIn : Step → ℕ | .testValue y => (List.range 32).countP (y · ≠ none) | .accept y | .release y => (List.range 32).countP (y · ≠ none) | _ => 0
variable (key j x) in
/-- The signer has sent the step f as its message number n + 1, and waits with k. -/
def Flies (f : Outgoing Tri OutputShares) (k : Next Tri) (n : ℕ) (a : Proc Tri) : Prop := a.t = tb key ∧ a.live = true ∧ a.depth ≠ 0 ∧
  (pool a.memory).isSome ∧ a.quick 0 = some (f.body (additiveShares (tb key) j x)).sum ∧
  ∃ b pre rest, a.memory.phases 1 = some b ∧ b.wait = some (fun r l => blank (k r l)) ∧ b.log.head? = some (f, {}) ∧ b.own = x ∧ b.transcript.task = tb key ∧
    b.transcript.past = pre ++ { request := ([0], []), fast := true } :: rest ∧ pre.length = n ∧ ∀ r ∈ pre, r.request.1 = []
theorem Flies.aged {f k n} (h : Flies key j x f k n a) (m : ℕ) : Flies key j x f k n { a with age := m } := h
theorem attempts_at {b : Phase Tri} {pre rest} (e : b.transcript.past = pre ++ { request := ([0], []), fast := true } :: rest) (u : ∀ r ∈ pre, r.request.1 = []) :
    attemptsOf b = [0] := by
  rw [attemptsOf, e, List.find?_append, List.find?_eq_none.2 fun r m => by simp [u r m]]; rfl
theorem Flies.phased {f k n} (h : Flies key j x f k n a) (u : n = 0 ∨ liveIn f.step = 1) : Phased key (faceOf a.memory 1) n := by
  obtain ⟨-, -, -, -, -, b, pre, rest, hb, -, hl, -, ht, hp, rfl, bare⟩ := h
  have fc : faceOf a.memory 1 = ⟨tb key, pre ++ { request := ([0], []), fast := true } :: rest, f.step, f.echo, f.lists, f.spread⟩ := by simp only [faceOf, faceAt, hb, hl, ht, hp]
  have d : (faceOf a.memory 1).depth = pre.length := by
    rw [fc, Face.depth, List.findIdx_append, List.findIdx_eq_length.2 fun r m => by simp [bare r m]]; simp [List.findIdx_cons]
  intro i
  unfold linkOf; dsimp only
  rw [d, if_pos (by rw [fc]; simp)]
  refine ⟨by rw [fc], ?_⟩
  rw [fc]
  simp only [Link.fields, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, List.length_singleton, one_ne_zero, if_false, if_true]
  show (fastRounds (tb key) 1 (liveIn f.step)).getD (pre.length - 0) [] = _
  rcases u with u | u <;> rw [u] <;> rfl
variable (key j x) in
/-- What the signer sends for the step f. -/
def told (f : Outgoing Tri OutputShares) : Vals :=
  leaves (tb key).signers (sizeOf (tb key) [0] f.step) (f.step matches .accept _) j ((f.body (additiveShares (tb key) j x)).sum + sgn j)
/-- No step of the run fails. -/
theorem not_falls (w) {y : Feed} (u : ∀ k z, y = .online k z → (a.quick k).isSome ∨ a.memory.phases (k + 1) = none) (v) :
    a.falls j N.form (eval w (a.reads j N.form l y)) v = false := by
  have : ∀ k x t, eval w (a.reads j N.form l y) ≠ .online k x t := fun k x t => by
    cases y with
    | reply y => simp only [Proc.reads]; split_ifs <;> simp only [eval_bind, eval_pure] <;> (try split) <;> nofun
    | handed y => simp only [Proc.reads, eval_pure]; split_ifs <;> nofun
    | stop => simp only [Proc.reads, eval_pure]; split_ifs <;> nofun
    | sign k y => simp only [Proc.reads, eval_pure]; split <;> (try split_ifs) <;> nofun
    | online k' y =>
      simp only [Proc.reads, eval_pure]
      rcases u k' y rfl with c | c
      · split
        · nofun
        · split
          · rw [if_pos c]; split_ifs
            · nofun
            · cases N.form.wire.sum _ _ _ _ <;> nofun
          · nofun
      · rw [c]; nofun
  generalize eval w (a.reads j N.form l y) = z at this
  cases z <;> first | rfl | exact (this _ _ _ rfl).elim
theorem term_eq {o : OutputShares} (p) (hm : o .macKeys = 0) : depositShare (tb key) j p (update o .pad (sgn j)) = cut (11664, 128) (sgn j) := by
  rw [depositShare, deposited_zero p (by rw [update_of_ne (show Output.macKeys ≠ .pad from nofun)]; exact hm), smul_zero, zero_add, update_self,
    show #(tb key).signers = 3 by rw [signers_eq]; decide, show (tb key).attempts = 4 from rfl]
end MoulinHelped.Sealed.OnBytes.RunSix
