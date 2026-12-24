import MoulinHelped.Adaptive.Counted.Proof.Code.GameRel
import MoulinHelped.Adaptive.Counted.Statement
import MoulinHelped.Adaptive.Proof.Sane
import MoulinHelped.Counted.Proof.Forgery.Plan
/-! # The ports, the prices and the steps of the proof -/
open Common Cost Moulin Moulin.Proof MoulinMajority MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)
open MoulinHelped.Counted.Forgery (hashTo Tolls far near setAt Since cells)

/-! ## The port of the book -/
abbrev dithsAt (t : Task G) : Cost.Rep (Party G → Fin 64 → Pair) := fits (2 ^ 35) (atSeats t fun e => diths (nth e))
abbrev widesAt (t : Task G) : Cost.Rep (Party G → Fin 1301 → ℤ) := fits (2 ^ 39) (atSeats t fun v => vals (wideOf v))
/-- The draws for one round of four: the streams for pads, a message and a mask. -/
def spareAt (t : Task G) : Cost.Rep (Stored.Spare G) := fun v w => streams t (lateOf v.1) (place 0 w) ∧ vals (nth v.2.1) (place 1 w) ∧ vals (nth v.2.2) (place 2 w)
/-- The draws of a session beside its streams, for its parties. -/
def coinsAt (t : Task G) : Cost.Rep (Coins G) := fun ω w => dithsAt t ω.dith (place 0 w) ∧ widesAt t ω.wide (place 1 w) ∧
  streams t (lateOf ω.π) (place 2 w) ∧ table (fun u => vals (nth u)) ω.u (place 3 w) ∧
  (t.attempts ≠ 0 → ∀ h : Party G, t.parties.min = some h → table (pairs 70) (ω.R h) (place 4 w)) ∧
  (t.attempts ≠ 0 → ∀ j ∈ t.signers, table (table (spareAt t.afterCommit)) (ω.round j) ((place 5 w).get (code j).path))
def moved : Cost.Rep (Moved G) := fun y w => keep y.total (place 0 w) ∧ keep y.secret (place 1 w) ∧ vals y.own (place 2 w) ∧ w.size ≤ 2 ^ 40 ∧
  Quiet y.total ∧ keep y.first (place 3 w)
def notePort (β : ℕ) (φ : Fees) : Port (Stored.Note G) Stored.Note.Reply where
  call
    | .box x, u => (boxPort β φ).call x u
    | .fresh I, u => ∃ a, u = .inl (pair (num 3) a) ∧ rid I a
    | .coins I, u => ∃ a, u = .inl (pair (num 4) a) ∧ rid I a
    | .recoin I e v, u => ∃ a b c, u = .inl (tuple [num 5, a, b, c]) ∧ rid I a ∧ dithsAt I.1 e b ∧ widesAt I.1 v c
    | .mark no y, u => ∃ a b, u = .inl (tuple [num 6, a, b]) ∧ cnt no a ∧ moved y b
    | .marked no, u => ∃ a, u = .inl (pair (num 7) a) ∧ cnt no a
    | .bump no v, u => ∃ a b, u = .inl (tuple [num 8, a, b]) ∧ cnt no a ∧ keep v b ∧ Quiet v
  reply
    | .box x => (boxPort β φ).reply x | .fresh I => streams I.1 | .coins I => maybe (coinsAt I.1) | .marked _ => maybe moved
    | .recoin .. => any | .mark .. => any | .bump .. => any
  fee | .box x => (boxPort β φ).fee x | .fresh _ => φ.show | _ => φ.sec
/-- A program on the ideal signer runs on the port of the book with the same code. -/
theorem ex_up {E δ β φ α v c n} {p : OverIdeal α} {r : Cost.Rep α} (h : Cost.Ex E δ (boxPort β φ) v p r c n) :
    Cost.Ex E δ (notePort (G := G) β φ) v (Stored.up p) r c n := by
  have key {γ : Type} {P : α → γ → ℕ → Prop} {p : OverIdeal α} {m} (h : Sim δ (boxPort β φ) P p m) : Sim δ (notePort (G := G) β φ) P (Stored.up p) m := by
    induction h with
    | ret h => exact .ret h
    | ask hc _ ih => exact .ask (x := Stored.Note.box _) hc ih
    | draw C b hC _ ih => exact .draw C b hC ih
    | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
  exact ⟨key h.out⟩
abbrev bookPrices : Prices4 := ⟨⟨2 ^ 30, 8, 1, 0, 0, 0⟩, ⟨433 * 2 ^ 48, 2 ^ 18, 0, 0, 0, 0⟩, ⟨2 ^ 41, 0, 0, 0, 0, 0⟩, ⟨2 ^ 30, 8, 0, 0, 0, 1⟩⟩
def BookCert : Prop := Each k true (2 ^ 20) fun M E β π δ φ _ u => ∃ S,
  Cert' E δ M Stored.Note.isOra (Stored.book G) (notePort β (bookPrices.at π φ)) (atop E (boxPort β φ)) S any (output β) any (output β)
    16 (fun _ => u + 16) fun _ => u

/-! ## The aids of a move -/
def aids [Bad] : Aids G (Stored.Note G) Stored.Note.Reply :=
  ⟨Stored.hooks, fun I => call (Stored.Note.fresh I), Stored.dithers, Stored.opening, Stored.adding⟩
theorem aids_mode [Bad] (I : SessionId G) : aids.mode I = Stored.around I := rfl
def aidCounts (β π : ℕ) (φ : Fees) : Counts := ⟨big β + φ.ora + 30, 2, 2 ^ 48 + 2 ^ 18 * π + 32 * φ.move + φ.ora + 2 * φ.sec, 2 ^ 31 + φ.show,
  2 ^ 31 + φ.sec, 2 ^ 52 + 2 ^ 21 * π + 8 * φ.move + 2 * φ.sec, 2 ^ 43 + 2 ^ 12 * π + 2 * φ.sec⟩
def Aided : Prop := ∃ C : Codes, C.size ≤ 2 ^ 27 ∧ ∀ E β π [Lends E G k β π] δ φ [Bad],
  Hooked β E δ (notePort (G := G) β φ) aids C (aidCounts β π φ)

/-! ## The rounds of four -/
def closeFee (π : ℕ) (φ : Fees) : ℕ := 1720 * 2 ^ 38 + 25 * 2 ^ 13 * π + 32 * φ.move + φ.ora + φ.sec
/-- The run a is read with the transcript of the step f. -/
def Closing : Prop := Made (2 ^ 24) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] n (a : OnlineRun G) f (s : State G) y wd wf wo ws wy, n < 2 ^ 299 →
  digest β a.transcript wd → cnt a.own.1 wo → (∃ i, spokeAt β a.transcript a.party (i, f) wf) → state β n s ws → aside β y wy →
  Cost.Ex E δ (notePort β φ) (tuple [wd, wo, wf, code a.party, ws, wy]) (Stored.close a f s y) (Cost.both vals (aside β)) c (closeFee π φ)
def roundFee (π : ℕ) (φ : Fees) : ℕ := closeFee π φ + 1319 * 2 ^ 38 + 2 ^ 12 * π + φ.sec
def Rounding : Prop := Made (2 ^ 25) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] n (w : World G) (i : ℕ) (a : OnlineRun G) f g e x (s : State G) l
  ww wi wa wf wx ws wl wn, n < 2 ^ 299 → world β n w ww → cnt i wi → lateRun β a wa → going β (shortKind β G) a.transcript a.party e (.send f g) wf →
  vals x wx → state β n s ws → Cost.both (linkedBy β) (aside β) l wl → upto 44 a.log.length wn →
  Cost.Ex E δ (notePort β φ) (tuple [ww, wi, wa, wf, wx, ws, wl, wn]) (Stored.round w i a f x s l)
    (fun r u => Cost.both (Cost.both vals (state β n)) (Cost.both (linkedBy β) (aside β)) r u ∧ r.1.2.runs = s.runs ∧ r.1.2.fast.waits = s.fast.waits)
    c (roundFee π φ)
abbrev standing (β n : ℕ) : Cost.Rep (Stand G × Stored.Side G) := Cost.both (stand β n) (aside β)
def shortFee (β π : ℕ) (φ : Fees) : ℕ := roundFee π φ + 543 * 2 ^ 38 + 2 ^ 11 * π + 2 ^ 10 * (big β + φ.ora + 30)
def Shorts : Prop := Made (2 ^ 28) fun c => ∀ E β π [Lends E G k β π] δ φ n (x : OnlineMove G) (z : Stand G × Stored.Side G) wx wz, n < 2 ^ 298 →
  (x matches .fastSign .. | .fastNext ..) → afterCall β x wx → standing β n z wz →
  Cost.Ex E δ (notePort β φ) (pair wx wz) (Stored.answer (.move (.online x)) z)
    (Cost.both (heard β n (z.1.w, z.1.s) (.online x)) (standing β (n + 4))) c (shortFee β π φ)

/-! ## The parts of a patch -/
section
variable (E : Library) (β : ℕ)
/-- What the parties of a session hold of private parts and dithers. -/
def crewAt (t : Task G) : Cost.Rep (SessionView G) := fun S w => atSeats t (holding t) S.own w
/-- The values that all parts of a patch read: the fallen parties D, the party j that falls, the view S and the transcript d. The run has
passed its commit point, and j may fall. -/
structure Scope (D : Finset (Party G)) (j : Party G) (S : SessionView G) (d : Transcript G) (w : Val) : Prop where
  fallen : flags D (place 0 w)
  party : place 1 w = code j
  crew : crewAt d.task S (place 2 w)
  said : digest β d (place 3 w)
  home : G.committee j = d.task.committee ∧ d.task.receivers = ∅ ∧ j ∉ D ∧ G.Bears (insert j D)
  passed : ∃ i κ, i ∈ d.task.parties ∧ (d.task.plan.party d.task i).after d.gots = .done κ
end
/-- A part of a patch: a code of at most s symbols that takes the scope and an input to an output in a + b π steps. -/
def Part {α γ : Type} (s a b : ℕ) (r : Task G → Cost.Rep α) (r' : Task G → Cost.Rep γ)
    (P : Finset (Party G) → Party G → Transcript G → α → Prop) (f : Finset (Party G) → Party G → SessionView G → Transcript G → α → γ) : Prop :=
  Made s fun c => ∀ E β π [Lends E G k β π] D j S d w x u, Scope β D j S d w → r d.task x u → P D j d x →
    Ev E (pair w u) (f D j S d x) (r' d.task) c (a + b * π)
/-- h is the least holder of the session outside D and j. -/
def Heir (D : Finset (Party G)) (j : Party G) (d : Transcript G) (h : Party G) : Prop := (d.task.holders \ insert j D).min = some h
def Holds : Prop := Part k (2 ^ 15) (2 ^ 29) (2 ^ 8) (fun t => Cost.both (streams t) (Cost.both (dithsAt t) seat)) own
  (fun _ _ d x => x.2.2 ∈ seats d.task) fun D _ S d x => Patch.holds D S d x.1 x.2.1 x.2.2
def DeltaPlain : Prop := Part k (2 ^ 25) (2 ^ 52) (2 ^ 14) (fun _ => keep) (fun _ => sides vals)
  (fun _ _ d _ => d.task.slots = 0) fun _ _ _ d x => Patch.solver d x
def DeltaPacked : Prop := Part k (2 ^ 25) (2 ^ 52) (2 ^ 14) (fun _ => keep) (fun _ => vals)
  (fun _ _ d x => d.task.slots ≠ 0 ∧ Quiet x) fun _ _ _ d x => Packed.Solve.solution d.task d.reply x true
def Shift : Prop := Part k (2 ^ 18) (2 ^ 52) (2 ^ 18) (fun t => Cost.both (sides vals) (streams t)) streams
  (fun _ _ d x => d.task.slots ≠ 0 → x.1 false = 0) fun D j _ d x => x.2 + Patch.shift D j d x.1
abbrev twoTables (t : Task G) : Cost.Rep (Party G × (Party G → Fin 64 → Pair) × Table G × Table G) :=
  Cost.both seat (Cost.both (dithsAt t) (Cost.both (streams t) (streams t)))
def Repadded : Prop := Part k (2 ^ 25) (101 * 2 ^ 55 + 2 ^ 52) (49 * 2 ^ 17) twoTables streams (fun D j d x => Heir D j d x.1)
  fun D _ S d x => Stored.repadded D S d x.1 x.2.1 x.2.2.1 x.2.2.2
def Passed : Prop := Part k (2 ^ 16) (2 ^ 38) (2 ^ 16) dithsAt dithsAt (fun _ _ _ _ => True) fun D j _ d x => Stored.passed D j d x
def Rerounded : Prop := Part k (2 ^ 25) (5 * 2 ^ 51) (6 * 2 ^ 17) twoTables streams (fun D j d x => Heir D j d x.1)
  fun D j S d x => Stored.rerounded D j S d x.1 x.2.1 x.2.2.1 x.2.2.2
def Relate : Prop := Part k (2 ^ 17) (2 ^ 53) (2 ^ 9) (fun t => Cost.both seat (Cost.both moved (Cost.both (coinsAt t) (streams t)))) streams
  (fun D j d x => Heir D j d x.1) fun D j _ d x => Stored.relate D j d x.1 x.2.1 x.2.2.1 x.2.2.2
def HandOver : Prop := Part k (2 ^ 16) (2 ^ 40) (2 ^ 9) (fun t => Cost.both moved (Cost.both (coinsAt t) (Cost.both seat keep))) (fun _ => keep)
  (fun _ _ _ _ => True) fun D j _ d x => Patch.handOver D j d.task x.1 x.2.1 x.2.2.1 x.2.2.2
def Redeposit : Prop := Made (2 ^ 25) fun c => ∀ E β π [Lends E G k β π] D (j : Party G) S d w h κ share y x p e T ws wy wx wp we wT, Scope β D j S d w → Heir D j d h →
  (∃ i, (d.task.plan.party d.task i).after d.gots = .done κ) → atSeats d.task vals share ws → moved y wy → keep x wx → pool p wp →
  dithsAt d.task e we → streams d.task T wT → Ev E (pair w (tuple [code h, ws, wy, wx, wp, we, wT]))
    (Stored.redeposit D j S d h κ share y x p e T) (streams d.task) c (2 ^ 52 + 2 ^ 20 * π)
/-- Tools on tables of streams: the sum, and the moves of pads for one use and for the 32 openings. -/
def Tables : Prop := (Made (2 ^ 14) fun c => ∀ E [Fair G] (t : Task G) T T' ws u u', many seat 128 (seats t) ws → streams t T u → streams t T' u' →
    Ev E (tuple [ws, u, u']) (T + T') (streams t) c (2 ^ 51)) ∧
  (Made (2 ^ 14) fun c => ∀ E [Fair G] [Bad] (t : Task G) s (x : Use) (h : Party G) v wF ws wv, flags G.corrupt wF → seatSet s ws →
    (∀ i ∈ s, i ∈ seats t) → atSeats t vals v wv → Ev E (tuple [wF, ws, code x, code h, wv]) (movePads s x h v) (streams t) c (2 ^ 40)) ∧
  Made (2 ^ 14) fun c => ∀ E [Fair G] [Bad] (t : Task G) (s : Fin 32 → Finset (Party G)) (h : Party G) (v : Fin 32 → Party G → Vals) wF wS ws wv,
    flags G.corrupt wF → many seat 256 (seats t) wS → table seatSet s ws → (∀ n, ∀ i ∈ s n, i ∈ seats t) → table (atSeats t vals) v wv →
    Ev E (tuple [wF, wS, ws, code h, wv]) (∑ n : Fin 32, movePads (s n) (.opening n) h (v n)) (streams t) c (2 ^ 45)

/-! ## The parts of a fall, and the last step -/
def patchFee (π : ℕ) (φ : Fees) : ℕ := 205 * 2 ^ 54 + 5 * 2 ^ 21 * π + 4 * φ.sec
def handFee (π : ℕ) : ℕ := 19 * 2 ^ 39 + 2 ^ 12 * π
/-- The runs after the commit point of session x in the committee of j. -/
def visits (z : Stand G) (j : Party G) (x : ℕ × SessionId G) : ℕ :=
  z.s.runs.countP fun b => b.own.1 = x.1 ∧ G.committee b.party = G.committee j
def Patches : Prop := Made (2 ^ 28) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (j : Party G) x e wz wx we, n < 2 ^ 299 → z.Tidy → z.May j →
  stand β n z wz → table keep e we → (∀ no, Quiet (e no)) → Cost.both cnt rid x wx → x ∈ Stored.due z.w.committed (G.committee j) →
  Cost.Ex E δ (notePort β φ) (tuple [code j, wz, wx, we]) (Stored.patch j e z x) (stand β n) c (patchFee π φ + visits z j x * handFee π)
/-- The sessions, runs and shares that the fall of j shows. -/
def shows (z : Stand G) (j : Party G) : ℕ := z.w.tables.countP (fun y => j ∈ seats y.1.1) + z.w.runs.countP (·.party = j) +
  z.s.runs.countP (·.party = j) + z.s.stored.countP (·.1 = j) + (Stored.linked z.links j).length + z.s.fast.marks.countP (·.1.1 = j)
def replyBits (β n : ℕ) : ℕ := (2 ^ 46 + 2 ^ 9 * β) * (n + 1)
def shownIn (b : ℕ) : Cost.Rep Val := fun y w => w = y ∧ w.size ≤ b
def History : Prop := Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.Tidy → Few n z → stand β n z wz →
  Ev E (pair (code j) wz) (Counted.Call.shown (Stored.begun z) (.fall j) (some (z.history j))) (shownIn (replyBits β n)) c
    ((shows z j + 1) * (21 * 2 ^ 40 + 2 ^ 9 * π))
def Without : Prop := Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.Tidy → z.May j →
  stand β n z wz → Ev E (pair (code j) wz) (z.without j) (stand β n) c ((shows z j + 1) * (2 ^ 42 + 2 ^ 17 * π))
def Ending : Prop := ∀ all, Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (o : Win) wo wz, n < 2 ^ 299 → sized β o wo →
  stand β n z wz → Cost.Ex E δ (notePort β φ) (pair wo wz) (Stored.ending (trim all o) z) (output β) c
    (2 ^ 38 + 2 ^ 14 * π + φ.ora)

/-! ## Written moves and shown replies -/
def Parses : Prop := (Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (z : Counted.Call G) x, z.act = .move x → ¬ z.isOra → z.Tidy β →
    Ev E (code z) x (moveCall β) c (2 ^ 44)) ∧
  ∀ [Fair G] B (z : Counted.Call G), ¬ z.isOra → z.Tidy B → (code z).size ≤ 2 ^ 45 + 2 * B
def callPort (β f b : ℕ) : Port (Counted.Call G) Counted.Call.Reply where
  call x u := u = .inl (code x) ∧ ¬ x.isOra ∧ x.Tidy β
  reply | .h _ => never | .a _ => never | .tie .. => never | .start .. => shownIn (2 ^ 44) | .reply .. => shownIn (2 ^ 44)
        | .abort _ => shownIn (2 ^ 44) | .look => shownIn b | .next .. => shownIn (2 ^ 44) | .sign .. => shownIn (2 ^ 44) | .watch _ => shownIn b | .fall _ => shownIn b
        | .fastSign .. => shownIn (2 ^ 44) | .fastNext .. => shownIn (2 ^ 44) | .peek .. => shownIn (2 ^ 44)
  fee _ := f
def heardAct (β n : ℕ) (z : GameState G) : (x : Act G) → Cost.Rep x.Reply | .move y => heard β n z y | .fall _ => never
def Shows : Prop := Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (x : Counted.Call G) r wr wz, n < 2 ^ 299 → ¬ x.isOra →
  x.Tidy β → stand β n z wz → heardAct β n (z.w, z.s) x.act r wr →
  Ev E (tuple [code x, wr, wz]) (x.shown (Stored.begun z) r) ((callPort β 0 (replyBits β n)).reply x) c (2 ^ 45 + 2 ^ 4 * π)
end MoulinHelped.Adaptive.Code
