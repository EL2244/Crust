import MoulinMajority.Adaptive.Counted.Proof.Code.GameRel
import MoulinMajority.Adaptive.Counted.Statement
import MoulinMajority.Adaptive.Proof.Sane
import MoulinMajority.Counted.Proof.Forgery.Plan
/-! # The ports, the prices and the steps of the proof -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)
open MoulinMajority.Counted.Forgery (hashTo Tolls far near setAt Since cells)

/-! ## The port of the book -/
abbrev dithsAt (t : Task G) : Cost.Rep (Party G → Fin 64 → Pair) := fits (2 ^ 35) (atSeats t fun e => diths (nth e))
abbrev widesAt (t : Task G) : Cost.Rep (Party G → Fin 1301 → ℤ) := fits (2 ^ 39) (atSeats t fun v => vals (wideOf v))
/-- The draws of a session beside its streams, for its parties. -/
def coinsAt (t : Task G) : Cost.Rep (Coins G) := fun ω w => dithsAt t ω.dith (place 0 w) ∧ widesAt t ω.wide (place 1 w) ∧
  streams t (lateOf ω.π) (place 2 w) ∧ vals (nth ω.u) (place 3 w) ∧
  (t.attempts ≠ 0 → ∀ h : Party G, t.parties.min = some h → table (pairs 70) (ω.R h) (place 4 w))
/-- The noise of attempts from number 32 on does not move. -/
def Quiet (v : OutputShares) : Prop := ∀ τ, 32 ≤ τ → v (.noise τ) = 0
def moved : Cost.Rep (Moved G) := fun y w => keep y.total (place 0 w) ∧ keep y.secret (place 1 w) ∧ vals y.own (place 2 w) ∧ w.size ≤ 2 ^ 40 ∧
  Quiet y.total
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
abbrev bookPrices : Prices4 := ⟨⟨2 ^ 30, 8, 1, 0, 0, 0⟩, ⟨2 ^ 51, 2 ^ 18, 0, 0, 0, 0⟩, ⟨2 ^ 41, 0, 0, 0, 0, 0⟩, ⟨2 ^ 30, 8, 0, 0, 0, 1⟩⟩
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
def moveFee' (π : ℕ) (N : Counts) : ℕ := 2 ^ 51 + 2 ^ 15 * π + 2 ^ 11 * N.f + N.W + N.B + N.T + N.D + N.F + N.A
def Moves : Prop := ∀ C : Codes, Made (2 ^ 31 + 2 ^ 5 * C.size) fun c => ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R)
  (z : Stand G), letI := Bad.of z.fallen; ∀ (Y : Aids G Q R) N, Hooked β E δ J Y C N → ∀ n x wx wz, n < 2 ^ 298 → moveCall β x wx → ¬ x.isOra →
    Few n z → stand β n z wz → Cost.Ex E δ J (pair wx wz) (z.move Y.η (Y.mode (Stored.session z.w x)) x)
      (Cost.both (heard β n (z.w, z.s) x) (stand β (n + 4))) c (moveFee' π N)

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
/-- h is the least party of the session outside D and j. -/
def Heir (D : Finset (Party G)) (j : Party G) (d : Transcript G) (h : Party G) : Prop := (d.task.parties \ insert j D).min = some h
def Holds : Prop := Part k (2 ^ 14) (2 ^ 24) (2 ^ 4) (fun t => Cost.both (streams t) (Cost.both (dithsAt t) seat)) own
  (fun _ _ d x => x.2.2 ∈ seats d.task) fun D _ S d x => Patch.holds D S d x.1 x.2.1 x.2.2
def DeltaPlain : Prop := Part k (2 ^ 25) (2 ^ 52) (2 ^ 14) (fun _ => keep) (fun _ => sides vals)
  (fun _ _ d _ => d.task.slots = 0) fun _ _ _ d x => Patch.solver d x
def DeltaPacked : Prop := Part k (2 ^ 25) (2 ^ 52) (2 ^ 14) (fun _ => keep) (fun _ => vals)
  (fun _ _ d x => d.task.slots ≠ 0 ∧ Quiet x) fun _ _ _ d x => Packed.Solve.solution d.task d.reply x true
def Shift : Prop := Part k (2 ^ 18) (2 ^ 52) (2 ^ 18) (fun t => Cost.both (sides vals) (streams t)) streams
  (fun _ _ d x => d.task.slots ≠ 0 → x.1 false = 0) fun D j _ d x => x.2 + Patch.shift D j d x.1
abbrev twoTables (t : Task G) : Cost.Rep (Party G × (Party G → Fin 64 → Pair) × Table G × Table G) :=
  Cost.both seat (Cost.both (dithsAt t) (Cost.both (streams t) (streams t)))
def Repadded : Prop := Part k (2 ^ 25) (2 ^ 62) (2 ^ 23) twoTables streams (fun D j d x => Heir D j d x.1)
  fun D _ S d x => Stored.repadded D S d x.1 x.2.1 x.2.2.1 x.2.2.2
def Passed : Prop := Part k (2 ^ 16) (2 ^ 36) (2 ^ 12) dithsAt dithsAt (fun _ _ _ _ => True) fun D j _ d x => Stored.passed D j d x
def Rerounded : Prop := Part k (2 ^ 25) (2 ^ 58) (2 ^ 20) twoTables streams (fun D j d x => Heir D j d x.1)
  fun D j S d x => Stored.rerounded D j S d x.1 x.2.1 x.2.2.1 x.2.2.2
def Relate : Prop := Part k (2 ^ 16) (2 ^ 53) (2 ^ 6) (fun t => Cost.both seat (Cost.both moved (Cost.both (coinsAt t) (streams t)))) streams
  (fun D j d x => Heir D j d x.1) fun D j _ d x => Stored.relate D j d x.1 x.2.1 x.2.2.1 x.2.2.2
def HandOver : Prop := Part k (2 ^ 14) (2 ^ 40) 4 (fun t => Cost.both moved (Cost.both (coinsAt t) (Cost.both seat keep))) (fun _ => keep)
  (fun _ _ _ _ => True) fun D j _ d x => Patch.handOver D j d.task x.1 x.2.1 x.2.2.1 x.2.2.2
/-- Tools on tables of streams: the sum, and the moves of pads for one use and for the 32 openings. -/
def Tables : Prop := (Made (2 ^ 14) fun c => ∀ E [Fair G] (t : Task G) T T' ws u u', many seat 128 (seats t) ws → streams t T u → streams t T' u' →
    Ev E (tuple [ws, u, u']) (T + T') (streams t) c (2 ^ 51)) ∧
  (Made (2 ^ 14) fun c => ∀ E [Fair G] [Bad] (t : Task G) s (x : Use) (h : Party G) v wF ws wv, flags G.corrupt wF → seatSet s ws →
    (∀ i ∈ s, i ∈ seats t) → atSeats t vals v wv → Ev E (tuple [wF, ws, code x, code h, wv]) (movePads s x h v) (streams t) c (2 ^ 40)) ∧
  Made (2 ^ 14) fun c => ∀ E [Fair G] [Bad] (t : Task G) (s : Fin 32 → Finset (Party G)) (h : Party G) (v : Fin 32 → Party G → Vals) wF wS ws wv,
    flags G.corrupt wF → many seat 256 (seats t) wS → table seatSet s ws → (∀ n, ∀ i ∈ s n, i ∈ seats t) → table (atSeats t vals) v wv →
    Ev E (tuple [wF, wS, ws, code h, wv]) (∑ n : Fin 32, movePads (s n) (.opening n) h (v n)) (streams t) c (2 ^ 45)

/-! ## Falls and the last step -/
def patchFee (π : ℕ) (φ : Fees) : ℕ := 2 ^ 62 + 2 ^ 60 + 2 ^ 25 * π + 4 * φ.sec
def handFee (π : ℕ) : ℕ := 2 ^ 42 + 2 ^ 5 * π
def showFee (π : ℕ) : ℕ := 2 ^ 46 + 2 ^ 20 * π
def lastFee (π : ℕ) : ℕ := 2 ^ 21 + 2 ^ 4 * π
/-- The runs after the commit point of session x that j or its heir holds. -/
def visits (z : Stand G) (j : Party G) (x : ℕ × SessionId G) : ℕ :=
  z.s.runs.countP fun b => b.own.1 = x.1 ∧ (b.party = j ∨ (x.2.1.parties \ insert j z.fallen).min = some b.party)
def Patches : Prop := Made (2 ^ 28) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (j : Party G) x wz wx, n < 2 ^ 299 → z.Tidy → z.May j →
  stand β n z wz → Cost.both cnt rid x wx → x ∈ Stored.due z.w.committed (G.committee j) →
  Cost.Ex E δ (notePort β φ) (tuple [code j, wz, wx]) (Stored.patch j z x) (stand β n) c (patchFee π φ + visits z j x * handFee π)
/-- The sessions, runs and shares that the fall of j shows. -/
def shows (z : Stand G) (j : Party G) : ℕ := z.w.tables.countP (fun y => j ∈ seats y.1.1) + z.w.runs.countP (·.party = j) +
  z.s.runs.countP (·.party = j) + z.s.stored.countP (·.1 = j)
def replyBits (β n : ℕ) : ℕ := (2 ^ 45 + 2 ^ 8 * β) * (n + 1)
def shownIn (b : ℕ) : Cost.Rep Val := fun y w => w = y ∧ w.size ≤ b
def History : Prop := Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.Tidy → stand β n z wz →
  Ev E (pair (code j) wz) (Counted.Call.shown (Stored.begun z) (.fall j) (some (z.history j))) (shownIn (replyBits β n)) c
    ((shows z j + 1) * (2 ^ 45 + 2 ^ 19 * π))
def Without : Prop := Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.Tidy → z.May j →
  stand β n z wz → Ev E (pair (code j) wz) (z.without j) (stand β n) c ((shows z j + 1) * (2 ^ 44 + 2 ^ 18 * π))
def fallFee (π : ℕ) (φ : Fees) (z : Stand G) (j : Party G) : ℕ := showFee π + if z.May j then
  ((Stored.due z.w.committed (G.committee j)).map fun x => patchFee π φ + 2 ^ 10 + visits z j x * handFee π).sum + shows z j * showFee π else 0
def Falls : Prop := Made (2 ^ 29) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.Tidy → stand β n z wz →
  Cost.Ex E δ (notePort β φ) (pair (code j) wz) ((fun r => (Counted.Call.shown (Stored.begun z) (.fall j) r.1, r.2)) <$> Stored.answer (.fall j) z)
    (Cost.both (shownIn (replyBits β n)) (stand β n)) c (fallFee π φ z j)
def Ending : Prop := ∀ all, Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (o : Win) wo wz, n < 2 ^ 299 → sized β o wo →
  stand β n z wz → Cost.Ex E δ (notePort β φ) (pair wo wz) (Stored.ending (trim all o) z) (output β) c
    (2 ^ 38 + 2 ^ 14 * π + φ.ora + (z.w.runs.length + z.opened.length) * lastFee π)

/-! ## Written moves and shown replies -/
def Parses : Prop := (Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (z : Counted.Call G) x, z.act = .move x → ¬ z.isOra → z.Tidy β →
    Ev E (code z) x (moveCall β) c (2 ^ 44)) ∧
  ∀ [Fair G] B (z : Counted.Call G), ¬ z.isOra → z.Tidy B → (code z).size ≤ 2 ^ 45 + 2 * B
def callPort (β f b : ℕ) : Port (Counted.Call G) Counted.Call.Reply where
  call x u := u = .inl (code x) ∧ ¬ x.isOra ∧ x.Tidy β
  reply | .h _ => never | .a _ => never | .tie .. => never | .start .. => shownIn (2 ^ 44) | .reply .. => shownIn (2 ^ 44)
        | .abort _ => shownIn (2 ^ 44) | .look => shownIn b | .next .. => shownIn (2 ^ 44) | .sign .. => shownIn (2 ^ 44) | .watch _ => shownIn b | .fall _ => shownIn b
  fee _ := f
def heardAct (β n : ℕ) (z : GameState G) : (x : Act G) → Cost.Rep x.Reply | .move y => heard β n z y | .fall _ => never
def Shows : Prop := Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (x : Counted.Call G) r wr wz, n < 2 ^ 299 → ¬ x.isOra →
  x.Tidy β → stand β n z wz → heardAct β n (z.w, z.s) x.act r wr →
  Ev E (tuple [code x, wr, wz]) (x.shown (Stored.begun z) r) ((callPort β 0 (replyBits β n)).reply x) c (2 ^ 45 + 2 ^ 4 * π)

/-! ## The credit for falls and for the last step -/
/-- The falls that committee ρ may still bear. -/
def left (F : Finset (Party G)) (ρ : ℕ) : ℕ := G.f ρ - #(G.members ρ ∩ F)
/-- The starts and replies that the runs have taken. -/
def runMoves (w : World G) : ℕ := (w.runs.map (·.transcript.past.length + 1)).sum
/-- The runs with 16 replies in sessions that have passed their commit point. -/
def cashed (w : World G) : ℕ := w.runs.countP fun a => 16 ≤ a.transcript.past.length ∧ a.transcript.sid ∈ w.committed.map (some ·.1)
/-- The patches that are paid ahead: half a patch for each of U runs until it is cashed, and the patches that each key generation or
batch may still get once it has passed its commit point. -/
def banked (U : ℕ) (F : Finset (Party G)) (w : World G) : ℕ :=
  (U - cashed w) / 2 + (w.committed.map fun y => if y.1.1.receivers = ∅ then left F y.1.1.committee else 0).sum
/-- P pays a patch, H a visit, S a part of a history and L a run or an opening in the last step. R bounds the runs, U the runs with 16
replies, and n the shares. -/
def credit (P H S L R U n : ℕ) (z : Stand G) : ℕ := banked U z.fallen z.w * P + ((R - z.w.runs.length) * (257 * S + L) +
  (z.w.runs.map fun a => (if a.transcript.past = [] then 256 * S else 0) + (if a.party ∈ z.fallen then 0 else S) + L).sum +
  (z.w.tables.map fun y => (seats y.1.1).countP (· ∉ z.fallen) * S).sum) +
  (z.s.runs.map fun b => left z.fallen (G.committee b.party) * H + if b.party ∈ z.fallen then 0 else S).sum +
  (n - z.s.stored.countP (·.1 ∈ z.fallen)) * S + z.opened.length * L
def Banks : Prop := ∀ [Fair G] (P H S L N n : ℕ) (z : Stand G), z.Tidy → Few n z → runMoves z.w < N → z.s.stored.length ≤ n →
  let φ := credit P H S L (min N G.maxRuns) (min (N / 16) G.maxRuns)
  (∀ x, Leaves (fun y => y.2.Tidy ∧ Few (n + 4) y.2 ∧ runMoves y.2.w ≤ runMoves z.w + 1 ∧ φ (n + 4) y.2 ≤ φ n z + (63 * H + 5 * S + L))
    (Stored.answer (.move x) z)) ∧
  ∀ j, Leaves (fun y => y.2.Tidy ∧ Few n y.2 ∧ runMoves y.2.w = runMoves z.w ∧ φ n y.2 + (if z.May j then
      ((Stored.due z.w.committed (G.committee j)).map fun x => P + visits z j x * H).sum + shows z j * S else 0) ≤ φ n z)
    (Stored.answer (.fall j) z)

/-! ## The certificate of the steps -/
abbrev stepPrice : Price := ⟨2 ^ 53, 2 ^ 24, 64, 1, 16, 2 ^ 12⟩
abbrev runPrice : Price := ⟨257 * 2 ^ 46 + 2 ^ 21, 257 * 2 ^ 20 + 2 ^ 4, 0, 0, 0, 0⟩
/-- Half the price of a patch. -/
abbrev patchPrice : Price := ⟨5 * 2 ^ 59 + 2 ^ 10, 2 ^ 24, 0, 0, 2, 0⟩
/-- What is paid ahead for the runs of a game of N moves. -/
def prepaid (G : Setup) (N π : ℕ) (φ : Fees) : ℕ := min N G.maxRuns * runPrice.at π φ + min (N / 16) G.maxRuns * patchPrice.at π φ
abbrev endPrice : Price := ⟨2 ^ 39, 2 ^ 14, 0, 0, 0, 1⟩
def StepsCert : Prop := ∀ all, Each k true (2 ^ 33) fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Counted.Call.isOra N (Stored.steps G all) (callPort β (stepPrice.at π φ) (replyBits β (4 * N))) (atop E (notePort β φ)) S
    any (sized β) any (output β) (16 + prepaid G N π φ) (fun _ => endPrice.at π φ + u) fun _ => u
end MoulinMajority.Adaptive.Code
