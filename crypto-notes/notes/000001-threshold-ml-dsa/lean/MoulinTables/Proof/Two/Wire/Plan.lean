import MoulinTables.Statement.Two.Wire.Translator

/-! # Messages in two rounds apart from the signer: the board, its three forms and the steps between them

A call outside the rules breaks the board, and a broken board counts as a win. -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-- All that the terms under a label read. -/
structure Job where (setting : Setting R) (values : Values R) (coin : Toss) (noise : p.Party → Pair)
/-- The calls of the board. A showing names the attempt, on which the party has sent a body. -/
inductive Post | hash (z : Hash R) | send (j : p.Party) (l : Label p) (job : Job R) | show (j : p.Party) (a : Name) (k : Bunch R)
variable {R} in
abbrev Post.Reply : Post R → Type | hash z => z.Val | send _ l _ => l.Msg R × Bare R | «show» .. => Prop
/-- What a job fixes of an attempt: the named values, `μ`, `û`, `Γ̂`, `r̂` and the bits. -/
abbrev Fixed := Named R × Vec 5 Fq × (Fin 256 → Fm p.seeds) × (Fin 128 → Fm p.seeds) × Fm p.seeds × (Cell p → R.K)
/-- The record of the board: the job of each label, the job of each list with no challenges, the last view of a party on a coin, what is fixed of
each attempt and each coin, the lists whose keys `ξ` have shown, and the list in which an attempt has a live position. -/
structure Board extends Notes R where
  jobs : Label p → Option (Job R) := fun _ => none
  bases : Listing p → Option (Job R) := fun _ => none
  last : p.Party → Name → Option (View p) := fun _ _ => none
  fixed : Name → Option (Fixed R) := fun _ => none
  coins : Name → Option (Named R × Toss) := fun _ => none
  opened : Set (Listing p) := ∅
  claimed : Name → Option (Listing p) := fun _ => none
  broken : Prop := False
abbrev Caller := Prog (Bytes ⊕ Post R) (Two (fun _ => Out) Post.Reply)
abbrev Code' := With R Bytes fun _ => Out
abbrev Host := (x : Post R) → Board R → Code' R (x.Reply × Board R)

variable {R} (C C' : Finset p.Party)
/-- The view before the last request. -/
def before (v : View p) : View p := if v.steps.length ≤ 1 then { list := v.list } else { v with steps := v.steps.dropLast }
/-- The label under which the messages on a view are sent. -/
def labelOf (v : View p) : Label p := if v.steps = [] then .list v.list else .step v
/-- The attempts that the terms under a label read. -/
def Label.Reads : Label p → Name → Prop
  | .commit a, b => b = a | .list l, b => ∃ x ∈ l.positions, x.attempt = b | .step v, b => ∃ x ∈ v.list.positions, x.attempt = b
namespace Job
variable (J : Job R)
def base : Job R := { J with setting := { J.setting with chals := [] } }
def fixes (a : Name) : Fixed R :=
  (J.setting.named (.attempt a), J.values.μ a, J.values.second a, J.values.gram a, J.values.mask a, J.values.bit a)
/-- The true value `v`, the verdict bit and the response at a position. -/
def number (v : View p) (i : ℕ) : Fm p.seeds := let a := attemptAt v i
  weigh (J.setting.chals.getD i 0) (J.values.second a) (J.values.gram a) + J.values.mask a
def Passes (v : View p) (i : ℕ) : Prop := J.values.bit (attemptAt v i) (cellAt R (∑ n, stride R n (residues (J.number v i) n))) = 1
def answer (v : View p) (i : ℕ) : Option (Vec 5 Fq) :=
  if J.Passes v i then some (J.values.μ (attemptAt v i) + scale (J.setting.chals.getD i 0) J.values.s₁) else none
/-- The reported coin is true, and no earlier position passes. -/
def Live (v : View p) (i : ℕ) : Prop := v.toss = J.coin ∧ ∀ k < i, ¬ J.Passes v k
/-- The sums of Commit. -/
def sums (a : Name) : Vec 5 Fq × Vec 6 Fq :=
  (fun i => ∑ j ∈ p.wide a i \ C, ((J.noise j).1 i : Fq) - J.values.μ a i,
    fun i => ∑ j ∈ p.narrow a i \ C, ((J.noise j).2 i : Fq) + J.setting.A.app (J.values.μ a) i)
/-- The notes with the true values under a label. -/
def notes (M : Notes R) : Label p → Notes R
  | .commit a => { M with sums := update M.sums a (J.sums C a) }
  | .list l => { M with toss := update M.toss l.coin J.coin }
  | .step v => { M with toss := update M.toss v.list.coin J.coin }
/-- The sum of all terms under a label. -/
def total (s : Secrets R) : (l : Label p) → l.Msg R
  | .commit a => ((J.sums C a).1, (J.sums C a).2, fun t g => (J.setting.named (.attempt a)).seedAt C' (s.2 0) g (decide (J.values.bit a t = 1)))
  | .list _ => R.enc J.coin
  | .step v => (((J.notes C {} (.step v)).total C' J.setting s (.step v)).1, fun i => let x := residues (J.number v i)
      (x, fun g => (J.setting.attempt v i).labelAt C' (s.2 i) g x))
/-- The values are bits. -/
def Bits : Prop := ∀ a t, J.values.bit a t = 0 ∨ J.values.bit a t = 1
/-- The live positions that the message of `j` on the view `v` completes. -/
def Opens (M : Notes R) (j : p.Party) (v : View p) (i : ℕ) : Prop :=
  Released v i ∧ (v.list.signers \ C).erase j ⊆ M.who (.step v) ∧ J.Live v i
/-- The notes with the answers at these positions. -/
def answered (M : Notes R) (j : p.Party) : Label p → Notes R
  | .step v => { M with answers := update M.answers v fun i => if J.Opens C M j v i then some (J.number v i, J.answer v i) else none }
  | _ => M
end Job
/-- The keys `ξ` of the list have shown or show with the message of `j` on the view `v`, and the attempt `a` stands at a live position of this view or
of a view of the list on which a message was sent before. -/
def Board.Claims (B : Board R) (J : Job R) (j : p.Party) (v : View p) (a : Name) : Prop :=
  (v.list ∈ B.opened ∨ (v.list.signers \ C).erase j ⊆ B.who (.step v)) ∧ ∃ w I, (w = v ∧ I = J ∨ B.jobs (.step w) = some I ∧ w.list = v.list) ∧
    ∃ i < w.steps.sum, I.Live w i ∧ attemptAt w i = a

/-- Each honest party sends once under a label, all on one job, and jobs agree on attempts and coins. The views of a party on a coin form one
chain. An attempt has live positions in one opened list alone. -/
def Board.Allows (B : Board R) : Post R → Prop
  | .hash _ => True
  | .send j l J => j ∉ C ∧ j ∉ B.who l ∧ (B.jobs l = none ∨ B.jobs l = some J) ∧ J.Bits ∧
      (∀ a, l.Reads a → B.fixed a = none ∨ B.fixed a = some (J.fixes a)) ∧ match l with
    | .commit _ => True
    | .list l => j ∈ l.signers ∧ l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ l.positions.length ≤ 16 ∧ (l.positions.map (·.attempt)).Nodup ∧
        B.last j l.coin = none ∧ J.setting.chals = [] ∧ J.values.toss l.coin = R.enc J.coin ∧ (B.bases l = none ∨ B.bases l = some J) ∧
        (B.coins l.coin = none ∨ B.coins l.coin = some (J.setting.named (.coin l.coin), J.coin))
    | .step v => v.steps ≠ [] ∧ B.last j v.list.coin = some (before v) ∧ (before v).steps = v.steps.dropLast ∧ B.bases v.list = some J.base ∧
        v.steps.sum ≤ v.list.positions.length ∧ sent v < v.steps.sum ∧ J.setting.chals.length = v.steps.sum ∧
        (∀ J' ∈ B.jobs (labelOf (before v)), J'.setting.chals = J.setting.chals.take (sent v)) ∧
        ∀ a, B.Claims C J j v a → B.claimed a = none ∨ B.claimed a = some v.list
  | .show j a _ => j ∉ C ∧ B.fixed a ≠ none
def Post.refuse : (x : Post R) → x.Reply
  | hash (.body ..) | hash (.lock ..) | hash (.first ..) | hash (.last ..) | hash (.row ..) | hash (.bundle ..) => 0 | send .. => 0
  | «show» .. => False
/-- The record after a message. -/
def Board.note (B : Board R) (M : Notes R) (j : p.Party) (l : Label p) (J : Job R) : Board R :=
  let B' := { B with toNotes := M, jobs := update B.jobs l (some J), fixed := fun a => if l.Reads a then some (J.fixes a) else B.fixed a }
  match l with
  | .commit _ => B'
  | .list l => { B' with
      bases := update B.bases l (some J), last := update B.last j (update (B.last j) l.coin (some { list := l }))
      coins := update B.coins l.coin (some (J.setting.named (.coin l.coin), J.coin)) }
  | .step v => { B' with
      last := update B.last j (update (B.last j) v.list.coin (some v))
      opened := if v.toss = J.coin ∧ (v.list.signers \ C).erase j ⊆ B.who (.step v) then insert v.list B.opened else B.opened
      claimed := fun a => if B.Claims C J j v a then some v.list else B.claimed a }
/-- A board from its rule for messages and a further test on showings. -/
def board (f : (j : p.Party) → (l : Label p) → Job R → Notes R → Code' R ((l.Msg R × Bare R) × Notes R))
    (g : Notes R → p.Party → Name → Prop) : Host R :=
  fun x B => if B.Allows C x ∧ ¬ B.broken then match x with
    | .hash z => (·, B) <$> (B.set z).elim (look (.hash z)) pure
    | .send j l J => (fun r => (r.1, B.note C r.2 j l J)) <$> f j l J B.toNotes
    | .show j a k => (fun s => (k = ((B.fixed a).elim {} (·.1)).bunch C C' s a j true ∧ g B.toNotes j a, B)) <$> hidden a
  else pure (x.refuse, { B with broken := True })
/-- The messages of the protocol. -/
def realBoard : Host R := board C C' (fun j l J M =>
  (·, { M with who := update M.who l (insert j (M.who l)) }) <$> send C C' J.setting J.values (J.noise j) j l) fun _ _ _ => True
/-- The terms of rows are drawn ahead, and the garbler apart completes their sums. -/
def ahead (J : Job R) (s : Secrets R) (j : p.Party) : (l : Label p) → l.Msg R → Code' R (l.Msg R)
  | .commit a, m => do
    let y ← all fun n => look (.rows a n); let l := Label.commit a; let O := R.panel a
    let rest : l.Msg R := J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O
    pure (l.gather j fun _ => (m.1, m.2.1, if Apart C' (R.garblers a) j then rest.2.2 - ∑ i ∈ (O \ C).erase j, y i else y j))
  | _, m => pure m
/-- Pads are gone. An entry is uniform, or completes its sum. All parties garble, lock and cover. -/
def padBoard : Host R := board C C' (fun j l J M => do
  let s ← secretsOf l
  let u : l.Msg R ← sample (match l with | .commit _ | .list _ | .step _ => unif _)
  let m := l.gather j fun O => if (O \ C).erase j ⊆ M.who l then
    J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  pure ((← ahead C C' J s j l m, ← bare C C' J.setting J.values s j l) + (← streams C C' J.setting s j l),
    { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) })) fun _ _ _ => True
/-- The messages of the translator, on the true values. -/
def lockBoard : Host R := board C C' (fun j l J M => do
  let (u, M) ← fake C C' J.setting (J.answered C (J.notes C M l) j l) j l
  (u, ·) <$> unlockAll C C' J.setting M l) fun M j a => j ∈ C' ∨ a ∈ M.passed
/-- The run of a caller beside a board. -/
def run (h : Host R) (D : Caller R Prop) : P Prop := (fun r => r.1 ∨ r.2.broken) <$> aside Table.law (D.serve (σ := Board R)
  (fun | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, B => h x B) {})
/-- At most `h'` calls of `Hash` and `m` showings. -/
def Caller.Calls (D : Caller R Prop) (h' m : ℕ) : Prop :=
  Law.Calls (fun | .inr (.hash _) => true | _ => false) D h' ∧ Law.Calls (fun | .inr (.show ..) => true | _ => false) D m

/-- Pads, and the sums of weighted points. It is exact. -/
def StepPads : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f →
  Pr (run (realBoard C C') D) ≤ Pr (run (padBoard C C') D)
/-- Keys, labels, seeds, streams, locks and showings. -/
def StepLocks : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop) (h' m : ℕ), p.Ok → R.Ok ε →
  C ⊆ C' → #C' = p.f → D.Calls h' m → Pr (run (padBoard C C') D) ≤ Pr (run (lockBoard C C') D) + 2 * (h' + m) * ε
/-- The two ends. The game is a caller beside the real board, with the counts of the adversary. Beside the last board this caller keeps the rules
and reads only what the ideal steps show. -/
def StepEnds : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (A : Player R (Bytes × Sig)), p.Ok → R.Ok ε → C ⊆ C' →
  #C' = p.f → ∃ D : Caller R Prop, Pr (game C C' Q A) ≤ Pr (run (realBoard C C') D) ∧ (∀ h h' m, A.Calls h h' m → D.Calls h' m) ∧
    Pr (run (lockBoard C C') D) ≤ Pr (Two.game C C' Q (translate C C' Q A))

theorem translates_of (a : StepPads) (b : StepLocks) (c : StepEnds) : Translates := fun p R C C' Q A h h' m ε ok hR hC hf calls => by
  obtain ⟨D, d₁, d₂, d₃⟩ := c p R C C' Q ε A ok hR hC hf
  linarith [a p R C C' ε D ok hR hC hf, b p R C C' ε D h' m ok hR hC hf (d₂ h h' m calls)]
theorem onMessages_of (t : Translates) (c : TranslatorCalls) (u : Unforgeable) : UnforgeableOnMessages :=
  fun p R C C' Q A h h' m ε ok hR hC hf hQ calls => by
    linarith [t p R C C' Q A h h' m ε ok hR hC hf calls, u p C C' Q _ _ _ ok hC hf.le hQ (c p R C C' Q _ A h h' m calls)]
theorem numbers_of (t : Translates) (c : TranslatorCalls) (u : InNumbers) : NumbersOnMessages :=
  fun p R C C' Q A h h' m ε a ok hR hC hf hQ calls => by
    linarith [t p R C C' Q A h h' m ε ok hR hC hf calls, u p C C' Q _ _ _ a ok hC hf.le hQ (c p R C C' Q _ A h h' m calls)]

end MoulinTables.Two.Wire
