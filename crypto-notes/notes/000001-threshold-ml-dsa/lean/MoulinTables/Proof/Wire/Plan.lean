import MoulinTables.Statement.Wire.Translator

/-! # Messages apart from the signer: the board, its three forms and the steps between them -/
noncomputable section
namespace MoulinTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-- All that the terms under a label read. -/
structure Job where (setting : Setting R) (values : Values R) (coin : Toss) (noise : p.Party → Pair)
/-- The calls of the board. A showing names the view in which the body was sent. -/
inductive Post | hash (z : Hash R) | send (j : p.Party) (l : Label p) (job : Job R) | show (j : p.Party) (v : View p) (i : Fin 16) (k : R.K)
variable {R} in
abbrev Post.Reply : Post R → Type | hash z => z.Val | send _ l _ => l.Msg R × (Fin 16 → Vec 5 Fq) | «show» .. => Prop
/-- The record of the board: the job of each label, the job of each list with no challenges, the last view of a party on a coin, and the kits that a
party has masked. -/
structure Board extends Notes R where
  jobs : Label p → Option (Job R) := fun _ => none
  bases : Listing p → Option (Job R) := fun _ => none
  last : p.Party → Name → Option (View p) := fun _ _ => none
  masked : p.Party → Set Name := fun _ => ∅
abbrev Caller := Prog (Bytes ⊕ Post R) (Two (fun _ => Out) Post.Reply)
abbrev Code' := With R Bytes fun _ => Out
abbrev Host := (x : Post R) → Board R → Code' R (x.Reply × Board R)

variable {R} (C C' : Finset p.Party)
/-- The view before the last request. -/
def before (v : View p) : View p := if v.steps.length ≤ 1 then { list := v.list } else { v with steps := v.steps.dropLast }
/-- The label under which the messages on a view are sent. -/
def labelOf (v : View p) : Label p := if v.steps = [] then .list v.list else .step v
namespace Job
variable (J : Job R)
def base : Job R := { J with setting := { J.setting with chals := [] } }
/-- The true number `D`, the verdict bit at the reported number, and the response at a position. -/
def number (v : View p) (i : ℕ) : Fp := let c := J.setting.chals.getD i 0; let x := position v i
  ∑ l, c l * J.values.second x.attempt l + ∑ l, (Negacyclic.mul c (Negacyclic.conj c) l : ℤ) * J.values.gram l + J.values.mask x.kit
def Passes (v : View p) (i : ℕ) : Prop := J.values.bit (position v i).kit (cellOf p (reported v i)) = 1
def answer (v : View p) (i : ℕ) : Option (Vec 5 Fq) :=
  if J.Passes v i then some (J.values.μ (position v i).attempt + scale (J.setting.chals.getD i 0) J.values.s₁) else none
/-- The reported coin and all reported numbers are true, and no earlier position passes. -/
def Live (v : View p) (i : ℕ) : Prop := v.toss = J.coin ∧ (∀ k < done v, reported v k = J.number v k) ∧ ∀ k < i, ¬ J.Passes v k
/-- The sums of Commit. -/
def sums (a : Name) : Vec 5 Fq × Vec 6 Fq :=
  (fun i => ∑ j ∈ p.wide a i \ C, ((J.noise j).1 i : Fq) - J.values.μ a i,
    fun i => ∑ j ∈ p.narrow a i \ C, ((J.noise j).2 i : Fq) + J.setting.A.app (J.values.μ a) i)
/-- The notes with the true values under a label. -/
def notes (M : Notes R) : Label p → Notes R
  | .commit a => { M with sums := update M.sums a (J.sums C a) }
  | .list l => { M with toss := update M.toss l.coin J.coin }
  | .step v => { M with
      toss := update M.toss v.list.coin J.coin
      mask := fun κ => if h : ∃ i < v.list.positions.length, (position v i).kit = κ then J.number v h.choose else M.mask κ }
/-- The sum of all terms under a label. -/
def total (s : Secrets R) : (l : Label p) → l.Msg R
  | .step v => let m : Terms R := (J.notes C {} (.step v)).total C' J.setting s (.step v)
    (m.1, m.2.1, m.2.2.1, fun i g => let n := J.setting.kit v i
      if J.Passes v i then n.accept C' (s.2 i) g else (n.seeds C' (s.2 i) g).1)
  | l => (J.notes C {} l).total C' J.setting s l
/-- The values are those of a coin and of bits. -/
def Fine (l : Listing p) : Prop := J.values.toss l.coin = R.enc J.coin ∧ ∀ κ b, J.values.bit κ b = 0 ∨ J.values.bit κ b = 1
end Job

/-- Each honest party sends once under a label, all on one job. Its views on a coin form one chain, and it masks a kit once. -/
def Board.Allows (B : Board R) : Post R → Prop
  | .hash _ => True
  | .send j l J => j ∉ C ∧ j ∉ B.who l ∧ (B.jobs l = none ∨ B.jobs l = some J) ∧ match l with
    | .commit _ => True
    | .list l => j ∈ l.signers ∧ #l.signers = p.T ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧ B.last j l.coin = none ∧ J.setting.chals = [] ∧
        J.Fine l ∧ (B.bases l = none ∨ B.bases l = some J)
    | .step v => v.steps ≠ [] ∧ B.last j v.list.coin = some (before v) ∧ (before v).steps = v.steps.dropLast ∧ B.bases v.list = some J.base ∧
        (v.steps.map (·.2)).sum ≤ v.list.positions.length ∧ J.setting.chals.length = (v.steps.map (·.2)).sum ∧
        (∀ J' ∈ B.jobs (labelOf (before v)), J'.setting.chals = J.setting.chals.take (done v)) ∧
        (v.steps.flatMap (·.1)).length = done v ∧ (sent v < done v ∨ done v < (v.steps.map (·.2)).sum) ∧
        ∀ i, Masked v i → (position v i).kit ∉ B.masked j
  | .show j v i _ => j ∈ B.who (.step v) ∧ Released v i
def Post.refuse : (x : Post R) → x.Reply | hash (.body ..) | hash (.lock ..) => 0 | send .. => 0 | «show» .. => False
/-- The record after a message. -/
def Board.note (B : Board R) (M : Notes R) (j : p.Party) (l : Label p) (J : Job R) : Board R :=
  let B := { B with toNotes := M, jobs := update B.jobs l (some J) }
  match l with
  | .commit _ => B
  | .list l => { B with bases := update B.bases l (some J), last := update B.last j (update (B.last j) l.coin (some { list := l })) }
  | .step v => { B with
      last := update B.last j (update (B.last j) v.list.coin (some v))
      masked := update B.masked j (B.masked j ∪ {κ | ∃ i, Masked v i ∧ (position v i).kit = κ}) }
/-- A board from its rule for messages and a further test on showings. -/
def board (f : (j : p.Party) → (l : Label p) → Job R → Notes R → Code' R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R))
    (g : Notes R → p.Party → View p → ℕ → Prop) : Host R :=
  fun x B => if B.Allows C x then match x with
    | .hash z => (·, B) <$> (B.set z).elim (look (.hash z)) pure
    | .send j l J => (fun r => (r.1, B.note r.2 j l J)) <$> f j l J B.toNotes
    | .show j v i k => (fun s : KitKeys R => (k = ((B.jobs (.step v)).elim {} (·.setting.kit v i)).accept C' s j ∧ g B.toNotes j v i, B)) <$>
        look (.kitKeys (position v i).kit)
  else pure (x.refuse, B)
/-- The messages of the protocol. -/
def realBoard : Host R := board C C' (fun j l J M =>
  (·, { M with who := update M.who l (insert j (M.who l)) }) <$> send C C' J.setting J.values (J.noise j) j l) fun _ _ _ _ => True
/-- Pads are gone. An entry is uniform, or completes its sum. All parties lock and cover. -/
def padBoard : Host R := board C C' (fun j l J M => do
  let s ← secretsOf l
  let u : l.Msg R ← sample (match l with | .commit _ | .list _ | .step _ => unif _)
  let m := l.gather j fun O => if (O \ C).erase j ⊆ M.who l then
    J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  pure ((m, ← locked C' J.setting J.values s j l) + (← streams C' J.setting s j l),
    { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) })) fun _ _ _ _ => True
/-- The messages of the translator, on the true values. -/
def lockBoard : Host R := board C C' (fun j l J M => do
  let (u, M) ← fake C C' J.setting (J.notes C M l) j l
  let ask (v : View p) (M : Notes R) (i : Fin 16) : Code' R (Notes R) :=
    if Released v i ∧ v.list.signers \ C ⊆ M.who l ∧ J.Live v i then unlock C C' J.setting v i (J.answer v i) M else pure M
  let M ← match l with | .step v => (List.finRange 16).foldlM (ask v) M | _ => pure M
  pure (u, M)) fun M j v i => j ∈ C' ∨ (v.list, i) ∈ M.passed
/-- The run of a caller beside a board. -/
def run (h : Host R) (D : Caller R Prop) : P Prop := Prod.fst <$> aside Table.law (D.serve (σ := Board R)
  (fun | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, B => h x B) {})
/-- At most `h'` calls of `Hash` and `m` showings. -/
def Caller.Calls (D : Caller R Prop) (h' m : ℕ) : Prop :=
  Law.Calls (fun | .inr (.hash _) => true | _ => false) D h' ∧ Law.Calls (fun | .inr (.show ..) => true | _ => false) D m

/-- Pads, and the sums of weighted points. It is exact. -/
def StepPads : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f →
  Pr (run (realBoard C C') D) ≤ Pr (run (padBoard C C') D)
/-- Keys, seeds, streams, locks and showings. -/
def StepLocks : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop) (h' m : ℕ), p.Ok → R.Ok ε →
  C ⊆ C' → #C' = p.f → D.Calls h' m → Pr (run (padBoard C C') D) ≤ Pr (run (lockBoard C C') D) + 2 * (h' + m) * ε
/-- The two ends. The game is a caller beside the real board, with the counts of the adversary, and beside the last board this caller reads only
what the ideal steps show. -/
def StepEnds : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (A : Player R (Bytes × Sig)), p.Ok → R.Ok ε → C ⊆ C' →
  #C' = p.f → ∃ D : Caller R Prop, Pr (game C C' Q A) ≤ Pr (run (realBoard C C') D) ∧ (∀ h h' m, A.Calls h h' m → D.Calls h' m) ∧
    Pr (run (lockBoard C C') D) ≤ Pr (MoulinTables.game C C' Q (translate C C' Q A))

theorem translates_of (a : StepPads) (b : StepLocks) (c : StepEnds) : Translates := fun p R C C' Q A h h' m ε ok hR hC hf calls => by
  obtain ⟨D, d₁, d₂, d₃⟩ := c p R C C' Q ε A ok hR hC hf
  linarith [a p R C C' ε D ok hR hC hf, b p R C C' ε D h' m ok hR hC hf (d₂ h h' m calls)]
theorem onMessages_of (t : Translates) (c : TranslatorCalls) (u : Unforgeable) : UnforgeableOnMessages :=
  fun p R C C' Q A h h' m ε ok hR hC hf hQ calls => by
    linarith [t p R C C' Q A h h' m ε ok hR hC hf calls, u p C C' Q _ _ _ ok hC hf.le hQ (c p R C C' Q _ A h h' m calls)]
theorem numbers_of (t : Translates) (c : TranslatorCalls) (u : InNumbers) : NumbersOnMessages :=
  fun p R C C' Q A h h' m ε a ok hR hC hf hQ calls => by
    linarith [t p R C C' Q A h h' m ε ok hR hC hf calls, u p C C' Q _ _ _ a ok hC hf.le hQ (c p R C C' Q _ A h h' m calls)]

end MoulinTables.Wire
