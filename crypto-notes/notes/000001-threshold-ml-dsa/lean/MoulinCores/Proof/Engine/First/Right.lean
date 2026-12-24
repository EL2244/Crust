import MoulinCores.Proof.Engine.First.Client
import MoulinCores.Proof.Engine.First.Owned

/-! # The client over the translator's service against the translator over the game: the relation, and one claim for each kind of move -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core Client
open Wire.First (Lot Label Tag Twin Named tagKey tagOf testing)
open First (More desk Pooled Deposits lot replies moved poolOf)
open scoped ENNReal

/-- Runs beside two hosts, where the left one may get lost for good and then pays nothing. -/
theorem doomed {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
    {Lost : σ → Prop} (stay : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) (zero : ∀ r, Lost r.2 → φ r = 0) (le : ∀ a s t, Rel s t → φ (a, s) ≤ φ' (a, t))
    (P : Prog Q R α) {s t} (hs : Lost s ∨ Rel s t) : mean (lawWith h P s) φ ≤ mean (lawWith h' P t) φ' := by
  have lost (P : Prog Q R α) : ∀ s, Lost s → mean (lawWith h P s) φ = 0 := by
    induction P with
    | ret a => exact fun s l => (mean_pure _ _).trans (zero _ l)
    | draw l k ih => exact fun s e => (mean_bind _ _ _).trans ((mean_congr l fun b _ => ih b s e).trans (mean_const _ _))
    | ask x k ih => exact fun s e => (mean_bind _ _ _).trans ((mean_congr _ fun r hr => ih r.1 r.2 (stay x s e r hr)).trans (mean_const _ _))
  rcases hs with hs | hs
  · rw [lost P s hs]; exact zero_le
  induction P generalizing s t with
  | ret a => exact (mean_pure _ _).trans_le ((le a s t hs).trans (mean_pure (a, t) φ').ge)
  | draw l k ih => exact (mean_bind _ _ _).trans_le ((mean_mono l fun b _ => ih b hs).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    have := step x s t hs (fun r => mean (lawWith h (k r.1) r.2) φ) (fun r => mean (lawWith h' (k r.1) r.2) φ')
      (fun _ => (mean_mono _ fun _ _ => one _).trans (mean_const _ _).le) fun r r' e => by
        rcases e with e | ⟨e, e'⟩
        · rw [lost _ _ e]; exact zero_le
        · obtain ⟨a, u⟩ := r; obtain ⟨a', u'⟩ := r'; cases e; exact ih a e'
    rw [one_mul, add_zero] at this
    exact (mean_bind _ _ _).trans_le (this.trans (mean_bind _ _ _).ge)

variable [D : Draws]
namespace Client
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')

/-- Batch `n` has had its first pass. -/
def Passed (c : F.Copy C C') (n : ℕ) : Prop := ∃ o rid b, c.orders[n]? = some o ∧ c.name n = some rid ∧ c.func.records rid = some b ∧ b.x = .inl o ∧
  b.first.isSome ∧ b.req.prog.span ≤ b.stage ∧ b.Joined ∧ c.func.known.isSome
/-- The run `m` of `j` is on the request `o`, or over. -/
def On (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (o : F.Order) : Prop := m ≤ f.count j ∧ (f.stand j m = .over ∨ ∃ rid b, f.records rid = some b ∧
  b.x = .inl o ∧ (f.stand j m = .joined rid ∨ (∃ r, f.stand j m = .going rid r) ∨ ∃ out y, f.stand j m = .passed out ∧ b.first = some (out.digest, y)))
/-- The tag of the move under the true keys. -/
def trueMove (k : p.Party → F.Weights) (s : First.Copy F C C') (a : Name) (v : p.Party) : Tag F.rings :=
  tagOf (k v) 0 fun i => F.embQ (moved ((s.record a.1).elim 0 (·.2.named)) a.2 i)
/-- The part of it in the weighted point of `j` among `S`, for `v` outside `C⁺`. -/
def hiddenPart (k : p.Party → F.Weights) (s : First.Copy F C C') (S : Finset p.Party) (a : Name) (j v : p.Party) : Tag F.rings :=
  (F.F.pts.weight (F.F.slot default) S j * F.F.pts.phi (F.F.slot default) C'.1 (F.F.pts.x j) * (trueMove k s a v).1, 0)
/-- The shift of the pads of a label. Only the last stage has one, toward signers outside `C⁺`. -/
def padShift (k : p.Party → F.Weights) (s : First.Copy F C C') : (l : Label F.rings) → Sym2 p.Party → l.Msg
  | .stage a t _, z => (0, 0, fun v => if t = p.last ∧ v ∉ C'.1 then s.base.desk.book.requests[a.1]?.elim 0 fun r =>
      ∑ j with j ≠ v ∧ z = s(j, v), -signed j v (hiddenPart k s (p.signers r.crew) a j v) else 0)
  | _, _ => 0
/-- The tables agree but for the pads, which are filled only for batches that have passed. -/
structure Tables (k₀ k : p.Party → F.Weights) (s : First.Copy F C C') (T T' : Tab (YV F C C')) : Prop where
  keys : T (.inr .tagKeys) = some k₀
  other : ∀ z, (∀ l, z ≠ .inr (.pads l)) → T' z = T z
  pads : ∀ l : Label F.rings, T' (.inr (.pads l)) = (T (.inr (.pads l))).map (· + padShift k s l) ∧
    ((T (.inr (.pads l))).isSome → s.more.named l.attempt.1 ≠ none)
/-- The desk of the game against that of the service. -/
structure Boards (s : First.Copy F C C') (V : Wire.Desk F.rings) (B : Wire.First.Desk F.rings) : Prop where
  (book : B.book = V.book) (lead : B.lead = V.lead) (tested : B.tested = V.tested)
  (checked : B.checked = s.more.checked) (answered : B.answered = s.more.answered) (deposited : B.deposited = s.more.deposited)
  pool : ∀ n o, s.base.orders[n]? = some o → o.program = .nonces → ∃ n' r, poolOf s.base.toFront o = some n' ∧ B.pool n = n' ∧
    s.base.desk.book.requests[n']? = some r ∧ r.program = .kits ∧ r.crew = o.crew ∧ s.more.named n' ≠ none
  key : (∀ h, B.named none = some h → s.base.desk.book.keyed ∧ (h 0).tagKey = s.more.key.tagKey ∧ (h 0).sigma = s.more.key.sigma ∧
    (h 0).holds.s₁ = s.base.named.s₁ ∧ (h 0).holds.s₂ = s.base.named.s₂ ∧ (h 0).holds.gamma = s.base.named.gamma) ∧
    ∀ n, s.more.named n ≠ none → (B.named none).isSome
  named : ∀ n, B.named (some n) = (s.more.named n).map (s.naming n) ∧ (s.more.named n ≠ none → Passed s.base n)
  passed : ∀ j n, s.base.desk.book.status j n = .passed → s.more.named n ≠ none ∧
    ∃ m out, s.base.runs j m = some n ∧ s.base.func.stand j m = .passed out ∧ s.shown j n = out.shown
/-- What a helper of batch `n` holds. -/
def helperOf (c : F.Copy C C') (V : Vault p) (j : p.Party) (n : ℕ) (o : F.Order) : Helped F := fun a => let y := outs c n
  (fun i => if o.Has .nonces a then F.ptsP.fill (F.slotP default) C'.1 ((V.nonces (n, a)).product i) (y .wide (a, some i)) j else 0,
    if o.Has .kits a then F.ptsP.fill (F.slotP default) C'.1 (V.kits (n, a)).mask (y .wide (a, none)) j else 0,
    fun i => if o.Has .kits a then F.ptsE.fill (F.slotE (F.kitSlot a)) C'.1 (if i.val = (V.kits (n, a)).cell then 1 else 0)
      (y .bit (.inr (.inr (a, i)))) j else 0)
/-- The whole relation, for the drawn tag keys `k₀`. -/
structure Rel (k₀ : p.Party → F.Weights) (l : (Mem F × Core.Right F C C') × Tab (YV F C C')) (r : G F C C' × Tab (YV F C C')) : Prop where
  (base : r.1.1.base = l.1.2.1.1) (more : r.1.1.more = l.1.1.more)
  (vault : r.1.2.vault = l.1.2.1.2.2.1) (noise : r.1.2.noise = l.1.2.1.2.2.2)
  boards : Boards r.1.1 l.1.2.1.2.1 r.1.2.desk
  tables : Tables k₀ l.1.2.2 r.1.1 l.2 r.2
  /-- Before the key nothing is stored, and under a key the service keeps the tag keys. -/
  unkeyed : ¬ r.1.1.base.desk.book.keyed → r.1.1.base.desk.book.key = none ∧ r.1.1.base.salts = 0 ∧ r.1.1.base.orders = [] ∧
    r.1.1.base.func.store = fun _ _ => none
  keyed : r.1.1.base.desk.book.key ≠ none → r.1.1.base.desk.book.keyed ∧ l.1.2.2 = tagKey C'.1 r.1.1.more.key.tagKey k₀
  helps : ∀ j m o, r.1.1.more.helps j m = some o → On r.1.1.base.func j m o
  taken : ∀ j n, (j, n) ∈ r.1.1.more.taken → Passed r.1.1.base n ∧ ∃ o, r.1.1.base.orders[n]? = some o ∧
    l.1.1.helped j n = some (helperOf r.1.1.base r.1.2.vault j n o) ∧
    ∀ q y, r.1.1.base.desk.book.requests[n]? = some q → q.New n y → y ∈ r.1.2.desk.book.made
  /-- The kept entry after the last stage. -/
  kept : ∀ a j v q, r.1.1.base.desk.book.phase j a = some (.after p.last, v) → r.1.1.base.desk.book.requests[a.1]? = some q →
    r.1.2.kept a j = l.1.1.kept a j + r.1.1.weighed q a j j + if j ∈ C'.1 then 0 else trueMove l.1.2.2 r.1.1 a j
  owned : Owned C r.1.1.base.toFront
variable [E : FirstDraws]
/-- On a fine state, the two sides agree on the move `x`. -/
def Agree (key : Key) (k₀ : p.Party → F.Weights) (x : First.Turn F (F.setting C C').Adv) : Prop := ∀ m u T r, Rel k₀ ((m, u), T) r → Fine u.1.1 u.1.2.1 →
  Coupled (fun a b => a.1.1.2.lost = m.lost ∧ (Fine a.1.2.1.1 a.1.2.1.2.1 → a.1.1.1 = b.1.1 ∧ Rel k₀ ((a.1.1.2, a.1.2), a.2) (b.1.2, b.2))) 1 0
    (lawWith (ro law) ((act panel N key u.1.1.toFront x m).serve (serviceT N X key) u) T) (lawWith (ro law) (codeE panel N X key (.inr x) r.1) r.2)
end Client
open Client

/-- A family of moves on which the two sides agree. -/
def FirstOn [FirstDraws] (S : ∀ {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}, First.Turn F (F.setting C C').Adv → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
    k₀ ε (x : First.Turn F (F.setting C C').Adv), Given X → F.tagged → (∀ c, panel c ⊆ F.preparers c) → Wire.First.Ok F.rings panel ε → S x →
    Client.Agree panel N X key k₀ x
def FirstSmall [FirstDraws] : Prop := FirstOn fun | .hash _ | .key _ | .draw _ | .fail .. | .engine _ => True | _ => False
def FirstPass [FirstDraws] : Prop := FirstOn fun | .start .. | .collect .. => True | _ => False
def FirstSends [FirstDraws] : Prop := FirstOn fun | .late .. | .deposit .. | .answer .. => True | _ => False

end MoulinCores.Run
