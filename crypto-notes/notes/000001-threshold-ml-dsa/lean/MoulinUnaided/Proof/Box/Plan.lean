import MoulinUnaided.Proof.Box.Plus
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (O : Table)

def Table.mu (pk : PK) (m : Bytes) : Bytes := take 64 (O (.h (take 64 (O (.h pk.encode)) ++ m)))
def Table.pick (row : Moulin.Proof.Row) (A : Mat) (mu : Bytes) (wt : Digits) : Option Pick :=
  let ct (j : Fin 16) := take 48 (O (.h (points row A mu wt j))); let c (j : Fin 16) := sampleInBall (O (.h (ct j)))
  (first c).map fun j => ⟨least row A wt j, ct j, c j⟩
def Run.Keying : Run G → Prop | .batch .. => False | _ => True
variable (D : Duo G)

structure Duo.Has (key : StoredShare) : Prop where
  lt : key.of < D.2.length
  live : (D.holder key.of).live = some (key.pk (O (.a key.rho)), key.T)
  run : ∃ u ∈ D.1.s.runs[key.run]?, u.Keying ∧ u.of = key.of ∧ u.home = key.home
  shown : (D.holder key.of).shown.isSome
structure Duo.Ran (r : ℕ) (u : Run G) : Prop where
  lt : u.of < D.2.length
  cls : (D.holder u.of).cls = G.cls u.home
  lead : (lead u.parties).isSome
  gen : ∀ of ρ id, u = .keygen of ρ id → let t := D.1.told r; let k := D.holder of; let A := O (.a (rhoOf t.ω)); let b := Moulin.Proof.bits u.row k.s
    t.d = 0 ∧ (∃ qm, k.shown = some (qm, t.Tz) ∧ t.Tz = opened A k.s qm) ∧ t.bits = elem ![bitVals b 0, bitVals b 1, 0] ∧
    k.live = if Lives b t.Tz then some (⟨rhoOf t.ω, A, high (reduced t.Tz)⟩, reduced t.Tz) else none
  batch : ∀ P key, u = .batch P key → D.Has O key
  hand : ∀ P key ρ id, u = .reshare P key ρ id → D.Has O key ∧ P ⊆ G.on key.home ∧ ρ ≠ key.home
def Then.Opens : Then G → Ln → Prop
  | .rho .., .inl _ | .weights .., .inl _ | .tee .., .inr _ | .tie .., .inr (.inl _) => True
  | _, _ => False
def Then.Fits (t : Told) (g : Weights) : Then G → Run G → Seen G → Prop
  | .rho _ db .., .keygen .., [.sums _ _ a] => db = a.2
  | .tee ρ g' .., .keygen .., [_, _, _, .sums ..] => ρ = rhoOf t.ω ∧ g' = g
  | .weights d _ db _, .reshare .., [.sums d' _ a] => d = d' ∧ db = a.2
  | .tie g' _, .reshare .., [_, _, _, .sums ..] => g' = g
  | _, _, _ => False
def Then.Commits (t : Told) (g : Weights) (k : Then G) (u : Run G) (y : Ln → Moulin.F) (L : Seen G) : Prop :=
  (∃ d dw pool a P key, k = .serve d dw pool ∧ u = .batch P key ∧ L = [.sums d dw a]) ∨
    ∃ yq L', L = .opened y yq :: L' ∧ k.Fits t g u L'
def PartyRun.Shaped (t : Told) (g : Weights) (u : Run G) (b : PartyRun G) : Prop := match b.stage with
  | .made .. => (u matches .keygen ..) ∧ b.seen = []
  | .entered .. => (u matches .batch ..) ∧ b.seen = []
  | .resharing .. => (u matches .reshare ..) ∧ b.seen = []
  | .sums ls _ k => k.Fits t g u b.seen ∧ ∀ x, (ls x).isSome ↔ k.Opens x
  | .coms y _ k => k.Commits t g u y b.seen
  | .opens y l k => ∃ L, b.seen = .coms l :: L ∧ k.Commits t g u y L
  | .serving .. => (u matches .batch ..)
  | .waiting => (u matches .reshare ..) ∧ b.seen = []
  | .listed g' .. => (u matches .reshare ..) ∧ g' = g ∧ b.seen.length = 4
  | _ => True

def Untie (c : Fin 429 → Row Unit Moulin.Fp) : Prop := ∀ l : Fin 3, (c (l.castLE (by decide))).tie = 0
def Request.took (a : Request G) : Finset Tn := match a.start with | .request ts _ :: _ => ts | _ => ∅
def Stage.pool : Stage G → Option Pool
  | .entered _ p | .coms _ _ (.serve _ _ p) | .opens _ _ (.serve _ _ p) | .serving _ _ p => some p
  | _ => none
def Duo.At (of r : ℕ) (i : Tn) (x : Moulin.Proof.Box.Stage) : Prop := ∃ τ ∈ (D.holder of).tries.get (blockNo r i) i.2, τ.stage = x
structure Duo.Pooled (r : ℕ) (key : StoredShare) (p : Pool) : Prop where
  A : p.A = O (.a key.rho)
  tries : ∀ i, ∀ t ∈ p.attempts i, D.At key.of r i .made ∧ (D.1.notes r i).tie = t.rows.test.tie ∧ Untie t.rows.cover ∧
    ∀ a ∈ D.1.s.requests, a.run = r → D.1.s.Leads r a.party → i ∉ a.took
def Attempts.Late : Attempts → Tn → Prop | .three x, i => (x i).isSome | .four x, i => (x i).isSome | _, _ => False
structure Duo.Waved (a : Request G) (key : StoredShare) (K : Known) : Prop where
  start : ∃ L, a.start = .request a.took a.m :: L
  A : a.A = O (.a key.rho)
  d : a.d.v = K.t.d.v
  mu : a.mu = O.mu (key.pk a.A) a.m
  boxed : ∀ i ∈ a.took, ∃ x, D.At key.of a.run i x
  out2 : ∀ v ∈ a.out2, ∀ i, ((v i).isSome ↔ i ∈ a.took) ∧ (i ∈ a.took → D.At key.of a.run i .made)
  out3 : ∀ v ∈ a.out3, ∀ i, ((v.2 i).isSome → i ∈ a.took ∧ (a.picks i).isSome) ∧ (a.attempts.Late i → (v.2 i).isSome)
  out4 : ∀ v ∈ a.out4, ∀ i, ((v.2 i).isSome → i ∈ a.took) ∧ (a.attempts.Late i → (v.2 i).isSome)
  two : ∀ x, a.attempts = .two x → a.out3 = none ∧ a.out4 = none ∧ ∀ i, ((x i).isSome ↔ i ∈ a.took) ∧
    ∀ t ∈ x i, (K.note i).tie = t.rows.test.tie ∧ Untie t.rows.cover
  three : ∀ x, a.attempts = .three x → a.out4 = none ∧ ∀ i, ∀ t ∈ x i, Untie t.cover ∧
    t.test.base = (testLine ⟨(K.note i).tie, 0, 0, 0⟩ K.row ((a.picks i).getD 0) a.d.v).base
  four : ∀ x, a.attempts = .four x → a.out4 = none → a.out3 = none
  late : ∀ i, a.attempts.Late i → i ∈ a.took ∧ (a.out3 = none → a.out2 = none) ∧ (a.picks i).isSome ∧
    a.picks i = (O.pick K.row a.A a.mu (wTilde K.row a.A (K.note i).tie (a.W i))).map (·.c)
  shown : a.out2 = none → ∀ i ∈ a.took, let w := Common.image a.A (K.τ i).y
    let p := O.pick K.row a.A a.mu (unpack (K.note i).W + shown K.row a.A (K.note i).tie)
    (K.note i).W = a.dw i + (K.note i).mw + K.packed a.A i ∧
    ((a.attempts matches .two _) ∨ (∃ v ∈ a.out3, (v.2 i).isSome) → D.At key.of a.run i (.opened a.mu w p)) ∧
    (a.out3 = none → a.attempts.Late i → (K.note i).gv = K.gvOn i a ∧
      D.At key.of a.run i (.gated a.mu w p ((a.picks i).getD 0) (K.gvOn i a)))
def State.hidden (s : State G) : ℕ := (s.requests.map fun a => if s.Leads a.run a.party ∧ a.out2.isSome then #a.took else 0).sum

structure Duo.Sound (sig : Party G → ℕ → Seen G → Moulin.F) : Prop where
  stage : ∀ r i y σ k, (D.1.s.place r i).stage = .coms y σ k → ¬ D.1.s.Leads r i → σ = sig i r (D.1.s.place r i).seen
  opened : ∀ i r l L σ, (i, r, .coms l :: L, some σ) ∈ D.1.s.tags → ¬ D.1.s.Leads r i → σ = sig i r L
  lead : ∀ h r l L σ, (h, r, .coms l :: L, some σ) ∈ D.1.s.tags → ∀ u ∈ D.1.s.runs[r]?, lead u.parties = some h →
    D.1.s.Tagged u.parties r L ∧ ((D.known O 0 r u).Holds u L ∨
      σ + ∑ i ∈ (u.parties \ G.C).erase h, sig i r L + ∑ i ∈ u.parties ∩ G.C, l i ≠ 0)
structure Duo.Facts : Prop where
  counts : let s := D.1.s; D.2.length = s.made ∧ s.runs.length = s.made + s.batches + s.reshares ∧ s.made ≤ G.R ∧
    s.batches ≤ G.B ∧ s.reshares ≤ G.Rh ∧ s.met ≤ G.N
  keys : ∀ k ∈ D.2, (∃ e, k.s = keyOf e) ∧ (∀ x ∈ k.live, Common.image x.1.A k.s = x.2) ∧
    (∀ x ∈ k.runs, x.1 ≤ D.1.s.runs.length) ∧ k.runs.length ≤ 1 + D.1.s.reshares ∧
    (∀ x ∈ k.tries.blocks, x.1 < 8 * D.1.s.runs.length) ∧ k.tries.blocks.length ≤ 8 * D.1.s.batches ∧
    k.tries.mus.length + D.1.s.hidden ≤ D.1.s.met
  runs : ∀ r, ∀ u ∈ D.1.s.runs[r]?, D.Ran O r u
  recs : ∀ x ∈ D.1.s.stored, D.Has O x.2
  shaped : ∀ r, ∀ u ∈ D.1.s.runs[r]?, ∀ j, (D.1.s.place r j).Shaped (D.1.told r) (O (.tie u.sid (D.1.told r).ω)) u
  serving : ∀ r j d dw p, D.1.s.Leads r j → (D.1.s.place r j).stage = .serving d dw p → d.v = (D.1.told r).d.v
  pooled : ∀ r P key j, D.1.s.runs[r]? = some (.batch P key) → lead P = some j →
    ∀ p ∈ (D.1.s.place r j).stage.pool, D.Pooled O r key p
  started : ∀ a ∈ D.1.s.requests, ∃ P key, D.1.s.runs[a.run]? = some (.batch P key)
  waved : ∀ a ∈ D.1.s.requests, ∀ P key, D.1.s.runs[a.run]? = some (.batch P key) → lead P = some a.party →
    D.Waved O a key (D.known O 0 a.run (.batch P key))
  apart : D.1.s.requests.Pairwise fun a b => a.run = b.run → D.1.s.Leads a.run a.party → D.1.s.Leads b.run b.party →
    Disjoint a.took b.took
  signed : ∀ of, ∀ k ∈ D.2[of]?, ∀ mu ∈ k.tries.mus, ∃ a ∈ D.1.s.requests, D.1.s.Signs a of ∧ a.mu = mu
  tags : ∀ x ∈ D.1.s.tags, x.2.1 < D.1.s.runs.length ∧
    ((∃ ts m, .request ts m ∈ x.2.2.1) ∨ x.2.2.1.length ≤ (D.1.s.place x.2.1 x.1).seen.length)
  plain : ∀ r j ts m, .request ts m ∉ (D.1.s.place r j).seen
  wavy : ∀ a ∈ D.1.s.requests, ∃ ts m, .request ts m ∈ a.seen
  weights : ∀ h r P key ρ id l yq l' y yq' x, D.1.s.runs[r]? = some (.reshare P key ρ id) → lead P = some h →
    (h, r, [.opens l yq, .coms l', .opened y yq', x], none) ∈ D.1.s.tags → omegaOf y = (D.1.told r).ω
  seated : ∀ r j, D.1.s.Leads r j → ¬ ((D.1.s.place r j).stage matches .waiting | .listed ..)
  guessed : ∀ r j d dw a, ∀ u ∈ D.1.s.runs[r]?, lead u.parties = some j → ¬ (u matches .keygen ..) →
    (D.1.s.place r j).seen.getLast? = some (.sums d dw a) → (u.of, guess (d - (D.1.told r).d)) ∈ D.1.found
  sound : ∃ sig, D.Sound O sig

def Couples (x : Call G) : Prop := ∀ F : x.Reply × State G → ℝ≥0∞, (∀ r, F r ≤ 1) →
  avg (unif (Noises G)) (fun n => avg (fixed O (answer x (D.plus O n))) F) ≤
    avg (fixed O (both x D)) (fun r => avg (unif (Noises G)) fun n => F (r.1, r.2.plus O n)) + D.1.s.lawCost x * unit
def Always (p : (G : Setup) → Table → Duo G → Prop) : Prop := ∀ (G : Setup) O (D : Duo G), G.Ok → D.Facts O → p G O D
def CouplesPlain : Prop := Always fun _ O D => (∀ z, Couples O D (.ora z)) ∧ (∀ ρ v, Couples O D (.toss ρ v)) ∧ Couples O D .look
def CouplesMake : Prop := Always fun _ O D => ∀ N, Couples O D (.keygen N)
def CouplesBatch : Prop := Always fun _ O D => ∀ P key nb x, Couples O D (.batch P key nb x)
def CouplesHand : Prop := Always fun _ O D => ∀ P key N, Couples O D (.reshare P key N)
def CouplesNet : Prop := Always fun _ O D => (∀ r j x, Couples O D (.net r j x)) ∧ ∀ r j L, Couples O D (.relay r j L)
def CouplesWave : Prop := Always fun _ O D => (∀ c x, Couples O D (.turn c x)) ∧ ∀ c, Couples O D (.unpad c)

abbrev Ghost := Vec 5 Moulin.Fp × (Fin 21 → Moulin.Fp) × Omega
def Conversion.truth (x z : Conversion Moulin.Fp) : Ghost :=
  (fun k => (x.tie 0).mask (.inl k) - (z.tie 0).mask (.inl k) + (z.tie 0).tie (.inl k),
    fun l => let i := Fin.divNat (m := 7) (n := 3) l; let a := Sum.inr (Fin.modNat (m := 7) l)
      (x.tie i).mask a - (z.tie i).mask a + (z.tie i).tie a,
    fun l => let i := Fin.divNat (m := 4) (n := 3) l; let a := Fin.modNat (m := 4) l; (x.ω i).mask a - (z.ω i).mask a + (z.ω i).tie a)
def State.newest (s : State G) (h : Party G) : Option (Conversion Moulin.Fp) := match (s.place (s.runs.length - 1) h).stage with
  | .made x _ | .resharing _ x => some x
  | _ => none
def State.named (s : State G) : Call G → Option (Party G × Conversion Moulin.Fp)
  | .keygen N => (s.canKeygen N).map fun x => (x.1, x.2.move.map (stand (G.on N.ρ) x.1))
  | .reshare P key N => (s.canReshare P key N).map fun x => (x.1, x.2.move.map (stand P x.1))
  | _ => none
def State.ghost (s : State G) (x : Call G) (s' : State G) : Option Ghost :=
  (s.named x).bind fun z => (s'.newest z.1).map (·.truth z.2)
def Duo.ghost (r : ℕ) : Option Ghost := D.1.s.runs[r]?.map fun u => let K := D.known O 0 r u
  (K.base, K.t.yq - weighed K.g (modP K.s).1, K.t.ω)
def Ghosts : Prop := Always fun _ O D => ∀ x, (D.1.s.named x).isSome → ∀ r ∈ (fixed O (both x D)).support, ∀ n,
  D.1.s.ghost x (r.2.plus O n) = r.2.ghost O D.1.s.runs.length

def Keeps (x : Call G) : Prop := avg (fixed O (both x D)) (fun r => if r.2.Facts O then 0 else 1) ≤ D.1.s.checkCost x * unit
def KeepsGate : Prop := (∀ (G : Setup) O, (Duo.init : Duo G).Facts O) ∧ Always fun _ O D =>
  (∀ z, Keeps O D (.ora z)) ∧ (∀ ρ v, Keeps O D (.toss ρ v)) ∧ Keeps O D .look ∧ (∀ N, Keeps O D (.keygen N)) ∧
  (∀ P key nb x, Keeps O D (.batch P key nb x)) ∧ ∀ P key N, Keeps O D (.reshare P key N)
def KeepsNet : Prop := Always fun _ O D => (∀ r j x, Keeps O D (.net r j x)) ∧ ∀ r j L, Keeps O D (.relay r j L)
def KeepsWave : Prop := Always fun _ O D => (∀ c x, Keeps O D (.turn c x)) ∧ ∀ c, Keeps O D (.unpad c)
def Until : Prop := Always fun _ _ D => ∀ x, D.Found ∨ both x D = bothSim x D
def StaysFound : Prop := ∀ (G : Setup) O (D : Duo G) x, D.Found → ∀ r ∈ (fixed O (bothSim x D)).support, r.2.Found
def Pays : Prop := Always fun _ O D => ∀ x, ∀ r ∈ (fixed O (both x D)).support,
  r.2.1.s.budget + D.1.s.lawCost x + D.1.s.checkCost x ≤ D.1.s.budget
def Ends : Prop := (Always fun _ O D => ∀ o n, fixed O (verdict Unmet o (D.plus O n)) true ≤
    fixed O (Moulin.Proof.Box.verdict (Sim.last o D.1) D.2) true) ∧
  ∀ (G : Setup) O (D : Duo G) o, D.Found → fixed O (Moulin.Proof.Box.verdict (Sim.last o D.1) D.2) true = 1
def Joined : Prop := CouplesPlain → CouplesMake → CouplesBatch → CouplesHand → CouplesNet → CouplesWave → KeepsGate →
  KeepsNet → KeepsWave → Until → StaysFound → Pays → Ends → Simulated
end MoulinUnaided.Box
