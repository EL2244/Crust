import Whiteout.Statement.Simulator.Games
/-! # The real game and its hybrids -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General

noncomputable def run {S : Type} (step : S → PMF S) (init : PMF S) : ℕ → PMF S
  | 0 => init
  | n + 1 => (run step init n).bind step
noncomputable def Pr {S : Type} (p : PMF S) (E : S → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}

variable (τ : Ty)
variable {τ} (P : Par τ) (𝒜 : Adv τ)
def share {d : ℕ} (s : τ.V) (a : Fin d → τ.V) (x : τ.F) : τ.V := s + ∑ j, x ^ (j.1 + 1) • a j

noncomputable def Par.keygen : PMF (τ.G × (τ.Pa → τ.V)) :=
  P.Dk.bind fun s => (unif (Fin P.d → τ.V)).map fun a =>
    (P.Abar s, fun i => share (P.pr (s + P.δ (P.Abar s))) a (P.pt i))
noncomputable def Par.pub (ks : τ.G × (τ.Pa → τ.V)) : Pub τ := (ks.1, fun i => if i ∈ P.C then ks.2 i else 0)

structure S0 (τ : Ty) where
  view : View τ
  sh : τ.Pa → τ.V
  Hc : τ.Pa × τ.Wh → τ.Cm
  H : τ.Pt → τ.CT
  u : τ.Ct → τ.Pa × τ.Pa → τ.V
  tok : τ.Pa → τ.Cm → Option (τ.Kc × τ.Z)
  opn : τ.Pa → τ.Ct → Option τ.Z
  led : τ.Pa → τ.Ct → Entry τ.Ch

noncomputable def init0 : PMF (S0 τ) :=
  P.keygen.bind fun ks => (unif (τ.Pa × τ.Wh → τ.Cm)).bind fun Hc => (unif (τ.Pt → τ.CT)).bind fun H =>
    (unif (τ.Ct → τ.Pa × τ.Pa → τ.V)).map fun u =>
      ⟨(P.pub ks, []), ks.2, Hc, H, u, fun _ _ => none, fun _ _ => none, fun _ _ => .none⟩

/-- One query in the real game. -/
noncomputable def step0 (s : S0 τ) : PMF (S0 τ) :=
  let q := 𝒜.next s.view
  let bot : PMF (S0 τ) := PMF.pure { s with view := say s.view q .bot }
  match q with
  | .hcm i wh => PMF.pure { s with view := say s.view q (.cm (s.Hc (i, wh))) }
  | .h p => PMF.pure { s with view := say s.view q (.ct (s.H p)) }
  | .s1 i kc => if i ∈ P.C then bot else (P.Dm kc 1).map fun r =>
      let cm := s.Hc (i, P.Trunc kc (P.Abar r))
      { s with view := say s.view q (.cm cm), tok := upd2 s.tok i cm (some (kc, r)) }
  | .s2 i ct => match s.tok i (ct.2.2 i) with
      | none => bot
      | some (kc, r) => if kc = ct.kc ∧ P.chk2 s.led i ct then PMF.pure
          { s with view := say s.view q (.wh (P.Trunc kc (P.Abar r))),
                   tok := upd2 s.tok i (ct.2.2 i) none,
                   opn := upd2 s.opn i ct (some r), led := upd2 s.led i ct (P.resv ct) } else bot
  | .s3 i ct whs => match s.opn i ct with
      | none => bot
      | some r => if ∀ j ∈ ct.2.1, P.cls (whs j) = ct.kc ∧ s.Hc (j, whs j) = ct.2.2 j then
          let W := P.W ct whs
          let c := P.chosen ct s.view.1.1 W fun j => s.H (P.pts s.view.1.1 ct W j)
          PMF.pure { s with
            view := say s.view q (match c with
              | none => .bot
              | some c => .z ((P.γ ct i).v (P.pr r) + P.cV c (P.lam ct.2.1 i • s.sh i) + P.kmask ct i
                  + mask (P.HS ct) (s.u ct) i))
            opn := upd2 s.opn i ct none, led := upd2 s.led i ct (P.entryOf ct c) } else bot
  | .ex i ct => match s.opn i ct with
      | none => bot
      | some _ => PMF.pure
          { s with view := say s.view q .bot, opn := upd2 s.opn i ct none,
                   led := upd2 s.led i ct (P.entryOf ct none) }
noncomputable def win0 (n : ℕ) : ℝ≥0∞ := Pr (run (step0 P 𝒜) (init0 P) n) fun s => Win P 𝒜 s.view

structure S1 (τ : Ty) where
  b : Base τ
  sh : τ.Pa → τ.V
  H : τ.Pt → τ.CT
  u : τ.Ct → τ.Pa × τ.Pa → τ.V

noncomputable def init1 : PMF (S1 τ) :=
  P.keygen.bind fun ks => (unif (τ.Pt → τ.CT)).bind fun H =>
    (unif (τ.Ct → τ.Pa × τ.Pa → τ.V)).map fun u => ⟨Base.start (P.pub ks), ks.2, H, u⟩

noncomputable def Par.con (sh : τ.Pa → τ.V) (ct : τ.Ct) (i : τ.Pa) (r : τ.Z) (c : τ.Ch) : τ.V :=
  (P.γ ct i).v (P.pr r) + P.cV c (P.lam ct.2.1 i • sh i) + P.kmask ct i

noncomputable def step1 (s : S1 τ) : PMF (S1 τ) :=
  let q := 𝒜.next s.b.view
  let bot : PMF (S1 τ) := PMF.pure { s with b := s.b.say q .bot }
  match q with
  | .hcm i wh => (s.b.hcm i wh).map fun b => { s with b := b }
  | .h p => PMF.pure { s with b := s.b.say q (.ct (s.H p)) }
  | .s1 i kc => (s.b.s1 P i kc).map fun b => { s with b := b }
  | .s2 i ct => if s.b.can2 P i ct then
      (P.Dm ct.kc 1).map fun r => { s with b := s.b.bind2 P i ct (P.Trunc ct.kc (P.Abar r)) r } else bot
  | .s3 i ct whs => match s.b.opn i ct with
      | none => bot
      | some r => if s.b.chk3 P ct whs then
          let W := P.W ct whs
          let c := P.chosen ct s.b.view.1.1 W fun j => s.H (P.pts s.b.view.1.1 ct W j)
          PMF.pure { s with b := s.b.close P i ct whs c (match c with
            | none => .bot
            | some c => .z (P.con s.sh ct i r c + mask (P.HS ct) (s.u ct) i)) } else bot
  | .ex i ct => PMF.pure { s with b := s.b.ex P i ct }
noncomputable def win1 (n : ℕ) : ℝ≥0∞ := Pr (run (step1 P 𝒜) (init1 P) n) fun s => Win P 𝒜 s.b.view

noncomputable def Ans.answer (a : Ans τ) (ct : τ.Ct) (i : τ.Pa) (x : τ.V) : PMF τ.V :=
  if a.last P ct i then PMF.pure (a.total P ct i x) else unif τ.V

structure S2 (τ : Ty) where
  b : Base τ
  a : Ans τ
  sh : τ.Pa → τ.V
  H : τ.Pt → τ.CT

noncomputable def init2 : PMF (S2 τ) :=
  P.keygen.bind fun ks => (unif (τ.Pt → τ.CT)).map fun H => ⟨Base.start (P.pub ks), Ans.start, ks.2, H⟩

noncomputable def step2 (s : S2 τ) : PMF (S2 τ) :=
  let q := 𝒜.next s.b.view
  let bot : PMF (S2 τ) := PMF.pure { s with b := s.b.say q .bot }
  match q with
  | .hcm i wh => (s.b.hcm i wh).map fun b => { s with b := b }
  | .h p => PMF.pure { s with b := s.b.say q (.ct (s.H p)) }
  | .s1 i kc => (s.b.s1 P i kc).map fun b => { s with b := b }
  | .s2 i ct => if s.b.can2 P i ct then
      (P.Dm ct.kc 1).map fun r => { s with b := s.b.bind2 P i ct (P.Trunc ct.kc (P.Abar r)) r } else bot
  | .s3 i ct whs => match s.b.opn i ct with
      | none => bot
      | some r => if s.b.chk3 P ct whs then
          let W := P.W ct whs
          match P.chosen ct s.b.view.1.1 W fun j => s.H (P.pts s.b.view.1.1 ct W j) with
          | none => PMF.pure { s with b := s.b.close P i ct whs none .bot }
          | some c => (s.a.answer P ct i (P.con s.sh ct i r c)).map fun v =>
              { s with b := s.b.close P i ct whs (some c) (.z v), a := s.a.put ct i (P.con s.sh ct i r c) v }
        else bot
  | .ex i ct => PMF.pure { s with b := s.b.ex P i ct }
noncomputable def win2 (n : ℕ) : ℝ≥0∞ := Pr (run (step2 P 𝒜) (init2 P) n) fun s => Win P 𝒜 s.b.view

structure Sd (τ : Ty) where
  b : Base τ
  a : Ans τ
  df : Dfr τ
  sh : τ.Pa → τ.V
  H : τ.Pt → τ.CT

noncomputable def initd : PMF (Sd τ) :=
  P.keygen.bind fun ks => (unif (τ.Pt → τ.CT)).map fun H =>
    ⟨Base.start (P.pub ks), Ans.start, fun _ _ => none, ks.2, H⟩

noncomputable def stepd (s : Sd τ) : PMF (Sd τ) :=
  let q := 𝒜.next s.b.view
  let bot : PMF (Sd τ) := PMF.pure { s with b := s.b.say q .bot }
  match q with
  | .hcm i wh => (s.b.hcm i wh).map fun b => { s with b := b }
  | .h p => PMF.pure { s with b := s.b.say q (.ct (s.H p)) }
  | .s1 i kc => (s.b.s1 P i kc).map fun b => { s with b := b }
  | .s2 i ct => if s.b.can2 P i ct then
      (draw2 P s.b s.df i ct).map fun x => { s with b := s.b.bind2 P i ct x.1 x.2.1, df := x.2.2 } else bot
  | .s3 i ct whs => match s.b.opn i ct with
      | none => bot
      | some r => if s.b.chk3 P ct whs then
          let W := P.W ct whs
          match P.chosen ct s.b.view.1.1 W fun j => s.H (P.pts s.b.view.1.1 ct W j) with
          | none => PMF.pure { s with b := s.b.close P i ct whs none .bot }
          | some c => (s.a.answer P ct i (P.con s.sh ct i r c)).map fun v =>
              { s with b := s.b.close P i ct whs (some c) (.z v), a := s.a.put ct i (P.con s.sh ct i r c) v }
        else bot
  | .ex i ct => PMF.pure { s with b := s.b.ex P i ct }
noncomputable def wind (n : ℕ) : ℝ≥0∞ := Pr (run (stepd P 𝒜) (initd P) n) fun s => Win P 𝒜 s.b.view

structure S3 (τ : Ty) where
  b : Base τ
  a : Ans τ
  df : Dfr τ
  sh : τ.Pa → τ.V
  th : Tab τ

noncomputable def init3 : PMF (S3 τ) :=
  P.keygen.map fun ks => ⟨Base.start (P.pub ks), Ans.start, fun _ _ => none, ks.2, fun _ => none⟩

noncomputable def step3 (s : S3 τ) : PMF (S3 τ) :=
  let q := 𝒜.next s.b.view
  let t := s.b.view.1.1
  let bot : PMF (S3 τ) := PMF.pure { s with b := s.b.say q .bot }
  match q with
  | .hcm i wh => (s.b.hcm i wh).map fun b => { s with b := b }
  | .h p => (fill s.th {p}).map fun th => { s with b := s.b.say q (.ct (th.get p)), th := th }
  | .s1 i kc => (s.b.s1 P i kc).map fun b => { s with b := b }
  | .s2 i ct => if s.b.can2 P i ct then
      (draw2 P s.b s.df i ct).bind fun x =>
        (if s.b.liveLast P i ct then fill s.th (Set.range (P.pts t ct (s.b.Wat P i ct x.1)))
          else PMF.pure s.th).map fun th =>
            { s with b := s.b.bind2 P i ct x.1 x.2.1, df := x.2.2, th := th }
      else bot
  | .s3 i ct whs => match s.b.opn i ct with
      | none => bot
      | some r => if s.b.chk3 P ct whs then
          let W := P.W ct whs
          (fill s.th (Set.range (P.pts t ct W))).bind fun th =>
            match P.chosen ct t W fun j => th.get (P.pts t ct W j) with
            | none => PMF.pure { s with b := s.b.close P i ct whs none .bot, th := th }
            | some c => (s.a.answer P ct i (P.con s.sh ct i r c)).map fun v =>
                { s with b := s.b.close P i ct whs (some c) (.z v),
                         a := s.a.put ct i (P.con s.sh ct i r c) v, th := th }
        else bot
  | .ex i ct => PMF.pure { s with b := s.b.ex P i ct }
noncomputable def win3 (n : ℕ) : ℝ≥0∞ := Pr (run (step3 P 𝒜) (init3 P) n) fun s => Win P 𝒜 s.b.view

noncomputable def step4 (fit : Y4 τ → τ.Ct → τ.Ch → Prop) (s : τ.Z) (p : X4 τ × (τ.Ct → τ.Z)) :
    PMF (X4 τ × (τ.Ct → τ.Z)) :=
  let y := p.1.1
  match y.addr 𝒜 with
  | none => (plainX P 𝒜 p.1).map fun x => (x, p.2)
  | some (i, ct) =>
    if y.op P 𝒜 = 1 then
      (unif (Fin τ.K2 → τ.CT)).bind fun cts => (P.Dm ct.kc (P.he ct)).map fun R =>
        let c := y.chal P fit ct (y.pick P i ct cts (P.Abar R)) cts
        ((y.afterOpen P i ct c cts (P.Abar R), p.1.2), Function.update p.2 ct (P.CzO c *ᵥ s + R))
    else if y.op P 𝒜 = 2 then
      PMF.pure ((y.afterReveal P 𝒜 (p.2 ct), p.1.2), Function.update p.2 ct 0)
    else if y.op P 𝒜 = 3 then PMF.pure ((y.afterWithdraw P 𝒜, p.1.2), Function.update p.2 ct 0)
    else (plainX P 𝒜 p.1).map fun x => (x, p.2)

noncomputable def run4 (fit : Y4 τ → τ.Ct → τ.Ch → Prop) (s : τ.Z) (n : ℕ) :
    PMF (X4 τ × (τ.Ct → τ.Z)) :=
  run (step4 P 𝒜 fit s) ((startX P (P.Abar s)).map fun x => (x, fun _ => 0)) n

noncomputable def win4 (fit : Y4 τ → τ.Ct → τ.Ch → Prop) (n : ℕ) : ℝ≥0∞ :=
  Pr (P.Dk.bind fun s => run4 P 𝒜 fit s n) fun p => Win P 𝒜 p.1.1.b.view

variable {P}

noncomputable def Led.TmS (L : Led P) (y : Y4 τ) (j : L.Slot) : ℝ :=
  ∑ ct, if y.cnt ct then L.wgt ct * L.specO (y.rcd ct).1 j else 0

def Led.Mgf (L : Led P) : Prop := ∀ j,
  ∑ ct : τ.CT, Real.exp (L.x * (L.spec (P.SIB ct) j - L.FL)) ≤ Fintype.card τ.CT

noncomputable def Led.epsSpec (L : Led P) : ℝ≥0∞ :=
  Fintype.card L.Slot * ENNReal.ofReal (Real.exp (-(L.x * L.slack / L.wF)))

variable (P)

structure Entropy (p1 p2 : ℝ≥0∞) : Prop where
  wh : ∀ kc wh, Pr (P.Dm kc 1) (fun r => P.Trunc kc (P.Abar r) = wh) ≤ p1
  w1 : ∀ ct t v v' i w1, 1 ≤ P.he ct → Pr (P.Dm ct.kc (P.he ct)) (fun R => w1 ∈ Set.range (P.List ct t
    (v + (P.γ ct i).g (P.Lift (P.Trunc ct.kc ((P.γ ct i).g.symm (P.Abar R - v'))))))) ≤ p2
  inj : ∀ ct t W, Function.Injective (P.List ct t W)

structure Defer (cD : ℝ≥0∞) : Prop where
  one_le : 1 ≤ cD
  one : ∀ kc m, P.allowed kc m → 1 < m - P.f → ∀ w,
    Pr (P.Dm kc 1) (fun r => P.Abar r = w) ≤ cD * (Fintype.card τ.G : ℝ≥0∞)⁻¹
  conv : ∀ kc m g, P.allowed kc m → 1 ≤ g → g < m - P.f → ∀ w R,
    ∑' r, (if P.Abar r = w then P.Dm kc 1 r * P.Dm kc g (R - r) else 0)
      ≤ cD * (Fintype.card τ.G : ℝ≥0∞)⁻¹ * P.Dm kc (g + 1) R

noncomputable def eps1 (p1 : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) ^ 2 * (2 * Fintype.card τ.Pa + 2) * ((Fintype.card τ.Cm : ℝ≥0∞)⁻¹ + p1)
noncomputable def eps4 (p2 : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := (n : ℝ≥0∞) ^ 2 * (τ.K2 + 1) * p2
def Hop01 : Prop := ∀ p1 p2, Entropy P p1 p2 → ∀ n, win0 P 𝒜 n ≤ win1 P 𝒜 n + eps1 (τ := τ) p1 n
def Hop12 : Prop := ∀ n, win1 P 𝒜 n ≤ win2 P 𝒜 n
def Hop2d : Prop := ∀ cD, Defer P cD → ∀ n, win2 P 𝒜 n ≤ cD ^ n * wind P 𝒜 n
def Hopd3 : Prop := ∀ n, wind P 𝒜 n ≤ win3 P 𝒜 n

def Hop34 : Prop := ∀ p1 p2, Entropy P p1 p2 → ∀ n,
  win3 P 𝒜 n ≤ win4 P 𝒜 (fun _ _ _ => True) n + eps4 (τ := τ) p2 n

def Hop4F (L : Led P) : Prop := L.Sound → L.Mgf → ∀ n,
  win4 P 𝒜 (fun _ _ _ => True) n ≤ win4 P 𝒜 L.fit n + L.epsSpec

def LedgerInv (L : Led P) : Prop := L.Sound → ∀ s n p, p ∈ (run4 P 𝒜 L.fit s n).support →
  (∀ ct, p.1.1.live ct → p.1.1.cnt ct) ∧ (∀ j, L.TmS p.1.1 j ≤ L.B0) ∧
  (∀ ct, p.1.1.cnt ct → P.allowed ct.kc ct.2.1.card ∧
    (P.isSel ct → ∀ j, L.specO (p.1.1.rcd ct).1 j ≤ L.Bc)) ∧
  (p.1.1.op P 𝒜 = 1 → ∀ i ct, p.1.1.addr 𝒜 = some (i, ct) → ¬ p.1.1.cnt ct ∧
    (P.isSel ct → ∀ j, L.TmS p.1.1 j + L.wgt ct * L.Bc ≤ L.B0) ∧
    (¬ P.isSel ct → ∀ c, L.fit p.1.1 ct c → ∀ j, L.TmS p.1.1 j + L.wgt ct * L.spec c j ≤ L.B0))

end Whiteout.General
