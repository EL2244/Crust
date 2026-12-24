import Gyre.Async.Proof.Keygen.CoverVals
import Gyre.Async.Proof.Signing.CoverBox
import Gyre.Async.Statement.Game.Binding
import Gyre.Async.Statement.Game.Run
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Cover Classical Filter Gyre.Async.Whole
variable {T : Type} {l : Filter T} {t₀ : T}
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) {τ : T → Place (V L) → V L} {υ : T → MulCall (V L) → V L}
  {c : Ctx Fq (V L) ℕ} {o : T → Ctx Fq (V L) ℕ} {sup : Sid ℕ (V L) → List Shape → List Val}

def prov (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  let ask s ds st j n hs ts v := υ ⟨s, ds, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩
  let c : Ctx Fq (V L) ℕ := { c with
    dealTag := p.tag, nmask := masks
    weight := fun s ds st j hs v => let θ b := diag (nth (ask s ds st j 0 hs [] []) b); θ 27 * Whole.bitProd 27 θ v }
  let B : Whole.BoxP (V L) ℕ := Plan.boxP p.counts
    { dealRounds := rounds, rounds := 0, mask := fun _ _ _ _ _ _ => .key 0
      dealTheta := fun s i prev N ro b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩)) b)
      dealCalls := fun s i prev N ro => chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
      chkCalls := fun s _ _ st j dg ts => chain fun last v => τ (.check s st j last ⟨dg, [], ts, v⟩)
      mulTheta := fun s _ pub st j hs ts b => diag (nth (ask s pub.deals st j 1 hs ts []) b)
      mulCalls := fun s _ pub st j hs ts => chain fun last v => ask s pub.deals st j (if last then 3 else 2) hs ts v }
  let c' := c.withBoxPOn B (Luck.Deal.coordClaims c (Luck.Deal.inAll Fq L))
  let never (e : ℕ) {ι : Type} : Form Fq (V L) ι := ⟨0, if e = 2 then 1 else 0⟩
  { c' with
    forms := fun s i prev N ro ms e => if ms.length = masks s prev - 2 then c'.forms s i prev N ro ms e
      else never e
    chkForms := fun s η pub st j pf e => if pf.masked.length = 2 * B.rounds s [η] st 1 + 2 then
      c'.chkForms s η pub st j pf e else never e
    mulForms := fun s ys pub st j pf e => if pf.masked.length = 2 * B.rounds s ys st 2 + 2 then
      c'.mulForms s ys pub st j pf e else never e }
def mulAt (s : Sid ℕ (V L)) (ds : List (Stmts ℕ (V L))) (st : Step) (j n : ℕ) (hs : List (List (V L) × ℕ)) (ts v : List (V L)) :
    MulCall (V L) := ⟨s, ds, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩
def weightOf (a : V L) (u : ℕ) : V L := diag (nth a 27) * bitProd 27 (fun b => diag (nth a b)) u
def omegaOf (f : ℕ) (a : V L) : ℕ → V L := bitProd (f + 1) fun b => diag (nth a b)
def boxOf (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (_c : Ctx Fq (V L) ℕ) : BoxP (V L) ℕ := Plan.boxP p.counts
  { dealRounds := rounds, rounds := 0, mask := fun _ _ _ _ _ _ => .key 0
    dealTheta := fun s i prev N ro b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩)) b)
    dealCalls := fun s i prev N ro => chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
    chkCalls := fun s _ _ st j dg ts => chain fun last v => τ (.check s st j last ⟨dg, [], ts, v⟩)
    mulTheta := fun s _ pub st j hs ts b => diag (nth (υ (mulAt p s pub.deals st j 1 hs ts [])) b)
    mulCalls := fun s _ pub st j hs ts => chain fun last v => υ (mulAt p s pub.deals st j (if last then 3 else 2) hs ts v) }
def fixed (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  { c with dealTag := p.tag, nmask := masks }
theorem proved_orc (τ υ) (c d : Ctx Fq (V L) ℕ) :
    prov p τ υ (orc c d) = orc (fixed p c) (prov p τ υ (orc c d)) := rfl
theorem proved_masked (τ υ) (c d : Ctx Fq (V L) ℕ) :
    (prov p τ υ (orc c d)).masked = dealMasked (boxOf p τ υ c) (claimsOf (fixed p c)) := rfl
theorem proved_forms (τ υ) (c d : Ctx Fq (V L) ℕ) (s i prev N ro ms e) : (prov p τ υ (orc c d)).forms s i prev N ro ms e =
    if ms.length = masks s prev - 2 then dealForms (fixed p c) (boxOf p τ υ c) (claimsOf (fixed p c)) s i prev N ro ms e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem proved_chkMasked (τ υ) (c d : Ctx Fq (V L) ℕ) :
    (prov p τ υ (orc c d)).chkMasked = chkMaskedP (orc c d) (boxOf p τ υ c) := rfl
theorem proved_weight (τ υ) (c : Ctx Fq (V L) ℕ) (s ds st j hs) :
    (prov p τ υ c).weight s ds st j hs = weightOf (υ (mulAt p s ds st j 0 hs [] [])) := rfl
theorem listOf_loc (h : Reads l t₀ sup o) (s η vals st) : Loc l t₀ fun t => listOf (orc c (o t)) s η vals st := by
  cases st with
  | pre k => exact (h.prods s η vals k).comp fun L => L.map fun z => (firstF z.1, firstF z.2.1, firstF z.2.2)
  | _ => exact .const _
theorem weights_loc (h : Reads l t₀ sup o) (dg) : Loc l t₀ fun t => digestWeights (orc c (o t)) dg := by
  cases dg with
  | none => exact .const _
  | some dg => exact h.digestW dg
theorem chkForms_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (h : Reads l t₀ sup o) (s η st j pf e) {ι : Type}
    (pub : ι → Pub ℕ (V L)) (hl : Loc l t₀ fun t z => listOf (orc c (o t)) s η (pub z).vals st) :
    Loc l t₀ fun t z => (prov p (τ t) (υ t) (orc c (o t))).chkForms s η (pub z) st j pf e := by
  have hc (v) := chain_loc (l := l) (t₀ := t₀) (x := fun t last v => τ t (.check s st j last ⟨pf.dg, [], pf.ts, v⟩))
    (fun _ _ => hτ _) v
  have hr : Loc l t₀ fun t => (Chain.chal (chain fun last v => τ t (.check s st j last ⟨pf.dg, [], pf.ts, v⟩)).rnd pf.masked :
      Fin ((boxOf p 0 0 c).rounds s [η] st 1) → V L) := Loc.pi fun _ => (hc _).1
  filter_upwards [hr.ev, (hc pf.masked).2.ev, (weights_loc (c := c) h pf.dg).ev, hl.ev] with t e1 e2 e3 e4
  funext z
  have w (t) : (prov p (τ t) (υ t) (orc c (o t))).chkForms s η (pub z) st j pf e =
      if pf.masked.length = 2 * (boxOf p 0 0 c).rounds s [η] st 1 + 2 then
        chainForm (half c) ((boxOf p 0 0 c).rounds s [η] st 1)
          (chain fun last v => τ t (.check s st j last ⟨pf.dg, [], pf.ts, v⟩)).rnd
          (chain fun last v => τ t (.check s st j last ⟨pf.dg, [], pf.ts, v⟩)).zeta
          (fun u => digestWeights (orc c (o t)) pf.dg u • (tripleAt (listOf (orc c (o t)) s η (pub z).vals st) u).1)
          (fun u => (tripleAt (listOf (orc c (o t)) s η (pub z).vals st) u).2.1)
          (constF (pf.ts.getD 0 0) + thirdSum (digestWeights (orc c (o t)) pf.dg) (listOf (orc c (o t)) s η (pub z).vals st) -
            ∑ i ∈ Finset.range s.f, (j : V L) ^ (1 + i) • projF (c.circ.nu s η st (1 + i)))
          ((boxOf p 0 0 c).mask s [η] st 1 j) pf.masked e
      else ⟨0, if e = 2 then 1 else 0⟩ := rfl
  rw [w, w, chainForm, chainForm, e1, e2, e3, congrFun e4 z]
def sumAt (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (ys : List Shape) (st : Step) (j : ℕ) (ts : List (V L)) (W ω : ℕ → V L)
    (M : List (Triple Fq (V L) Wire)) : AForm Fq (V L) Wire :=
  ∑ g ∈ Finset.range (s.f + 1), ω g • (constF (ts.getD g 0) - projF (c.circ.mu s ys st j g)) -
    ∑ q ∈ Finset.range ((M.length + s.f) / (s.f + 1)), ∑ g ∈ Finset.range s.f, ∑ i ∈ Finset.range s.f,
      (W q * ω (g + 1) * (j : V L) ^ (1 + i)) • projF (c.circ.zero s ys st q (g + 1) (1 + i)) +
    thirdSum (fun t => W (t / (s.f + 1)) * ω (t % (s.f + 1))) M
theorem mulForms_loc (hυ : ∀ x, Loc l t₀ fun t => υ t x) (s ys ds st j pf e) {ι : Type} (pub : ι → Pub ℕ (V L))
    (hd : ∀ z, (pub z).deals = ds) (hl : Loc l t₀ fun t z => listOf (orc c (o t)) s (.first ys) (pub z).vals st) :
    Loc l t₀ fun t z => (prov p (τ t) (υ t) (orc c (o t))).mulForms s ys (pub z) st j pf e := by
  have hc (v) := chain_loc (l := l) (t₀ := t₀)
    (x := fun t last v => υ t (mulAt p s ds st j (if last then 3 else 2) pf.hashes pf.ts v)) (fun _ _ => hυ _) v
  have hr : Loc l t₀ fun t => (Chain.chal (chain fun last v => υ t (mulAt p s ds st j (if last then 3 else 2) pf.hashes pf.ts v)).rnd
      pf.masked : Fin ((boxOf p 0 0 c).rounds s ys st 2) → V L) := Loc.pi fun _ => (hc _).1
  filter_upwards [hr.ev, (hc pf.masked).2.ev, (hυ (mulAt p s ds st j 0 pf.hashes [] [])).ev,
    (hυ (mulAt p s ds st j 1 pf.hashes pf.ts [])).ev, hl.ev] with t e1 e2 e3 e4 e5
  funext z
  have w (t) : (prov p (τ t) (υ t) (orc c (o t))).mulForms s ys (pub z) st j pf e =
      if pf.masked.length = 2 * (boxOf p 0 0 c).rounds s ys st 2 + 2 then
        chainForm (half c) ((boxOf p 0 0 c).rounds s ys st 2)
          (chain fun last v => υ t (mulAt p s (pub z).deals st j (if last then 3 else 2) pf.hashes pf.ts v)).rnd
          (chain fun last v => υ t (mulAt p s (pub z).deals st j (if last then 3 else 2) pf.hashes pf.ts v)).zeta
          (fun u => (weightOf (υ t (mulAt p s (pub z).deals st j 0 pf.hashes [] [])) (u / (s.f + 1)) *
            omegaOf s.f (υ t (mulAt p s (pub z).deals st j 1 pf.hashes pf.ts [])) (u % (s.f + 1))) •
              (tripleAt (listOf (orc c (o t)) s (.first ys) (pub z).vals st) u).1)
          (fun u => (tripleAt (listOf (orc c (o t)) s (.first ys) (pub z).vals st) u).2.1)
          (sumAt c s ys st j pf.ts (weightOf (υ t (mulAt p s (pub z).deals st j 0 pf.hashes [] [])))
            (omegaOf s.f (υ t (mulAt p s (pub z).deals st j 1 pf.hashes pf.ts [])))
            (listOf (orc c (o t)) s (.first ys) (pub z).vals st))
          ((boxOf p 0 0 c).mask s ys st 2 j) pf.masked e
      else ⟨0, if e = 2 then 1 else 0⟩ := rfl
  rw [w, w, hd, chainForm, chainForm, e1, e2, e3, e4, congrFun e5 z]
theorem mulMasked_loc (hυ : ∀ x, Loc l t₀ fun t => υ t x) (h : Reads l t₀ sup o) (s ys pub st j hs ts x) :
    Loc l t₀ fun t => (prov p (τ t) (υ t) (orc c (o t))).mulMasked s ys pub st j hs ts x := by
  have w (t) : (prov p (τ t) (υ t) (orc c (o t))).mulMasked s ys pub st j hs ts x =
      chainMasked ((boxOf p 0 0 c).rounds s ys st 2)
        (chain fun last v => υ t (mulAt p s pub.deals st j (if last then 3 else 2) hs ts v)).rnd
        (fun u => (weightOf (υ t (mulAt p s pub.deals st j 0 hs [] [])) (u / (s.f + 1)) *
          omegaOf s.f (υ t (mulAt p s pub.deals st j 1 hs ts [])) (u % (s.f + 1))) •
            (tripleAt (listOf (orc c (o t)) s (.first ys) pub.vals st) u).1)
        (fun u => (tripleAt (listOf (orc c (o t)) s (.first ys) pub.vals st) u).2.1) ((boxOf p 0 0 c).mask s ys st 2 j) x := rfl
  simp only [w]
  have hl := listOf_loc (c := c) h s (.first ys) pub.vals st
  exact chainMasked_loc _ (fun v => (chain_loc (x := fun t last v =>
      υ t (mulAt p s pub.deals st j (if last then 3 else 2) hs ts v)) (fun _ _ => hυ _) v).1)
    (Loc.comp₂ (fun (a : V L × V L) (M : List (Triple Fq (V L) Wire)) u =>
      (weightOf a.1 (u / (s.f + 1)) * omegaOf s.f a.2 (u % (s.f + 1))) • (tripleAt M u).1)
      (Loc.comp₂ Prod.mk (hυ _) (hυ _)) hl) (hl.comp fun M u => (tripleAt M u).2.1) _ x

theorem fixed_masks (c : Ctx Fq (V L) ℕ) (s prev) (h : s.proves prev = true) :
    2 * rounds s prev + 4 ≤ (fixed p c).nmask s prev := (if_pos h).ge
theorem proved_reads (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x) (h : Reads l t₀ sup o) :
    Reads l t₀ (fixed p c).layout fun t => prov p (τ t) (υ t) (orc c (o t)) := by
  have hd s i prev N ro v := chain_loc (l := l) (t₀ := t₀)
    (x := fun t last v => τ t (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)) (fun _ _ => hτ _) v
  have hw s i prev N ro : Loc l t₀ fun t => dealW (boxOf p (τ t) (υ t) c) s i prev N ro := by
    filter_upwards [(hτ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩)).ev] with t e
    simp only [dealW, boxOf, Plan.boxP, e]
  refine ⟨h.strm, h.colW, h.coefW, fun s i prev N ro x => ?_, fun s i prev N ro ms e => ?_, h.digestW, fun s η pub st j dg u x => ?_,
    fun s η pub st j pf e => ?_, fun s ys pub st j pf e => ?_, fun s ds st j hs => ?_, mulMasked_loc p hυ h,
    h.cforms, h.prods, h.runs, h.live, h.accepts, h.result, h.pad, h.omega, h.tee, h.bits,
    fun t s i prev N ro x y e => ?_, fun s i prev N ro ms e x y he => ?_⟩
  · simp only [proved_masked]
    exact dealMasked_loc (B := fun t => boxOf p (τ t) (υ t) c) (m := rounds s prev) _ (fun _ => rfl) (hw s i prev N ro)
      (fun v => (hd s i prev N ro v).1) x
  · simp only [proved_forms]
    exact Loc.ite (dealForms_loc (B := fun t => boxOf p (τ t) (υ t) c) (m := rounds s prev) _ (fixed p c) (fun _ => rfl)
      (hw s i prev N ro) (fun v => (hd s i prev N ro v).1) (fun v => (hd s i prev N ro v).2) ms e) (.const _)
  · simp only [proved_chkMasked]
    exact chkMasked_loc (B := fun t => boxOf p (τ t) (υ t) c) (m := (boxOf p 0 0 c).rounds s [η] st 1)
      (mk := (boxOf p 0 0 c).mask s [η] st 1 j) (fun _ => rfl) (fun _ => rfl)
      (fun v => (chain_loc (x := fun t last v => τ t (.check s st j last ⟨some dg, [], [u], v⟩)) (fun _ _ => hτ _) v).1)
      (weights_loc (c := c) h (some dg)) (listOf_loc (c := c) h s η pub.vals st) x
  · exact (chkForms_loc p hτ h s η st j pf e (fun _ : Unit => pub)
      ((listOf_loc (c := c) h s η pub.vals st).comp fun L _ => L)).comp fun f => f ()
  · exact (mulForms_loc p hυ s ys pub.deals st j pf e (fun _ : Unit => pub) (fun _ => rfl)
      ((listOf_loc (c := c) h s (.first ys) pub.vals st).comp fun L _ => L)).comp fun f => f ()
  · simp only [proved_weight]
    exact (hυ _).comp weightOf
  · simp only [proved_masked]
    exact dealMasked_congr _ _ (claims_dealt' e) fun hp n hn' => e _ (mask_mem_layout (fixed p c) (lt_of_lt_of_le hn' (fixed_masks p c s prev hp)))
  · simp only [proved_forms]
    split
    · exact dealFormsDealt_on (fixed p c) _ (fixed_masks p c) (fun _ _ _ _ _ h => claims_dealt' h) s i prev N ro ms e x y he
    · rfl

theorem atZero_loc (h : Reads l t₀ sup o) (s i H v) : Loc l t₀ fun t => atZero (orc c (o t)) s i H v :=
  Loc.cond (.const (c.honest s i)) (interp_loc c.I _ (fun j => h.boundPt i H j v) 0) (h.truePt 0 i H v)

theorem excused_reads (p : Setup L) (h : Reads l t₀ sup o) :
    Reads l t₀ (fun s prev => .mask 60 :: sup s prev) fun t => p.excused (orc c (o t)) := by
  refine ⟨fun s b i j key u => ?_, h.colW, h.coefW, h.masked, fun s i prev N ro ms e => ?_, h.digestW, h.chkMasked, h.chkForms, h.mulForms,
    h.weight, h.mulMasked, h.cforms, h.prods, h.runs, h.live, h.accepts, h.result, h.pad, h.omega, h.tee, h.bits,
    fun t s i prev N ro x y e => h.maskedDealt t s i prev N ro x y fun v hv => e v (List.mem_cons_of_mem _ hv),
    fun s i prev N ro ms e x y he => ?_⟩
  · exact Loc.ite (p := c.honest s i ∧ u = .point (.mask 60)) (.const _) (h.strm s b i j key u)
  · have hx e := h.ev (s := s) i prev N ro ms e (atZero_loc (c := c) h s i ⟨prev, N, ro, ms, []⟩)
    exact Loc.ite (p := e = 2 ∧ c.honest s i) (Loc.comp₂ (fun (φ : Form Fq (V L) Val) (a : V L) =>
      (⟨φ.lin + a • .proj (.mask 60), φ.cst⟩ : Form Fq (V L) Val)) (h.forms s i prev N ro ms 2)
      (Loc.comp₂ (· - ·) (Loc.comp₂ (· * ·) (hx 0) (hx 1)) (hx 2))) (h.forms s i prev N ro ms e)
  · have hd e := h.formsDealt s i prev N ro ms e x y fun v hv => he v (List.mem_cons_of_mem _ hv)
    have w : ∃ a : V L, (p.excused (orc c (o t₀))).forms s i prev N ro ms e = if e = 2 ∧ c.honest s i then
        ⟨((o t₀).forms s i prev N ro ms 2).lin + a • .proj (.mask 60), ((o t₀).forms s i prev N ro ms 2).cst⟩
        else (o t₀).forms s i prev N ro ms e := ⟨_, rfl⟩
    obtain ⟨a, w⟩ := w
    simp only [w]
    split
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, hd 2, he _ List.mem_cons_self]
    · exact hd e
end Gyre.Async.Coupling.Cover
