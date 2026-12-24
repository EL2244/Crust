import Gyre.Async.Proof.Model.BasicAct

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P)

def LogOk (σ : State P A) : Entry P A → Prop
  | .deal s b sts => s.t ≤ (Ctx.counted Faults.none s b sts).length
  | .fix s acks => s.hd.kind ≠ .sign ∧ positionSet s.n' (acks.map (·.1)) = true ∧ s.n' - s.a' ≤ acks.length ∧
      ∀ a ∈ acks, ∃ p, s.party' a.1 = some p ∧ (c.cor p = true ∨ σ.SignedBy p (.ack s a.2.1 a.2.2))
  | _ => True

def FactOk (σ : State P A) (x : Proc P A) : Fact P A → Prop
  | .ok t => c.mayApprove t = true
  | .held e => (∃ w, e ∈ x.logs w) ∧ Fact.echoed e ∈ x.mem ∧
      ∀ s k, e.dec = some (s, k) → ∃ j sh, Fact.joined s j sh ∈ x.mem
  | .holds o => ∃ p, c.cor p = false ∧ σ.SignedBy p (.out o)
  | .joined s j _ => s.party j = some x.party ∧ c.committeeOk s.committee = true
  | .given q s v => c.committeeOk s.committee = true ∧ ∃ j, s.party' j = some x.party ∧
      (c.cor q = true ∨ ∃ y ∈ σ.net, y.p = q ∧ y.x.2 = .give s j v)
  | .decoded s v => ∃ (js : List ℕ) (vec : ℕ → List A), memberSet s js = true ∧ 2 * s.f + 1 ≤ js.length ∧
      c.onDeg s.f (2 * s.chunks') js vec = true ∧ v = pairsAt (c.atZero s.f (2 * s.chunks') js vec) 0 s.chunks' ∧
      ∀ h ∈ js, ∃ q g, s.party h = some q ∧ Fact.given q s g ∈ x.mem ∧ vec h = flat g
  | _ => True

def SigOk (x : Proc P A) : Signed P A → Prop
  | .ack s r z => ∃ j v, positionIn s.hd.target x.party = some j ∧ Fact.decoded s v ∈ x.mem ∧
      z = c.encryptShare x.party s j r v
  | .out o => (∃ j sh, Fact.joined o.sid j sh ∈ x.mem) ∧ ∃ acks cs rho pb, Fact.held (.fix o.sid acks) ∈ x.mem ∧
      Fact.opened o.sid .coms cs ∈ x.mem ∧
      (o.sid.fromBlank = true → Fact.opened o.sid .rho rho ∈ x.mem ∧ Fact.opened o.sid .pub pb ∈ x.mem) ∧
      o = c.mkOut Faults.none o.sid acks cs rho pb
  | .stmt _ => True

def PostOk (x : Proc P A) : P × Msg P A → Prop
  | (q, .give s j v) => s.party' j = some q ∧ ∃ i sh pub pt, Fact.joined s i sh ∈ x.mem ∧
      Fact.used s .give 1 pub ∈ x.mem ∧ v = c.giveVals Faults.none s pub j pt ∧
      ∀ D ∈ Ctx.countedAll Faults.none s pub.deals, ∀ d ∈ D, ∃ xs, Fact.pts s d.1 d.2 xs ∈ x.mem ∧
        ∀ w, pt d.1 d.2 w = xs.getD ((c.layout s d.2.prev).idxOf w) 0
  | _ => True

structure Inv (σ : State P A) : Prop where
  logs : ∀ (pid : ℕ) (x : Proc P A), σ.procs[pid]? = some x → ∀ w, ∀ e ∈ x.logs w, LogOk c σ e
  facts : ∀ (pid : ℕ) (x : Proc P A), σ.procs[pid]? = some x → ∀ f ∈ x.mem, FactOk c σ x f
  sigs : ∀ y ∈ σ.sigs, ∃ x, σ.procs[y.pid]? = some x ∧ x.party = y.p ∧ SigOk c x y.x
  net : ∀ y ∈ σ.net, ∃ x, σ.procs[y.pid]? = some x ∧ x.party = y.p ∧ PostOk c x y.x

variable {c}

theorem LogOk.mono {σ σ' : State P A} (h : ∀ p b, σ.SignedBy p b → σ'.SignedBy p b) {e : Entry P A}
    (he : LogOk c σ e) : LogOk c σ' e := by
  cases e with
  | fix s acks =>
    refine ⟨he.1, he.2.1, he.2.2.1, fun a ha => ?_⟩
    obtain ⟨p, hp, hq⟩ := he.2.2.2 a ha
    exact ⟨p, hp, hq.imp_right (h _ _)⟩
  | _ => exact he

theorem FactOk.mono {σ σ' : State P A} (h : ∀ p b, σ.SignedBy p b → σ'.SignedBy p b)
    (hn : ∀ y ∈ σ.net, y ∈ σ'.net) {x x' : Proc P A} (hx : Basic.Later x x') {f : Fact P A}
    (hf : FactOk c σ x f) : FactOk c σ' x' f := by
  cases f with
  | held e =>
    obtain ⟨⟨w, hw⟩, h2, h3⟩ := hf
    exact ⟨⟨w, (hx.logs w).subset hw⟩, hx.mem _ h2, fun s k e =>
      (h3 s k e).imp fun _ h4 => h4.imp fun _ h5 => hx.mem _ h5⟩
  | holds o =>
    obtain ⟨p, h1, h2⟩ := hf
    exact ⟨p, h1, h _ _ h2⟩
  | joined s j sh => exact ⟨hx.party ▸ hf.1, hf.2⟩
  | given q s v =>
    obtain ⟨h1, j, h2, h3⟩ := hf
    exact ⟨h1, j, hx.party ▸ h2, h3.imp_right fun ⟨y, hy, e⟩ => ⟨y, hn y hy, e⟩⟩
  | decoded s v =>
    obtain ⟨js, vec, h1, h2, h3, h4, h5⟩ := hf
    refine ⟨js, vec, h1, h2, h3, h4, fun i hi => ?_⟩
    obtain ⟨q, g, k1, k2, k3⟩ := h5 i hi
    exact ⟨q, g, k1, hx.mem _ k2, k3⟩
  | _ => exact hf

theorem SigOk.mono {x x' : Proc P A} (hx : Basic.Later x x') {b : Signed P A} (h : SigOk c x b) : SigOk c x' b := by
  cases b with
  | stmt st => trivial
  | ack s r z =>
    obtain ⟨j, v, h1, h2, h3⟩ := h
    exact ⟨j, v, hx.party ▸ h1, hx.mem _ h2, hx.party ▸ h3⟩
  | out o =>
    obtain ⟨⟨j, sh, h0⟩, acks, cs, rho, pb, h1, h2, h3, h4⟩ := h
    exact ⟨⟨j, sh, hx.mem _ h0⟩, acks, cs, rho, pb, hx.mem _ h1, hx.mem _ h2,
      fun e => ⟨hx.mem _ (h3 e).1, hx.mem _ (h3 e).2⟩, h4⟩

theorem PostOk.mono {x x' : Proc P A} (hx : Basic.Later x x') {p : P × Msg P A} (h : PostOk c x p) :
    PostOk c x' p := by
  obtain ⟨q, m⟩ := p
  cases m with
  | give s j v =>
    obtain ⟨h0, i, sh, pub, pt, h1, h2, h3, h4⟩ := h
    refine ⟨h0, i, sh, pub, pt, hx.mem _ h1, hx.mem _ h2, h3, fun D hD d hd => ?_⟩
    obtain ⟨xs, k1, k2⟩ := h4 D hD d hd
    exact ⟨xs, hx.mem _ k1, k2⟩
  | _ => trivial

theorem factOk_of_kind {σ : State P A} {x : Proc P A} {f : Fact P A} (h : Basic.factKind f ∉ [0, 1, 2, 15, 19, 20]) :
    FactOk c σ x f := by
  cases f <;> first | trivial | simp [Basic.factKind] at h

theorem had_get {σ : State P A} {f : Fact P A} (h : σ.Had f) :
    ∃ (pid : ℕ) (x : Proc P A), σ.procs[pid]? = some x ∧ f ∈ x.mem := by
  obtain ⟨x, hx, hf⟩ := h
  obtain ⟨pid, hp⟩ := List.mem_iff_getElem?.1 hx
  exact ⟨pid, x, hp, hf⟩

end Output

end Gyre.Async
