import Nunatak.Engine.Proof.Slips.DealerInv
/-! # Each step of the engine keeps what the runs hold

On every path that a table allows, each ask of the engine keeps the invariant of the runs and slips. So a run whose first slip
is a delivery with a false relation of a corrupt dealer's proof ends with a bad table. -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac}

/-! ## Notes that change no run -/
/-- The state `z'` has the runs of `z`, and more slips, none of the dealer's kind. -/
def Adds (z z' : RState F M) : Prop := z'.runs = z.runs ∧ ∃ l, z'.slips = z.slips ++ l ∧ .dealerRel ∉ l
theorem Adds.refl (z : RState F M) : Adds z z := ⟨rfl, [], (List.append_nil _).symm, List.not_mem_nil⟩
theorem Adds.trans {z z' z'' : RState F M} (h : Adds z z') (h' : Adds z' z'') : Adds z z'' := by
  obtain ⟨a, l, b, d⟩ := h
  obtain ⟨a', l', b', d'⟩ := h'
  exact ⟨a'.trans a, l ++ l', by rw [b', b, List.append_assoc], fun m => (List.mem_append.1 m).elim d d'⟩
theorem adds_slip (z : RState F M) {k : SlipKind} (hk : k ≠ .dealerRel) (b : Prop) : Adds z (z.slip k b) := by
  unfold RState.slip
  split_ifs
  · exact ⟨rfl, [k], rfl, fun m => hk (List.mem_singleton.1 m).symm⟩
  · exact .refl z
theorem adds_named (z : RState F M) (rq : Request) (sd : Sid) : Adds z (z.named rq sd) := by
  unfold RState.named
  split_ifs
  · exact adds_slip (z.reads rq.plan) (by decide) _
  · exact adds_slip z (by decide) _
theorem adds_keyCheck (z : RState F M) (hid : List B32) : Adds z (z.keyCheck hid) := adds_slip z (by decide) _
theorem adds_drop (z : RState F M) (p : Party) (plan : Plan) : Adds z (z.drop p plan) := Adds.refl z
theorem adds_keep (z : RState F M) (r : Run F M) (I : Inputs F M) : Adds z (z.keep r I) := Adds.refl z
theorem adds_join (z : RState F M) (rq : Request) (sd : Sid) (idx : List ℕ) : Adds z (z.join rq sd idx) := Adds.refl z
theorem Adds.fresh {z z' : RState F M} {n : B32} (h : Adds (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) z') (e : z'.slips = []) :
    ∀ x ∈ z'.runs, x.own ≠ n := by
  obtain ⟨a, l, b, -⟩ := h
  intro x hx hn
  rw [a, (adds_slip z (by decide) _).1] at hx
  rw [b, RState.slip, if_pos ⟨x, hx, hn⟩] at e
  simp at e

variable {c : Corruption} {A : Mat} {seedAt : Party → Sid → Seed F M} {T : Tab (Call.Reply F M)}
theorem Adds.inv {z z' : RState F M} (h : Adds z z') (i : Inv c A seedAt T z.runs z.slips) :
    Inv c A seedAt T z'.runs z'.slips := by
  obtain ⟨a, l, b, d⟩ := h
  rw [a, b]
  exact i.slips fun _ m => absurd m d
theorem RunOk.blank {rs : List (Run F M)} {r : Run F M} (plan : r.plan.Ok)
    (named : ∀ rq sd, r.request = some rq → r.sid = some sd → T (.sid rq) = some sd) (early : r.other = none → r.sid = none)
    (h₁ : r.st.part = none) (h₂ : r.st.mine = []) (h₃ : r.st.theirs = []) : RunOk c A seedAt T rs r :=
  ⟨plan, named, fun e => ⟨early e, h₁⟩, fun _ => ⟨h₂, h₃⟩, fun _ e => (by rw [h₁] at e; cases e),
    fun _ _ _ _ _ e => (by rw [h₁] at e; cases e), fun _ _ _ _ _ _ e => (by rw [h₁] at e; cases e),
    fun _ _ _ _ _ e => (by rw [h₁] at e; cases e)⟩
theorem Inv.fail {rs : List (Run F M)} {sl : List SlipKind} (h : Inv c A seedAt T rs sl) {i : ℕ} {r : Run F M}
    (hi : rs[i]? = some r) : Inv c A seedAt T (rs.set i { r with st := { r.st with failed := true } }) sl :=
  have o := h.1 r (List.mem_of_getElem? hi)
  h.set hi rfl (fun _ e => ⟨rfl, rfl, rfl, e⟩) ⟨o.plan, o.named, o.early, o.quiet, o.form, o.digests, o.sent, o.took⟩
theorem Inv.failRun {z : RState F M} (h : Inv c A seedAt T z.runs z.slips) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) : Inv c A seedAt T (z.failRun i r).runs (z.failRun i r).slips := by
  unfold RState.failRun
  split_ifs <;> exact h.fail hi
theorem first_of_next {r : Run F M} {rq : Request} {sd : Sid} {seed : Piece → Sid → Seed F M} {P : Part F M}
    {st : RunState F M} {b : Body F} (hs : seed (pieceOf r.me) = (inputsOf A seedAt rq sd r.me).seedD)
    (h : Ran (Holds T) ((Run.inputs F M A r rq sd seed).nextBody P st) b) (hm : st.mine = []) :
    ∃ fp, b.first = some fp ∧ First A seedAt T rq sd r.me P fp := by
  obtain ⟨fp, e, f⟩ := ran_nextBody _ _ _ h hm
  rw [firstPart_congr (I := Run.inputs F M A r rq sd seed) (I' := inputsOf A seedAt rq sd r.me) P st blank rfl rfl rfl rfl hs] at f
  exact ⟨fp, e, f⟩
theorem digests_of {r : Run F M} {rq : Request} {sd : Sid} {seed : Piece → Sid → Seed F M} {P : Part F M} {gs : Fin 6 → B64}
    (hs : seed (pieceOf r.me) = (inputsOf A seedAt rq sd r.me).seedD)
    (h : Ran (Holds T) ((Run.inputs F M A r rq sd seed).digests P) gs) : Digests A seedAt T rq sd r.me P gs := by
  rwa [digests_congr (I := Run.inputs F M A r rq sd seed) (I' := inputsOf A seedAt rq sd r.me) P rfl hs] at h

/-! ## The hook -/
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} {h : Hook F M W Q R σ} {ok : (x : Q) → R x → Prop}
/-- On the paths that `ok` allows, the hook answers the engine's oracles from the table `T`, and reads the seeds of a key that
the forger holds from `seedAt`. -/
structure Faithful (h : Hook F M W Q R σ) (ok : (x : Q) → R x → Prop) (T : Tab (Call.Reply F M)) (c : Corruption)
    (seedAt : Party → Sid → Seed F M) : Prop where
  ora : ∀ y s r, Ran ok (h.ora (.inr y) s) r → T y = some r.1
  src : ∀ p o sd s r, ¬ hiddenKey c p → Ran ok (h.src p o sd s) r → r.1 = seedAt p sd
namespace Faithful
variable (hf : Faithful h ok T c seedAt)
include hf
theorem run {α : Type} {p : Ask F M α} {s : σ} {r : α × σ} (hr : Ran ok (h.run p s) r) : Ran (Holds T) p r.1 := by
  unfold Hook.run at hr
  induction p generalizing s with
  | ret a => exact congrArg Prod.fst (show r = (a, s) from hr)
  | draw l k ih => exact hr.imp fun x => ih x
  | ask x k ih =>
    obtain ⟨y, h₁, h₂⟩ := ran_bind.1 hr
    exact ⟨y.1, hf.ora _ _ _ h₁, ih _ h₂⟩
theorem fold {p : Party} (hp : ¬ hiddenKey c p) (l : List (Sid × Fin cap)) {acc r : List (Sid × Seed F M) × σ}
    (hr : Ran ok (l.foldlM (fun (acc : List (Sid × Seed F M) × σ) x => do
      let (v, s) ← h.src p none x.1 acc.2
      pure (acc.1 ++ [(x.1, v)], s)) acc) r) : r.1 = acc.1 ++ l.map fun x => (x.1, seedAt p x.1) := by
  induction l generalizing acc with
  | nil => rw [List.foldlM_nil] at hr; rw [ran_pure.1 hr, List.map_nil, List.append_nil]
  | cons x l ih =>
    rw [List.foldlM_cons] at hr
    obtain ⟨y, h₁, h₂⟩ := ran_bind.1 hr
    obtain ⟨⟨v, s⟩, h₃, h₄⟩ := ran_bind.1 h₁
    obtain rfl := ran_pure.1 h₄
    obtain rfl : v = seedAt p x.1 := hf.src _ _ _ _ _ hp h₃
    rw [ih h₂, List.map_cons]
    exact List.append_assoc _ _ _
theorem fetch {p : Party} (hp : ¬ hiddenKey c p) {rq : Request} {sd : Sid} {s : σ} {r : (Sid → Seed F M) × σ}
    (hr : Ran ok (h.fetch p rq sd s) r) : r.1 = fetched (seedAt p) rq sd := by
  unfold Hook.fetch at hr
  obtain ⟨⟨here, s₁⟩, h₁, h₂⟩ := ran_bind.1 hr
  obtain ⟨⟨olds, s₂⟩, h₃, h₄⟩ := ran_bind.1 h₂
  obtain rfl := ran_pure.1 h₄
  obtain rfl : here = _ := hf.src _ _ _ _ _ hp h₁
  obtain rfl : olds = _ := hf.fold hp _ h₃
  unfold fetched
  simp only [List.nil_append]
theorem seedsZ (A : Mat) {rq : Request} {sd : Sid} {z : RState F M} {s : σ} {r : (Piece → Sid → Seed F M) × RState F M × σ}
    (hr : Ran ok (h.seedsZ c rq sd z s) r) : Adds z r.2.1 ∧
      (c.At rq.plan.roles 0 → ∀ i : Signer, r.1 (pieceOf i) = (inputsOf A seedAt rq sd i).seedD) := by
  unfold Hook.seedsZ Hook.seeds at hr
  obtain ⟨⟨seed, s₁⟩, h₁, h₂⟩ := ran_bind.1 hr
  obtain rfl := ran_pure.1 h₂
  refine ⟨adds_keyCheck (z.known c rq sd seed) _, fun hc i => ?_⟩
  obtain ⟨⟨s0, t0⟩, f0, h₃⟩ := ran_bind.1 h₁
  obtain ⟨⟨s1, t1⟩, f1, h₄⟩ := ran_bind.1 h₃
  obtain ⟨⟨s2, t2⟩, -, h₅⟩ := ran_bind.1 h₄
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ran_pure.1 h₅)
  have known (K : Piece) (hK : lacking K ≠ 0) : ¬ hiddenKey c (rq.plan.roles (lacking K)) := fun e => hK (by
    rw [← hc.2, Corruption.role, ← e hc.1, Equiv.symm_apply_apply])
  fin_cases i
  · exact hf.fetch (known 0 (by decide)) f0
  · exact hf.fetch (known 1 (by decide)) f1

/-- A run's taking of a body keeps the invariant, if under a corrupt dealer the first body that it takes is the first body
of a run of the other signer with its name and its digests. -/
theorem takeBody (hS : Facts.Sizes) (hL : Facts.Lanes) {z : RState F M} (inv : Inv c A seedAt T z.runs z.slips) {i : ℕ}
    {r : Run F M} (hi : z.runs[i]? = some r) {b : Body F}
    (hb : ∀ rq sd, r.request = some rq → r.sid = some sd → c.At rq.plan.roles 0 → r.st.theirs = [] →
      ∃ x ∈ z.runs, x.me = 1 - r.me ∧ x.sid = some sd ∧ x.gs = r.gs ∧ x.st.mine.head? = some b)
    {piece : Party → ModPair} {s : σ} {res : Option (Option (Body F) × Bool) × RState F M × σ}
    (hr : Ran ok (z.takeBody h A c piece i r b s) res) : Inv c A seedAt T res.2.1.runs res.2.1.slips := by
  unfold RState.takeBody at hr
  split at hr
  swap
  · obtain rfl := ran_pure.1 hr; exact inv
  rename_i rq sd P h₁ h₂ h₃
  rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
  swap
  · obtain rfl := ran_pure.1 hr; exact inv
  obtain ⟨⟨seed, z₁, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
  obtain ⟨add, hs⟩ := hf.seedsZ A e₁
  obtain ⟨⟨⟨out, st⟩, s₂⟩, e₂, hr⟩ := ran_bind.1 hr
  obtain ⟨t₁, t₂, t₃⟩ := ran_take _ _ _ (hf.run e₂)
  dsimp only at add hs t₁ t₂ t₃ hr
  have inv₁ := add.inv inv
  rw [← add.1] at hi hb
  have o := inv₁.1 r (List.mem_of_getElem? hi)
  have new (d : Bool) : RunOk c A seedAt T z₁.runs { r with st := st, done := d } := by
    refine ⟨o.plan, o.named, fun e => ?_, fun e => ?_, fun P' e => o.form P' (t₁ ▸ e),
      fun rq' sd' P' a₁ a₂ a₃ hc => o.digests rq' sd' P' a₁ a₂ (t₁ ▸ a₃) hc, fun rq' sd' P' b' a₁ a₂ a₃ hc a₅ => ?_,
      fun rq' sd' P' a₁ a₂ a₃ hc a₅ => ?_⟩
    · rw [(o.early e).1] at h₂; cases h₂
    · rw [show st.part = none from e, h₃] at t₁; cases t₁
    all_goals
      obtain rfl : rq = rq' := Option.some.inj (h₁.symm.trans a₁)
      obtain rfl : sd = sd' := Option.some.inj (h₂.symm.trans a₂)
      obtain rfl : P = P' := Option.some.inj (h₃.symm.trans (t₁.symm.trans a₃))
    · change st.mine.head? = some b' at a₅
      rcases t₃ with t₃ | ⟨b'', st', t₃, t₄, t₅⟩
      · exact o.sent rq sd P b' h₁ h₂ h₃ hc (t₃ ▸ a₅)
      · rw [t₃] at a₅
        rcases hm : r.st.mine with _ | ⟨y, l⟩
        · rw [hm] at a₅
          obtain rfl : b'' = b' := Option.some.inj a₅
          exact first_of_next (hs hc r.me) t₅ (t₄.trans hm)
        · rw [hm] at a₅
          exact o.sent rq sd P b' h₁ h₂ h₃ hc (by rw [hm]; exact a₅)
    · change st.theirs ≠ [] at a₅
      by_cases ht : r.st.theirs = []
      swap
      · exact o.took rq sd P h₁ h₂ h₃ hc ht
      rcases t₂ with t₂ | ⟨-, acc, t₄, t₅⟩
      · exact absurd (t₂.trans ht) a₅
      obtain ⟨fp, fp', f₁, f₂, f₃⟩ := ran_accepts _ _ _ t₄ t₅ ht
      rw [firstPart_congr (I := Run.inputs F M A r rq sd seed) (I' := inputsOf A seedAt rq sd r.me) P r.st blank rfl rfl rfl rfl
        (hs hc r.me)] at f₁
      obtain ⟨x, hx, xme, xsid, xgs, xb⟩ := hb rq sd h₁ h₂ hc ht
      have ox := inv₁.1 x hx
      obtain ⟨rqx, xrq⟩ := ox.request xsid
      rcases xP : x.st.part with _ | Px
      · rw [(ox.quiet xP).1] at xb; cases xb
      refine ⟨rqx, Px, ⟨x, hx, xme, xrq, xsid, xP⟩, ?_⟩
      rintro rfl
      obtain ⟨fp'', g₁, g₂⟩ := ox.sent _ _ _ _ xrq xsid xP hc xb
      obtain rfl : fp'' = fp' := Option.some.inj (g₁.symm.trans f₂)
      obtain ⟨gs, d₁, d₂⟩ := o.digests _ _ _ h₁ h₂ h₃ hc
      obtain ⟨gs', d₃, d₄⟩ := ox.digests _ _ _ xrq xsid xP hc
      obtain rfl : gs' = gs := Option.some.inj (d₃.symm.trans (xgs.trans d₁))
      exact ⟨fp, fp'', gs', f₁, xme ▸ g₂, d₂, xme ▸ d₄, f₃.2⟩
  have key (a₁ a₃ : Prop) (d : Bool) : ∀ z₂ : RState F M, z₂ = (((z₁.slip .coin a₁).slip .dealerRel
      (st.delivered ∧ falseDealerAt c A z₁ seed rq sd { r with st := st } P)).slip .signerRel a₃).setRun i
        { r with st := st, done := d } → Inv c A seedAt T z₂.runs z₂.slips := by
    rintro _ rfl
    have add₂ := adds_slip z₁ (k := .coin) (by decide) a₁
    have inv₂ := add₂.inv inv₁
    generalize z₁.slip .coin a₁ = z₂ at add₂ inv₂
    have inv₃ : ∀ z₃, z₃ = z₂.slip .dealerRel (st.delivered ∧ falseDealerAt c A z₁ seed rq sd { r with st := st } P) →
        z₃.runs = z₁.runs ∧ Inv c A seedAt T z₃.runs z₃.slips := by
      rintro _ rfl
      unfold RState.slip
      split_ifs with hd
      · refine ⟨add₂.1, inv₂.slips fun e _ => ?_⟩
        have hn := inv₂.2.1 e
        rw [add₂.1] at hn
        refine bad_of_false hS hL inv₁.1 hn (new r.done) h₁ h₂ (t₁.trans h₃) (fun e => hd.1.2 ?_) hs hd.2
        rw [show st.theirs = [] from e]; rfl
      · exact ⟨add₂.1, inv₂⟩
    obtain ⟨e₃, inv₃⟩ := inv₃ _ rfl
    have add₄ := adds_slip (z₂.slip .dealerRel (st.delivered ∧ falseDealerAt c A z₁ seed rq sd { r with st := st } P))
      (k := .signerRel) (by decide) a₃
    have inv₄ := add₄.inv inv₃
    have e₄ := add₄.1.trans e₃
    exact inv₄.set (r := r) (e₄ ▸ hi) rfl (fun P' e => ⟨rfl, rfl, rfl, t₁.trans e⟩) (e₄ ▸ new d)
  rcases out with _ | out
  · obtain rfl := ran_pure.1 hr
    dsimp only
    split_ifs
    · exact key _ _ _ _ rfl
    · exact (adds_drop _ _ _).inv (key _ _ _ _ rfl)
  · rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
    · rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
      · obtain ⟨⟨s₃, idx⟩, -, hr⟩ := ran_bind.1 hr
        obtain rfl := ran_pure.1 hr
        exact (adds_join _ _ _ _).inv ((adds_keep _ _ _).inv (key _ _ _ _ rfl))
      · obtain rfl := ran_pure.1 hr
        exact (adds_keep _ _ _).inv (key _ _ _ _ rfl)
    · obtain rfl := ran_pure.1 hr
      exact key _ _ _ _ rfl

/-- A run's taking of the dealer's part keeps the invariant. -/
theorem tookPart {z : RState F M} (inv : Inv c A seedAt T z.runs z.slips) {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r)
    {rq : Request} {sd : Sid} (h₁ : r.request = some rq) (h₂ : r.sid = some sd) (h₃ : r.st.part = none) {P : Part F M}
    (form : P.isLeft = true ↔ r.me = 0) {st : RunState F M} {gs : Fin 6 → B64}
    (t₀ : c.At rq.plan.roles 0 → Digests A seedAt T rq sd r.me P gs) (t₁ : st.part = some P)
    (t₂ : st.theirs = r.st.theirs) (t₃ : ∀ b, c.At rq.plan.roles 0 → st.mine.head? = some b →
      ∃ fp, b.first = some fp ∧ First A seedAt T rq sd r.me P fp) :
    Inv c A seedAt T (z.runs.set i { r with st := st, gs := some gs }) z.slips := by
  have o := inv.1 r (List.mem_of_getElem? hi)
  refine inv.set hi rfl (fun _ e => by rw [h₃] at e; cases e) ⟨o.plan, o.named, fun e => ?_, fun e => ?_, fun P' e => ?_,
    fun rq' sd' P' a₁ a₂ a₃ hc => ?_, fun rq' sd' P' b' a₁ a₂ a₃ hc a₅ => ?_, fun rq' sd' P' a₁ a₂ a₃ hc a₅ => absurd (t₂.trans (o.quiet h₃).2) a₅⟩
  · rw [(o.early e).1] at h₂; cases h₂
  · rw [show st.part = none from e] at t₁; cases t₁
  · obtain rfl : P = P' := Option.some.inj (t₁.symm.trans e)
    exact form
  all_goals
    obtain rfl : rq = rq' := Option.some.inj (h₁.symm.trans a₁)
    obtain rfl : sd = sd' := Option.some.inj (h₂.symm.trans a₂)
    obtain rfl : P = P' := Option.some.inj (t₁.symm.trans a₃)
  · exact ⟨gs, rfl, t₀ hc⟩
  · exact t₃ b' hc a₅

/-- **Each ask keeps the invariant.** -/
theorem step (hS : Facts.Sizes) (hL : Facts.Lanes) {piece : Party → ModPair} (x : (W.Q ⊕ Call F M) ⊕ RAsk F M)
    {z : RState F M} {s : σ} (inv : Inv c A seedAt T z.runs z.slips)
    {res : Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x × RState F M × σ}
    (hr : Ran ok (engine h A c piece x (z, s)) res) : Inv c A seedAt T res.2.1.runs res.2.1.slips := by
  rcases x with y | x
  · simp only [engine] at hr
    obtain ⟨⟨v, s₁⟩, -, hr⟩ := ran_bind.1 hr
    obtain rfl := ran_pure.1 hr
    refine (adds_keyCheck _ _).inv ?_
    split
    · exact (adds_named _ _ _).inv inv
    all_goals exact inv
  cases x with
  | start plan =>
    simp only [engine] at hr
    rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · obtain ⟨n, -, hr⟩ := ran_bind.1 hr
      obtain rfl := ran_pure.1 hr
      exact ((adds_slip z (k := .fresh) (by decide) _).inv inv).append
        (.blank hp.2.1 (fun _ _ _ e => by cases e) (fun _ => rfl) rfl rfl rfl) (Adds.refl _).fresh
    · obtain rfl := ran_pure.1 hr; exact inv
  | join plan n₁ =>
    simp only [engine] at hr
    rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · obtain ⟨n, -, hr⟩ := ran_bind.1 hr
      obtain ⟨⟨sd, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
      obtain ⟨⟨seed, z₁, s₂⟩, e₂, hr⟩ := ran_bind.1 hr
      obtain rfl := ran_pure.1 hr
      have add := (adds_named _ _ _).trans (hf.seedsZ A e₂).1
      refine (((adds_slip z (k := .fresh) (by decide) _).trans add).inv inv).append
        (.blank hp.2.1 (fun rq sd' a₁ a₂ => ?_) (fun e => by cases e) rfl rfl rfl) add.fresh
      obtain rfl : (⟨plan, n₁, n⟩ : Request) = rq := Option.some.inj a₁
      obtain rfl : sd = sd' := Option.some.inj a₂
      exact hf.ora _ _ _ e₁
    · obtain rfl := ran_pure.1 hr; exact inv
  | adopt i n₂ =>
    simp only [engine] at hr
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i r hi
    rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · obtain ⟨⟨sd, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
      obtain ⟨⟨seed, z₁, s₂⟩, e₂, hr⟩ := ran_bind.1 hr
      obtain rfl := ran_pure.1 hr
      have add := (adds_named _ _ _).trans (hf.seedsZ A e₂).1
      have o := inv.1 r (List.mem_of_getElem? hi)
      have hP := (o.early hp.2).2
      refine (add.inv inv).set (r := r) (add.1 ▸ hi) rfl (fun _ e => by rw [hP] at e; cases e)
        (.blank o.plan (fun rq sd' a₁ a₂ => ?_) (fun e => by cases e) hP (o.quiet hP).1 (o.quiet hP).2)
      obtain rfl : (⟨r.plan, r.own, n₂⟩ : Request) = rq := (if_pos hp.1).symm.trans (Option.some.inj a₁)
      obtain rfl : sd = sd' := Option.some.inj a₂
      exact hf.ora _ _ _ e₁
    · obtain rfl := ran_pure.1 hr; exact inv
  | deal rq t₁ t₂ =>
    simp only [engine] at hr
    rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · obtain ⟨⟨sd, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
      obtain ⟨⟨seed, z₁, s₂⟩, e₂, hr⟩ := ran_bind.1 hr
      have inv₁ := ((adds_named _ _ _).trans (hf.seedsZ A e₂).1).inv inv
      dsimp only at hr
      rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
      · obtain ⟨⟨out, s₃⟩, -, hr⟩ := ran_bind.1 hr
        obtain rfl := ran_pure.1 hr
        exact inv₁
      · obtain rfl := ran_pure.1 hr; exact inv₁
    · obtain rfl := ran_pure.1 hr; exact inv
  | part i x mac =>
    simp only [engine] at hr
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i r hi
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i rq sd h₁ h₂
    have o := inv.1 r (List.mem_of_getElem? hi)
    rcases x with p | p <;> dsimp only at hr <;> rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · obtain ⟨⟨seed, z₁, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
      obtain ⟨add, hs⟩ := hf.seedsZ A e₁
      obtain ⟨⟨mac', s₂⟩, -, hr⟩ := ran_bind.1 hr
      dsimp only at hr add hs
      have add₂ := fun b => add.trans (adds_slip z₁ (k := .part) (by decide) b)
      rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
      · obtain ⟨⟨gs, s₃⟩, e₃, hr⟩ := ran_bind.1 hr
        rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨hme, -⟩
        swap
        · exact absurd (by simp [show r.me = 0 from hp.2.2]) hme
        obtain ⟨⟨⟨out, st⟩, s₄⟩, e₄, hr⟩ := ran_bind.1 hr
        obtain rfl := ran_pure.1 hr
        obtain ⟨t₁, t₂⟩ := ran_send _ _ _ (hf.run e₄)
        dsimp only at t₁ t₂
        refine hf.tookPart (r := r) ((add₂ _).inv inv) ((add₂ _).1 ▸ hi) h₁ h₂ hp.1 ⟨fun _ => hp.2.2, fun _ => rfl⟩
          (fun hc => digests_of (hs hc r.me) (hf.run e₃))
          (congrArg RunState.part t₁ :) (congrArg RunState.theirs t₁ :) fun b hc e => ?_
        rw [t₁] at e
        dsimp only at e
        rw [(o.quiet hp.1).1] at e
        obtain rfl : out = b := Option.some.inj e
        exact first_of_next (hs hc r.me) t₂ (o.quiet hp.1).1
      · obtain rfl := ran_pure.1 hr
        exact ((add₂ _).inv inv).fail (r := r) ((add₂ _).1 ▸ hi)
    · obtain rfl := ran_pure.1 hr; exact inv
    · obtain ⟨⟨seed, z₁, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
      obtain ⟨add, hs⟩ := hf.seedsZ A e₁
      obtain ⟨⟨mac', s₂⟩, -, hr⟩ := ran_bind.1 hr
      dsimp only at hr add hs
      have add₂ := fun b => add.trans (adds_slip z₁ (k := .part) (by decide) b)
      have hme : ¬ r.me = 0 := by rw [hp.2.2]; decide
      rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
      · obtain ⟨⟨gs, s₃⟩, e₃, hr⟩ := ran_bind.1 hr
        rcases ran_ite.1 hr with ⟨hme', -⟩ | ⟨-, hr⟩
        · exact absurd hme' (by rw [show r.me = 1 from hp.2.2]; decide)
        obtain rfl := ran_pure.1 hr
        refine hf.tookPart (r := r) ((add₂ _).inv inv) ((add₂ _).1 ▸ hi) h₁ h₂ hp.1 ⟨fun e => (by cases e), fun e => absurd e hme⟩
          (fun hc => digests_of (hs hc r.me) (hf.run e₃))
          rfl rfl fun b hc e => ?_
        dsimp only at e
        rw [(o.quiet hp.1).1] at e
        cases e
      · obtain rfl := ran_pure.1 hr
        exact ((add₂ _).inv inv).fail (r := r) ((add₂ _).1 ▸ hi)
    · obtain rfl := ran_pure.1 hr; exact inv
  | body i b =>
    simp only [engine] at hr
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i r hi
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i rq h₁
    rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · refine hf.takeBody hS hL inv hi (fun rq' sd a₁ _ hc => ?_) hr
      obtain rfl : rq = rq' := Option.some.inj (h₁.symm.trans a₁)
      exact absurd (hp.2.symm.trans hc.2) (Fin.succ_ne_zero _)
    · obtain rfl := ran_pure.1 hr; exact inv
  | relay i =>
    simp only [engine] at hr
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i r hi
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i rq sd h₁ h₂
    rcases ran_ite.1 hr with ⟨hp, hr⟩ | ⟨hp, hr⟩
    · obtain rfl := ran_pure.1 hr; exact inv
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i x hx
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i b hb
    rcases ran_ite.1 hr with ⟨hg, hr⟩ | ⟨-, hr⟩
    · refine hf.takeBody hS hL inv hi (fun rq' sd' _ a₂ _ ht => ?_) hr
      obtain rfl : sd = sd' := Option.some.inj (h₂.symm.trans a₂)
      have := List.find?_some hx
      rw [decide_eq_true_eq] at this
      rw [ht, List.length_nil, ← List.head?_eq_getElem?] at hb
      exact ⟨x, List.mem_of_find?_eq_some hx, this.1, this.2, hg, hb⟩
    · obtain rfl := ran_pure.1 hr; exact inv.failRun hi
  | sign x =>
    cases x <;> simp only [engine] at hr <;>
      first
      | (obtain rfl := ran_pure.1 hr; exact inv)
      | (obtain ⟨y, -, rfl⟩ := ran_map.1 hr; exact inv)
  | spoil i =>
    simp only [engine] at hr
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    rename_i r hi
    rcases ran_ite.1 hr with ⟨-, hr⟩ | ⟨-, hr⟩
    · obtain rfl := ran_pure.1 hr; exact inv.failRun hi
    · obtain rfl := ran_pure.1 hr; exact inv
  | view i => simp only [engine] at hr; obtain rfl := ran_pure.1 hr; exact inv
  | onlineKey i =>
    simp only [engine] at hr
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    split at hr
    swap
    · obtain rfl := ran_pure.1 hr; exact inv
    obtain ⟨⟨seed, z₁, s₁⟩, e₁, hr⟩ := ran_bind.1 hr
    obtain rfl := ran_pure.1 hr
    exact (hf.seedsZ A e₁).1.inv inv
end Faithful
end Nunatak.Engine.Slips.Dealer
