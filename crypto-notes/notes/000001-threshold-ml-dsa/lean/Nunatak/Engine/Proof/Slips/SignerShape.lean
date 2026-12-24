import Nunatak.Engine.Proof.Slips.SignerComm
import Nunatak.Engine.Proof.Slips.SignerGrow
/-! # What one step does to the engine's state

Over fixed tables, each step leaves the runs and the dealer's answers as they are, adds a run, gives a run its name, adds an
answer of the dealer, fails a run, gives a run its part, or lets a run take a body. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Each name has one request. -/
def One (z : RState F M) : Prop := ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
/-- Names and slips only grow, each name keeps one request while no slip comes, and if `q` holds no slip comes for a false
relation of a signer. -/
structure Base (q : Prop) (z z' : RState F M) : Prop where
  names : ∀ x ∈ z.names, x ∈ z'.names
  slips : Grows q z.slips z'.slips
  one : z'.slips = [] → One z → One z'
theorem Base.live {q : Prop} {z z' : RState F M} (h : Base q z z') (e : z'.slips = []) : z.slips = [] :=
  List.prefix_nil.1 (e ▸ h.slips.1)
theorem Base.trans {q : Prop} {z z' z'' : RState F M} (h : Base q z z') (h' : Base q z' z'') : Base q z z'' :=
  ⟨fun x e => h'.names x (h.names x e), h.slips.trans h'.slips, fun e o => h'.one e (h.one (h'.live e) o)⟩
theorem Base.of_eq {q : Prop} {z z' : RState F M} (h : z'.names = z.names) (h' : Grows q z.slips z'.slips) : Base q z z' :=
  ⟨fun _ e => h ▸ e, h', fun _ o => by unfold One; rw [h]; exact o⟩
theorem Base.refl (q : Prop) (z : RState F M) : Base q z z := .of_eq rfl (.refl ..)
theorem Base.mono {q q' : Prop} {z z' : RState F M} (h : Base q z z') (i : q' → q) : Base q' z z' :=
  ⟨h.names, ⟨h.slips.1, fun k => h.slips.2 (i k)⟩, h.one⟩
/-- The same, with the runs and the dealer's answers as they were. -/
structure Side (q : Prop) (z z' : RState F M) : Prop extends Base q z z' where
  runs : z'.runs = z.runs
  dealt : z'.dealt = z.dealt
theorem Side.refl (q : Prop) (z : RState F M) : Side q z z := ⟨.refl .., rfl, rfl⟩
theorem Side.trans {q : Prop} {z z' z'' : RState F M} (h : Side q z z') (h' : Side q z' z'') : Side q z z'' :=
  ⟨h.toBase.trans h'.toBase, h'.runs.trans h.runs, h'.dealt.trans h.dealt⟩
theorem side_slip {q : Prop} (z : RState F M) {k : SlipKind} {b : Prop} (h : q → b → k ≠ .signerRel) : Side q z (z.slip k b) :=
  ⟨.of_eq (by unfold RState.slip; split_ifs <;> rfl) (grows_slip z h), by unfold RState.slip; split_ifs <;> rfl,
    by unfold RState.slip; split_ifs <;> rfl⟩
theorem live_slip {z : RState F M} {k : SlipKind} {b : Prop} (h : (z.slip k b).slips = []) : ¬ b := fun hb => by
  rw [slips_slip, if_pos hb] at h; simp at h
theorem names_named (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split_ifs <;> rfl
theorem side_named (q : Prop) (z : RState F M) (rq : Request) (sd : Sid) : Side q z (z.named rq sd) := by
  have key : ∀ y : RState F M, Side q y { y.slip .clash (y.clash rq sd) with names := y.names ++ [(rq, sd)] } := fun y => by
    have s := side_slip (q := q) y (k := .clash) (b := y.clash rq sd) fun _ _ => by decide
    refine ⟨⟨fun x e => List.mem_append_left _ e, s.slips, fun e o => ?_⟩, s.runs, s.dealt⟩
    have k : ∀ x ∈ y.names, x.2 = sd → x.1 = rq := fun x hx e' => by_contra fun ne => live_slip e (.inl ⟨x, hx, e', ne⟩)
    intro x hx x' hx' e'
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hx' with hx' | hx'
    · exact o x hx x' hx' e'
    · obtain rfl := List.mem_singleton.1 hx'; exact k x hx e'
    · obtain rfl := List.mem_singleton.1 hx; exact (k x' hx' e'.symm).symm
    · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hx']
  unfold RState.named
  split_ifs
  · exact Side.trans (z' := z.reads rq.plan) ⟨.of_eq rfl (.refl ..), rfl, rfl⟩ (key _)
  · exact key _
variable (c : Corruption)
theorem side_readZ (q : Prop) (v : Party → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Side q z (readZ c v rq sd z st) :=
  Side.trans (z' := z.known c rq sd (fam v rq sd)) ⟨.of_eq rfl (.refl ..), rfl, rfl⟩ (side_slip _ fun _ _ => by decide)
theorem names_readZ (v : Party → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    (readZ c v rq sd z st).names = z.names := by
  unfold readZ RState.keyCheck RState.slip; split_ifs <;> rfl

variable {W : World}
/-- The run, its name and the body, if the ask lets a run take a body from a corrupt signer. -/
def watchedTake (z : RState F M) : FAsk F M W → Option (Run F M × Sid × Body F)
  | .inr (.body i b) => z.runs[i]?.bind fun r => r.sid.bind fun sd =>
      if Watched c r ∧ r.other.isSome ∧ r.st.part.isSome ∧ ¬ r.st.failed ∧ ¬ r.done then some (r, sd, b) else none
  | _ => none
variable (A : Mat) (v : Party → Sid → Seed F M) (Wt : Wts F)
/-- What one step does to the engine's state. -/
inductive Shape (x : FAsk F M W) (z z' : RState F M) : Prop
  | idle (h : Side True z z') (w : watchedTake c z x = none)
  | add (r : Run F M) (h : Base True z z') (d : z'.dealt = z.dealt) (e : z'.runs = z.runs ++ [r]) (m : x.isRun)
      (st : r.st = ⟨none, [], [], false⟩) (hh : ¬ c.At r.plan.roles (roleOf r.me)) (ok : r.plan.Ok)
      (new : z'.slips = [] → ∀ r' ∈ z.runs, r'.own ≠ r.own) (o : r.other = none → r.sid = none)
      (nm : ∀ sd, r.sid = some sd → ∃ rq, r.request F M = some rq ∧ (rq, sd) ∈ z'.names) (w : watchedTake c z x = none)
  | adopt (i : ℕ) (r : Run F M) (n : B32) (sd : Sid) (h : Base True z z') (d : z'.dealt = z.dealt) (hr : z.runs[i]? = some r)
      (o : r.other = none) (e : z'.runs = z.runs.set i { r with other := some n, sid := some sd })
      (nm : ∃ rq, ({ r with other := some n, sid := some sd } : Run F M).request F M = some rq ∧ (rq, sd) ∈ z'.names)
      (w : watchedTake c z x = none)
  | deal (rq : Request) (sd : Sid) (out : (PartOne F M × B32) × (PartTwo F M × B32)) (h : Base True z z') (e : z'.runs = z.runs)
      (d : z'.dealt = z.dealt ++ [(rq, sd, out)]) (nm : (rq, sd) ∈ z'.names) (hd : ¬ c.At rq.plan.roles 0)
      (sum : ∀ i, Inputs.otherFromPart (outPart i out) =
        plain A rq sd (fam v rq sd) Wt i + Inputs.otherFromPart (padPart rq sd (fam v rq sd) i))
      (m : ∃ t₁ t₂, x = .inr (.deal rq t₁ t₂))
  | fail (i : ℕ) (r : Run F M) (h : Base True z z') (d : z'.dealt = z.dealt) (hr : z.runs[i]? = some r)
      (e : z'.runs = z.runs.set i { r with st := { r.st with failed := true } }) (w : watchedTake c z x = none)
  | part (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (st : RunState F M) (gs : Option (Fin 6 → B64))
      (h : Base True z z') (d : z'.dealt = z.dealt) (hr : z.runs[i]? = some r) (hq : r.request F M = some rq) (hs : r.sid = some sd)
      (hp : r.st.part = none) (e : z'.runs = z.runs.set i { r with st := st, gs := gs })
      (hst : st.theirs = [] ∧ st.part = some P ∧ st.failed = r.st.failed ∧ Inputs.coinsOut st = 0 ∧ ¬ Ended st)
      (given : z'.slips = [] → Watched c r → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ Inputs.otherFromPart P =
        Inputs.otherFromPart (outPart (1 - r.me) d.2.2) - Inputs.otherFromPart (padPart rq sd (fam v rq sd) (1 - r.me)))
      (w : watchedTake c z x = none)
  | take (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F) (st : RunState F M)
      (h : Base (¬ (st.delivered ∧ falseSignerAt c A (fam v rq sd) rq sd { r with st := st })) z z') (d : z'.dealt = z.dealt)
      (hr : z.runs[i]? = some r) (hq : r.request F M = some rq) (hs : r.sid = some sd) (hp : r.st.part = some P)
      (hl : ¬ r.st.failed ∧ ¬ r.done) (e : z'.runs = z.runs.set i (ran r st))
      (hst : st = { r.st with failed := true } ∨ Took Wt (Run.inputs F M A r rq sd (fam v rq sd)) P r.st b st)
      (w : watchedTake c z x = if Watched c r then some (r, sd, b) else none)

variable [EarlyRule] (W) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
omit [EarlyRule] in
theorem afterTake_shape (seed : Family F M) (rq : Request) (sd : Sid) (z : RState F M) (es : RandState F M) (i : ℕ) (r : Run F M)
    (P : Part F M) (b : Body F) (x : Option (Option (Body F) × Bool) × RunState F M) :
    let z' := (afterTake c a piece seed rq sd z es i r P b x).2.1
    Base (¬ (x.2.delivered ∧ falseSignerAt c a.2 seed rq sd { r with st := x.2 })) z z' ∧ z'.dealt = z.dealt ∧
      z'.runs = z.runs.set i (ran r x.2) := by
  have k : Side (¬ (x.2.delivered ∧ falseSignerAt c a.2 seed rq sd { r with st := x.2 })) z (noted c a.2 seed rq sd z r P b x) :=
    ((side_slip z fun _ _ => by decide).trans (side_slip _ fun _ _ => by decide)).trans (side_slip _ fun q e => absurd e q)
  have k' : ∀ y : RState F M, y.names = (noted c a.2 seed rq sd z r P b x).names → y.slips = (noted c a.2 seed rq sd z r P b x).slips →
      y.dealt = (noted c a.2 seed rq sd z r P b x).dealt → y.runs = (noted c a.2 seed rq sd z r P b x).runs.set i (ran r x.2) →
      Base (¬ (x.2.delivered ∧ falseSignerAt c a.2 seed rq sd { r with st := x.2 })) z y ∧ y.dealt = z.dealt ∧
        y.runs = z.runs.set i (ran r x.2) := fun y h₁ h₂ h₃ h₄ =>
    ⟨k.toBase.trans (.of_eq h₁ (h₂ ▸ .refl ..)), h₃.trans k.dealt, by rw [h₄, k.runs]⟩
  unfold afterTake
  obtain ⟨o, st⟩ := x
  rcases o with _ | o <;> dsimp only <;> split_ifs <;> exact k' _ rfl rfl rfl rfl
theorem takeBody_shape {x : FAsk F M W} {z : RState F M} {i : ℕ} {r : Run F M} (hr : z.runs[i]? = some r) (b : Body F)
    (w : ∀ sd, r.sid = some sd → r.other.isSome ∧ r.st.part.isSome ∧ ¬ r.st.failed ∧ ¬ r.done →
      watchedTake c z x = if Watched c r then some (r, sd, b) else none)
    (w' : (¬ ∃ sd, r.sid = some sd ∧ r.other.isSome ∧ r.st.part.isSome ∧ ¬ r.st.failed ∧ ¬ r.done) → watchedTake c z x = none)
    (st : RandState F M) :
    Leaves (fun y => Shape c a.2 v Wt x z y.2.1) (z.takeBody (eagerHook c W a s piece v Wt) a.2 c piece i r b st) := by
  by_cases h : ∃ rq sd P, r.request F M = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧ ¬ r.st.failed ∧ ¬ r.done
  · obtain ⟨rq, sd, P, hq, hs, hp, hl⟩ := h
    rw [takeBody_eager c W a s piece _ _ hq hs hp hl]
    refine lv_map (lv_via (take_leaves Wt _ P r.st b) _) fun y hy => ?_
    obtain ⟨k₁, k₂, k₃⟩ := afterTake_shape c a piece (fam v rq sd) rq sd (readZ c v rq sd z st) (notes c v rq sd st) i r P b y
    have k := side_readZ c (¬ (y.2.delivered ∧ falseSignerAt c a.2 (fam v rq sd) rq sd { r with st := y.2 })) v rq sd z st
    refine .take i r rq sd P b y.2 (k.toBase.trans k₁) (k₂.trans k.dealt) hr hq hs hp hl (by rw [k₃, k.runs]) hy
      (w sd hs ⟨?_, by rw [hp]; rfl, hl⟩)
    rcases ho : r.other with _ | o
    · simp [Run.request, ho] at hq
    · rfl
  · rw [takeBody_idle c W a s piece _ _ h]
    refine lv_pure (.idle (.refl ..) (w' fun ⟨sd, hs, ho, hp, hl⟩ => h ?_))
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ho
    obtain ⟨P, hp⟩ := Option.isSome_iff_exists.1 hp
    exact ⟨_, sd, P, by rw [Run.request, ho]; rfl, hs, hp, hl⟩
omit [EarlyRule] in
/-- The dealer's answer once the request has its name. -/
theorem dealRest_leaves (rq : Request) (t₁ t₂ : B32) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (fun y => Base True z y.2.1 ∧ y.2.1.runs = z.runs ∧ y.2.1.names = z.names ++ [(rq, sd)] ∧
      if t₁ = (fam v rq sd 0 sd).requestTag 0 ∧ t₂ = (fam v rq sd 1 sd).requestTag 1 then
        ∃ out, y.2.1.dealt = z.dealt ++ [(rq, sd, out)] ∧ ∀ i, Inputs.otherFromPart (outPart i out) =
          plain a.2 rq sd (fam v rq sd) Wt i + Inputs.otherFromPart (padPart rq sd (fam v rq sd) i)
      else y.2.1.dealt = z.dealt) (dealRest c W a piece v Wt rq t₁ t₂ sd z st) := by
  have k := (side_named True z rq sd).trans (side_readZ c True v rq sd _ st)
  have n := (names_readZ c v rq sd (z.named rq sd) st).trans (names_named z rq sd)
  refine lv_ite (fun h => lv_map (lv_via (dealer_leaves a.2 rq sd _ Wt _ _) _) fun out ho => ?_) fun h => lv_pure ?_
  · rw [if_pos h]
    exact ⟨k.toBase.trans (.of_eq rfl (.refl ..)), k.runs, n, out, congrArg (· ++ _) k.dealt, ho⟩
  · rw [if_neg h]; exact ⟨k.toBase, k.runs, n, k.dealt⟩
omit [EarlyRule] in
theorem unpad_given {r : Run F M} {x : Part F M} (hx : Fitting r x) (rq : Request) (sd : Sid) (seed : Family F M) (mac : B32)
    (out : (PartOne F M × B32) × (PartTwo F M × B32))
    (h : match cutPart rq x with | .inl p => out.1 = (p, mac) | .inr p => out.2 = (p, mac)) :
    Inputs.otherFromPart (unpad rq (seed (pieceOf r.me) sd) (cutPart rq x)) =
      Inputs.otherFromPart (outPart (1 - r.me) out) - Inputs.otherFromPart (padPart rq sd seed (1 - r.me)) := by
  rcases x with p | p
  · have e : r.me = 0 := hx
    have h' : out.1.1 = p.restrict rq := congrArg Prod.fst h
    rw [e]
    show _ = Inputs.otherFromPart (Sum.inl out.1.1 : Part F M) - _
    rw [h']; rfl
  · have e : r.me = 1 := hx
    have h' : out.2.1 = p.restrict rq := congrArg Prod.fst h
    rw [e]
    show _ = Inputs.otherFromPart (Sum.inr out.2.1 : Part F M) - _
    rw [h']; rfl
/-- **The shape of a step.** -/
theorem engine_shape (z : RState F M) (hz : ∀ r ∈ z.runs, Sound c r) (x : FAsk F M W) (st : RandState F M) :
    Leaves (fun y => Shape c a.2 v Wt x z y.2.1) (engine (eagerHook c W a s piece v Wt) a.2 c piece x (z, st)) := by
  rcases x with y | x
  · refine lv_seq _ fun ⟨r, s'⟩ => lv_pure (.idle (Side.trans ?_ (side_slip _ fun _ _ => by decide)) rfl)
    rcases y with y | y
    · exact .refl ..
    · cases y <;> first | exact .refl .. | exact side_named .. | exact ⟨.of_eq rfl (.refl ..), rfl, rfl⟩
  cases x with
  | start plan =>
    refine lv_ite (fun k => lv_seq _ fun n => lv_pure ?_) fun _ => lv_pure (.idle (.refl ..) rfl)
    have h := side_slip (q := True) z (k := .fresh) (b := ∃ r ∈ z.runs, r.own = n) fun _ _ => by decide
    exact .add _ (h.toBase.trans (.of_eq rfl (.refl ..))) h.dealt (congrArg (· ++ _) h.runs) rfl rfl k.1 k.2.1
      (fun e r' hr' e' => live_slip e ⟨r', hr', e'⟩) (fun _ => rfl) (fun _ e => by simp at e) rfl
  | join plan n₁ =>
    refine lv_ite (fun k => lv_seq _ fun n => lv_seq _ fun ⟨sd, st'⟩ => ?_) fun _ => lv_pure (.idle (.refl ..) rfl)
    dsimp only
    rw [seedsZ_eager, pure_bind]
    have h₀ := side_slip (q := True) z (k := .fresh) (b := ∃ r ∈ z.runs, r.own = n) fun _ _ => by decide
    have h₁ := (side_named True (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) ⟨plan, n₁, n⟩ sd).trans
      (side_readZ c True v ⟨plan, n₁, n⟩ sd _ st')
    have h := h₀.trans h₁
    refine lv_pure (.add _ (h.toBase.trans (.of_eq rfl (.refl ..))) h.dealt (congrArg (· ++ _) h.runs) rfl rfl k.1 k.2.1
      (fun e r' hr' e' => live_slip (h₁.toBase.live e) ⟨r', hr', e'⟩) (fun e => by simp at e) (fun sd' e => ?_) rfl)
    obtain rfl := Option.some.inj e
    refine ⟨_, rfl, ?_⟩
    show _ ∈ (readZ ..).names
    rw [names_readZ, names_named]; simp
  | adopt i n₂ =>
    simp only [engine]
    rcases hr : z.runs[i]? with _ | r
    · exact lv_pure (.idle (.refl ..) rfl)
    refine lv_ite (fun k => lv_seq _ fun ⟨sd, st'⟩ => ?_) fun _ => lv_pure (.idle (.refl ..) rfl)
    dsimp only
    rw [seedsZ_eager, pure_bind]
    have h := (side_named True z ⟨r.plan, r.own, n₂⟩ sd).trans (side_readZ c True v ⟨r.plan, r.own, n₂⟩ sd _ st')
    refine lv_pure (.adopt i r n₂ sd (h.toBase.trans (.of_eq rfl (.refl ..))) h.dealt hr k.2 (congrArg (List.set · _ _) h.runs)
      ⟨⟨r.plan, r.own, n₂⟩, by simp [Run.request, k.1], ?_⟩ rfl)
    show _ ∈ (readZ ..).names
    rw [names_readZ, names_named]; simp
  | deal rq t₁ t₂ =>
    rw [deal_eager]
    refine lv_ite (fun k => lv_seq _ fun sd => lv_mono (dealRest_leaves c W v Wt a piece rq t₁ t₂ sd z st) fun y hy => ?_)
      fun _ => lv_pure (.idle (.refl ..) rfl)
    obtain ⟨h, e, n, d⟩ := hy
    split_ifs at d
    · obtain ⟨out, d, sum⟩ := d
      exact .deal rq sd out h e d (by rw [n]; simp) k.1 sum ⟨_, _, rfl⟩
    · exact .idle ⟨h, e, d⟩ rfl
  | part i x mac =>
    by_cases h : ∃ r rq sd, z.runs[i]? = some r ∧ r.request F M = some rq ∧ r.sid = some sd
    swap
    · rw [part_idle c W a s piece _ _ h]; exact lv_pure (.idle (.refl ..) rfl)
    obtain ⟨r, rq, sd, hr, hq, hs⟩ := h
    rw [part_eager c W a s piece _ _ hr hq hs]
    refine lv_ite (fun k => lv_seq _ fun mac' => ?_) fun _ => lv_pure (.idle (.refl ..) rfl)
    have hb := (hz r (List.mem_of_getElem? hr)).2.2 k.1
    have h₀ := side_readZ c True v rq sd z st
    have h := h₀.trans (side_slip (k := .part)
      (b := mac = mac' ∧ ¬ Given c (readZ c v rq sd z st) rq sd (cutPart rq x) mac) _ fun _ _ => by decide)
    refine lv_ite (fun k' => ?_) fun _ => lv_pure
      (.fail i r (h.toBase.trans (.of_eq rfl (.refl ..))) h.dealt hr (congrArg (List.set · _ _) h.runs) rfl)
    have given : ((readZ c v rq sd z st).slip .part
        (mac = mac' ∧ ¬ Given c (readZ c v rq sd z st) rq sd (cutPart rq x) mac)).slips = [] → Watched c r →
        ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ Inputs.otherFromPart (unpad rq (fam v rq sd (pieceOf r.me) sd) (cutPart rq x)) =
          Inputs.otherFromPart (outPart (1 - r.me) d.2.2) - Inputs.otherFromPart (padPart rq sd (fam v rq sd) (1 - r.me)) :=
      fun e w => by
        have g : Given c (readZ c v rq sd z st) rq sd (cutPart rq x) mac := by_contra fun g => live_slip e ⟨k'.1, g⟩
        obtain ⟨d, hd, d₁, d₂, d₃⟩ := g fun h0 => by
          rw [request_plan hq] at h0
          exact absurd (h0.2.symm.trans w.2) (Fin.succ_ne_zero _).symm
        exact ⟨d, h₀.dealt ▸ hd, d₁, d₂, unpad_given k.2.2 rq sd _ mac d.2.2 d₃⟩
    refine lv_seq _ fun gs => lv_ite (fun _ => ?_) fun _ => lv_pure ?_
    · refine lv_map (lv_via (lv_via (send_leaves _ _ { r.st with part := some _ } hb.2 hb.1) _) _) fun y hy => ?_
      exact .part i r rq sd _ y.2 _ (h.toBase.trans (.of_eq rfl (.refl ..))) h.dealt hr hq hs k.1
        (congrArg (List.set · _ _) h.runs) hy given rfl
    · exact .part i r rq sd _ _ _ (h.toBase.trans (.of_eq rfl (.refl ..))) h.dealt hr hq hs k.1
        (congrArg (List.set · _ _) h.runs) ⟨hb.2, rfl, rfl, by simp [Inputs.coinsOut, hb.1], by simp [Ended, hb.1]⟩ given rfl
  | body i b =>
    simp only [engine]
    rcases hr : z.runs[i]? with _ | r
    · exact lv_pure (.idle (.refl ..) (by simp [watchedTake, hr]))
    dsimp only
    rcases hq : r.request F M with _ | rq
    · refine lv_pure (.idle (.refl ..) ?_)
      have : r.other = none := by simpa [Run.request] using hq
      simp [watchedTake, hr, this]
    refine lv_ite (fun k => ?_) fun k => lv_pure (.idle (.refl ..) ?_)
    · have w : Watched c r := by rw [request_plan hq] at k; exact k
      refine takeBody_shape c W v Wt a s piece hr b (fun sd hs h => ?_) (fun h => ?_) st
      · simp only [watchedTake, hr, hs, Option.bind_some]
        rw [if_pos ⟨w, h⟩, if_pos w]
      · simp only [watchedTake, hr, Option.bind_some]
        rcases hs : r.sid with _ | sd
        · rfl
        · exact if_neg fun k => h ⟨sd, hs, k.2⟩
    · have w : ¬ Watched c r := by rw [request_plan hq] at k; exact k
      simp [watchedTake, hr, w]
  | relay i =>
    simp only [engine]
    rcases hr : z.runs[i]? with _ | r
    · exact lv_pure (.idle (.refl ..) rfl)
    dsimp only
    split
    swap
    · exact lv_pure (.idle (.refl ..) rfl)
    rename_i rq sd hq hs
    refine lv_ite (fun _ => lv_pure (.idle (.refl ..) rfl)) fun k => ?_
    have w : ¬ Watched c r := by rw [request_plan hq] at k; exact k
    split
    swap
    · exact lv_pure (.idle (.refl ..) rfl)
    split
    swap
    · exact lv_pure (.idle (.refl ..) rfl)
    refine lv_ite (fun _ => takeBody_shape c W v Wt a s piece hr _ (fun _ _ _ => (if_neg w).symm) (fun _ => rfl) st) fun _ => ?_
    refine lv_pure ?_
    unfold RState.failRun
    split_ifs <;> exact .fail i r (.of_eq rfl (.refl ..)) rfl hr rfl rfl
  | sign x =>
    cases x
    all_goals first
      | exact lv_pure (.idle (.refl ..) rfl)
      | exact lv_seq _ fun _ => lv_pure (.idle (.refl ..) rfl)
  | spoil i =>
    simp only [engine]
    rcases hr : z.runs[i]? with _ | r
    · exact lv_pure (.idle (.refl ..) rfl)
    refine lv_ite (fun _ => lv_pure ?_) fun _ => lv_pure (.idle (.refl ..) rfl)
    unfold RState.failRun
    split_ifs <;> exact .fail i r (.of_eq rfl (.refl ..)) rfl hr rfl rfl
  | view i => exact lv_pure (.idle (.refl ..) rfl)
  | onlineKey i =>
    simp only [engine]
    split
    · split
      · rw [seedsZ_eager, pure_bind]; exact lv_pure (.idle (side_readZ ..) rfl)
      · exact lv_pure (.idle (.refl ..) rfl)
    · exact lv_pure (.idle (.refl ..) rfl)
end Nunatak.Engine.Slips.Signer
