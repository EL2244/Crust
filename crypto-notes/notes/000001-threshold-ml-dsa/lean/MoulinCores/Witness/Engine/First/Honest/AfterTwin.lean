import MoulinCores.Witness.Engine.First.Honest.AfterStart
import MoulinCores.Witness.Engine.First.Honest.Plan
import MoulinCores.Witness.Engine.Honest.After

/-! # The first kind: messages on own points, with zero tag keys and masks -/
noncomputable section
namespace MoulinCores.Run.First.Honest.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First Wire.First.Witness Wire.First.Witness.Run Wire.First.Ends
open Wire (Rings)
open Run.Honest.Late (Five Gives Near refusing)

section Messages
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C' : Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val)
/-- `send`, for any terms. -/
def sendBy (c : p.Crew) (ν : Name) (j : p.Party) (l : Label R) (t : Hidden R → Products R → Twin R → Finset p.Party → l.Msg) :
    Wire.First.Code R l.Msg := do
  let κ := l.kit
  let from' (y : Lot) : Wire.First.Code R (y.Msg R) := (fun h => ∑ i ∈ (panel c \ p.signers c) \ ∅, h i j) <$> look (.hands y)
  let hand := joined (← from' (.pool κ.1)) (← from' (.kit κ)) (← from' (.nonce ν))
  let ξ : Twin R ← match l with | .answer a v e => (· j) <$> look (.keys a v e) | _ => pure 0
  let u := t (← hidden κ) hand ξ
  let pads ← look (.pads l)
  cover c ξ j l (l.gather c j fun O => u O + ∑ i ∈ (O \ ∅).erase j, signed j i (pads s(j, i)))
theorem fixed_by (c ν j) (l : Label R) (t) : fixed (oracles H g) (sendBy panel c ν j l t) =
    let from' (y : Lot) : y.Msg R := ∑ i ∈ (panel c \ p.signers c) \ ∅, g (.hands y) i j
    fixed (oracles H g) (cover c (own g j l) j l (l.gather c j fun O => t (Wire.First.Witness.drawn g l.kit)
      (joined (from' (.pool l.kit.1)) (from' (.kit l.kit)) (from' (.nonce ν))) (own g j l) O + ∑ i ∈ (O \ ∅).erase j, signed j i (g (.pads l) s(j, i)))) := by
  cases l <;> rfl
theorem tagOf_zero {K : R.Weights} (h : R.weighLow K = 0 ∧ R.weighTop K = 0) (W ψ) : tagOf K W ψ = 0 := by simp [tagOf, h.1, h.2]
theorem pointOf_zero (j t) : R.pointOf C' j t default 0 = 0 := by
  simp [Wire.Rings.pointOf, SeedEngine.Points.fill, show (default : R.Held t).2 = 0 from rfl]
theorem ownProducts_eq (O m s) (o : R.Values) (j) : ownProducts C' O m s (m.holds.zip o (R.pointOf C' j)) j = products C' O m s o j := rfl
/-- With zero keys and masks, and points that fit, the terms are those of `Wire/First`. -/
theorem ownTerm_eq (c) (m : Named R) (s : Hidden R) (o : R.Values) (y hand ξ j l O) (tag : m.tag = default)
    (zero : ∀ i W ψ, tagOf (tagKey C' m.tagKey s.tagKeys i) W ψ = 0) :
    ownTerm panel C' c m s o.s₂ (m.holds.zip o (R.pointOf C' j)) 0 y hand ξ j l O = term panel C' c m s o y hand ξ j l O := by
  cases l with
  | stage a n v =>
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    simp only [ownTerm, term, zero, tag, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero]
    exact Prod.ext (congrArg₂ (· + ·) ((mul_zero _).symm.trans (congrArg _ (pointOf_zero C' j .low).symm)) rfl)
      ((mul_zero _).symm.trans (congrArg _ (pointOf_zero C' j .top).symm))
  | _ => rfl
theorem fixed_ownSend (c) (m : Named R) (o : R.Values) (y ν j l) (tag : m.tag = default)
    (zero : ∀ i W ψ, tagOf (tagKey C' m.tagKey (g .tagKeys) i) W ψ = 0) :
    fixed (oracles H g) (ownSend panel ∅ C' c m o.s₂ (m.holds.zip o (R.pointOf C' j)) 0 y ν j l) = fixed (oracles H g) (send panel ∅ C' c m o y ν j l) := by
  have e₁ : ownSend panel ∅ C' c m o.s₂ (m.holds.zip o (R.pointOf C' j)) 0 y ν j l = sendBy panel c ν j l fun s hand ξ =>
    ownTerm panel C' c m s o.s₂ (m.holds.zip o (R.pointOf C' j)) 0 y hand ξ j l := by cases l <;> rfl
  have e₂ : send panel ∅ C' c m o y ν j l = sendBy panel c ν j l fun s hand ξ => term panel C' c m s o y hand ξ j l := by cases l <;> rfl
  rw [e₁, e₂, fixed_by, fixed_by]
  simp only [fun hand ξ O => ownTerm_eq panel C' c m (Wire.First.Witness.drawn g l.kit) o y hand ξ j l O tag zero]
theorem fixed_ownGive {c} {m : Named R} {x o : R.Values} {κ j y} (e : ∀ s, (ownProducts C' (panel c) m s x j).part y = (products C' (panel c) m s o j).part y) :
    ∃ d, fixed (oracles H g) (ownGive panel ∅ C' c m x κ j y) = .pure d ∧ fixed (oracles H g) (give panel ∅ C' c m o κ j y) = .pure d :=
  ⟨_, congrArg (fun u => PMF.pure (u + _)) (e _), rfl⟩
end Messages

section Books
variable {p : Profile} {H : Bytes → Out} {N : Counts} {B B₁ : Book p} {j : p.Party}
/-- A call of a signer keeps the requests and the record of what was made. -/
theorem keeps {x : Five p} {r} (h : Gives H N (x.act j) B r B₁) : B₁.requests = B.requests ∧ B₁.made = B.made := by
  have e : Wire.Outer.Ends (fun o => o.2.requests = B.requests ∧ o.2.made = B.made) (Book.step ∅ N (.act 2 (x.act j)) B) := by
    refine ends_act N B 2 ⟨rfl, rfl⟩ fun pk q => ?_
    have m {α β : Type} {Φ : β → Prop} {f : α → β} {x : MoulinCores.Code p α} := (Wire.Outer.Ends.map_iff (Φ := Φ) x f).2
    have s {α β : Type} {Φ : β → Prop} {f : α → MoulinCores.Code p β} {x : MoulinCores.Code p α} := (Wire.Outer.Ends.seq_iff (Φ := Φ) x f).2
    have a {α : Type} {Φ : α → Prop} {x : MoulinCores.Code p α} (h : ∀ a, Φ a) := Wire.Outer.Ends.all h x
    cases x <;> simp only [Five.act, Book.act]
    · split_ifs
      exacts [m (m (a fun _ => ⟨rfl, rfl⟩)), m (m (a fun _ => ⟨rfl, rfl⟩)), ⟨rfl, rfl⟩]
    · split
      · refine s (a fun _ => s (a fun _ => (Wire.Outer.Ends.pure_iff _).2 ?_)); dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · split
      · exact (ends_ite ..).2 ⟨fun _ => m (s (a fun _ => (ends_ite ..).2
          ⟨fun _ => s (a fun _ => s (a fun _ => ⟨rfl, rfl⟩)), fun _ => ⟨rfl, rfl⟩⟩)), fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, rfl⟩
    · split
      · refine (Wire.Outer.Ends.pure_iff _).2 ?_; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · split
      · refine (ends_ite ..).2 ⟨fun _ => m ((ends_ite ..).2 ⟨fun _ => s (a fun _ => (Wire.Outer.Ends.pure_iff _).2 ?_), fun _ => ⟨rfl, rfl⟩⟩), fun _ => ⟨rfl, rfl⟩⟩
        dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  have := h Unit (fun z u => .pure (refusing H z, u)) () ⟨fun _ => rfl, fun _ _ => rfl⟩
  exact e.support _ () ((r, B₁), ()) (by rw [this]; exact (PMF.mem_support_pure_iff ..).2 rfl)
end Books

/-! ## The game on runs after the message -/
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew) (N : Counts)
  (H : Bytes → Out) (T : (z : Table F.rings) → z.Val) (hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z) (key : Key)
abbrev Both (F : Frame p) (C' : Sets p.Party p.f) := Home F ∅ C' × (F.setting ∅ C').Func
/-- A move after the message in the game on runs. -/
def onHome (x : Bytes ⊕ Wire.First.Move F.rings) (s : Both F C') : PMF (Two (fun _ => Out) Wire.First.Move.Reply x × Both F C') :=
  lawWith (step panel X N H T hash key) (late x) s
theorem law_plain {Z α σ : Type} {Y : Z → Type} (h : (z : (F.setting ∅ C').Both) → σ → PMF (Setting.Both.Ans _ z × σ))
    (k : (z : Z) → Code F (F.setting ∅ C').Both (Setting.Both.Ans _) (Y z)) (G : (z : Z) → Y z) (e : ∀ z, plain H T (k z) = pure (G z))
    (m : Prog Z Y α) (f : σ) : lawWith h (plain H T (m.via k)) f = (fixed G m).map (·, f) := by
  induction m with
  | ret a => exact (PMF.pure_map (·, f) a).symm
  | draw l m ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z m ih =>
    have : plain H T ((Prog.ask z m).via k) = plain H T (k z) >>= fun r => plain H T ((m r).via k) := via_bind ..
    rw [this, e]; exact ih _
theorem law_after {α σ : Type} (h : (z : (F.setting ∅ C').Both) → σ → PMF (Setting.Both.Ans _ z × σ)) (m : Wire.First.Code F.rings α) (f : σ) :
    lawWith h (plain H T (First.after m)) f = (fixed (oracles H T) m).map (·, f) := law_plain H T h _ _ (fun z => by cases z <;> rfl) m f
theorem plain_bind {α β} (m : Code F (F.setting ∅ C').Both (Setting.Both.Ans _) α) (g : α → Code F (F.setting ∅ C').Both (Setting.Both.Ans _) β) :
    plain H T (m >>= g) = plain H T m >>= fun a => plain H T (g a) := via_bind ..
theorem plain_map {α β} (m : Code F (F.setting ∅ C').Both (Setting.Both.Ans _) α) (g : α → β) : plain H T (g <$> m) = g <$> plain H T m := via_map ..
theorem onHome_eq (x : Turn F (F.setting ∅ C').Adv) (s f) : lawWith (step panel X N H T hash key) (ask (.inr x)) (s, f) =
    (lawWith (Run.Honest.host X.profile X.matching hash) (plain H T (turn panel N (p.noise · 0) (runPorts F ∅ C') key x s)) f).map
      fun r => (r.1.1, r.1.2, r.2) := by rw [ask, lawWith_call]; rfl
theorem onHome_hash (z s) : onHome panel X N H T hash key (.inl z) s = .pure (H z, s) := by
  rw [onHome, late, ask, lawWith_call]; exact PMF.pure_map ..
theorem onHome_look (z s) : onHome panel X N H T hash key (.inr (.hash z)) s = .pure (T (.hash z), s) := by
  rw [onHome, late, onHome_eq]; exact PMF.pure_map ..

/-- The named points at the message. -/
def points (χ : F.Weights) : Named F.rings := { (dealt χ).named with holds := Run.Honest.places F }
/-- The values at the message. -/
abbrev truth (V : Vault p) (lead : High) : F.rings.Values := Wire.values key ({ lead := update 0 (2, 0) lead } : Wire.Desk F.rings) V (2, 0) (0, 0)
/-- What ties the memory to a state of the game on messages. -/
structure Twin (χ : F.Weights) (V : Vault p) (lead : High) (s : Home F ∅ C') (t : State F.rings) : Prop where
  vault : t.vault = V ∧ (V.tries (2, 0)).plan.nonce = (1, 0)
  near : Near c key.pub s.base.desk.book t.desk.book
  records : s.base.desk.tested = t.desk.tested ∧ s.more.checked = t.desk.checked ∧ s.more.answered = t.desk.answered ∧
    s.more.deposited = t.desk.deposited ∧ s.kept = t.kept
  wire : t.desk.named = (fun _ => some fun _ => points χ) ∧ t.desk.lead = update (0 : Name → High) (2, 0) lead ∧ t.desk.pool = 0
  programs : t.desk.program 0 = some (.kits, c) ∧ t.desk.program 1 = some (.nonces, c) ∧ .kit (0, 0) ∈ t.desk.book.made ∧ .nonce (1, 0) ∈ t.desk.book.made
  own : s.base.named = default ∧ s.more.key = (dealt χ).named ∧ ∀ n < 3, s.more.named n = some fun _ => {}
  pool : (desk s.base.toFront s.more).pool 1 = 0
  requests : (∃ r, s.base.desk.book.requests[0]? = some r ∧ r.program = .kits ∧ r.crew = c ∧ r.size = 1) ∧
    ∃ r, s.base.desk.book.requests[1]? = some r ∧ r.program = .nonces ∧ r.crew = c ∧ r.size = 1
  signers : ∀ j ∈ p.signers c, s.base.lead j (2, 0) = lead ∧
    s.base.points key j (2, 0) (1, 0) (0, 0) = (Run.Honest.places F).zip (truth key V lead) (F.rings.pointOf C'.1 j) ∧
    t.noise (2, 0) j = s.base.noise (2, 0) j ∧ s.masks j (2, 0) = 0 ∧ replies (s.shown j 2) 0 j = 0
  helpers : ∀ j ∈ panel c \ p.signers c, (j, 0) ∈ s.more.taken ∧ (j, 1) ∈ s.more.taken ∧
    let x := Frame.Home.points { s.base with results := s.helped } key j 0 (1, 0) (0, 0)
    let y := (Run.Honest.places F).zip (truth key V lead) (F.rings.pointOf C'.1 j)
    x.product = y.product ∧ x.mask = y.mask ∧ x.cells = y.cells

variable {panel X c N H T hash key} {χ : F.Weights} {V : Vault p} {lead : High} {s : Home F ∅ C'} {t : State F.rings}
theorem Twin.values (h : Twin panel c key χ V lead s t) : Wire.First.values key t (2, 0) (1, 0) (0, 0) = truth key V lead := by
  simp only [Wire.First.values, truth, Wire.values, h.vault.1, h.vault.2, h.wire.2.1]
theorem Twin.wire_points (h : Twin panel c key χ V lead s t) (a ν κ) : t.desk.points a ν κ = points χ := by
  simp only [Desk.points, Desk.at', h.wire.1]; rfl
theorem Twin.named (h : Twin panel c key χ V lead s t) {r : MoulinCores.Request p} {a : Name} (ha : a.1 < 3) (hr : ∀ b, (r.blockAt a.1 a.2 b).1.2 = 0)
    {n} (hn : n < 3) : s.named r a (n, 0) (0, 0) = points χ := by
  simp only [Home.named, Desk.points, Desk.at', desk, h.own.2.2 _ ha, h.own.2.2 _ hn, h.own.2.2 0 (by omega), h.own.2.1, Frame.Home.slots, h.own.1, hr]
  rfl
theorem Twin.crews (h : Twin panel c key χ V lead s t) {q q' : MoulinCores.Request p} (e : q.crew = c) (e' : q'.crew = c) {l : Label F.rings}
    (hk : l.kit = (0, 0)) : (desk s.base.toFront s.more).crew q l = c ∧ t.desk.crew q' l = c := by
  obtain ⟨⟨r, r₁, -, r₂, -⟩, -⟩ := h.requests
  have a : (desk s.base.toFront s.more).program 0 = some (r.program, c) := by rw [Desk.program, ← r₂]; exact congrArg _ r₁
  cases l <;> simp only [Desk.crew, e, e', and_self] <;> simp only [Label.kit] at hk <;> simp only [hk, a, h.programs.1] <;> exact ⟨rfl, rfl⟩
/-- The message of a signer is that of the game on messages. -/
theorem Twin.send (h : Twin panel c key χ V lead s t) (zero : ∀ W ψ, tagOf (R := F.rings) χ W ψ = 0) (hT : T .tagKeys = fun _ => χ) {j} (hj : j ∈ p.signers c)
    {l : Label F.rings} (ha : l.attempt = (2, 0)) (hk : l.kit = (0, 0)) {q q'} (e : s.base.desk.book.requests[2]? = some q)
    (e' : t.desk.book.requests[2]? = some q') {σ : Type} (h' : (z : (F.setting ∅ C').Both) → σ → PMF (Setting.Both.Ans _ z × σ)) (f : σ) :
    lawWith h' (plain H T (s.send panel key q j l)) f = .pure (sent panel T ∅ C'.1 (jobOf key t.desk t.vault t.noise q' l) j l, f) := by
  obtain ⟨⟨r, r₁, r₂, r₃, r₄⟩, -⟩ := h.near.shaped.1
  obtain ⟨⟨r', r₁', r₂', r₃', -⟩, -⟩ := h.near.shaped.2
  obtain rfl : r = q := Option.some.inj (r₁.symm.trans e)
  obtain rfl : r' = q' := Option.some.inj (r₁'.symm.trans e')
  obtain ⟨-, pt, no, ma, -⟩ := h.signers j hj
  rw [Home.send, law_after, ← PMF.pure_map (·, f), ← fixed_sends panel H, State.send]
  simp only [ha, hk, r₃, r₃', (h.crews r₂ r₂' hk).1, (h.crews r₂ r₂' hk).2, h.values, h.wire_points, no, pt, ma,
    h.named (r := r) (a := (2, 0)) (by omega) (fun b => by simp [Request.blockAt, r₄]) (n := 1) (by omega)]
  refine congrArg _ (fixed_ownSend panel C'.1 H T c (points χ) (truth key V lead) _ _ j l rfl fun i W ψ => ?_)
  rw [hT, show tagKey C'.1 (points χ).tagKey (fun _ => χ) i = χ from ite_self _, zero]

end MoulinCores.Run.First.Honest.Late
