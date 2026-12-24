import MoulinCores.Witness.Engine.Signs.FirstPlan
import MoulinCores.Witness.Engine.First.Honest.After

/-! # The first kind after the message, behind any ports and under any points of `C⁺` -/
noncomputable section
namespace MoulinCores.Run.Signs.First
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First Wire.First.Witness Wire.First.Witness.Run Wire.First.Ends Run.First
open Wire (Rings)
open Run.Honest (Placed places)
open Run.Honest.Late (Five Gives Near refusing)
open Run.First.Honest (dealt)
open Run.First.Honest.Late (booked Checks truth keeps Lots fixed_ownSend fixed_ownGive mirror Closing Signing only_respond only_second read_last
  exists_start deskOf joint_second same_host tagOf_zero)
open Wire.Witness.Run (Joint Asks)
namespace Late
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {Q Z β σ : Type} {A : Q → Type} {Y : Z → Type}

section Own
variable (panel : p.Crew → Finset p.Party) (m : Named F.rings) {h : F.rings.Holds} (hp : Placed h)
include hp
/-- A party reads the slots alone, and nothing of the named points. -/
theorem ownProducts_holds (O s x j) : ownProducts C'.1 O { m with holds := places F } s x j = ownProducts C'.1 O { m with holds := h } s x j := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := hp
  simp only [ownProducts, Rings.Outputs.zip, e₅, e₆, e₇, e₈]; rfl
theorem ownSend_holds (c s₂ x ζ y ν j l) : Run.First.ownSend panel ∅ C'.1 c { m with holds := places F } s₂ x ζ y ν j l =
    Run.First.ownSend panel ∅ C'.1 c { m with holds := h } s₂ x ζ y ν j l := by
  have : ∀ s hand ξ, Run.First.ownTerm panel C'.1 c { m with holds := places F } s s₂ x ζ y hand ξ j l = Run.First.ownTerm panel C'.1 c { m with holds := h } s s₂ x ζ y hand ξ j l :=
    fun s hand ξ => funext fun O => by
      have e := ownProducts_holds (C' := C') m hp (panel c) s x j
      obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := hp
      cases l <;> simp only [Run.First.ownTerm, e, Rings.Outputs.zip, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈] <;> rfl
  simp only [Run.First.ownSend, this]
end Own

variable (panel : p.Crew → Finset p.Party) (c : p.Crew) (ν : Vec 5 Short → PMF Pair) (N : Counts) (H : Bytes → Out) (T : (z : Table F.rings) → z.Val)
  (E : Ports F ∅ C' Q A Z β Y) (g : (z : Q) → σ → PMF (A z × σ)) (key : Key)
/-- A move after the message. -/
def onHome (x : Bytes ⊕ Wire.First.Move F.rings) (s : Home F ∅ C' × σ) : PMF (Two (fun _ => Out) Wire.First.Move.Reply x × Home F ∅ C' × σ) :=
  lawWith (step panel ν N H T E g key) (late β Y x) s
theorem law_plain {Z' α : Type} {Y' : Z' → Type} (k : (z : Z') → Run.First.Code F Q A (Y' z)) (G : (z : Z') → Y' z) (e : ∀ z, plain H T (k z) = pure (G z))
    (m : Prog Z' Y' α) (f : σ) : lawWith g (plain H T (m.via k)) f = (fixed G m).map (·, f) := by
  induction m with
  | ret a => exact (PMF.pure_map (·, f) a).symm
  | draw l m ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z m ih =>
    have : plain H T ((Prog.ask z m).via k) = plain H T (k z) >>= fun r => plain H T ((m r).via k) := via_bind ..
    rw [this, e]; exact ih _
theorem law_after {α : Type} (m : Wire.First.Code F.rings α) (f : σ) : lawWith g (plain H T (Run.First.after m)) f = (fixed (oracles H T) m).map (·, f) :=
  law_plain H T g _ _ (fun z => by cases z <;> rfl) m f
theorem plain_bind {α γ} (m : Run.First.Code F Q A α) (k : α → Run.First.Code F Q A γ) : plain H T (m >>= k) = plain H T m >>= fun a => plain H T (k a) := via_bind ..
theorem plain_map {α γ} (m : Run.First.Code F Q A α) (k : α → γ) : plain H T (k <$> m) = k <$> plain H T m := via_map ..
theorem onHome_eq (x : Turn F Z) (s f) : lawWith (step panel ν N H T E g key) (ask β Y (.inr x)) (s, f) =
    (lawWith g (plain H T (turn panel N ν E key x s)) f).map fun r => (r.1.1, r.1.2, r.2) := by rw [ask, lawWith_call]; rfl
theorem onHome_hash (z s) : onHome panel ν N H T E g key (.inl z) s = .pure (H z, s) := by
  rw [onHome, late, ask, lawWith_call]; exact PMF.pure_map ..
theorem onHome_look (z s) : onHome panel ν N H T E g key (.inr (.hash z)) s = .pure (T (.hash z), s) := by
  rw [onHome, late, onHome_eq]; exact PMF.pure_map ..

/-- The named points at the message. -/
def points (χ : F.Weights) (hd : F.rings.Holds) : Named F.rings := { (dealt χ).named with holds := hd }
/-- What ties the memory to a state of the game on messages. The results stay those of `s₀`. -/
structure Twin (χ : F.Weights) (hd : F.rings.Holds) (s₀ : Home F ∅ C') (V : Vault p) (lead : High) (s : Home F ∅ C') (t : State F.rings) : Prop where
  vault : t.vault = V ∧ (V.tries (2, 0)).plan.nonce = (1, 0)
  near : Near c key.pub s.base.desk.book t.desk.book
  records : s.base.desk.tested = t.desk.tested ∧ s.more.checked = t.desk.checked ∧ s.more.answered = t.desk.answered ∧
    s.more.deposited = t.desk.deposited ∧ s.kept = t.kept
  wire : t.desk.named = (fun _ => some fun _ => points χ hd) ∧ t.desk.lead = update (0 : Name → High) (2, 0) lead ∧ t.desk.pool = 0
  programs : t.desk.program 0 = some (.kits, c) ∧ t.desk.program 1 = some (.nonces, c) ∧ .kit (0, 0) ∈ t.desk.book.made ∧ .nonce (1, 0) ∈ t.desk.book.made
  own : s.base.named = default ∧ s.more.key = (dealt χ).named ∧ ∀ n < 3, s.more.named n = some fun _ => {}
  pool : (desk s.base.toFront s.more).pool 1 = 0
  requests : (∃ r, s.base.desk.book.requests[0]? = some r ∧ r.program = .kits ∧ r.crew = c ∧ r.size = 1) ∧
    ∃ r, s.base.desk.book.requests[1]? = some r ∧ r.program = .nonces ∧ r.crew = c ∧ r.size = 1
  signers : ∀ j ∈ p.signers c, s.base.lead j (2, 0) = lead ∧
    s.base.points key j (2, 0) (1, 0) (0, 0) = hd.zip (truth key V lead) (F.rings.pointOf C'.1 j) ∧
    t.noise (2, 0) j = s.base.noise (2, 0) j ∧ s.masks j (2, 0) = 0 ∧ replies (s.shown j 2) 0 j = 0
  helpers : ∀ j ∈ panel c \ p.signers c, (j, 0) ∈ s.more.taken ∧ (j, 1) ∈ s.more.taken ∧
    let x := Frame.Home.points { s.base with results := s.helped } key j 0 (1, 0) (0, 0)
    let y := hd.zip (truth key V lead) (F.rings.pointOf C'.1 j)
    x.product = y.product ∧ x.mask = y.mask ∧ x.cells = y.cells
  placed : Placed hd ∧ hd.gamma = (places F).gamma
  same : s.base.results = s₀.base.results ∧ s.helped = s₀.helped

variable {panel c ν N H T E g key} {χ : F.Weights} {hd : F.rings.Holds} {s₀ : Home F ∅ C'} {V : Vault p} {lead : High} {s : Home F ∅ C'} {t : State F.rings} {f : σ}
theorem Twin.values (h : Twin panel c key χ hd s₀ V lead s t) : Wire.First.values key t (2, 0) (1, 0) (0, 0) = truth key V lead := by
  simp only [Wire.First.values, truth, Wire.values, h.vault.1, h.vault.2, h.wire.2.1]
theorem Twin.wire_points (h : Twin panel c key χ hd s₀ V lead s t) (a ν' κ) : t.desk.points a ν' κ = points χ hd := by
  simp only [Desk.points, Desk.at', h.wire.1]; rfl
theorem Twin.named (h : Twin panel c key χ hd s₀ V lead s t) {r : MoulinCores.Request p} {a : Name} (ha : a.1 < 3) (hr : ∀ b, (r.blockAt a.1 a.2 b).1.2 = 0)
    {n} (hn : n < 3) : s.named r a (n, 0) (0, 0) = points χ (places F) := by
  simp only [Home.named, Desk.points, Desk.at', desk, h.own.2.2 _ ha, h.own.2.2 _ hn, h.own.2.2 0 (by omega), h.own.2.1, Frame.Home.slots, h.own.1, hr]
  rfl
theorem Twin.crews (h : Twin panel c key χ hd s₀ V lead s t) {q q' : MoulinCores.Request p} (e : q.crew = c) (e' : q'.crew = c) {l : Label F.rings}
    (hk : l.kit = (0, 0)) : (desk s.base.toFront s.more).crew q l = c ∧ t.desk.crew q' l = c := by
  obtain ⟨⟨r, r₁, -, r₂, -⟩, -⟩ := h.requests
  have a : (desk s.base.toFront s.more).program 0 = some (r.program, c) := by rw [Desk.program, ← r₂]; exact congrArg _ r₁
  cases l <;> simp only [Desk.crew, e, e', and_self] <;> simp only [Label.kit] at hk <;> simp only [hk, a, h.programs.1] <;> exact ⟨rfl, rfl⟩
/-- The message of a signer is that of the game on messages. -/
theorem Twin.send (h : Twin panel c key χ hd s₀ V lead s t) (zero : ∀ W ψ, tagOf (R := F.rings) χ W ψ = 0) (hT : T .tagKeys = fun _ => χ) {j} (hj : j ∈ p.signers c)
    {l : Label F.rings} (ha : l.attempt = (2, 0)) (hk : l.kit = (0, 0)) {q q'} (e : s.base.desk.book.requests[2]? = some q)
    (e' : t.desk.book.requests[2]? = some q') (f : σ) :
    lawWith g (plain H T (s.send panel key q j l)) f = .pure (sent panel T ∅ C'.1 (jobOf key t.desk t.vault t.noise q' l) j l, f) := by
  obtain ⟨⟨r, r₁, r₂, r₃, r₄⟩, -⟩ := h.near.shaped.1
  obtain ⟨⟨r', r₁', r₂', r₃', -⟩, -⟩ := h.near.shaped.2
  obtain rfl : r = q := Option.some.inj (r₁.symm.trans e)
  obtain rfl : r' = q' := Option.some.inj (r₁'.symm.trans e')
  obtain ⟨-, pt, no, ma, -⟩ := h.signers j hj
  rw [Home.send, law_after, ← PMF.pure_map (·, f), ← fixed_sends panel H, State.send]
  simp only [ha, hk, r₃, r₃', (h.crews r₂ r₂' hk).1, (h.crews r₂ r₂' hk).2, h.values, h.wire_points, no, pt, ma,
    h.named (r := r) (a := (2, 0)) (by omega) (fun b => by simp [Request.blockAt, r₄]) (n := 1) (by omega)]
  rw [points, ownSend_holds panel _ h.placed.1]
  refine congrArg _ (fixed_ownSend panel C'.1 H T c (points χ hd) (truth key V lead) _ _ j l rfl fun i W ψ => ?_)
  rw [hT, show tagKey C'.1 (points χ hd).tagKey (fun _ => χ) i = χ from ite_self _, zero]

variable (panel H T g key f) in
/-- The message or the test of a step. -/
def result {γ : Type} (r : γ) (s : Home F ∅ C') (reply : Tag F.rings) : Option ((p.Party × Label F.rings) × MoulinCores.Request p) →
    Option (Name × p.Party × View) → PMF ((γ × Option ((l : Label F.rings) × l.Msg) × Prop) × Home F ∅ C' × σ)
  | some ((j, l), u), _ => (lawWith g (plain H T (s.send panel key u j l)) f).map fun m =>
      ((r, some ⟨l, l.shown j m.1⟩, False), { s with kept := keep s.kept j l m.1 }, m.2)
  | none, some (a, j, v) => let ok := Checks T s reply a j v
    .pure ((r, none, ok), { s with more := { s.more with checked := if ok then insert (a, j) s.more.checked else s.more.checked } }, f)
  | none, none => .pure ((r, none, False), s, f)
theorem onHome_call {x : MoulinCores.Call p} (named pool reply) (hx : Frame.Late x ∧ (desk s.base.toFront s.more).Admits N x) {r B}
    (e : fixed (refusing H) (Book.step ∅ N x s.base.desk.book) = .pure (r, B)) :
    onHome panel ν N H T E g key (.inr (.call x named pool reply)) (s, f) = let W := (desk s.base.toFront s.more).note (fun _ => {}) 0 B x r
      result panel H T g key f r (booked s B W.1.tested) reply (toSend B W.2) (testing B x r) := by
  rw [onHome, late, onHome_eq]
  simp only [turn, if_pos hx]
  rw [plain_bind, lawWith_seq, law_plain H T g _ (refusing H) (fun z => by cases z <;> rfl)]
  erw [e]
  rw [PMF.pure_map, PMF.pure_bind]
  simp only [toSend]
  generalize (desk s.base.toFront s.more).note (fun _ => {}) 0 B x r = W', testing B x r = ts
  rcases W'.2.bind _ with _ | ⟨⟨j, l⟩, u⟩
  · rcases ts with _ | ⟨a, j, v⟩
    · exact PMF.pure_map ..
    · exact (PMF.pure_map ..).trans (congrArg (fun A => PMF.pure ((r, none, Checks T (booked s B W'.1.tested) reply a j v),
        ({ booked s B W'.1.tested with more := { s.more with checked := A } } : Home F ∅ C'), f)) (if_congr Iff.rfl rfl rfl))
  · simp only [result]
    rw [plain_bind, lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun m => ?_)
    cases l <;> exact PMF.pure_map ..

theorem Twin.book (h : Twin panel c key χ hd s₀ V lead s t) {B B' : Book p} (near : Near c key.pub B B') (e : B.requests = s.base.desk.book.requests)
    (e' : B'.requests = t.desk.book.requests ∧ B'.made = t.desk.book.made) (u) :
    Twin panel c key χ hd s₀ V lead (booked s B u) { t with desk := { t.desk with book := B', tested := u } } :=
  { h with
    near := near, records := ⟨rfl, h.records.2⟩
    programs := by simpa only [Desk.program, e'.1, e'.2] using h.programs
    requests := by simpa only [booked, e] using h.requests }

variable (zero : ∀ W ψ, tagOf (R := F.rings) χ W ψ = 0) (hT : T .tagKeys = fun _ => χ)
include zero hT
/-- A call of a signer gives one reply on both sides. -/
theorem Twin.call (h : Twin panel c key χ hd s₀ V lead s t) {j} (hj : j ∈ p.signers c) (x : Five p) (named reply) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ hd s₀ V lead r.2.1 r'.2 ∧ ∀ l m, r.1.2.1 = some ⟨l, m⟩ → l.kit = (0, 0))
      (onHome panel ν N H T E g key (.inr (.call (.act 2 (x.act j)) named 0 reply)) (s, f))
      (onWire panel H T C'.1 N key (.inr (.call (.act 2 (x.act j)) named 0 reply)) t) := by
  obtain ⟨⟨q₀, a₁, -, a₂, -⟩, -⟩ := h.near.shaped.1
  obtain ⟨⟨q₀', a₁', -, a₂', -⟩, -⟩ := h.near.shaped.2
  have ad : (desk s.base.toFront s.more).Admits N (.act 2 (x.act j)) ↔ t.desk.Admits N (.act 2 (x.act j)) := by
    cases x <;> simp only [Five.act, Desk.Admits]
    · refine iff_of_true (fun v r _ e => ?_) fun v r _ _ => by rw [h.wire.2.2]; rfl
      obtain rfl : q₀ = r := Option.some.inj (a₁.symm.trans e)
      rw [a₂]; exact h.pool.symm
    · rw [← h.records.1, ← h.records.2.1]; rfl
  have late : Frame.Late (.act 2 (x.act j)) := by cases x <;> trivial
  by_cases a : t.desk.Admits N (.act 2 (x.act j))
  swap
  · have e₁ : onHome panel ν N H T E g key (.inr (.call (.act 2 (x.act j)) named 0 reply)) (s, f) = .pure ((none, none, False), s, f) := by
      rw [onHome, First.late, onHome_eq]
      simp only [turn, if_neg (mt (fun x => ad.1 (And.right x)) a)]
      exact PMF.pure_map ..
    rw [e₁, onWire, gameHost, move_call, if_neg a]
    exact .pure ⟨rfl, h, nofun⟩
  obtain ⟨r, B, B', k₀, k₀', near⟩ := h.near.step (H := H) (N := N) hj x
  rw [onHome_call named 0 reply ⟨late, ad.2 a⟩ k₀.fixed, onWire, gameHost, move_call, if_pos a, Threshold.Witness.fixed_bind, fixed_early, k₀'.half,
    PMF.pure_bind, fixed_sending]
  let W₁ := (desk s.base.toFront s.more).note (fun _ => {}) 0 B (.act 2 (x.act j)) r
  let W₂ := t.desk.note named 0 B' (.act 2 (x.act j)) r
  have both : W₂.1 = { t.desk with book := B', tested := W₁.1.tested } ∧ W₁.2 = W₂.2 ∧
      (∀ i l, W₁.2 = some (i, l) → i = j ∧ l.attempt = (2, 0) ∧ l.kit = (0, 0)) ∧
      testing B (.act 2 (x.act j)) r = testing B' (.act 2 (x.act j)) r ∧ ∀ a i v, testing B (.act 2 (x.act j)) r = some (a, i, v) → a = (2, 0) ∧ i = j := by
    have m : (desk s.base.toFront s.more).tested = t.desk.tested := h.records.1
    cases x <;> rcases r with _ | r <;> simp only [W₁, W₂, Five.act, Desk.note, testing, m]
    case top.some => exact ⟨trivial, trivial, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩, trivial, nofun⟩
    case opens.some =>
      refine ⟨trivial, by rw [(near.phase j hj).1], fun i l e => ?_, trivial, nofun⟩
      split at e
      · next n v ph => cases e; exact ⟨rfl, rfl, (near.phase j hj).2 _ _ ph⟩
      · cases e
    case tell.some =>
      refine ⟨trivial, trivial, nofun, by rw [near.opens], fun a i v e => ?_⟩
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e; exact ⟨rfl, rfl⟩
    case release.some =>
      refine ⟨trivial, by rw [near.releases.1], fun i l e => ?_, trivial, nofun⟩
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 e
      cases e; exact ⟨rfl, rfl, near.releases.2 j v hv⟩
    all_goals exact ⟨trivial, trivial, nofun, trivial, nofun⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := both
  have ny : Wire.Outer.noiseAfter t.vault t.vault t.noise (.act 2 (x.act j)) = t.noise := by cases x <;> rfl
  have tw := h.book near (keeps k₀).1 (keeps k₀') W₁.1.tested
  change Joint _ (result panel H T g key f r (booked s B W₁.1.tested) reply (toSend B W₁.2) _)
    (.pure (outcome panel T C'.1 key r ⟨W₂.1, t.vault, _, t.kept⟩ reply (toSend B' W₂.2) _))
  rw [ny, b₁, ← b₂, ← b₄]
  rcases e : W₁.2 with _ | ⟨i, l⟩
  · rcases e' : testing B (.act 2 (x.act j)) r with _ | ⟨a, i, v⟩
    · exact .pure ⟨rfl, tw, nofun⟩
    obtain ⟨rfl, rfl⟩ := b₅ a i v e'
    have ok : Checks T (booked s B W₁.1.tested) reply (2, 0) i v =
        Passes T C'.1 ⟨{ t.desk with book := B', tested := W₁.1.tested }, t.vault, t.noise, t.kept⟩ reply (2, 0) i v := by
      have k₁ : tagKey C'.1 s.more.key.tagKey (fun _ => χ) i = χ := by rw [h.own.2.1]; exact ite_self _
      have k₂ : tagKey C'.1 (t.desk.at' none 0).tagKey (fun _ => χ) i = χ := by rw [Desk.at', h.wire.1]; exact ite_self _
      have z : replies (s.shown i 2) 0 i = 0 := (h.signers i hj).2.2.2.2
      change (reply + s.kept (2, 0) i + replies (s.shown i 2) 0 i = tagOf (tagKey C'.1 s.more.key.tagKey (T .tagKeys) i) _ _) =
        (reply + t.kept (2, 0) i = tagOf (tagKey C'.1 (t.desk.at' none 0).tagKey (T .tagKeys) i) _ _)
      rw [hT, k₁, k₂, zero, zero, z, add_zero, h.records.2.2.2.2]
    simp only [result, toSend, Option.bind_none, outcome, ok]
    exact .pure ⟨rfl, { tw with records := ⟨rfl, if_congr Iff.rfl (congrArg _ h.records.2.1) h.records.2.1, tw.records.2.2⟩ }, nofun⟩
  · obtain ⟨rfl, at', kt⟩ := b₃ i l e
    have r₁ := (congrArg (·[2]?) (keeps k₀).1).trans a₁
    have r₂ := (congrArg (·[2]?) (keeps k₀').1).trans a₁'
    rw [toSend_some (r := q₀) (by rw [at']; exact r₁), toSend_some (r := q₀') (by rw [at']; exact r₂), result,
      tw.send zero hT hj at' kt r₁ r₂, PMF.pure_map]
    exact .pure ⟨rfl, { tw with records := ⟨rfl, tw.records.2.1, tw.records.2.2.1, tw.records.2.2.2.1,
      congrArg (keep · _ _ _) h.records.2.2.2.2⟩ }, by rintro _ _ ⟨⟩; exact kt⟩
/-- An answer of a signer is one on both sides. -/
theorem Twin.answer (h : Twin panel c key χ hd s₀ V lead s t) {j} (hj : j ∈ p.signers c) (e) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ hd s₀ V lead r.2.1 r'.2) (onHome panel ν N H T E g key (.inr (.answer (2, 0) j e)) (s, f))
      (onWire panel H T C'.1 N key (.inr (.answer (2, 0) j e)) t) := by
  obtain ⟨⟨u, a₁, -⟩, -⟩ := h.near.shaped.1
  obtain ⟨⟨u', a₁', -⟩, -⟩ := h.near.shaped.2
  have re := congrFun h.near.releases.1 j
  rw [onHome, late, onHome_eq, onWire, gameHost]
  rcases e₁ : s.base.desk.book.releases (2, 0) j with _ | v
  · simp only [turn, Wire.First.move, e₁, ← re]
    exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, h⟩
  simp only [turn, Wire.First.move, e₁, ← re, a₁, a₁', ← h.records.2.2.1]
  split_ifs
  · exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, h⟩
  rw [plain_map, lawWith_map, h.send zero hT hj (l := .answer (2, 0) v e) rfl (h.near.releases.2 j v e₁) a₁ a₁', PMF.pure_map, PMF.pure_map,
    Threshold.Witness.fixed_bind]
  erw [fixed_sends, PMF.pure_bind]
  exact .pure ⟨rfl, { h with records := ⟨h.records.1, h.records.2.1, rfl, h.records.2.2.2⟩ }⟩
omit zero hT
/-- A deposit of a helper is one on both sides. -/
theorem Twin.deposit (h : Twin panel c key χ hd s₀ V lead s t) {j} (hj : j ∈ panel c \ p.signers c) {y} (hy : Lots y) (named) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ hd s₀ V lead r.2.1 r'.2) (onHome panel ν N H T E g key (.inr (.deposit j y named)) (s, f))
      (onWire panel H T C'.1 N key (.inr (.deposit j y named)) t) := by
  rw [onHome, late, onHome_eq, onWire, gameHost]
  by_cases d : (j, y) ∈ t.desk.deposited
  · simp only [turn, Wire.First.move, dif_neg (show ¬ ∃ c, Deposits panel ∅ s.base.toFront s.more j y c from fun ⟨_, z⟩ => z.2.1 (h.records.2.2.2.1 ▸ d)),
      dif_neg (show ¬ ∃ c, t.desk.Deposits panel ∅ j y c from fun ⟨_, z⟩ => z.2.1 d)]
    exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, h⟩
  obtain ⟨⟨r₀, a₁, a₂, a₃, a₄⟩, r₁, b₁, b₂, b₃, b₄⟩ := h.requests
  obtain ⟨t₀, t₁, x₁, x₂, x₃⟩ := h.helpers j hj
  have dep : Deposits panel ∅ s.base.toFront s.more j y c := by
    refine ⟨by simpa using hj, h.records.2.2.2.1 ▸ d, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact ⟨t₀, r₀, a₁, a₃, a₂⟩
    · exact ⟨t₀, r₀, a₁, a₃, 0, by omega, by rw [a₂]⟩
    · exact ⟨t₁, r₁, b₁, b₃, ⟨0, by omega, by rw [b₂]⟩, by rw [h.pool]; exact t₀⟩
  have dep' : t.desk.Deposits panel ∅ j y c := by
    refine ⟨by simpa using hj, d, by rw [h.near.key.2]; nofun, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact h.programs.1
    · exact ⟨h.programs.1, h.programs.2.2.1⟩
    · exact ⟨h.programs.2.1, h.programs.2.2.2, by rw [h.wire.2.2]; exact h.programs.1, by rw [h.wire.1]; nofun⟩
  have ex : ∃ c, Deposits panel ∅ s.base.toFront s.more j y c := ⟨c, dep⟩
  have ex' : ∃ c, t.desk.Deposits panel ∅ j y c := ⟨c, dep'⟩
  have ec : ex.choose = c := by
    obtain ⟨-, -, -, u, z, z', -⟩ := ex.choose_spec
    obtain ⟨-, -, -, u', w, w', -⟩ := dep
    rw [← z', ← w', Option.some.inj (z.symm.trans w)]
  have ec' : ex'.choose = c := by
    have d := ex'.choose_spec.2.2.2
    have d' := dep'.2.2.2
    rcases hy with rfl | rfl | rfl
    · exact (Prod.mk.inj (Option.some.inj (d.symm.trans d'))).2
    · exact (Prod.mk.inj (Option.some.inj (d.1.symm.trans d'.1))).2
    · exact (Prod.mk.inj (Option.some.inj (d.1.symm.trans d'.1))).2
  have nm : s.more.name y.batch named = s.more := by
    have : y.batch < 3 := by rcases hy with rfl | rfl | rfl <;> decide
    simp only [More.name, h.own.2.2 _ this, Option.getD_some]; rw [← h.own.2.2 _ this, update_eq_self]
  have nm' : (t.desk.name none named).name y.batch named = t.desk := by
    rw [name_same (W := t.desk) (by rw [h.wire.1]; nofun), name_same (by rw [h.wire.1]; nofun)]
  have tw : Twin panel c key χ hd s₀ V lead { s with more := { s.more with deposited := insert (j, y) s.more.deposited } }
      { t with desk := { t.desk with deposited := insert (j, y) t.desk.deposited } } :=
    { h with records := ⟨h.records.1, h.records.2.1, h.records.2.2.1, by rw [h.records.2.2.2.1], h.records.2.2.2.2⟩ }
  have na (n) (hn : n < 3) := tw.named (r := ⟨.kits, c, 0, 0, fun _ _ => none⟩) (a := 0) (by decide) (fun _ => rfl) hn
  have fin {x o} (e : ∀ u, (ownProducts C'.1 (panel c) (points χ hd) u x j).part y = (products C'.1 (panel c) (points χ hd) u o j).part y) :
      Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ hd s₀ V lead r.2.1 r'.2)
        ((((fixed (oracles H T) (ownGive panel ∅ C'.1 c (points χ (places F)) x (0, 0) j y)).map (·, f)).map fun r => ((some r.1,
          ({ s with more := { s.more with deposited := insert (j, y) s.more.deposited } } : Home F ∅ C')), r.2)).map fun r => (r.1.1, r.1.2, r.2))
        ((fixed (oracles H T) (give panel ∅ C'.1 c (points χ hd) o (0, 0) j y)).map fun d => (some d,
          ({ t with desk := { t.desk with deposited := insert (j, y) t.desk.deposited } } : State F.rings))) := by
    obtain ⟨d, e₁, e₂⟩ := fixed_ownGive panel C'.1 H T (κ := (0, 0)) e
    rw [show ownGive panel ∅ C'.1 c (points χ (places F)) x (0, 0) j y = ownGive panel ∅ C'.1 c (points χ hd) x (0, 0) j y by
      simp only [ownGive, points, ownProducts_holds _ h.placed.1], e₁, e₂, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, tw⟩
  simp only [turn, Wire.First.move, dif_pos ex, dif_pos ex', ec, ec', nm, nm']
  rcases hy with rfl | rfl | rfl
  all_goals
    simp only [lot, tw.pool, show t.desk.pool 1 = 0 from congrFun h.wire.2.2 1]
    rw [plain_map, lawWith_map, law_after, Threshold.Witness.fixed_map, tw.wire_points]
    erw [na _ (by decide)]
    refine fin fun u => ?_
  · simp only [Products.part, ownProducts, products, Wire.Rings.Outputs.zip, Frame.Home.points, h.own.1, points, h.placed.2]; rfl
  · simp only [Products.part, ownProducts, products, Wire.Rings.Outputs.zip]
    erw [x₂, x₃]
    simp only [Wire.First.values, Wire.values, h.vault.1]; rfl
  · simp only [Products.part, ownProducts, products, Wire.Rings.Outputs.zip]
    erw [x₁]
    simp only [Wire.First.values, Wire.values, truth, h.vault.1, h.vault.2, Wire.Rings.Outputs.zip]; rfl

/-! ## Programs of such moves -/
variable (panel c N H T key) in
/-- A host answers the moves after the message as the game on messages does. -/
structure Steps {τ : Type} (I : (x : Bytes ⊕ Wire.First.Move F.rings) → τ → PMF (Two (fun _ => Out) Wire.First.Move.Reply x × τ))
    (Rel : τ → State F.rings → Prop) : Prop where
  hash : ∀ z u, I (.inl z) u = .pure (H z, u)
  look : ∀ z u, I (.inr (.hash z)) u = .pure (T (.hash z), u)
  call : ∀ u t, Rel u t → ∀ j ∈ p.signers c, ∀ (x : Five p) named reply, Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2 ∧ ∀ l m, r.1.2.1 = some ⟨l, m⟩ → l.kit = (0, 0))
    (I (.inr (.call (.act 2 (x.act j)) named 0 reply)) u) (onWire panel H T C'.1 N key (.inr (.call (.act 2 (x.act j)) named 0 reply)) t)
  deposit : ∀ u t, Rel u t → ∀ j ∈ panel c \ p.signers c, ∀ y, Lots y → ∀ named, Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2)
    (I (.inr (.deposit j y named)) u) (onWire panel H T C'.1 N key (.inr (.deposit j y named)) t)
  answer : ∀ u t, Rel u t → ∀ j ∈ p.signers c, ∀ e, Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2)
    (I (.inr (.answer (2, 0) j e)) u) (onWire panel H T C'.1 N key (.inr (.answer (2, 0) j e)) t)
theorem steps_home (zero : ∀ W ψ, tagOf (R := F.rings) χ W ψ = 0) (hT : T .tagKeys = fun _ => χ) :
    Steps (C' := C') panel c N H T key (onHome panel ν N H T E g key) fun u t => Twin panel c key χ hd s₀ V lead u.1 t :=
  ⟨onHome_hash _ _ _ _ _ _ _ _, onHome_look _ _ _ _ _ _ _ _, fun _ _ h _ hj x named reply => h.call zero hT hj x named reply,
    fun _ _ h _ hj _ hy named => h.deposit hj hy named, fun _ _ h _ hj e => h.answer zero hT hj e⟩
variable {τ : Type} {I : (x : Bytes ⊕ Wire.First.Move F.rings) → τ → PMF (Two (fun _ => Out) Wire.First.Move.Reply x × τ)} {Rel : τ → State F.rings → Prop}
theorem Steps.runs (S : Steps (C' := C') panel c N H T key I Rel) {α : Type} {U : Adversary p α} (hA : Only (Signing c) U) (named) (L : Tally F.rings)
    (hL : ∀ a, (L.last a).kit = (0, 0)) {u} (h : Rel u t) : Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2.2 r'.2.2)
      (lawWith (under I (clerk panel c (1, 0) named)) U (L, u)) (lawWith (onClerk panel H T C'.1 N key c (1, 0) named) U (L, t)) := by
  refine (mirror (Rel := fun s t => s.1 = t.1 ∧ (∀ a, (s.1.last a).kit = (0, 0)) ∧ Rel s.2 t.2)
    (fun x ⟨L, u⟩ ⟨L', t⟩ hx ⟨e, hL, h⟩ => ?_) hA ⟨rfl, hL, h⟩).mono fun _ _ ⟨a, _, _, b⟩ => ⟨a, b⟩
  obtain rfl : L = L' := e
  rcases x with z | x
  · rw [onClerk_hash]
    simp only [Common.under, clerk, lawWith_map, Wire.First.Witness.play, lawWith_call]
    rw [S.hash, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, hL, h⟩
  rcases hx with ⟨j, hj, y, rfl⟩ | rfl
  · have no : ¬ Asks (.act 2 (y.act j)) := by cases y <;> exact not_false
    simp only [onClerk, Common.under, clerk_call _ _ _ _ no, lawWith_map, Wire.First.Witness.play, lawWith_call, PMF.map_comp]
    exact .map _ _ ((S.call _ _ h j hj y named _).mono fun _ _ ⟨a, b, d⟩ => ⟨by rw [comp_apply, comp_apply, a], by rw [comp_apply, comp_apply, a],
      read_last _ _ _ hL d, b⟩)
  · simp only [onClerk, Common.under, clerk, lawWith_map, PMF.map_comp]
    refine .map _ _ ((mirror (Rel := Rel) (fun x u t hx h => ?_) (only_respond named (hL _) _) h).mono
      fun _ _ ⟨a, b⟩ => ⟨by rw [comp_apply, comp_apply, a], rfl, hL, b⟩)
    rcases x with z | z | _ | ⟨j, y, n⟩ | ⟨a, j, e⟩
    · rw [S.hash]; exact .pure ⟨rfl, h⟩
    · rw [S.look]; exact .pure ⟨rfl, h⟩
    · exact hx.elim
    · exact S.deposit _ _ h j hx.1 y hx.2 n
    · obtain ⟨rfl, hj⟩ := hx; exact S.answer _ _ h j hj e
open MoulinCores.Honest in
/-- From a memory that is ready, each host that keeps a twin of this memory signs. -/
theorem signs_of {msg : Bytes} {ε : ℝ} (ok : p.Ok) (hR : Ok F.rings panel ε) (t₁ : 1 ≤ N.tries) (t' : 1 ≤ N.tests) (ht : KeyTest key.2.1)
    (h : Ready panel c key χ hd s V lead) (π : τ → Home F ∅ C') (K : τ → Prop) {u : τ} (hu : π u = s) (k : K u)
    (S : ∀ hd V, Steps (C' := C') panel c N H T key I fun u t => Twin panel c key χ hd s V lead (π u) t ∧ K u) :
    ∀ r ∈ (lawWith I (after panel c key.pub msg lead) u).support, msg ∈ (π r.2).base.desk.book.signed ∧ (Pass H key msg V → r.1 = some (sigOf H key msg V)) := by
  intro r hr
  subst hu
  have fit : Wire.First.Witness.Fits panel ∅ C'.1 F.rings ε := ⟨ok, hR, empty_subset _, C'.2⟩
  obtain ⟨j₀, hj₀⟩ := Wire.Witness.Run.signers_nonempty ok c
  let v : Choices p := ⟨c, 0, 0, ⟨Pi.single j₀ 1, 0⟩, default⟩
  have Sv : hon v ∅ = p.signers c := sdiff_empty
  let hd' : F.rings.Holds := { hd with gamma := (places F).gamma }
  obtain ⟨B, pr, sg, made, tied⟩ := exists_start (key := key) (points χ hd') H T v fit t₁ (by rw [Sv]; exact (sum_pi_single' ..).trans (if_pos hj₀)) ht
  let V' : Vault p := { V with tries := update V.tries (2, 0) { V.tries (2, 0) with
    plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } }
  have e' : V'.tries (2, 0) = { V.tries (2, 0) with plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } := by
    simp only [V', update_self]
  let y : Name → p.Party → Vec 5 Fq := fun a j => if a = (2, 0) ∧ j ∈ hon v ∅ then (π u).base.noise (2, 0) j else 0
  have b := h.base
  have tie := tied V' y lead (by rw [e']) (by rw [e']; exact b.noise.1) (by rw [e'])
    (by rw [e', Sv]; exact b.noise.2.trans (sum_congr rfl fun j hj => (if_pos ⟨rfl, Sv ▸ hj⟩).symm)) fun _ _ n => if_neg n
  have va : truth (F := F) key V' lead = truth key V lead := by simp only [truth, Wire.values, e']; rfl
  obtain ⟨⟨q₁, -, q₃, q₄, q₅, -⟩, rq, lc⟩ := id pr
  obtain ⟨p₁, p₂, p₃, p₄, p₅, -, p₇, p₈⟩ := b.named.2
  have pts (j) (hj : j ∈ p.signers c) : (π u).base.points key j (2, 0) (1, 0) (0, 0) = hd'.zip (truth key V lead) (F.rings.pointOf C'.1 j) := by
    have e := (b.points j hj).2
    rw [Frame.Home.points, Rings.Outputs.zip, Rings.Outputs.mk.injEq] at e ⊢
    exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, by rw [b.named.1]; rfl, e.2.2.2.2.2.2⟩
  have twin : Twin panel c key χ hd' (π u) V' lead (π u) ⟨deskOf (points χ hd') B lead, V', y, 0⟩ :=
    ⟨⟨rfl, by rw [e']; exact b.noise.1⟩, ⟨⟨b.key', q₁⟩, ⟨b.requests, ⟨_, by rw [deskOf, rq]; rfl, rfl, rfl, fun _ => rfl⟩, _, by rw [deskOf, rq]; rfl, rfl⟩,
      fun j hj => ⟨(b.held j hj).2.2.2.trans (lc j (Sv ▸ hj)).2.2.2.symm, fun _ _ e => by rw [(b.held j hj).2.2.2] at e; cases e; rfl⟩,
      fun j hj z hz => by
        rcases hz with rfl | rfl | ⟨x, rfl⟩
        exacts [(b.held j hj).1.trans (lc j (Sv ▸ hj)).1.symm, (b.held j hj).2.1.trans (lc j (Sv ▸ hj)).2.1.symm,
          ((b.held j hj).2.2.1 x).trans ((lc j (Sv ▸ hj)).2.2.1 x).symm],
      by rw [b.quiet.1, deskOf, q₃], by rw [b.quiet.2.1, deskOf, q₄], ⟨by rw [b.quiet.2.2.1, deskOf, q₅], by simp [b.quiet.2.2.1]⟩,
      by rw [deskOf, sg]; exact List.nil_subset _⟩, ⟨b.quiet.2.2.2.2.1, h.fresh⟩, ⟨rfl, rfl, rfl⟩,
      ⟨by rw [Desk.program, deskOf, rq]; rfl, by rw [Desk.program, deskOf, rq]; rfl, made⟩, ⟨b.named.1, h.named⟩, h.pool, h.requests,
      fun j hj => ⟨(b.points j hj).1, va ▸ pts j hj, if_pos ⟨rfl, Sv ▸ hj⟩, h.tags j hj⟩, fun j hj => va ▸ h.helpers j hj,
      ⟨⟨p₁, p₂, p₃, p₄, p₅, fun _ => rfl, p₇, p₈⟩, rfl⟩, rfl, rfl⟩
  rw [after, lawWith_map, lawWith_serve, PMF.map_comp] at hr
  obtain ⟨w₀, hw₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨μ, m₁, m₂, rel⟩ := (S hd' V').runs (only_second key.pub msg) (fun _ => {}) { lead := update 0 (2, 0) lead } (fun _ => rfl) ⟨twin, k⟩
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (m₁ ▸ hw₀ :)
  obtain ⟨e₁, tw, -⟩ := rel x hx
  obtain ⟨w, hw, good, -, sg'⟩ := (joint_second (H := H) (named := fun _ => {}) fit t' key.pub msg tie).right
    (m₂ ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩ :)
  obtain ⟨-, sig, -, out⟩ := second_ends (v := v) ok (Nat.zero_le _) t' pr.ready V' w (by rw [Sv, ← same_host]; exact hw)
  have ch : chal H key msg V' = chal H key msg V := by simp only [chal, e']
  have so : sigOf H key msg V' = sigOf H key msg V := by simp only [sigOf, ch, e']
  refine ⟨tw.near.signed (sg' ▸ sig), fun pass => ?_⟩
  have := out (by simpa only [Pass, ch, so, Vault.low, Vault.masked, e'] using pass)
  exact e₁.trans ((good (this ▸ nofun)).trans (this.trans (congrArg some so)))
theorem zero_tags (fr : F.Ok) (tg : F.tagged) (hz : Run.First.Honest.Zero χ) (W ψ) : tagOf (R := F.rings) χ W ψ = 0 := tagOf_zero
  ⟨funext fun i => ((fr.tags tg).1 χ i).trans (by simp [hz.1]), funext fun e => ((fr.tags tg).2 χ e).trans (by simp [hz.2])⟩ W ψ
end Late
open First.Late

theorem signsAt : SignsAt := by
  intro p F panel C' c ν N H T Q Z β σ A Y E g key χ msg ε hd s u V lead ok fr tg hR hz hT t t' _ _ ht h r hr
  rw [lawWith_via] at hr
  refine signs_of (T := T) (I := onHome panel ν N H T E g key) ok hR t t' ht h Prod.fst (fun _ => True) (u := (s, u)) rfl trivial (fun hd V => ?_) r hr
  simpa only [and_true] using steps_home (zero_tags fr tg hz) hT

end MoulinCores.Run.Signs.First
