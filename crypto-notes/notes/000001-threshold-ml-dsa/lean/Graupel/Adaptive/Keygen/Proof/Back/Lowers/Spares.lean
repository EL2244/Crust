import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Falling
/-! # The layer imitate asks for a share only when a party is marked -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Calm
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
section
variable {Z σ : Type} {R : Z → Type} {E : Evaluator} (A : Z → Prop) (c : Wide.Code R E σ)
/-- All parts of the code but mark make allowed calls. -/
structure Plain : Prop where
  (up : ∀ z, Only A (c.up z)) (commit : ∀ a b s, Only A (c.commit a b s)) (coin : ∀ m a b d s, Only A (c.coin m a b d s))
  (gate : ∀ a b d e s, Only A (c.gate a b d e s)) (other : ∀ a b, Only A (c.other a b)) (edge : ∀ a b d e s, Only A (c.edge a b d e s))
  (value : ∀ a s, Only A (c.value a s)) (look : ∀ z, Only A (c.look z)) (key : ∀ a, Only A (c.key a))
  (lot : ∀ a b d e s, Only A (c.lot a b d e s)) (fix : ∀ a b s, Only A (c.fix a b s)) (bare : ∀ a b d e s, Only A (c.bare a b d e s))
  («unseal» : ∀ a b s, Only A (c.unseal a b s)) (test : ∀ a b d s, Only A (c.test a b d s)) (settle : ∀ m a b s, Only A (c.settle m a b s))
  (free : ∀ a b d e s, Only A (c.free a b d e s)) (emit : ∀ a b d s, Only A (c.emit a b d s)) (tell : ∀ m a s, Only A (c.tell m a s))
  (close : ∀ m a b d s, Only A (c.close m a b d s)) (sync : ∀ m a b s, Only A (c.sync m a b s))
variable {A c}
theorem Plain.tests (h : Plain A c) (stem L o) : ∀ l s, Only A (c.tests stem L o l s)
  | [], _ => trivial
  | _ :: l, _ => (h.test ..).bind fun _ => (h.tests stem L o l _).image
attribute [local irreducible] each in
theorem Plain.serve (h : Plain A c) (P : Setting E) (x : Wide.Call E) (n : ∀ i, x ≠ .mark i) (m : Memory E) (s : σ) :
    Only A (c.serve P x (m, s)) := by
  have digest (pk msg) : Only A (digest (Up.hashing c.up) pk msg) := (h.up _).bind fun _ => (h.up _).bind fun _ => trivial
  have streams (a b) : Only A (Up.streams c.up a b) := only_each fun _ => (h.up _).bind fun n => h.up (.inl (.inr (.gen n)))
  have steer (a b d) : Only A (Up.steer c.up a b d) := by
    have one (y) : Only A (Up.hashing c.up y) := h.up _
    unfold Up.steer Sign.balls
    exact Only.bind (only_each fun _ => one _) fun _ => Only.image (only_each fun _ => Only.image (one _))
  cases x with
  | ora z =>
    rcases z with z | ⟨k, x⟩
    · cases z <;> first | exact (h.up _).image | exact (h.commit ..).image | exact (h.coin ..).image | exact (h.gate ..).image
    · refine Walks.ite ?_ (h.other ..).image
      rcases x with _ | _ | ⟨_, _, u, _⟩
      · exact (h.edge ..).image
      · exact (h.value ..).image
      have coin (i z x) : Only A (c.look ⟨i, z, .coinOpener, x⟩) := h.look _
      have w (i z x) : Only A (c.look ⟨i, z, .wOpener, x⟩) := h.look _
      cases u
      case coinOpener => exact Only.image (Walks.elim (coin ..) fun _ => trivial)
      case wOpener => exact Only.image (Walks.elim (w ..) fun _ => trivial)
      all_goals exact (h.look _).image
  | mark i => exact (n i rfl).elim
  | coin => simp only [Code.serve]; split; exacts [.ite (h.lot ..).image trivial, trivial]
  | reveal =>
    simp only [Code.serve]; split
    · split; exacts [.ite ((h.tests ..).bind fun _ => (h.bare ..).bind fun _ => trivial) trivial, trivial]
    · trivial
  | toss =>
    simp only [Code.serve]; split
    exacts [.ite ((h.tests ..).bind fun _ => .ite ((h.coin ..).bind fun _ => (streams ..).bind fun _ => trivial) trivial) trivial, trivial]
  | bind => trivial
  | fix => simp only [Code.serve]; split; exacts [.ite (h.fix ..).image trivial, trivial]
  | ask => exact .ite (digest ..).image trivial
  | settle => exact .ite (h.settle ..).image trivial
  | bare => simp only [Code.serve]; split; exacts [.ite (h.bare ..).image trivial, trivial]
  | «unseal» =>
    simp only [Code.serve]; split
    exacts [.ite (Only.bind (.elim (h.unseal ..) fun _ => trivial) fun _ => Only.bind (.elim trivial fun _ => h.free ..) fun _ => trivial) trivial,
      trivial]
  | emit => simp only [Code.serve]; split; exacts [.ite (h.emit ..).image trivial, trivial]
  | steer =>
    simp only [Code.serve]; split
    exacts [.ite ((h.tests ..).bind fun _ => .ite (Only.bind (.elim (h.unseal ..) fun _ => trivial) fun _ => .ite (steer ..).image trivial)
      trivial) trivial, trivial]
  | tell => simp only [Code.serve]; split; exacts [.ite (h.tell ..).image trivial, trivial]
  | close => simp only [Code.serve]; split; exacts [.ite (h.close ..).image trivial, trivial]
  | sync => simp only [Code.serve]; split; exacts [.ite (h.sync ..).image trivial, trivial]
  | finish =>
    simp only [Code.serve]; split
    exacts [.ite (Only.image (only_each fun _ => .elim (h.key _) fun _ => trivial)) trivial, trivial]
end

/-- All calls below but the request for a share. -/
def Spares : Sums.Call ⊕ Wide.Cell → Prop | .inl (.fall _) => False | _ => True
variable {E : Evaluator} (P : Setting E) (K : After.Picked)
theorem only_cell (z) : Only Spares (cell z) := only_call trivial
theorem only_top (z) : Only Spares (top z) := only_call trivial
theorem only_looked (z) : Only Spares (looked z) := Only.image (only_call trivial)
theorem only_sealed (z) : Only Spares (sealed z) := ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem only_read (s : Commit.State (seals caps Graupel.engine)) (a b) : Only Spares (s.read sealed a b) := by
  unfold Commit.State.read; cases s.place a b; exacts [trivial, only_sealed _]
theorem only_opens (s : Commit.State (seals caps Graupel.engine)) (a b) : Only Spares (s.opens a b : Wide.Below _) := by
  unfold Commit.State.opens; split; exacts [fun _ => trivial, trivial]
theorem only_lot (s : Commit.State (seals caps Graupel.engine)) (a b d e) : Only Spares (s.lot a b d e : Wide.Below _) := by
  unfold Commit.State.lot; split; exacts [.ite (fun _ _ => trivial) trivial, trivial]
attribute [local irreducible] Walks in
theorem only_stream {Z : Type} {R : Z → Type} {A : Z → Prop} {f : Stem × Digest → Prog Z R (Digest × Rounded)} (h : ∀ z, Only A (f z))
    (s : Commit.State (seals caps Graupel.engine)) (a : Stem) (b : Digest) : Only A (Wide.behind s f a b) := by
  unfold Wide.behind
  exact Walks.dite (fun _ => only_pure _) fun _ => h _
attribute [local irreducible] Walks Wide.behind in
theorem only_behind (s : Commit.State (seals caps Graupel.engine)) (a : Stem) (b : Digest) :
    Only Spares (Wide.behind s (fun z => cell (.seal (.inr z))) a b) :=
  only_stream (fun z => only_cell (.seal (.inr z))) ..
theorem only_ask (s : Falls.Gate.State) (a b d e) : Only Spares (s.ask (fun z => cell (.gate z)) a b d e) :=
  .ite (.elim (only_cell _) fun _ => trivial) (only_cell _)
theorem only_nonce (v) (u : At E) : Only Spares (u.nonce P looked v) := (only_looked _).bind fun _ => (only_looked _).bind fun _ => trivial
theorem only_pad (s : Store E) (z) : Only Spares (s.pad z) := .elim (only_cell _) fun _ => trivial
attribute [local irreducible] each
theorem only_toward (s : Store E) (x D j) : Only Spares (s.toward P x D j) := Only.image (only_each fun _ => .ite (only_pad ..) trivial)
theorem only_total (s : Store E) (m x H) : Only Spares (s.total P m x H) := by
  cases x
  exacts [trivial, Only.image (only_call trivial), Only.image (only_call trivial), Only.bind (only_call trivial) fun _ =>
    Only.bind (only_each fun _ => by split; exacts [.ite (only_nonce ..).image trivial, trivial]) fun _ => trivial]
theorem only_send (s : Store E) (m x j) : Only Spares (s.send P m x j) := by
  unfold Store.send
  dsimp only
  exact .ite ((only_total ..).image.bind fun _ => (only_toward ..).image) ((only_sample _).bind fun _ => (only_toward ..).image)
theorem only_worth (m : Memory E) (v x i) : Only Spares (m.worth P looked top v x i) := by
  cases x
  exacts [.elim trivial fun _ => (only_nonce ..).image, .elim trivial fun _ => (only_looked _).image.image,
    .elim trivial fun _ => Only.image (Only.bind (only_each fun _ => only_top _) fun _ => (only_looked _).bind fun _ =>
      (only_looked _).bind fun _ => trivial),
    .elim trivial fun _ => Only.image ((only_nonce ..).bind fun _ => (only_looked _).bind fun _ => (only_looked _).bind fun _ =>
      (only_top _).bind fun _ => trivial)]
theorem only_load (s : Store E) (e) : Only Spares (After.load K s e) := by
  unfold After.load; split; exacts [(only_cell _).image, trivial]
set_option maxRecDepth 4000 in
attribute [local irreducible] Store.send Store.total Store.toward Memory.worth At.nonce behind After.load Falls.Gate.State.ask in
theorem plain_picking : Plain Spares (After.picking K P) where
  up := only_top
  commit _ _ _ := only_read ..
  coin m a b d s := by
    refine Only.bind ?_ fun o => ?_
    · unfold Memory.due; split
      · trivial
      · split; exacts [trivial, .ite (Only.image (only_each fun _ => .ite (only_behind ..) trivial)) trivial]
    · rcases o with _ | _ | _
      exacts [(only_cell _).image, trivial, Only.image (only_call trivial)]
  gate _ _ _ _ _ := only_ask ..
  other _ _ := only_cell _
  edge _ _ _ _ _ := (only_pad ..).image
  value _ _ := (only_load ..).bind fun _ _ => trivial
  look := only_looked
  key _ := only_sample _
  lot _ _ _ _ _ := (only_lot ..).image
  fix _ _ _ := (only_lot ..).image
  bare _ _ _ _ _ := (only_sample _).bind fun _ => (only_opens ..).image
  «unseal» _ _ _ := Only.bind (.elim ((only_nonce ..).bind fun _ => (only_toward ..).bind fun _ => trivial) fun _ => trivial)
    fun _ => (only_opens ..).image
  test _ _ _ _ := Only.image (.ite trivial (only_read ..).image)
  settle _ _ _ _ := (only_sample _).bind fun _ => Only.bind (only_each fun _ => .ite (only_toward ..) trivial) fun _ =>
    Only.bind (only_each fun _ => .ite (only_behind ..) trivial) fun _ => Only.bind (only_call trivial) fun _ => trivial
  free _ _ _ _ _ := trivial
  emit _ _ _ _ := (only_foldlM (only_load K) ..).bind fun _ => Only.image
    (.ite (fun _ _ => trivial) (Only.bind (Only.image (only_each fun _ => .ite (only_ask ..).image trivial)) fun _ _ => trivial))
  tell _ _ _ := (only_send ..).image
  close _ _ _ _ _ := (only_send ..).bind fun _ => (only_send ..).bind fun _ => trivial
  sync _ _ _ _ := .ite ((only_worth ..).image.bind fun _ _ => trivial)
    (.ite ((only_total ..).image.bind fun _ _ => trivial) fun _ _ => trivial)
theorem only_route (y) (a : Spares y) : Only Spares (After.route K y) := by
  rcases y with y | (_ | _ | ⟨⟨k, x⟩, i, j⟩ | _ | _)
  case inr.pad => exact .elim (only_cell _) fun _ => (only_cell _).image
  all_goals exact only_call a
end Graupel.Adaptive.Keygen.Back.Calm
