import Refine.Stateless.Proof.Total.RunBase
import Refine.Stateless.Proof.Total.Adder
import Refine.Stateless.Proof.Total.Check
import Refine.Stateless.Proof.Start
import Refine.Stateless.Proof.GameCaps
import Fips204.Proof.RoundTrips
/-! # What a run keeps from round to round -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

/-- The fields that no round changes. -/
structure Static (r r' : party.Run) : Prop where
  (session : r'.session = r.session) (role : r'.role = r.role) (me : r'.me = r.me) (parties : r'.parties = r.parties)
  (mu : r'.mu = r.mu) (nonces : r'.nonces = r.nonces) (xi2 : r'.xi2 = r.xi2) (words : r'.words = r.words)
  (exchanges : r'.exchanges = r.exchanges)
variable (O : Oracles) (K : Keys) (e : Party) (w : ℕ) (g : Index → Vec 5 (ZMod 8))
abbrev setOf (r : party.Run) (w1 : Item → Vec 6 (ZMod 16)) (dealt : Item → Poly → Tag) : Setting :=
  setting O K (listing r.session) e g w1 dealt
/-- The session, its pieces, its plan w and its sizes. -/
structure Firm (r : party.Run) : Prop where
  hold : Holding (listing r.session) (setOf O K e g r 0 0) r
  xi2 : (listing r.session).attempts → List.Forall₂ (IsXi (setOf O K e g r 0 0)) r.xi2.val (listing r.session).listed
  plan : if (listing r.session).attempts then w = 1 ∨ w = 3 else w = 0 ∨ w = 2
  words : 64 * r.words.val = (if (listing r.session).attempts then 1536 else 1280) * (listing r.session).listed.length
  ex : r.exchanges.val = PD.E (planData w)
  fits : K.Fits (listing r.session) e
def Geared (r : party.Run) (st : Stage) : Prop := At r.adder w st ∧ r.adder.role = r.role ∧ r.adder.words = r.words
def Quiet (r : party.Run) : Prop := r.report.val = [] ∧ r.signature = none
def Coins (r : party.Run) : Prop := r.other_coins.val.length ≤ 2 ^ 10 ∧ r.dealer_coins.val.length ≤ 2 ^ 10
def Tagged (r : party.Run) : Prop :=
  (listing r.session).attempts = true → ∃ dealt, IsDealt (setOf O K e g r 0 dealt) r.dealer_tags.val
def dealerAt (E ρ : ℕ) : Stage := if ρ = 0 then .heard 0 else if ρ ≤ E then .dealt ρ else .last
def evalAt (E ρ : ℕ) : Stage := if ρ = 0 then .fresh else if ρ ≤ E then .opened ρ else if ρ = E + 1 then .topped else .last
/-- The state before the delivery that follows reply ρ. -/
inductive Phase (ρ : ℕ) (r : party.Run) : Prop
  | dealer : r.done = false → r.role = .Dealer → ρ ≤ r.exchanges.val + 1 → Quiet r →
      Geared w r (dealerAt r.exchanges.val ρ) → Phase ρ r
  | early : r.done = false → r.role ≠ .Dealer → ρ ≤ r.exchanges.val + 3 → Quiet r → Coins r →
      Geared w r (evalAt r.exchanges.val ρ) → (r.exchanges.val + 2 ≤ ρ → Tagged O K e g r) → Phase ρ r
  | ready (w1 dealt) : r.done = false → (ρ = r.exchanges.val + 4 ∨ r.role = .Second ∧ ρ = r.exchanges.val + 5) →
      r.signature = none → Ready (listing r.session) (setOf O K e g r w1 dealt) [] [] r → Phase ρ r
  | opened (w1 dealt x z) : r.done = false → r.role = .First → (ρ = r.exchanges.val + 5 ∨ ρ = r.exchanges.val + 6) →
      r.signature = none → (setOf O K e g r w1 dealt).step7 x = .ok z →
      Ready (listing r.session) (setOf O K e g r w1 dealt) z.2.2 z.2.1 r → Phase ρ r
  | ended (told) : r.done = true → (r.role = .Dealer ∨ r.exchanges.val + 4 ≤ ρ) → ρ ≤ r.exchanges.val + 7 →
      List.Forall₂ IsTold r.report.val told → told.length ≤ 2 ^ 16 → (∀ σ ∈ r.signature, σ.val.length < 2 ^ 29) → Phase ρ r
/-- **The invariant** of a cached run. -/
def Inv (r : party.Run) : Prop := (∃ w g, Firm O K e w g r ∧ Phase O K e w g r.round.val r) ∧
  ∀ m ∈ r.sent.val, ∀ y ∈ m, y.val.length < 2 ^ 30
/-- What a round leaves when it answers. -/
def Next (r : party.Run) (y : Res (Std.Array Buf 3#usize × Std.Array Bool 3#usize)) (r' : party.Run) : Prop :=
  ∀ o, y = .Ok o → Static r r' ∧ r'.round = r.round ∧ Phase O K e w g (r.round.val + 1) r' ∧ ∀ m ∈ o.1.val, m.val.length < 2 ^ 29

variable {O K e w g} {r r' : party.Run}
theorem Static.refl (r : party.Run) : Static r r := by constructor <;> rfl
theorem Static.trans {r'' : party.Run} (h : Static r r') (h' : Static r' r'') : Static r r'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h'.4.trans h.4, h'.5.trans h.5, h'.6.trans h.6, h'.7.trans h.7,
    h'.8.trans h.8, h'.9.trans h.9⟩
theorem Firm.move (h : Firm O K e w g r) (s : Static r r') : Firm O K e w g r' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := s
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [setOf, s1, s2, s3, s4, s5, s6, s7, s8, s9]
  exacts [⟨trivial, h.hold.session.2⟩, h.hold.role, h.hold.nonces, h.xi2, h.plan, h.words, h.ex, h.fits]
theorem ready_move {s L o t} (h : Ready s L o t r) (st : Static r r') (h1 : r'.dealer_tags = r.dealer_tags)
    (h2 : r'.attempts = r.attempts) (h3 : r'.passes = r.passes) (h4 : r'.report = r.report) : Ready s L o t r' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -, -⟩ := st
  have b := h.begun.2.1
  refine ⟨⟨h.begun.1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [s1, s2, s3, s4, s5, s6, s7, h1, h2, h3, h4]
  exacts [b.session, b.role, b.nonces, b.xi2, h.begun.2.2, h.attempts, h.passes, h.report]
theorem Firm.valid (h : Firm O K e w g r) : (listing r.session).Valid := h.hold.session.2.1
theorem Firm.items (h : Firm O K e w g r) : (listing r.session).listed.length ≤ 64 ∧
    r.session.items.val.length = (listing r.session).listed.length ∧ r.words.val ≤ 1536 := by
  obtain ⟨l, l64, -⟩ := items_at h.valid
  have := h.words
  refine ⟨by omega, l, ?_⟩
  split at this <;> omega
theorem Firm.party (h : Firm O K e w g r) : ∀ j < 3, (r.parties.val[j]!).val < 4 := by
  obtain ⟨v0, v1, v2, -⟩ := h.valid
  rw [h.hold.session.2.2.1]
  intro j hj
  interval_cases j
  exacts [v0, v1, v2]
theorem Firm.size (h : Firm O K e w g r) : 3 ≤ r.exchanges.val ∧ r.exchanges.val ≤ 6 ∧
    PD.top (planData w) = (if (listing r.session).attempts then 4 else 3) := by
  have p := h.plan
  rw [h.ex]
  split at p <;> rename_i c <;> rcases p with rfl | rfl <;> simp only [c] <;> decide
theorem Firm.begun (h : Firm O K e w g r) (hr : r.role ≠ .Dealer) (w1 dealt) :
    Begun (listing r.session) (setOf O K e g r w1 dealt) r :=
  ⟨h.hold.session, h.hold.role.resolve_left fun c => hr c.1,
    h.hold.nonces.imp fun _ _ x => ⟨x.1, fun a => x.2.1 a hr, x.2.2⟩, h.xi2⟩
theorem Phase.told (f : Firm O K e w g r) {ρ : ℕ} (h : Phase O K e w g ρ r) : ρ ≤ r.exchanges.val + 7 ∧
    (∃ told, List.Forall₂ IsTold r.report.val told ∧ told.length ≤ 2 ^ 16) ∧ ∀ σ ∈ r.signature, σ.val.length < 2 ^ 29 := by
  have none (q : Quiet r) : (∃ told, List.Forall₂ IsTold r.report.val told ∧ told.length ≤ 2 ^ 16) ∧
    ∀ σ ∈ r.signature, σ.val.length < 2 ^ 29 := ⟨⟨[], q.1 ▸ .nil, by simp⟩, by simp [q.2]⟩
  cases h with
  | dealer _ _ b q => exact ⟨by omega, none q⟩
  | early _ _ b q => exact ⟨by omega, none q⟩
  | ready _ _ _ b s y => exact ⟨by omega, ⟨[], y.report, by simp⟩, by simp [s]⟩
  | opened _ _ _ z _ _ b s e y =>
    have : z.2.1.length ≤ 2 * (listing r.session).listed.length := Setting.step7_length _ e
    have l := f.items.1
    exact ⟨by omega, ⟨_, y.report, by omega⟩, by simp [s]⟩
  | ended t _ _ b y l s => exact ⟨b, ⟨t, y, l⟩, s⟩
/-- The end of a round changes the view, the count of rounds, what was sent and reported, and takes the signature at the end. -/
theorem Phase.move {ρ : ℕ} (h : Phase O K e w g ρ r) (v n s u) (σ : Option Buf) (hσ : σ = r.signature ∨ r.done = true ∧ σ = none) :
    Phase O K e w g ρ { r with view := v, round := n, sent := s, reported_until := u, signature := σ } := by
  have keep (d : r.done = false) : σ = r.signature := hσ.resolve_right fun c => by simp [d] at c
  cases h with
  | dealer d a b q x => exact .dealer d a b ⟨q.1, (keep d).trans q.2⟩ x
  | early d a b q c x t => exact .early d a b ⟨q.1, (keep d).trans q.2⟩ c x t
  | ready w1 dealt d b s y => exact .ready w1 dealt d b ((keep d).trans s) (ready_move y (by constructor <;> rfl) rfl rfl rfl rfl)
  | opened w1 dealt x z d a b s e y =>
    exact .opened w1 dealt x z d a b ((keep d).trans s) e (ready_move y (by constructor <;> rfl) rfl rfl rfl rfl)
  | ended t d a b y l s => exact .ended t d a b y l (by rcases hσ with rfl | ⟨-, rfl⟩; exacts [s, by simp])

/-! ## Lengths of the late messages -/

theorem shows_length (L : Setting) (i : Item) (ps : List Poly) : (L.shows i ps).length = 736 * ps.length + 27 :=
  claimBytes_length ..
theorem step6_length (L : Setting) : L.step6.length ≤ 4443 * L.items.length := by
  unfold Setting.step6
  induction L.items with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons, List.length_append, shows_length, show lows.length = 6 from rfl, List.length_cons]; omega
theorem answer7_bytes (L : Setting) : ∀ (es : List Entry) (o : List Item), (L.answer7 es o).1.length ≤ 8151 * es.length
  | [], _ => Nat.le_refl 0
  | x :: l, o => by
    have a := answer7_bytes L l o
    have b := answer7_bytes L l (x.i :: o)
    have l6 : lows.length = 6 := rfl
    have l5 : highs.length = 5 := rfl
    rw [Setting.answer7_step]
    split
    · simp only [List.length_cons]; omega
    dsimp only
    split
    · simp only [List.length_append, List.length_cons, shows_length, l5, l6]; omega
    · split <;> simp only [List.length_append, List.length_cons, shows_length, l6, List.length_nil] <;> omega
theorem answer8_bytes (L : Setting) (es : List Entry) : ∀ (l : List Index) (free : Bool),
    (L.answer8 es l free).1.length ≤ 5472 * l.length
  | [], _ => Nat.zero_le _
  | ν :: l, free => by
    have a := answer8_bytes L es l
    have l5 : highs.length = 5 := rfl
    rw [Setting.answer8_step]
    dsimp only
    split
    · have := a (free && decide ((ν, 1023) ∈ L.items)); simp only [List.length_cons]; omega
    split
    · have := a free
      simp only [List.length_append, List.length_cons, shows_length, le_length, List.length_nil]; omega
    · have := a false
      split <;> simp only [List.length_append, List.length_cons, shows_length, le_length, bitPack_length, l5, List.length_nil] <;>
        omega
theorem step7_bytes {L : Setting} {x z} (h : L.step7 x = .ok z) : z.1.length ≤ 8151 * L.items.length := by
  unfold Setting.step7 at h
  dsimp only at h
  cases c : L.refusal (read6 L.items x) <;> rw [c] at h <;> cases h
  exact (answer7_bytes ..).trans (Nat.mul_le_mul_left _ (read6_length ..))
theorem step8_bytes {L : Setting} {x z} (h : L.step8 x = .ok z) : z.1.length ≤ 5472 * L.items.length := by
  unfold Setting.step8 at h
  dsimp only at h
  cases c : L.refusal (read7 L.items [] x) <;> rw [c] at h <;> cases h
  exact (answer8_bytes ..).trans (Nat.mul_le_mul_left _ L.nonces_length)
theorem step9_bytes {L : Setting} {o x z} (h : L.step9 o x = .ok z) : ∀ σ ∈ z.2, σ.length ≤ 2 ^ 13 := by
  unfold Setting.step9 at h
  dsimp only at h
  cases c : L.refusal (read9 L.items o x) <;> rw [c] at h <;> cases h
  intro σ hσ
  obtain ⟨y, -, hy⟩ := List.exists_of_findSome?_eq_some hσ
  split at hy
  · cases hy
    rw [Nunatak.sigBytes, Fips204.sigEncode, List.length_append, List.length_append, Fips204.hintBitPack_length,
      Fips204.length_flatMap_const _ _ _ fun w => Fips204.bitPack_length w _ _, Vector.length_toList]
    exact (congrArg (· + _ + _) (length_take48 _)).trans_le (by decide)
  · cases hy

end Refine.Stateless.Total
