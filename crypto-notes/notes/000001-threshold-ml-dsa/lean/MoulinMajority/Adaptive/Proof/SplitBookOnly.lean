import MoulinMajority.Adaptive.Proof.SplitDefs
/-! # What the steps after the commit point store and read -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles}

/-- Each stored share of the steps meets Q, and each result meets B. -/
inductive Only (Q : KeyInfo → (OutputShares → Vals) → Prop) (B : β → Prop) : PostCommit G β → Prop
  | done (b) : B b → Only Q B (.done b)
  | fail : Only Q B .fail
  | send (m k) : (∀ r l, Only Q B (k r l)) → Only Q B (.send m k)
  | ask (x k) : (∀ key share, x = Ask.store key share → Q key share) → (∀ y, Only Q B (k y)) → Only Q B (.ask x k)
variable {Q : KeyInfo → (OutputShares → Vals) → Prop} {A : α → Prop} {B : β → Prop}
theorem Only.bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Only Q A p) (hf : ∀ a, A a → Only Q B (f a)) : Only Q B (p.bind f) := by
  induction h with
  | done b hb => exact hf b hb
  | fail => exact .fail
  | send m k _ ih => exact .send _ _ ih
  | ask x k hx _ ih => exact .ask _ _ hx ih
theorem Only.seq {p : PostCommit G α} {f : α → PostCommit G β} (h : Only Q (fun _ => True) p) (hf : ∀ a, Only Q B (f a)) : Only Q B (p >>= f) :=
  h.bind fun a _ => hf a
theorem Only.asks {p : PostCommit G β} (h : Only Q B p) {key share} (m : Ask.store key share ∈ p.asks g) : Q key share := by
  induction h with
  | ask x k hx _ ih => exact (List.mem_cons.1 m).elim (fun e => hx _ _ e.symm) (ih _)
  | _ => cases m
theorem Only.head {p : PostCommit G β} (h : Only Q B p) : Only Q B (p.head g) := by
  induction h with
  | ask x k _ _ ih => exact ih _
  | done b hb => exact .done b hb
  | fail => exact .fail
  | send m k hk _ => exact .send m k hk
theorem only_exchange (m : Outgoing G OutputShares) : Only Q (fun _ => True) (exchange m : PostCommit G _) := .send _ _ fun _ _ => .done _ trivial
theorem only_require (p : Prop) : Only Q (fun _ => True) (require p : PostCommit G _) := by
  unfold require; split_ifs; exacts [.done _ trivial, .fail]
theorem only_fitted (s : Finset (Party G)) (f l) : Only Q (fun _ => True) (fitted s f l : PostCommit G _) := by
  unfold fitted; cases fit G.point s f l; exacts [.fail, .done _ trivial]
theorem only_listing (i : Party G) (s e x st) : Only Q (fun _ => True) (listing i s e x st : PostCommit G _) := .send _ _ fun _ _ => .done _ trivial
theorem only_ask (x : Ask) (h : ∀ key share, x = .store key share → Q key share) : Only Q (fun _ => True) (ask x : PostCommit G _) :=
  .ask _ _ h fun _ => .done _ trivial
theorem only_pure (a : α) : Only Q (fun _ => True) (pure a : PostCommit G α) := .done _ trivial
variable (t : Task G) (i : Party G)
theorem only_checked (x st) : Only Q (fun _ => True) (openChecked t i x st) :=
  (only_listing ..).seq fun _ => (only_fitted ..).seq fun _ => only_pure _
theorem only_batched (n x more st) : Only Q (fun _ => True) (openBatched t i n x more st) :=
  (only_exchange _).seq fun _ => (only_fitted ..).seq fun _ => (only_listing ..).seq fun _ => (only_fitted ..).seq fun _ => only_pure _
theorem only_storing (s : Finset (Party G)) {key share} (h : Q key share) : Only Q (fun _ => True) (storing s key share) :=
  (only_ask _ fun _ _ e => by cases e; exact h).seq fun _ => (only_exchange _).seq fun _ => only_ask (.report key) nofun
theorem only_noPool {p : PostCommit G Unit} (h : Only Q (fun _ => True) p) : Only Q (· = none) (noPool p) := h.bind fun _ _ => .done _ rfl
theorem only_load (key word told) : Only Q (fun _ => True) (some <$> openMaskedKey t i key word told) :=
  Only.bind (A := fun _ => True) ((only_batched t i ..).seq fun _ => (only_ask _ nofun).seq fun _ => only_pure _) fun _ _ => .done _ trivial
theorem only_signing (p ts m) : Only Q (fun _ => True) (noPool (signing t i p ts m)) :=
  Only.bind (A := fun _ => True) ((only_ask _ nofun).seq fun _ => (only_exchange _).seq fun _ => (only_batched t i ..).seq fun _ =>
    (only_ask _ nofun).seq fun _ => (only_require _).seq fun _ => (only_checked t i ..).seq fun _ => (only_checked t i ..).seq fun _ =>
    (only_require _).seq fun _ => .send _ _ fun _ _ => .fail) fun _ _ => .done _ trivial

/-- What a key generation stores after the sum r. -/
def Keyed (t : Task G) (no of : ℕ) (r : Vals) (key : KeyInfo) (share : OutputShares → Vals) : Prop :=
  key.runNo = no ∧ key.keyNo = of ∧ key.committee = t.committee ∧ share = keyStored r
theorem only_keyMid (rid no of r v) : Only (Keyed t no of r) (fun _ => True) (keyMid t i rid no of r v) :=
  (only_ask _ nofun).seq fun _ => (only_ask _ nofun).seq fun _ => (only_batched t i ..).seq fun _ =>
    (only_require _).seq fun _ => (only_require _).seq fun _ => only_storing _ ⟨rfl, rfl, rfl, rfl⟩
theorem keygen_form (rid no of) : ∃ k, noPool (keygenFinish t i rid no of) = .send (keySent t i) k ∧ ∀ r v, ∃ f k', k r v = .send f k' ∧
    f.echo = t.parties ∧ ∀ r' v', Only (Keyed t no of r.sum) (· = none) (k' r' v') :=
  ⟨fun r _ => noPool (openChecked t i (· .seedCoin) >>= keyMid t i rid no of r.sum), rfl, fun _ _ => ⟨_, _, rfl, rfl, fun _ _ =>
    Only.bind (A := fun _ => True) (Only.bind (A := fun _ => True) ((only_fitted t.parties t.f _).seq fun c => only_pure (c 0))
      fun _ _ => only_keyMid t i ..) fun _ _ => .done _ rfl⟩⟩

variable (key : KeyInfo) (ρ no : ℕ) (d : Vals) (r : KP × ResharingField.Kq)
def coinSent : Outgoing G OutputShares := upList i t.parties t.parties (· .checkCoin) .other
def rowsSent : Outgoing G OutputShares := upList i (t.parties ∪ t.receivers) (t.parties ∪ t.receivers)
  (fun o => ResharingField.fitSum (2944, 1280) r (handHeld t i o)) .other
def coinNext : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch) := fun _ l =>
  fitThen t.parties t.f l fun c => noPool (handRows t i key ρ no d (ResharingField.wide (c 0)))
def rowsNext : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch) := fun _ l => if i ∈ t.receivers then
  fitThen t.parties t.f l fun x => fitThen t.receivers (G.f ρ) l fun y =>
    if ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d) then
      noPool (storing t.receivers { key with runNo := no, committee := ρ } (handShare d)) else .fail
  else .fail
theorem resharing_form : noPool (resharing t i key ρ no) = .send (handSent t i) fun r _ => noPool (handCoin t i key ρ no r.sum) := rfl
theorem coin_form : noPool (handCoin t i key ρ no d) = .send (coinSent t i) (coinNext t i key ρ no d) :=
  letI := Bad.of (G := G) ∅
  fly_congr fun _ l => by
    show ((fitted _ _ l).bind _).bind _ = _
    rw [fitted_bind, fitThen_bind]; rfl
theorem rows_form : noPool (handRows t i key ρ no d r) = .send (rowsSent t i r) (rowsNext t i key ρ no d r) :=
  letI := Bad.of (G := G) ∅
  fly_congr fun _ l => by
    show ((require (i ∈ t.receivers)).bind fun _ => (fitted _ _ l).bind fun x => (fitted _ _ l).bind fun y =>
      (require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d))).bind _).bind _ = _
    simp only [require_bind, ite_bind, fail_bind, fitted_bind, fitThen_bind]; rfl
theorem storing_form (s : Finset (Party G)) (share) : noPool (storing s key share) =
    .ask (.store key share) fun _ => .send { echo := s } fun _ _ => noPool (ask (.report key)) := rfl
theorem only_report : Only Q (· = none) (noPool (ask (.report key)) : PostCommit G _) := only_noPool (only_ask (.report key) nofun)
theorem deaf_report : Deaf (noPool (ask (.report key)) : PostCommit G _) := .ask _ _ nofun fun _ => .done _
theorem deaf_fit {s : Finset (Party G)} {f l} {k : (ℕ → Vals) → PostCommit G β} (h : ∀ c, Deaf (k c)) : Deaf (fitThen s f l k) := by
  unfold fitThen; cases fit G.point s f l; exacts [.fail, h _]
theorem deaf_rows (b v) : Deaf (rowsNext t i key ρ no d r b v) := by
  unfold rowsNext
  split_ifs
  · refine deaf_fit fun x => deaf_fit fun y => ?_
    split_ifs
    · rw [storing_form]
      refine .ask _ _ (fun _ _ e o _ => ?_) fun _ => .send _ _ (fun _ _ => rfl) fun _ _ => deaf_report _
      cases e
      simp only [handShare, Pi.add_apply, Pi.single_eq_of_ne (show Output.keyMask ≠ .checkCoin from nofun), add_zero]
    · exact .fail
  · exact .fail
theorem deaf_coin (b v) : Deaf (coinNext t i key ρ no d b v) := deaf_fit fun c => by
  rw [rows_form]
  refine .send _ _ (fun o e => ?_) (deaf_rows t i key ρ no d _)
  simp only [rowsSent, upList, handHeld, Pi.add_apply, Pi.single_eq_of_ne (show Output.keyMask ≠ .checkCoin from nofun),
    Pi.single_eq_of_ne (show Output.key ≠ .checkCoin from nofun), Pi.single_eq_of_ne (show Output.blind ≠ .checkCoin from nofun), add_zero]
theorem fitThen_eq {s : Finset (Party G)} {f l} (k : (ℕ → Vals) → PostCommit G β) :
    fitThen s f l k = .fail ∨ ∃ c, fit G.point s f l = some c ∧ fitThen s f l k = k c := by
  unfold fitThen; cases fit G.point s f l; exacts [.inl rfl, .inr ⟨_, rfl, rfl⟩]
end MoulinMajority.Adaptive.Apart
