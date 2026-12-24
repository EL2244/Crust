import Refine.MoulinHelped.Proof.Channel.Send
import Refine.MoulinHelped.Proof.Prepare.Program
import Refine.MoulinHelped.Proof.Sign.Ready
import Rust.MoulinMajority.Funs.PrepareEither
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # What the coordinator uses of a batch that it follows or replays -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

/-- The steps that are left: those before the commit point, or the three rounds after it on the result κ. -/
inductive Course (G : Setup) | early (k : EarlyRest G) | locked (κ : PrepResult G) | spread (κ : PrepResult G) | listed (κ : PrepResult G)
abbrev Batcher := prepare.Prepare prepare.Either
abbrev either := prepare.Either.Insts.Moulin_majorityPrepareProgram (X := X.ext)
/-- The link past the commit point, among the holders. -/
def narrowed (l : Link G) : Link G := if l.task.slots = 0 then l else { l with task := l.task.afterCommit, n := 17 }
/-- The attempts that a batch ends with, from the coefficients a of the listed symbols, the images in word and the opened parts. -/
def poolOf (t : MoulinHelped.Task G) (key : KeyInfo) (word : Vals) (κ : PrepResult G) (a : ℕ → Vals) : ReadyBatch := let A := X.ora (.a key.rho)
  ⟨key, A, fun k => (cut (2816, 0) (fun k => a (k % (t.f + 1)) (k / (t.f + 1))) k).1,
    fun τ => (κ.revealed τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k⟩
/-- The links agree but for the last message, the counts of attempts and the challenges. -/
def SameLink (l l' : Link G) : Prop := l' = { l with last := l'.last, live := l'.live, taken := l'.taken, picks := l'.picks, runBelow := l'.runBelow }
structure Follows (role : Role) (key : KeyInfo) (t : MoulinHelped.Task G) (parts : List Bytes) (At : Batcher → Here G → Course G → Prop) : Prop where
  early : ∀ s H k, At s H (.early k) → EarlyIs X role s.early H ∧ Waits X role s.early.ch H ∧ Flies role H ∧
    (s.stage matches .Early _) ∧ H.l.task = t ∧ H.l.parts = parts ∧ H.l.n < (if t.slots = 0 then 16 else 17) ∧ H.spread = false
  late : ∀ s H c, At s H c → ¬ (c matches .early _) → (∃ skew, ChannelIs role false skew s.early.ch H) ∧ Waits X role s.early.ch H ∧
    Flies role H ∧ ¬ (s.stage matches .Early _) ∧ H.l.start = 0 ∧ H.l.attempts = 0 ∧
    match c with
    | .locked _ => H.l.task = t ∧ H.l.n = (if t.slots = 0 then 16 else 17) ∧ H.l.fields = [.echo "locked" t.partyList (t.holders.sort (· ≤ ·))]
    | .spread _ => H.l.task = t.afterCommit ∧ H.l.n = 17 ∧ H.l.fields = [.batched "load" (false, 2816)]
    | _ => H.l.task = t.afterCommit ∧ H.l.n = 18 ∧ H.l.fields = [.echo "loaded" t.afterCommit.partyList t.afterCommit.partyList [(false, t.groups 2816)]]
  /-- A reply before the commit point, which a replay gets whole and a follower without its private part. -/
  round : ∀ s H k (y : Slice U8) common p x, At s H (.early k) → unframe (bytes y.val) = (common, if role = .follower then [] else p) →
    H.l.cut common p = some x → prepare.Prepare.round (X := X.ext) (either X) s y ⦃ r =>
      let stops := (∃ a, r.1 = .Err a) ∧ (H.l.n ≠ 0 → r.2.early.ch.session = s.early.ch.session)
      if H.SpentAt X x then stops else match k (H.landingAt X x common).r (H.landingAt X x common).r.list with
      | .send m k' => ∃ H', Took X H x common H' ∧ (H.l.n = 0 → H'.runs = H.runs ∨ role ≠ .replay) ∧
        if m.step matches .commit then H.l.party ∈ t.holders → (∃ v, r.1 = .Ok (.Send v)) ∧ r.2.early.audit = s.early.audit ∧
          ∃ κ, (∀ c l, k' c l = .done κ) ∧ At r.2 (H'.sent' m) (.locked κ)
        else ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = sentAt X role (H'.sent' m) (m.body H'.own) ∧ (H'.sent' m).Sized X ∧
          At r.2 (H'.sent' m) (.early k')
      | .fail => stops
      | _ => False ⦄
  /-- The rounds after the commit point, for a follower. -/
  after : role = .follower → ∀ s H c (y : Slice U8) common p x, At s H c → unframe (bytes y.val) = (common, []) → H.l.cut common p = some x →
    let goes (l : Link G) (c : Course G) (r : core.result.Result (moulin_majority.Step (Option sign.Batch)) Abort × Batcher) :=
      (∃ v, r.1 = .Ok (.Send v)) ∧ r.2.early.audit = s.early.audit ∧ ∃ H', At r.2 H' c ∧ SameLink l H'.l ∧ H'.past = (H.landingAt X x common).r :: H.past
    match c with
    | .early _ => True
    | .locked κ => prepare.Prepare.round (X := X.ext) (either X) s y ⦃ goes (narrowed (H.linkAt X x common)) (.spread κ) ⦄
    | .spread κ => prepare.Prepare.round (X := X.ext) (either X) s y ⦃ goes (H.linkAt X x common) (.listed κ) ⦄
    | .listed κ => ∀ a, fit G.point t.afterCommit.parties t.f (H.landingAt X x common).r.list = some a → prepare.Prepare.round (X := X.ext) (either X) s y ⦃ r =>
        ∃ b v H' keep, r.1 = .Ok (.Done (some b) v) ∧ r.2.early.audit = s.early.audit ∧ SameLink (H.linkAt X x common) H'.l ∧
          Sign.ReadyAs .follower (fun τ => (κ.revealed τ).elim 0 fun x => nth fun k => ((rounded t x 0).1 k : Fq)) b H' keep
            (poolOf X t key (H.reply (if t.slots = 0 then 4 else 7)).word κ a) ⦄
/-- The follower of party i, and the replay of party i on its nonce and on the seeds and session keys that it disclosed. -/
structure Starts' (key : KeyInfo) (t : MoulinHelped.Task G) (parts : List Bytes) (AtF AtR : Batcher → Here G → Course G → Prop) : Prop where
  follow : ∀ c k i, BatchTaskIs c t parts → PublicKeyIs k key.rho (X.ora (.a key.rho)) key.t → i ∈ t.holders →
    prepare.Prepare.follow (X := X.ext) (either X) c k ⦃ s => ∃ H, AtF s H (.early fun _ _ => afterFirst t i) ∧ SameLink (Here.begin i t parts).l H.l ⦄
  replay : ∀ c k i (place : Usize) (nonce seeds keys : Slice U8) (sd : List Bytes) (runs : Party G → Bytes), BatchTaskIs c t parts →
    PublicKeyIs k key.rho (X.ora (.a key.rho)) key.t → i ∈ t.parties → place.val = placeOf t i → nonce.val.length = 64 →
    bytes seeds.val = sd.flatten → sd.length = (if i ∈ t.rounders then t.candidates else 0) → (∀ y ∈ sd, y.length = 64) →
    bytes keys.val = (t.partners i).flatMap runs → (∀ j ∈ t.partners i, (runs j).length = 64) →
    prepare.Prepare.replay (X := X.ext) (either X) c k place nonce seeds keys ⦃ s => ∃ H, AtR s H (.early fun _ _ => afterFirst t i) ∧
      SameLink { (Here.begin i t parts).l with nonce := bytes nonce.val } H.l ∧ H.seeds = sd ∧ H.runs = runs ∧ H.handed = 0 ⦄
end Refine.Helped
