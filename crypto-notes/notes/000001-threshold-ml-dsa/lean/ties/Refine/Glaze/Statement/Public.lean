import Refine.Glaze.Statement.Model
import Refine.Glaze.Statement.Honest
import Refine.Glaze.Statement.Joined
import Refine.Glaze.Statement.Hedge
/-! # The public calls of a signer

Four public calls take 32 bytes of the caller, and Prove takes zeros in their place. Each hashes them with the party's own key, and runs
the call of Statement/Calls on the result. Pool1 first tests the own key and the share, and these refusals are new. Under a key that passes, states and histories of public calls are those
of Statement/Calls, with the hedged bytes in the place of the seeds. That the own key is secret and uniform is no claim. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze
open Common (Bytes)
open Mldsa (Gives)

/-- The entry at the place me is there, is not zero, and differs from each other entry. -/
def OwnApart (pairs : List Bytes) (me : ℕ) : Prop :=
  me < pairs.length ∧ pairs[me]! ≠ .replicate 32 0 ∧ ∀ j < pairs.length, j ≠ me → pairs[j]! ≠ pairs[me]!
/-- The share has the length of the rest, lies below 2^40, is the rest at N = T, and is zero if the rest is. -/
def Tied (r : params.Row) (K : session.Key) : Prop := let x := K.tested.rest.x.val
  K.share.val.length = x.length ∧ (∀ a ∈ K.share.val, Small 40 (ip a)) ∧ (r.n = r.t → K.share.val = x) ∧
  ((∀ a ∈ x, ip a = 0) → ∀ a ∈ K.share.val, ip a = 0)
/-- The two tests that open the public Pool1. -/
def Opens (g : session.Group) (K : session.Key) : Prop := OwnApart (keyOf K).pairs (keyOf K).id ∧ Tied g.row K
/-- The call with the hedged bytes. Prove hashes the 36 bytes that name pool, block and attempt, and no bytes of the caller. -/
def Call.hedged (H : Hash) (κ : Key) : Call → Call
  | .start m u => .start m (hedge H κ 1 m u) | .check m u => .check m (hedge H κ 2 m u) | .commit m u => .commit m (hedge H κ 3 m u)
  | .score m u => .score m (hedge H κ 4 m u) | .prove m _ => .prove m (hedge H κ 5 (m.take 36) (.replicate 32 0)) | c => c
def Call.starts : Call → Prop | .start .. => True | _ => False
/-- One public call of the text, with the verdict of the two tests. -/
def Signer.take (O : Outside) (Γ : Setting) (κ : Key) (opens : Prop) (s : Signer) (c : Call) : Step Signer Bytes :=
  if c.starts ∧ ¬ opens then some (.error .key, s) else s.step O Γ κ (c.hedged O.H κ)
/-- The translated public call. -/
def Ask.offer [Ext] (s : session.Signer) (a : Ask) : Result (Except Abort Bytes × session.Signer) :=
  let told (x : Result (core.result.Result (Vec U8) session.Abort × session.Signer)) :=
    do let (r, s') ← x; pure (outcome text r, s')
  match a with
  | .start m x => told (s.pool_start m x) | .check m x => told (s.pool_check m x) | .commit m x => told (s.commit m x)
  | .score m x => told (s.score m x) | .prove m _ => told (s.prove m) | a => a.run s
/-- The signer after these public calls, oldest first, from Signer::new. -/
inductive Offered [Ext] (g : session.Group) (K : session.Key) : List Event → session.Signer → Prop
  | new {s} : session.Signer.new ⟨g⟩ K = .ok s → Offered g K [] s
  | step {h s a r s'} : Offered g K h s → a.Ok → Ask.offer s a = .ok (r, s') → Offered g K (h ++ [(a.call, r)]) s'

/-- **Each public call computes its step on the hedged bytes.** A history of public calls is a history of Statement/Calls with these
bytes as seeds, and under a key that fails a test no pool starts. -/
def Hedges : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → let κ := keyOf K
  (∀ s, Reached g K s → ∀ a : Ask, a.Ok →
    Runs (a.offer s) ((signerOf s).take O (setting g) κ (Opens g K) a.call) fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2) ∧
  ∀ h s, Offered g K h s → Reached g K s ∧ (Opens g K → After g K (h.map fun e => (e.1.hedged cshake κ, e.2)) s) ∧
    (¬ Opens g K → s.pool = none)
/-- **The tests and the stream**, with no premise on the key. The engine's crate calls the first test and the stream, and no claim here reads it. -/
def HedgeParts : Prop :=
  (∀ (pairs : Slice Seed) (me : Usize), session.own_apart pairs me ⦃ r => r = true ↔ OwnApart (strs pairs.val) me.val ⦄) ∧
  (∀ K (step : U8) (request fresh : Slice U8), request.length < 2 ^ 61 → fresh.length < 2 ^ 61 → let κ := keyOf K
    session.hedge K step request fresh ⦃ d => Gives d (stream cshake "glaze/hedge"
      (hedgeParts (κ.pairs.getD κ.id (.replicate 32 0)) κ.group κ.id step.val (bytes request.val) (bytes fresh.val))) 0 ⦄) ∧
  (∀ r K, session.share_fits r K ⦃ b => b = true ↔ Tied r K ⦄) ∧
  ∀ [Ext] (s : session.Signer) m u, ¬ Opens s.group.val s.key → s.pool_start m u = .ok (.Err .Key, s)
/-- The translated signers play round n of S by public calls, whose hedged bytes are the seeds of S. -/
def Session.Offers [Ext] (S : Session) (g : session.Group) (s : ℕ → ℕ → session.Signer) (a : ℕ → ℕ → Ask) (n : ℕ) : Prop :=
  ∀ i ∈ S.set, (a n i).Ok ∧ (a n i).call.hedged cshake (S.key i) = S.call (setting g) i n ∧
    (a n i).offer (s n i) = .ok (S.result n i, s (n + 1) i)
/-- **An honest run of the public calls completes** as in CodeCompletes, if each key passes both tests. -/
def PublicCompletes : Prop := ∀ [Ext] g O ρ (S : Session) (K : ℕ → session.Key) (s : ℕ → ℕ → session.Signer) a,
  let Γ := setting g
  S.Dealt O Γ ρ → (∀ i ∈ S.set, Premises g (K i) (S.outside O i) ρ ∧ keyOf (K i) = S.key i ∧ Reached g (K i) (s 0 i)) →
  (∀ i ∈ S.set, Opens g (K i)) → (∀ n i, S.state n i = signerOf (s n i)) →
  S.GoesOn O Γ (S.Offers g s a) ∧ S.Adds O Γ (S.Offers g s a)
/-- **The steps below the hedge read neither the own key nor the hash at its label.** The other functions of O stay fixed here, also
those that read the hash themselves (the rotation and the verifier). -/
def Unread : Prop := ∀ (O : Outside) Γ (κ : Key) (s : Signer) c,
  (∀ x, s.step O Γ { κ with pairs := κ.pairs.set κ.id x } c = s.step O Γ κ c) ∧
  ∀ H : Hash, (∀ l ≠ "glaze/hedge", H l = O.H l) → s.step { O with H := H } Γ κ c = s.step O Γ κ c
/-- Witness: the premises of PublicCompletes hold together. No round need be played. -/
def PublicMet : Prop := Words64 → ∃ (_ : Ext) (g : session.Group) (O : Outside) (ρ : Ranges) (S : Session) (K : ℕ → session.Key)
  (s : ℕ → ℕ → session.Signer), 5 ≤ S.set.length ∧ S.Dealt O (setting g) ρ ∧
    (∀ i ∈ S.set, Premises g (K i) (S.outside O i) ρ ∧ keyOf (K i) = S.key i ∧ Reached g (K i) (s 0 i)) ∧
    (∀ n i, S.state n i = signerOf (s n i)) ∧ ∀ i ∈ S.set, Opens g (K i)
/-- Witness and control: a signer of the translated code, with the crate's own hashes and samplers, holds coins and replies to the public
Pool1 on all bytes on whose hedged stream the first draw ends, which no proof shows of any bytes. With the own key set to zero or to a pair key it refuses. -/
def Offers : Prop := Words64 → ∃ (_ : Ext) (g : session.Group) (A : MatrixOf g) (L : Argument.Level) (K : session.Key) (Z : Prover),
  Made g A L ∧ Premises g K (own g A L K Z) ranges ∧ ∃ h s m, Offered g K h s ∧ ∀ u : Seed,
    ((Sample.fix (stream cshake "glaze/pool"
      [hedge cshake (keyOf K) 1 (bytes m.val) (bytes u.val), (bytes m.val).take 32, two K.id.val]) 0).isSome →
      ∃ out s', Ask.offer s (.start m u) = .ok (.ok out, s')) ∧
    ∀ x : Seed, bytes x.val = .replicate 32 0 ∨ bytes x.val = (keyOf K).pairs[1]! →
      let t := { s with key := { K with pairs := K.pairs.set K.id x } }; Ask.offer t (.start m u) = .ok (.error .key, t)
end Refine.Glaze
