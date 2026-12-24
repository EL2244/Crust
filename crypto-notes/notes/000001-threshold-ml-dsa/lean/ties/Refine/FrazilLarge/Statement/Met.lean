import Refine.FrazilLarge.Statement.Coordinator
import Refine.FrazilLarge.Statement.Keygen
import Refine.FrazilLarge.Statement.Rules
/-! # Premises on shapes can be met

The states of all witnesses are in shape, and none is shown reached by calls of the code. The signer that passes Release tests nothing, and TestsMet
shows apart that the two tests can be met. No claim names a witness for the shapes of the points that a batch gives. No witness meets a premise on streams, runs
a batch, passes lists 1 to 3 or a round of the host, answers
Number or Next, or gives a signature, so Desk.Verifies and the rules on Number, bodies and showings have no instance here. The keys and the record of
ML-KEM keys are idle values (equal keys of zeros, which no set-up takes), no witness draws a salt at a party, and no share belongs to its public key. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.party (Party)
open frazil_large.coordinator (Coordinator)
open frazil_large.keygen (Keygen Host)

/-- **Rows, keys and shares.** Each row of the table has a profile in each form, with a share on keys that fit it. The host starts on the name of
these keys. On some record of ML-KEM keys, key generation starts and a holder takes some string in the form of a dealer's. -/
def KeysMet : Prop := Words64 → (∀ n f, ∀ x ∈ table n f, ∀ chain groups absent, ∃ p, Listed p ∧ p.t.val = x.1 ∧ p.terms.n.val = n ∧ p.terms.f.val = f ∧
    [p.chain, p.groups, p.absent, p.few] = [chain, groups, absent, false]) ∧
  ∀ p, Listed p → ∀ j < p.terms.n.val, ∃ sh k, sh.group.profile = p ∧ sh.me.val = j ∧ FitShare sh ∧ LargeEngine.Fit k ∧ MadeOn sh k ∧
    (∃ H, Host.new p k.«name» = .ok (.Ok H)) ∧ ∃ kems, (∀ fresh, ∃ K out, Keygen.new p kems k fresh = .ok (.Ok (K, out))) ∧
    ∀ sender fresh, ∃ b sh', dealer.take (p, kems, k, sender) (.new _) b fresh = .ok (.Ok sh')
/-- **A holder lives up to a List.** A new party fits. It holds values in the shape of a load, of kits and of attempts, takes a commitment and
answers a List with 32 bytes. The same List a second time is refused and closes the list, and a third time its items are spent. -/
def HolderMet : Prop := Words64 → ∀ p, Listed p → p.few = false → ∃ X : frazil.Ext, Real X ∧ ∃ sh k P₀ P A seen, ∃ w b : Slice U8,
  sh.group.profile = p ∧ Party.new sh k = .ok (.Ok P₀) ∧ Holder.FitParty P₀ ∧ Holder.With P₀ P (Holder.memory P) ∧
  Holder.Lived P₀.signer (Holder.memory P) seen [] ∧ 8 < w.val.length ∧ Party.take P w ⦃ r P₁ => r = .Ok () ∧ Party.sign P₁ (some A) b ⦃ r P₂ =>
    (∃ v, r = .Ok v ∧ v.val.length = 32) ∧ Party.sign P₂ (some A) b ⦃ r P₃ => r = .Err .Order ∧ Party.sign P₃ (some A) b ⦃ r _ => r = .Err .Used ⦄ ⦄ ⦄ ⦄
/-- **A coordinator sends a List.** A new coordinator fits, and on a board that fits it starts a list. A round with no answers is then refused and ends the list. -/
def DeskMet : Prop := Words64 → ∀ p, Listed p → p.few = false → ∃ X : frazil.Ext, Real X ∧ ∃ g c₀ c, ∃ S : Slice Usize,
  g.profile = p ∧ Coordinator.new g = .ok (.Ok c₀) ∧ Desk.FitDesk c₀ ∧ Desk.Small (Desk.board c₀) ∧ Desk.Moved c₀ c (Desk.board c) ∧ Desk.Small (Desk.board c) ∧
  Coordinator.begin c S (.new _) (.new _) ⦃ r c₁ => (∃ m, r = .Ok (.List m) ∧ m.val.length = p.t.val) ∧ Desk.Small (Desk.board c₁) ∧
    Coordinator.round c₁ (.new _) ⦃ r c₂ => r = .Err .Malformed ∧ c₂.run = none ⦄ ⦄
/-- **A signer passes Release.** With no absent holders, a signer above rank f holds a list after Number and sends one body. In a chain, a showing
with the true key then gives back the attempt at the second position. -/
def ReleaseMet : Prop := Words64 → ∀ p, Listed p → p.few = false → p.absent = false → ∃ X : frazil.Ext, Real X ∧ ∃ P o, ∃ b : Slice U8,
  Holder.FitParty P ∧ P.signer.share.group.profile = p ∧ (Holder.memory P).lists = [o] ∧ o.picks ≠ [] ∧ p.terms.f.val < o.rank ∧
  byteAt (bytes b.val) 0 = 2 ∧ Party.sign P none b ⦃ r P₁ => (∃ v, r = .Ok v ∧ v.val.length = bodyBytes p) ∧ (p.chain →
    ∃ x ∈ o.positions[1]?, ∃ t : Slice U8, let free (P : Party) := Holder.Offers (·.attempts) (Holder.memory P) (attemptName x)
      byteAt (bytes t.val) 0 = 7 ∧ ¬ free P₁ ∧ Party.sign P₁ none t ⦃ r P₂ => (∃ v, r = .Ok v ∧ v.val = []) ∧ free P₂ ⦄) ⦄
/-- **A coordinator takes kits.** For each order of kits, a coordinator that fits holds an ended relay on the plan of the order, and it takes the kits. -/
def KitsMet : Prop := Words64 → ∀ p o, Listed p → p.few = false → Bounded o → o.kits → ∃ X : frazil.Ext, Real X ∧ ∃ c R s w m,
  Desk.FitDesk c ∧ Desk.Small (Desk.board c) ∧ c.group.profile = p ∧ c.work = some (R, o, s) ∧ batch.layout p o = .ok (.Ok (w, R.plan)) ∧ Desk.Ended R ∧
  Coordinator.committed c m ⦃ r c' => (∃ v, r = .Ok v ∧ v.val.length = 8) ∧ c'.work = none ∧ c'.kits.val.length = o.count.val ⦄
/-- **Key generation ends.** A holder that fits waits for the last list, and it makes a share from some reply. -/
def FinishMet : Prop := Words64 → ∀ p, Listed p → ∃ K k, ∃ b : Slice U8, K.profile = p ∧ Generation.FitHolder K ∧ Generation.On K k ∧ Serves k p ∧
  K.stage = .Listed 4#usize ∧ ∀ fresh, ∃ sh, Keygen.finish K k (.new _) b fresh = .ok (.Ok sh)
/-- **A log with a List.** -/
def LogMet : Prop := Words64 → ∀ p, Listed p → p.few = false → ∃ s m seen log, s.share.group.profile = p ∧ Holder.Lived s m seen log ∧
  ∃ n S μ l k, Holder.Event.listed n S μ l k ∈ log
/-- **The tests of Release can be met.** A keeper passes on any points of the other keepers, and a signer with absent holders on points that are read off
the values. -/
def TestsMet : Prop := ∀ (s : list.Signer) (o : Opened), let (f, n) := (s.share.group.profile.terms.f.val, o.positions.length)
  (∀ x : Common.Bytes, x.length = 64 * n * f → o.rank ≤ f → ∃ told b, told.length = 8 * n ∧ b.length = 64 * n * f + 32 ∧ b.take x.length = x ∧ o.Agrees s told b) ∧
  ∀ values, ∃ points, points.length = 64 * n ∧ ({ o with points } : Opened).Meets s o.wrap values

end Refine.FrazilLarge
