import Moulin.Proof.Majority.Link.RowAll
import MoulinUnaided.Proof.Whole.Flat.KeyTopPair
import MoulinUnaided.Proof.Whole.Flat.OneFrom
import MoulinUnaided.Whole.Consistent
open MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.KeyPairs MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Pairwise.OnHosts.KemCode MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.KeyPairs
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open _root_.Common (Layer Gains Sends)
open Common.Hop (tools)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open Moulin.Proof.Real (brokenAt_calls unfitAt_calls)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {l : Places} {k : Kit G} {last : Unit → State G → X Bool} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)}
  {A : Player l k last} {v : Gains} {M : ℕ} {y : ℝ}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing Game.chance Layer.run soundnessError
  KeyPairs.below

theorem within (box : RarePair) (ok : G.Ok) (hk : k.Ok) (hv : v.Bounds (mark l k last) A) (hs : Sends (mark l k last) A M)
    (h : Key.Meets last y) (hm : CheckKeys.Unmarked (spare last) ∧ Spares last)
    (hi : ∀ x ∈ Lines.lines l, Idle x (idle x)) (cut : KeyPairs.Costs l k.nb last idle)
    (hl : ∀ a t, Law.Calls (fun _ => true) (last a t) (1024 + tally t)) : Within idle A v M (y + hides G) := fun ι L m g => by
  obtain ⟨b, s⟩ := aheads hk hv hs
  obtain ⟨⟨b', n'⟩, w⟩ := lifts hl _ _ _ b s
  obtain ⟨b₂, n₂⟩ := flats (A := A) fitting b' n'
  have e := (serves G).2.2.2 ok
  obtain ⟨law, sh, -⟩ := fitting G Unit l k last
  have hp : ∀ p, (k.A p).Ok ∧ DigestLayer.Splits (k.A p) (family l k last).B := fun p => ⟨(hk.1.1.2.1 p).1, hk.1.2 p⟩
  have h3 : (told l k last).chance (keyless A) ≤ chains A + ((0 : ℕ) + 1) * k.nb ^ 2 / 2 ^ 512 + ∑ x : Fin (0 + 1),
      ((family l k last).Λ.at x).chance ((DigestLayer.OnKeys.others (family l k last).B k.A (telling G) k.nb (family l k last).route
        (family l k last).Λ (fun _ => []) (family l k last).ask x).run (keyless A)) :=
    DigestLayer.OnKeys.parts _ _ _ _ _ _ _ _ _ 0 _ (family l k last).B k.A (telling G) k.nb (family l k last).route
      (family l k last).Λ (family l k last).S e hp ((ProtocolLayer.said G).1 Unit ∅ last k.pk) (law ok) _ _ (keyless A) false sh nofun
  rw [Nat.cast_zero, zero_add, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h3
  have h4 : (Lines.flat l k.nb last true).chance (hashless A) ≤ KeyPairs.below l k.nb last idle (hashless A) (split v M k) (48 * M + 300) (y + hides G) :=
    below_le box ok h hm hi cut b₂ n₂ (by omega) (by omega)
  have w' : (broad l k last).chance ((ahead l k last).run A) ≤ ExpandA.plusShort (front v M k)
      (30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12))) (chains A + k.nb ^ 2 / 2 ^ 512 +
        KeyPairs.below l k.nb last idle (hashless A) (split v M k) (48 * M + 300) (y + hides G)) :=
    w _ (h3.trans (add_le_add le_rfl h4))
  have h2 := KemCode.linked _ _ _ _ _ _ k.N (code l k last) (net l k last) (seen l k last) k.K k.nb
    (through k.base) (taken A) hk.2.1 hk.2.2.2 (netted l k last ok hk.1 (law ok))
  have c1 : prf (OnHosts.joint k.N (through k.base)) (forTable A) ≤ prf k.f (coded k.A (forTable A)) +
      coll k.A (forTable A) + reuse k.A (forTable A) :=
    DigestLayer.OnHosts.priced _ _ _ _ _ _ _ k.A k.f (forTable A) fun p => (hp p).1
  have c2 : prf (OnHosts.joint k.N (through k.base)) (forPair A) ≤ prf k.f (coded k.A (forPair A)) +
      coll k.A (forPair A) + reuse k.A (forPair A) :=
    DigestLayer.OnHosts.priced _ _ _ _ _ _ _ k.A k.f (forPair A) fun p => (hp p).1
  have z1 : reuse k.A (forTable A) = 0 :=
    reuse_zero (unreused (k := k.base) hk.1.1) (KemCode.table_one ..)
  have z2 : reuse k.A (forPair A) = 0 :=
    reuse_zero (unreused (k := k.base) hk.1.1) (KemCode.pair_one ..)
  have h0 : Game.chance (game l k last) A = (linked l k last).chance (taken A) := Hop.chance_comp _ _ A
  rw [given_eq, ← ahead_run] at h2
  obtain ⟨c, e2, h2'⟩ : ∃ c, links A = c + prf k.f (coded k.A (forTable A)) +
      prf k.f (coded k.A (forPair A)) + k.nb / 2 ^ 256 + coll k.A (forTable A) +
      coll k.A (forPair A) ∧ (linked l k last).chance (taken A) ≤
      c + prf (OnHosts.joint k.N (through k.base)) (forTable A) + prf (OnHosts.joint k.N (through k.base)) (forPair A) +
      k.nb / 2 ^ 256 + (broad l k last).chance ((ahead l k last).run A) := ⟨_, rfl, h2⟩
  linarith [Draws.seeds_hold _ _ _ _ _ _ _ m g A]
theorem bound_of (S : KeyPairs.Splits) (box : RarePair) : Bound := fun G l k idle ok hk hi =>
  ⟨against fun _ _ _ b s => within box ok hk b s (Key.broken_meets ok) ⟨fun _ _ _ _ => rfl, broken_spares⟩ hi (S G l k.nb idle ok hi).1 brokenAt_calls,
    against fun _ _ _ b s => within box ok hk b s (Key.unfit_meets ok) ⟨fun _ _ _ _ => rfl, unfit_spares⟩ hi (S G l k.nb idle ok hi).2 unfitAt_calls⟩
end MoulinUnaided.Whole.Real.KeyPairs
