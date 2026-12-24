import Moulin.Proof.Majority.End.AimFlow
import MoulinUnaided.Proof.Shared.LowAll
import MoulinUnaided.Proof.Shared.OneNamedTop
import MoulinUnaided.Proof.Shared.OnePlan
import MoulinUnaided.Proof.Shared.SaysTop
import MoulinUnaided.Proof.Whole.Channels.DrawTop
import MoulinUnaided.Proof.Whole.Committees.AboveTop
import MoulinUnaided.Proof.Whole.Committees.DigCoded
import MoulinUnaided.Proof.Whole.Committees.KemKeyOne
import MoulinUnaided.Proof.Whole.Committees.KemKeyTop
import MoulinUnaided.Proof.Whole.Committees.KemRowsTop
import MoulinUnaided.Proof.Whole.Flat.SureLiftAsks
import MoulinUnaided.Proof.Whole.Flat.SureLiftCount
import MoulinUnaided.Proof.Whole.Flat.SureNet
import MoulinUnaided.Proof.Whole.Flat.SureOwed
open Moulin.Proof MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.Listed MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Pairwise.OnHosts.KemCode MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.CrsLayer (entire)
open _root_.Common (Layer Gains Sends)
open Common.Hop (tools)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open MoulinUnaided.Whole.Parts.Sizes (inLine)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → FirmUp.Book → X Bool}
  {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem against {claim : Player l k last → Gains → ℕ → Prop}
    (h : ∀ A v M, v.Bounds (mark l k last) A → Sends (mark l k last) A M → claim A v M) : Against l k last claim :=
  ⟨h, fun A q M hq hs => h A _ M ((tools.meets _ _ _ _ _).1 A q hq) hs,
    fun A q d j M hq hs => h _ _ M ((tools.meets _ _ _ _ _).2 A q d j hq) hs⟩
theorem ahead_run (A : Player l k last) : (ahead l k last).run A = (toAsks l k last).run ((toKeys l k last).run (taken A)) :=
  (tools.composes ..).trans (tools.composes ..)
attribute [local irreducible] Game.chance Layer.run soundnessError
variable {A : Player l k last} {v : Gains} {M : ℕ} (ok : G.Ok) (hk : k.Ok) (hv : v.Bounds (mark l k last) A)
  (hs : Sends (mark l k last) A M)
theorem costs : (net l k last).Costs 0 1 :=
  fun | (_, some _), _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
        fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩⟩
      | (_, none), _ => ⟨trivial, trivial, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩⟩
include hk hv hs in
theorem aheads : (front v M k).Bounds (wide l k last) ((ahead l k last).run A) ∧
    Sends (wide l k last) ((ahead l k last).run A) (2 * M + 10) := by
  obtain ⟨d1, d2, d3, d4⟩ := KemCode.passing (eng G) _ _ _ α _ k.N k.K k.nb (through k.base) (net l k last)
    k.c 0 1 hk.2.2.1 hk.2.2.2 costs
  obtain ⟨v1, s1⟩ := Committees.step tools (taking l k last) (fun _ => [], []) (taking_reads l k last)
    (taking_steps l k last _ 0 fun _ h => (congrArg Bool.toNat h).le) (taking_steps l k last _ 1 fun _ _ => Bool.toNat_le _) hv hs
  obtain ⟨v2, s2⟩ := Committees.step tools (toKeys l k last) (⟨fun _ => [], fun _ => [], fun _ => ([], 0)⟩, .init, fun _ => [], .empty)
    d1 d2 d3 v1 s1
  obtain ⟨_, e1⟩ := asks_reads l k last
  have q := tools.passes _ _ _ _ _ _ _ _ (toAsks l k last) _ _ _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1).1
  have v3 := q.1 ⟨()⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (toAsks l k last) _ _ _ _ s2).2.1 _ _ (asks_budget d4 _)) v2
  have s3 := q.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (toAsks l k last) _ _ _ _ s2).1 _ _ (asks_sends d4))
  rw [ahead_run]
  refine ⟨?_, fun i => Law.calls_mono (s3 i) (by omega)⟩
  refine (congrArg (Gains.Bounds · _ _) ?_).mp v3
  simp only [front, own, Gains.under, id, zero_mul, mul_zero, add_zero, zero_add, one_mul, add_assoc M, ← mul_add, add_assoc]
omit hk hv hs in
theorem flats {u : Gains} (hv : u.Bounds (free l k last) (keyless A)) (hs : Sends (free l k last) (keyless A) (2 * M + 10)) :
    (u.under id (12288 * (2 * M + 12))).Bounds (inLine G) (hashless A) ∧ Sends (inLine G) (hashless A) (12 * M + 72) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := world_counts l k.base last
  obtain ⟨c1, c2, c3⟩ := DigestLayer.OnKeys.passing (eng G) _ _ _ _ _ _ α _ 0 _ (family l k last).B k.A (telling G) k.nb
    (family l k last).route (family l k last).Λ (fun _ => []) (family l k last).ask 0 2 2048 b1 b2 b3 b4 b5
  obtain ⟨v3, s3⟩ := Committees.step tools (toFlat l k last) (none, ⟨[], ∅, DigestLayer.Handed.Side.start _⟩) c1 c2 c3 hv hs
  exact ⟨v3, fun i => Law.calls_mono (s3 i) (by omega)⟩
omit hk hv hs in
theorem aparts (x) {u : Gains} (hv : u.Bounds (inLine G) (hashless A)) (hs : Sends (inLine G) (hashless A) (12 * M + 72)) :
    (u.under id (4096 * (12 * M + 74))).Bounds (inLine G) (lined idle name A x) ∧ Sends (inLine G) (lined idle name A x) (24 * M + 148) := by
  obtain ⟨c1, c2, c3⟩ := Lines.passing G α l k.nb (fun _ _ => pure false) (idle x) x name
  obtain ⟨v3, s3⟩ := Committees.step tools (Listed.apart l k.nb (idle x) x name) (⟨[], [], [], [], [], 0⟩, (Lines.one l k.base fun (_ : α) _ => pure false).init 0) c1 c2 c3 hv hs
  exact ⟨v3, fun i => Law.calls_mono (s3 i) (by omega)⟩
include ok hk hv hs in
attribute [local irreducible] lined side in
theorem within (cut : ∀ B, (Listed.flat l k.nb last true).chance B ≤ ∑ x ∈ Lines.lines l, (Listed.line k.nb last x).chance ((Listed.apart l k.nb (idle x) x name).run B))
    (hl : ∀ a t l, Law.Calls Chain.Wide.isA (last a t l) 1) {y : Fin 128 → ℝ}
    (h : ∀ x, (split v M k).Bounds (inLine G) (lined idle name A x) → Sends (inLine G) (lined idle name A x) (24 * M + 148) →
      (Listed.line k.nb last x).chance (lined idle name A x) ≤ side idle name A x v M (y x)) : Within idle name A v M y := fun ι L m g => by
  obtain ⟨b, n⟩ := aheads hk hv hs
  obtain ⟨⟨b', n'⟩, w⟩ := lifts hl _ _ _ b n
  obtain ⟨b₂, n₂⟩ := flats (A := A) b' n'
  have each (x) : (Listed.line k.nb last x).chance ((Listed.apart l k.nb (idle x) x name).run (hashless A)) ≤ side idle name A x v M (y x) := by
    obtain ⟨b₃, n₃⟩ := aparts (idle := idle) (name := name) x b₂ n₂
    have := h x b₃ n₃
    unfold lined at this
    exact this
  have e := (serves G).2.2.2 ok
  have law : Lawful l k last := Listed.lawful l k.base last (Parts.low.fits G k.nb)
  have sh := shares l k.base last
  have hp : ∀ p, (k.A p).Ok ∧ DigestLayer.Splits (k.A p) (family l k last).B := fun p => ⟨(hk.1.1.2.1 p).1, hk.1.2 p⟩
  have h3 : (told l k last).chance (keyless A) ≤ chains A + ((0 : ℕ) + 1) * k.nb ^ 2 / 2 ^ 512 + ∑ x : Fin (0 + 1),
      ((family l k last).Λ.at x).chance ((others (family l k last).B k.A (telling G) k.nb (family l k last).route
        (family l k last).Λ (fun _ => []) (family l k last).ask x).run (keyless A)) :=
    DigestLayer.OnKeys.parts _ _ _ _ _ _ _ _ _ 0 _ (family l k last).B k.A (telling G) k.nb (family l k last).route
      (family l k last).Λ (family l k last).S e hp ((ProtocolLayer.said G).1 α ∅ (fun _ _ => pure false) k.pk) law _ _ (keyless A) false sh nofun
  rw [Nat.cast_zero, zero_add, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h3
  have h4 : (Listed.flat l k.nb last true).chance (hashless A) ≤ ∑ x ∈ Lines.lines l, side idle name A x v M (y x) :=
    (cut (hashless A)).trans (sum_le_sum fun x _ => each x)
  have w' : (broad l k last).chance ((ahead l k last).run A) ≤ ExpandA.plusShort (front v M k)
      (30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12))) (total idle name A v M y) :=
    w _ (h3.trans (add_le_add le_rfl h4))
  have h2 := KemCode.linked _ _ _ _ _ _ k.N (code l k last) (net l k last) (seen l k last) k.K k.nb
    (through k.base) (taken A) hk.2.1 hk.2.2.2 (netted l k last ok hk.1 law)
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
end MoulinUnaided.Whole.Real.Listed
