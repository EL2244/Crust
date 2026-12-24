import Refine.SeedEngineFirm.Proof.HonestSearch.Entry
import Refine.SeedEngineFirm.Proof.HonestSearch.Gap
import Refine.SeedEngineFirm.Proof.HonestSearch.Lanes
import Refine.SeedEngineFirm.Proof.HonestSearch.Bundles
/-! # A party beside the desk is faithful -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe SeedEngineFirm.Proof
open Honest (Beside)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {aes : Cipher} {d : Dying} {E : Desk} {x : Member}

variable {X : Ext}

theorem faithful_rows {i carried} (h : AtEnd X C I aes d E x i) (st : Standing C (viewIn C d.b i) (ownIn C aes d carried i)) (w : OwnWires d.b.P)
    (n : LinesAt d.b.P) (T : TestFacts C (viewIn C d.b i) d.views.val.length) : let v := viewIn C d.b i; let o := ownIn C aes d carried i
    ∀ k ∈ Slots.order v.t, ∀ p ∈ placeOf v.P k, ∀ j < (line v.P k).count.val, Sent C v o (fun r j => (E.log.getD r []).getD j []) p j
      (sent C v p o.me ((line v.P k).slot.elim 0 (·.val)) (formOn C v k j)) := by
  obtain ⟨W, A, al, K⟩ := h.base
  have h1 := h.ended.same.1
  have G := h.facts.plan.2.2.2.2.2
  refine rows_sent (v := viewIn C d.b i) h.laws ⟨h.facts, n, w, h.store, st.there.1⟩ T.test.2.1 (Batch.Proof.Safe.bang_mem T.test.1)
    (mem_range.1 (members_subset G.toFramed.preparers_lt st.keys.1)) fun p hp => ?_
  obtain ⟨u, eu, -, po⟩ := posted_of W A al K h.ended h.owed (s := (step d.b.P p).round.val) (round_facts h.facts hp).1
    (h1 ▸ (batch_tally G h.facts.plan.2.1).2.2.2 p hp) C carried i
  exact ⟨u, eu.symm, po⟩
theorem faithful_on (W : Words64) (A : Aes X aes) (al : Aligns X) (K : Either d.k) {D : ℕ → Dead R T} (g : GivenOnce aes d.x)
    (g' : GivenOnce aes { d.x with asked := some 0 }) (f : Failed aes d E)
    (o : Owed d) (w : OwnWires d.b.P) (l : OwnLate d.b.P) (n : LinesAt d.b.P) (ok : d.Ok) (p : Passes (D (deg d.b.P)) d) (st : StandsOn D aes d)
    (L : ∀ i, Tested (D (deg d.b.P)) (viewIn (D (deg d.b.P)) d.b i) → Laws (D (deg d.b.P)) d.b.P I) : FaithfulOn D aes d E := fun i hi e carried hr => by
  have r := g.reached
  have s : d.Searched := f.choose_spec.2.2.2.2.2
  obtain ⟨-, ⟨c, h⟩, -⟩ := safeFirm_holds W X aes A al _ r
  obtain ⟨x, en⟩ := ended_of W A al K f o w
  obtain ⟨p1, -, -, p4, -⟩ := p i hi e
  replace L := L i p1
  have S := st i hi e carried hr.1
  have h1 := en.same.1
  have at' : AtEnd X (D (deg d.b.P)) I aes d E x i := ⟨⟨W, A, al, K⟩, en, o, L, s.sent.facts ok, ⟨⟨h1 ▸ (tally_one ok).symm ▸ Nat.one_pos, h1 ▸ hi⟩,
    h1 ▸ p1.2.1⟩, ⟨_, stands h ok⟩, s.sent.shown ok, h1 ▸ (Tested.facts L ok.rules.1 p1).test.2.1, h1 ▸ p4⟩
  exact ⟨S, faithful_entry at', faithful_lanes W A al g' K s o w l L.known i hr, faithful_gap L.known h ok s (reached_held r) (reached_weighted r) hi e hr,
    faithful_rows at' S w n (Tested.facts L ok.rules.1 p1), faithful_nodes at' S, faithful_lasts at'⟩
theorem _root_.Refine.SeedEngineFirm.Proof.faithfully_holds : Faithfully := fun W X aes A al d E O J a g K f o ho w l n => by
  have r := g.reached
  have s : d.Searched := f.choose_spec.2.2.2.2.2
  obtain ⟨ok, pk, pf, pp, pl⟩ := opened W X aes A al d r K s o
  obtain ⟨sk, sf, sp, sl⟩ := stood_holds W X aes A al d O J a r K s o ho
  have V := ok.rules.1.valid
  have f' : Failed aes (d.ask (some 0)) E := by
    obtain ⟨y, a1, a2, a3, a4, a5, -⟩ := f
    exact ⟨y, a1, a2, a3, a4, by rw [Dying.ask, a5], rfl, s.2⟩
  have one {R T : Type} [CommRing R] {D : ℕ → Dead R T} {I : field.Whole T} (p : Passes (D (deg d.b.P)) d) (st : StandsOn D aes d)
      (L : ∀ i, Tested (D (deg d.b.P)) (viewIn (D (deg d.b.P)) d.b i) → Laws (D (deg d.b.P)) d.b.P I) : FaithfulOn D aes d E :=
    faithful_on (d := d.ask (some 0)) W A al K g g f' ⟨o.seen, o.keys, o.sizes, o.streams, o.values, o.reads⟩ w l n (ok.ask _) p st L
  exact ⟨one pk sk fun _ _ => lawsK W V, one pf sf fun _ _ => lawsF W V, one pp sp fun _ _ => lawsP W V,
    one pl sl fun _ t => lawsL W V (Rules.test (v := viewIn _ d.b _) ok.rules.1 t)⟩

end Refine.SeedEngineFirm.Dispute
