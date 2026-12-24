import Aggregate.Built.Statement.OnRequest
import Aggregate.Built.Proof.Inner
import Aggregate.Built.Proof.OnDemand
import Aggregate.Proof.LazyShown
import Aggregate.Outer.Main
import Aggregate.RandomSet.Main
/-! The built scheme on demand: counts, and the bound at the built circuit. -/
noncomputable section
namespace Aggregate.Built.Proof
open Aggregate.Iop.KeyLists (Addr)

theorem onRequest : OnRequest := by
  intro F₀ sol b U n t c B hs aim test
  refine ⟨onDemand.2 F₀ sol hs b Built.onRequest U n B, fun hR u => ?_,
    fun h => ⟨Lazy.Proof.salts B h, fun u => Lazy.Proof.playing_salts B h _ _⟩,
    fun m h u => ?_, ?_⟩
  · have s := (Lazy.same Addr U (Lazy.streams Addr) named B (Lazy.Proof.streams_lawful Digest.Main.moduleAgrees)
      (onDemand.1 _ b Built.onRequest) (aim u) (· = u) (Outer.Relation (Iop.Mod.Scheme.closedForm F₀ sol)) u).2 t 16129 hR
    exact ⟨fun r => (Lazy.moduleBounds Addr U Fips204.real b).2.1 r _ _ s.1, s.2⟩
  · clear test hs
    generalize Iop.Mod.Scheme.closedForm F₀ sol = F at B h ⊢
    exact (Lazy.counts _ _ U (F := form F b Built.onRequest) (Lazy.streams Addr) named B (aim u) (· = u) m).1 h u
  · exact (Nat.card_fun (α := Fin 56) (β := Fin 256)).trans (by rw [Nat.card_fin, Nat.card_fin])

theorem joinedOnDemand : JoinedOnDemand := fun F₀ file P sol b S U n B hs hp hh =>
  (onDemand.2 _ sol hs b S U n B hh).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => add_le_add le_rfl
      (splits _ _ _ _ _ _ (fidelity F₀ file P sol b S hp)).1))

theorem threshold : Threshold := by
  intro F₀ sol b U n encode whole M C A hs hn B aim
  have h := Silent.onDemand _ U _ _ encode whole M C A (onDemand.1 _ b Built.onRequest)
    fun _ _ _ _ sub h => ⟨h.1.imp (@sub _) (@sub _), h.2⟩
  exact h.1.trans ((add_comm _ _).trans_le
    (add_le_add le_rfl (onDemand.2 F₀ sol hs b Built.onRequest U n B (h.2.2.1 n hn))))

open Classical Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme in
theorem coversFree (F b S) : RandomSet.Covers (form F b S) Iop.KeyLists.addr 4032 := by
  refine ⟨fun _ _ => rfl, fun h ⟨o, w, e⟩ ⟨⟨hreg, htaken⟩, hrel, hmem⟩ => ?_⟩
  dsimp only at hreg htaken hrel hmem
  have hl := htaken.1
  have hfit : S.fits h.salt (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hrel; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation F (o.claim F h.table) w := by
    have := hrel; simp only [form, if_pos hfit] at this; exact this
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hs, hc, hj, hm, h4⟩ := leaf_spec _ h.table o hl hr hp
  refine ⟨mem_image.2 ⟨j, hj, rfl⟩, ?_⟩
  refine card_image_le.trans (card_image_le.trans (h4.2.2.2.trans ?_))
  have : 2 ^ (Mod.Indices.classOf o.list.length).ln ≤ 2 ^ 12 :=
    Nat.pow_le_pow_right two_pos (Mod.Indices.class_all.1 _ (short hl)).2.1
  show 2 ^ _ - 64 ≤ 4032
  omega

theorem setOnDemand : SetOnDemand := by
  intro F₀ sol b U n coin B hs hh h0 h1
  have he : (Outer.system (Iop.Mod.Scheme.closedForm F₀ sol)).Extracts Outer.error := Outer.extractsClosed.2 _ sol hs
  generalize Iop.Mod.Scheme.closedForm F₀ sol = F at B hh he ⊢
  exact (RandomSet.latticesOnDemand (Γ := mldsa65 Fips204.real b) (U := U) _ coin).1 (form F b Built.onRequest) named B 4032
    n Outer.error (onDemand.1 F b Built.onRequest) (coversFree F b _) ((Lazy.paidOnce _ _ U (Lazy.streams Addr) named B).2 _ he)
    hh h0 h1
end Aggregate.Built.Proof
