import Refine.MoulinHelped.Proof.Select.All
import MoulinHelped.Proof.Blame.Life
open MoulinHelped
/-! # A run with a dispute and a misfit -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset
variable {G : Setup} {ρ : ℕ} {σ : ℕ → Party G}

theorem stands_found {n t : ℕ} (R : Committee G ρ n t σ) {S : List U8} {y : select.Findings} (h1 : Indexed n y.cheaters.val)
    (h2 : ∀ p ∈ y.disputes.val, p.1.val ∈ Icc 1 n ∧ p.2.val ∈ Icc 1 n ∧ p.1 ≠ p.2) (h3 : Indexed n y.silent.val ∧ y.silent.val.Nodup)
    (h4 : ∀ m ∈ y.misfit, m.parties.val = S ∧ Formed n (G.f ρ) m) :
    Stands ρ σ n S y ⟨partiesOf σ y.cheaters.val, pairsOf σ y.disputes.val, partiesOf σ y.silent.val, y.misfit.map pointsOf⟩ := by
  refine ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩, ⟨rfl, h3⟩, ?_⟩
  cases h : y.misfit with
  | none => trivial
  | some m => exact ⟨(h4 m h).1, (h4 m h).2, reads_pointsOf R (h4 m h).2⟩
theorem fairOn {L K : Finset (Party G)} {S} {y : Finding G} (h : y.Fair ρ L K S) : y.FairOn ρ L K S S :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, nofun⟩, ⟨nofun, nofun, ⟨.nil, nofun⟩, h.1.2.2.2⟩, h.2⟩
theorem Lived.narrow {n t f : Usize} {L K m P linked k P' y Y P'' attempts} (h : Lived ρ σ n t f L K m P) (l : Linked σ n.val K linked)
    (e : select.Selector.pick P linked = ok (some k, P')) (g : Given n.val attempts P' k) (s : Stands ρ σ n.val k.parties.val y Y)
    (fr : Y.Fair ρ L K (partiesOf σ k.parties.val)) (e' : select.Selector.note P' y = ok P'') : Lived ρ σ n t f L K (m + 1) P'' :=
  .fails h l e (.inl rfl) s List.prefix_rfl (by rw [g.allowed.2.2.2]; split_ifs; exacts [List.prefix_rfl, List.take_prefix _ _]) (fairOn fr) e'
theorem lived_one {n t f : Usize} (R : Committee G ρ n.val t.val σ) (hf : f.val = G.f ρ) (h1 : t.val < n.val) (h2 : n.val - t.val ≤ 12) :
    ∃ K P, K ⊆ G.members ρ ∧ #K + t.val ≤ n.val ∧ Lived ρ σ n t f ∅ K 1 P := by
  have hne : G.members ρ ≠ ∅ := ne_empty_of_mem (R.mem_on (mem_Icc.2 ⟨le_rfl, R.pos⟩))
  have ht := R.f_le
  have hn := (R.ok.1 (σ n.val)).2
  rw [R.point _ (mem_Icc.2 ⟨R.pos, le_rfl⟩)] at hn
  obtain ⟨P, e0, s0, p0, -⟩ := spec_imp_exists (plan_meets.new G σ n t f 4#usize (by omega) h1.le hn (by omega))
  obtain ⟨m, -, hm⟩ := spec_imp_exists (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
  obtain ⟨v, -, hv⟩ := spec_imp_exists (plan_take_loop_spec m 0#u128 (by simp at hm; omega) (by simp at hm; omega))
  have hv' (s) : s ∈ nums v.val ↔ s ∈ Icc 1 n.val := by rw [hv]; simp at hm; simp [hm]
  have hl (K) : Linked σ n.val K v.deref := by
    rw [Linked, deref_val]
    exact ⟨fun s hs => mem_Icc.1 ((hv' _).1 (List.mem_map_of_mem hs)), fun s hs x => absurd ((hv' s).2 hs) x⟩
  obtain ⟨⟨o, P1⟩, e1, h3⟩ := spec_imp_exists ((bounded_of plan_meets G ρ σ n t f ∅ ∅ 0 P R hf subset_rfl (empty_subset _) (by simp)
    (by simpa using h1.le) (.start e0)).2.2 _ (hl ∅))
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (h3.resolve_right fun x => by have := x.2.1; omega)
  obtain ⟨s1, g, -, _, p', z, -, l1, -, l2, l3, -⟩ := pick_life plan_meets (L := ∅) R (hf ▸ s0) .start (by rw [p0]; rfl) (hl ∅) e1
  have hk := pick_size (life_inv R.ok (by simp) (life_univ l1)) (l2 (l3 _ rfl).1)
  obtain ⟨s, hs⟩ : ∃ s, s ∈ k.parties.val := List.exists_mem_of_ne_nil _ fun x => by simp [x, R.t] at hk; omega
  obtain ⟨w, -, hw⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) s (by clear * -; simp; scalar_tac))
  have hw' : w.val = [s] := by simpa using hw
  have st := stands_found R (S := k.parties.val) (y := ⟨.new _, .new _, w, none⟩) (by simp [Indexed]) (by simp)
    (by simpa [hw', Indexed] using (g k rfl).indexed s hs) (by simp)
  obtain ⟨P2, e2, -⟩ := spec_imp_exists (plan_meets.note G ρ _ _ σ _ P1 [] _ _ _ R s1 (g k rfl).indexed (g k rfl).clear st)
  refine ⟨{σ s.val}, P2, singleton_subset_iff.2 (R.mem_on ((g k rfl).indexed.mem hs)), by simp; omega,
    Lived.narrow (.start e0) (hl _) e1 (g k rfl) st ⟨⟨by simp, by simp, ?_, by simp⟩, by simp [Finding.Nonempty, hw']⟩ e2⟩
  simpa [hw', partiesOf] using ⟨s, hs, rfl⟩
end Refine.Helped.Plan
