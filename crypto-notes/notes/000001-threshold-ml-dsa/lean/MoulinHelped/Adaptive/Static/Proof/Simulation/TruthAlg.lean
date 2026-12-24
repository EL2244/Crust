-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.TruthAlg`.
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTag
import MoulinHelped.Adaptive.Static.Proof.Simulation.Shape
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {L : OutputShares → Vals} {E : Party G → OutputShares} {l : Party G → Vals} {c : ℕ → Vals}

def coreOf (s : Finset (Party G)) (f : ℕ) : Finset (Party G) := (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset
theorem total_eq (s : Finset (Party G)) (f : ℕ) (v : Party G → OutputShares) : secretOf s f v = through G.point (coreOf s f) v 0 := rfl
theorem coreOf_subset (s : Finset (Party G)) (f : ℕ) : coreOf s f ⊆ s \ G.corrupt := fun _ h =>
  (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem coreOf_card {s : Finset (Party G)} {f : ℕ} (h : f + 1 ≤ #(s \ G.corrupt)) : #(coreOf s f) = f + 1 := by
  rw [coreOf, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
  omega
theorem honest_more (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : t.f + 1 ≤ #(t.parties \ G.corrupt) := by
  have := f_bounds hG ht hn; have := corrupt_le hG ht; have := card_sdiff_add_card_inter t.parties G.corrupt; omega
theorem old_injOn (hG : G.Ok) (ht : t.Ok) : Set.InjOn G.point t.parties := (point_injOn hG t.committee).mono (old_subset ht)
theorem up_curve_zero {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  simp [curve, sum_range_succ']
theorem Lin.through (h : Lin L) (s : Finset (Party G)) (e : ℕ) :
    L (MoulinMajority.through G.point s E e) = MoulinMajority.through G.point s (fun j => L (E j)) e := by
  show IsLinearMap.mk' L h (∑ a ∈ s, _) = _
  rw [map_sum]; exact sum_congr rfl fun a _ => h.2 _ _
theorem curve_total (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (h : Lin L) (e : ∀ j ∈ t.parties \ G.corrupt, L (E j) = curve t.f c (G.point j)) :
    c 0 = L (secretOf t.parties t.f E) := by
  have sub := coreOf_subset t.parties t.f
  rw [total_eq, h.through, ← up_curve_zero t.f c, ← through_curve (x := G.point) (s := coreOf t.parties t.f)
    ((old_injOn hG ht).mono fun j hj => (mem_sdiff.1 (sub hj)).1) (fun a _ => (point_le hG a).2)
    (coreOf_card (honest_more hG ht hn)).ge]
  exact sum_congr rfl fun j hj => congrArg _ (e j (sub hj)).symm
theorem fit_total (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hf : fit G.point t.parties t.f l = some c) (h : Lin L)
    (e : ∀ j ∈ t.parties \ G.corrupt, l j = L (E j)) : c 0 = L (secretOf t.parties t.f E) :=
  curve_total hG ht hn h fun j hj => (e j hj).symm.trans (fit_spec hf j (mem_sdiff.1 hj).1)
theorem fit_rest (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hf : fit G.point t.parties t.f l = some c) (h : Lin L) (n : ℕ × ℕ) (y : Vals)
    (e : ∀ j ∈ t.parties \ G.corrupt, l j = cat (blocks t n) (codeword t.f y (G.point j)) (L (E j))) :
    restOf t n c = (cut n y, L (secretOf t.parties t.f E)) := by
  have m : ∀ j ∈ t.parties \ G.corrupt, L (E j) = curve t.f (fun k => skip (blocks t n) (c k)) (G.point j) := fun j hj => by
    rw [← skip_cat (blocks t n) (codeword t.f y (G.point j)) (L (E j)), ← e j hj, fit_spec hf j (mem_sdiff.1 hj).1]
    exact map_curve (skipL _) ..
  exact Prod.ext (spread_list (old_injOn hG ht) (fun a _ => (point_le hG a).2) hf sdiff_subset (honest_more hG ht hn) n y _
    fun j hj => by rw [e j hj, m j hj]; rfl).1 (curve_total hG ht hn h m)

theorem testers_roster (hG : G.Ok) (ht : t.Ok) : ∃ ρ, t.testers ⊆ G.members ρ ∧ t.degree true = G.f ρ ∧ G.f ρ + 1 ≤ #(t.testers \ G.corrupt) := by
  obtain ⟨ρ, h1, h2, -, h3, h4⟩ := seats_roster hG ht true (.inl rfl)
  rw [show (t.dealtTo true).toFinset = t.testers from seats_toFinset t true] at h1 h3 h4
  have := card_sdiff_add_card_inter t.testers G.corrupt
  exact ⟨ρ, h1, h2, by omega⟩
theorem aff_total (hG : G.Ok) (ht : t.Ok) {A : OutputShares → Vals} (h : Aff A L)
    (e : ∀ j ∈ t.testers \ G.corrupt, A (E j) = curve (t.degree true) c (G.point j)) : c 0 = A (secretOf t.testers (t.degree true) E) := by
  obtain ⟨ρ, sub', deg, more⟩ := testers_roster hG ht
  have sub := coreOf_subset t.testers (t.degree true)
  have inj : Set.InjOn G.point (coreOf t.testers (t.degree true)) := (point_injOn hG ρ).mono fun j hj => sub' (mem_sdiff.1 (sub hj)).1
  have card := (coreOf_card (deg ▸ more : t.degree true + 1 ≤ _)).ge
  have go (c : ℕ → Vals) := through_curve (x := G.point) inj (fun a _ => (point_le hG a).2) card c 0
  have e' (j) (hj : j ∈ coreOf t.testers (t.degree true)) : L (E j) =
      curve (t.degree true) (fun k => c k + if k = 0 then -A 0 else 0) (G.point j) := by
    have : curve (t.degree true) (fun k => c k + if k = 0 then -A 0 else 0) (G.point j) = curve (t.degree true) c (G.point j) + -A 0 := by
      simp [curve, sum_add_distrib]
    rw [this, ← e j (sub hj), h.2 (E j), add_neg_cancel_right]
  rw [h.2, total_eq, h.1.through, show through G.point _ (fun j => L (E j)) 0 = _ from
    (sum_congr rfl fun j hj => congrArg _ (e' j hj)).trans (go _), up_curve_zero, if_pos rfl, neg_add_cancel_right]

def upEntries {O : Type} (f : Outgoing G O) (r : Broadcast G) (p : Private G) : Party G → Vals := if f.spread then p.received false else r.list
theorem take_goes {a : OnlineRun G} {tags r p P} (h : a.take tags (fun _ => False) r p = some (.inr P)) :
    ∃ k ∈ a.wait, ∃ f b, a.log.head? = some (f, b) ∧ P = k r (upEntries f r p) ∧
      (f.lists → upEntries f r p a.party = b.entry a.party) ∧
      ∀ j ∈ f.echo \ G.corrupt, j ≠ a.party → ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = upEntries f r p j := by
  unfold Run.take at h
  cases hw : a.wait with
  | none => simp [hw] at h
  | some k =>
    cases hl : a.log.head? with
    | none => simp [hw, hl] at h
    | some y =>
      obtain ⟨f, b⟩ := y
      simp only [hw, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      rw [show (if f.spread then p.received false else r.list) = upEntries f r p from rfl] at h
      split_ifs at h with h1
      generalize hm : Finset.min (α := Party G) _ = o at h
      cases o with
      | coe j => cases h
      | top =>
        refine ⟨k, rfl, f, b, rfl, (Sum.inr.inj h).symm, fun hl => by_contra fun ne => h1 ⟨hl, ne⟩, fun j hj ne => ?_⟩
        have := filter_eq_empty_iff.1 (min_eq_top.1 hm) (mem_erase.2 ⟨ne, (mem_sdiff.1 hj).1⟩)
        by_contra no
        exact this (.inr ⟨(mem_sdiff.1 hj).2, .inr fun τ hτ x => no ⟨τ, hτ, x⟩⟩)
end MoulinHelped.Adaptive
