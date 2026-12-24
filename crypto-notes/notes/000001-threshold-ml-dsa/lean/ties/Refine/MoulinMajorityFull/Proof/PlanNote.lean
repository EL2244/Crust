import Refine.MoulinMajorityFull.Proof.Identify
import Refine.MoulinMajorityFull.Proof.PlanNoteMap
import Refine.MoulinMajorityFull.Proof.PlanSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset moulin_majority_full
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

def noteTail (ρ : ℕ) (p q : Selector G) (S : List (Party G)) (y : Finding G) : Selector G :=
  let j := y.misfit.elim (q.blamed, none) fun x => blameByDecoding ρ p S x (S.length + 1) q.blamed
  let p' := { q with blamed := j.1 }
  match j.2 with
  | none => p'
  | some v => if p.blamed.length < j.1.length then p' else
    match if p.wide then none else decode ρ v S with
    | some c => { p' with suspects := p.suspects ++ off ρ v c S }
    | none => if p.wide then { p' with stuck := p'.queue = [], queue := p'.queue.tail } else { p' with wide := true, suspects := [] }
theorem note_eq (p : Selector G) (S : List (Party G)) (y : Finding G) {pairs named queue}
    (h1 : y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes = pairs)
    (h2 : p.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < pairs.countP (i ∈ ·)).toFinset \ p.blamed.toFinset).sort (· ≤ ·) = named)
    (h3 : p.queue.filter (· ∉ y.silent) ++ y.silent = queue) :
    p.note ρ S y = noteTail ρ p { p with failed := true, disputes := pairs, blamed := named, queue := queue } S y := by
  subst h1 h2 h3; rfl
theorem identify_value (p : Selector G) (S : List (Party G)) (x : Party G → Vals) : ∀ k named v, (blameByDecoding ρ p S x k named).2 = some v →
    ∀ c, off ρ v c S ≠ []
  | 0, _, _, h, _ => by simp [blameByDecoding] at h
  | k + 1, named, v, h, c => by
    have key : misfitValue ρ x (S.filter (· ∉ named)) = some v → off ρ v c S ≠ [] := fun hm e =>
      off_ne_nil (misfitValue_spec hm) c (List.eq_nil_of_subset_nil (e ▸ (List.filter_sublist.filter _).subset))
    unfold blameByDecoding at h
    dsimp only at h
    cases hm : misfitValue ρ x (S.filter (· ∉ named)) with
    | none => rw [hm] at h; cases h
    | some w =>
      rw [hm] at h
      simp only [Option.elim] at h
      split at h
      · split_ifs at h
        · cases h; exact key hm
        · exact identify_value p S x k _ v h c
      · cases h; exact key hm

theorem note_spec (Φ : Fields) (G : Setup) (ρ n t : ℕ) (σ : ℕ → Party G) (tries : ℕ) (P : plan.Plan) (a₀ : List (Party G)) (S : List U8) (y : plan.Finding)
    (Y : Finding G) (R : Committee G ρ n t σ) (hs : Sound n t tries P) (_ : Indexed n S) (hc : ∀ s ∈ S, s ∉ P.suspects.val)
    (hy : Stands ρ σ n S y Y) : plan.Plan.note P y ⦃ P' => Sound n t tries P' ∧
      selector σ P' a₀ = (selector σ P a₀).note ρ (partiesOf σ S) Y ∧ P'.bounded = P.bounded ⦄ := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := hs.sizes
  have hz := hs.sizes
  have two : Two n y.pairs.val := hy.pairs.2
  obtain ⟨j1, j2, -⟩ := joined_sound hs.pairs.1 hs.pairs.2 two
  have l1 := hs.named.1.length_le hs.named.2
  have l2 := hs.queue.1.length_le hs.queue.2
  have l3 := hy.silent.2.1.length_le hy.silent.2.2
  have l4 := hs.suspects.1.length_le hs.suspects.2
  unfold plan.Plan.note
  refine spec_bind (pair_spec { P with failed := true } y.pairs.deref (z1 ▸ z8) (z1 ▸ hs.pairs.1) hs.pairs.2 (by simpa [z1] using two)) ?_
  rintro _ ⟨v, rfl, hv⟩
  refine spec_bind (name_spec _ y.cheaters.deref (z1 ▸ z8) (by dsimp only; omega)) ?_
  rintro _ ⟨w, L, rfl, hw, hL⟩
  refine spec_bind (silence_spec _ y.silent.deref (by rw [deref_val]; dsimp only; omega) (by simpa [z1] using hy.silent.2.1)) ?_
  rintro _ ⟨u, rfl, hu⟩
  simp only [deref_val] at hv hw hL hu
  rw [z1] at hL
  rw [← hv] at j1 j2
  have hf : P.f.val = G.f ρ := by rw [z3, R.f_eq]
  have n1 : Indexed n w.val := fun s h => (List.mem_append.1 (hw ▸ h)).elim (hs.named.1 s) (hL.indexed s)
  have n2 : w.val.Nodup := hw ▸ hL.nodup hs.named.2
  have q1 : Indexed n u.val := fun s h => (List.mem_append.1 (hu ▸ h)).elim (fun x => hs.queue.1 s (List.mem_of_mem_filter x)) (hy.silent.2.1 s)
  have q2 : u.val.Nodup := hu ▸ List.nodup_append.2 ⟨hs.queue.2.filter _, hy.silent.2.2, fun a ha b hb e => by
    have := (List.mem_filter.1 ha).2; simp [e, hb] at this⟩
  have few : ∀ s : U8, s ∉ w.val → meet v.val s ≤ (t - 1) / 2 := fun s h => z3 ▸ hL.few j1 (hw ▸ h)
  rw [note_eq (selector σ P a₀) (partiesOf σ S) Y (pairs := pairsOf σ v.val) (named := partiesOf σ w.val) (queue := partiesOf σ u.val)
    (by rw [hy.pairs.1, hv]; exact R.joined_up hs.pairs.1 hs.pairs.2 two)
    (by rw [hy.names.1, hw, partiesOf_append, ← R.named_up hL hf j1 hy.names.2 hs.named.1]; rfl)
    (by rw [hy.silent.1, hu, partiesOf_append]; exact congrArg (· ++ _) (R.unlisted_up hs.queue.1 hy.silent.2.1))]
  have hm := hy.misfit
  rcases e1 : y.misfit with _ | m <;> rcases e2 : Y.misfit with _ | x <;> rw [e1, e2] at hm <;> try exact hm.elim
  · exact (spec_ok _).2 ⟨⟨hz, ⟨n1, n2⟩, ⟨q1, q2⟩, hs.suspects, ⟨j1, j2⟩, hs.matched, few⟩, by simp only [noteTail, e2]; rfl, rfl⟩
  obtain ⟨rfl, hF, hR⟩ := hm
  refine spec_bind (identify_spec Φ m x w.deref P.matched.deref _ (selector σ P a₀) R hF hR (by simpa using n1) (by simpa using n2)
    (by simpa using hs.matched.1) (by simpa using hs.matched.2) (by simp [selector])) ?_
  rintro d ⟨⟨d1, d2, d3, d4, d5⟩, d6, d7, d8, d9⟩
  simp only [deref_val] at d1 d2 d3 d6
  have n3 : Indexed n (w.val ++ d.cheaters.val) := fun s h => (List.mem_append.1 h).elim (n1 s) (d4 s)
  have l5 := n3.length_le d6
  have l6 := d5.length_le d8
  rw [List.length_append] at l5
  refine spec_bind (extend8 w d.cheaters.deref (by rw [deref_val]; clear * - l5 z8; scalar_tac)) fun a ha => ?_
  rw [deref_val] at ha
  have few' : ∀ s : U8, s ∉ a.val → meet v.val s ≤ (t - 1) / 2 := fun s h => few s fun x => h (ha ▸ List.mem_append_left _ x)
  have n4 : Indexed n a.val ∧ a.val.Nodup := ha ▸ ⟨n3, d6⟩
  have hval := identify_value (ρ := ρ) (selector σ P a₀) (partiesOf σ m.parties.val) x ((partiesOf σ m.parties.val).length + 1) (partiesOf σ w.val)
  simp only [noteTail, e2, Option.elim]
  rw [← d1, ← ha]
  generalize (blameByDecoding ρ (selector σ P a₀) (partiesOf σ m.parties.val) x ((partiesOf σ m.parties.val).length + 1) (partiesOf σ w.val)).2 = o at d2 d3 hval
  have plain := fun (k : Bool) => Sound.mk (n := n) (t := t) (attempts := tries)
    (P := { P with failed := true, pairs := v, identified := a, queue := u, stuck := k }) hz n4 ⟨q1, q2⟩ hs.suspects ⟨j1, j2⟩ hs.matched few'
  rcases o with _ | val
  · rw [if_neg (by simp [d2])]
    exact (spec_ok _).2 ⟨plain _, rfl, rfl⟩
  rw [if_pos (by simp [d2])]
  have hlen : (selector σ P a₀).blamed.length < (partiesOf σ a.val).length ↔ a.len > P.identified.len := by simp [selector]
  simp only [hlen]
  split_ifs with h1 h2 h3 h3
  · exact (spec_ok _).2 ⟨plain _, rfl, rfl⟩
  · have : d.suspects.val = [] := by simpa [h2] using d3
    step as ⟨b, hb⟩
    rw [if_pos (by simp [hb, this])]
    step as ⟨c, hc'⟩
    split_ifs with h4
    · have : u.val = [] := by simpa [hc'] using h4
      exact (spec_ok _).2 ⟨plain _, by simp [selector, this], rfl⟩
    · have hne : u.val ≠ [] := by simpa [hc'] using h4
      have := List.length_pos_of_ne_nil hne
      step as ⟨s, h5⟩
      step as ⟨u1, h6⟩
      have e : u1.val = u.val.tail := by rw [← List.drop_one, ← h5, h6]
      exact ⟨⟨hz, n4, ⟨fun s h => q1 s (List.mem_of_mem_tail (e ▸ h)), e ▸ q2.sublist (List.tail_sublist _)⟩, hs.suspects, ⟨j1, j2⟩,
        hs.matched, few'⟩, by simp [selector, e, hne, partiesOf]⟩
  · exact absurd h2 h3
  · exact absurd h3 h2
  · have hn : d.cheaters.val = [] := by
      have : ¬ P.identified.val.length < a.val.length := by simpa using h1
      rw [ha, hw] at this
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [if_pos ⟨by simp [h2], hn⟩, Option.bind_some] at d3
    step as ⟨b, hb⟩
    cases hd : decode ρ val (partiesOf σ m.parties.val) with
    | none =>
      have : d.suspects.val = [] := by simpa [hd] using d3
      rw [if_pos (by simp [hb, this])]
      exact (spec_ok _).2 ⟨⟨hz, n4, ⟨q1, q2⟩, by simp [Indexed], ⟨j1, j2⟩, hs.matched, few'⟩, rfl, rfl⟩
    | some c =>
      rw [hd, Option.map_some, Option.getD_some] at d3
      have : d.suspects.val ≠ [] := fun e => hval val rfl c (by rw [← d3, e]; rfl)
      rw [if_neg (by simp [hb, this])]
      refine spec_bind (extend8 P.suspects d.suspects.deref (by rw [deref_val]; clear * - l4 l6 z8; scalar_tac)) fun s h5 => ?_
      rw [deref_val] at h5
      exact (spec_ok _).2 ⟨⟨hz, n4, ⟨q1, q2⟩, ⟨fun i h => (List.mem_append.1 (h5 ▸ h)).elim (hs.suspects.1 i) (d5 i),
        h5 ▸ List.nodup_append.2 ⟨hs.suspects.2, d8, fun i hi j hj e => hc j (d9 hj) (e ▸ hi)⟩⟩, ⟨j1, j2⟩, hs.matched, few'⟩,
        by simp only [selector, h5, partiesOf_append, d3], rfl⟩
end Refine.MoulinMajorityFull.Plan
