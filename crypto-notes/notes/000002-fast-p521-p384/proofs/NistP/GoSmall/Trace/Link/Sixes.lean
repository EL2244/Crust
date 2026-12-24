import NistP.GoSmall.Trace.Link.Vectors
/-! # The units of words384 -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
variable {F : Forms} {lanes : Bool} {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))}

theorem word_plain {u a l t} (e : wordTask u a l = some t) : ∀ x ∈ t.lanes, arithmetic x.2 ∧ ∀ y ∈ x.1 :: x.2.srcs, y.cls = 1 ∧ y.cells.length = 6 := by
  unfold wordTask at e
  split at e <;> simp only [reduceCtorEq] at e <;> split_ifs at e <;> cases e <;> intro x hx <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx <;> refine ⟨rfl, ?_⟩ <;>
    first | (simp [Elem.srcs, sixAt]; done) | (
      obtain ⟨_, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hi)
      simp only [List.forall_mem_cons, Elem.srcs, List.forall_mem_append, List.forall_mem_map, ← e]; simp [sixAt])

theorem value_congr {p D ι} {ν ν' : Src → ZMod p} {e : Elem} (a : arithmetic e) (k : ∀ s ∈ e.srcs, ν s = ν' s) : e.value D ι ν = e.value D ι ν' := by
  cases e <;> first | cases a | skip
  all_goals simp only [Elem.srcs, List.forall_mem_cons, List.forall_mem_append] at k
  all_goals simp only [Elem.value]
  all_goals first | rw [k.1, k.2.1] | rw [List.map_congr_left k.1, List.map_congr_left k.2] | rw [List.map_congr_left k]

theorem six_words (h : Pair C F) (h1 : F.heaviest = 1) : F.words = 6 := by rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩; exacts [rfl, nomatch h1]
theorem rep_six (_ : Pair C F) (h1 : F.heaviest = 1) {x v} : rep F C.p 1 x v ↔ Residue C.p x v := by
  rw [rep_whole (by decide)]; simp [whole, Bounded, radix, h1, Residue]

theorem meets_six {k : Call} {x} {t : Task} (n1 : k.name ∉ F.vec.names) (n2 : k.name ∈ wordUnits) (n0 : k.count = 0) (h1 : F.heaviest = 1) (e1 : wordCall k.args = some x) (ht : wordTask k.name x.2.1 x.2.2 = some t)
    (B : Behaves Φ k ⟨.six k.name x.2.1 x.2.2, [.cells (t.sources.map (x.1 + ·))], t.lanes.map (·.1.cells.map (x.1 + ·)), 0, t.junk.map (x.1 + ·)⟩) : Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  refine meets_cells n0 B fun known a ι ν s e b => ?_
  generalize hσ : (x.1 + ·) = σ at *
  obtain rfl : a = t.act σ := by
    have c : k.args.any (· matches .cell _ | .cells ..) := by
      unfold wordCall at e1
      match k.args, e1 with
      | .cell _ :: _, _ => rfl
      | [], e | .cells .. :: _, e | .dat _ :: _, e | .const _ :: _, e | .int _ :: _, e | .items _ :: _, e | .tab .. :: _, e => cases e
    have u : F.units known k = some (t.act σ) := by rw [Forms.units, if_pos ⟨n2, n1, h1⟩, e1, Option.bind_some, ht, hσ]; rfl
    have P : ∀ n ∈ wordUnits, parts n = [n] ∧ n ≠ "element384" ∧ n ≠ "scanThree" ∧ n ≠ "lent" := by decide +kernel
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩; swap; · cases h1
    simp only [Forms.act, P _ n2, forms384, List.headD_cons, List.getD_cons_succ, List.getD_nil, String.reduceAppend, String.reduceEq, if_false] at e
    exact Option.some.inj (((if_pos (by exact c)).symm.trans e).symm.trans u)
  have pl := word_plain ht
  refine ⟨rfl, trivial, fun m r => ⟨List.forall_mem_map.2 fun z hz => ?_, fun i h1 h2 q => ?_⟩⟩
  · obtain ⟨m0, m1, e0, e1, does⟩ := r t ht ⟨s.mem ∘ σ, by simp [In.read]⟩
    have e0 : ∀ i ∈ t.sources, s.mem (σ i) = m0 i := by simpa [In.read] using e0
    have e1 : ∀ x ∈ t.lanes, (x.1.cells.map σ).map m = x.1.cells.map m1 := by simpa [Function.comp_def] using e1
    have := does (fun x => ν (x.moved σ)) (fun y hy => ?_) z hz
    · rw [← e1 z hz, ← value_moved ν (pl z hz).1] at this
      exact ((pl z hz).2 _ List.mem_cons_self).1 ▸ (rep_six h h1).2 this
    · obtain ⟨z, hz, hy'⟩ := List.mem_flatMap.1 hy
      have := b.srcs (y.moved σ) (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hz, srcs_moved .. ▸ List.mem_map_of_mem hy'⟩))
      replace := (rep_six h h1).1 (((pl z hz).2 _ (List.mem_cons_of_mem _ hy')).1 ▸ this)
      rwa [show (y.moved σ).cells.map s.mem = y.cells.map m0 by
        simp only [Src.moved, List.map_map]; exact List.map_congr_left fun i hi => e0 i (List.mem_flatMap.2 ⟨y, hy, hi⟩)] at this
  · rcases q with q | q
    · exact absurd q h1
    · obtain ⟨_, a, q⟩ := List.mem_flatten.1 q
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 a
      exact absurd q (h2 _ (List.mem_map_of_mem hx))

end NistP.GoSmall.Trace.Link
