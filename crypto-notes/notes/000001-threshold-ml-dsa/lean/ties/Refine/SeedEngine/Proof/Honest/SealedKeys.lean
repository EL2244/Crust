import Refine.SeedEngine.Statement.HonestSealed
import Refine.SeedEngine.Proof.Honest.Keys
import Refine.SeedEngine.Proof.Sealed.Form
/-! # A sealed set-up, attach and load give sealed keys that agree -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Sealed
open Common (Bytes)

/-- The stored form fixes the marks. -/
theorem marks_of_form {k k' : keys.Keys} (h : Seal.Sealed k) (h' : Seal.Sealed k') (c : Seal.form k = Seal.form k') :
    bareKeys k = bareKeys k' ∧ markOf k = markOf k' := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h.2
  obtain ⟨s', e'⟩ := Option.isSome_iff_exists.1 h'.2
  have lm := marked h.1.fit.by h.1.marks.1 e
  have lm' := marked h'.1.fit.by h'.1.marks.1 e'
  obtain ⟨b, -, c3, -⟩ := form_bare h h' e e' c
  have j : k.me.val = k'.me.val := congrArg (·.me.val) b
  have len : ∀ (s : sealed.Hedge) j, ∀ x ∈ (s.marks.val.map (bytes ·.val)).eraseIdx j, x.length = 64 := fun s j x hx => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_eraseIdx hx); simp
  have c3 := flatten_inj (by norm_num) (len _ _) (len _ _) c3
  have lp : k.me.val < (s.marks.val.map (bytes ·.val)).length := by simpa [lm] using h.1.fit.me
  have lp' : k.me.val < (s'.marks.val.map (bytes ·.val)).length := by simpa [lm', j] using h'.1.fit.me
  have own := (h.1.marks.2 h.2).trans (h'.1.marks.2 h'.2).symm
  rw [markOf, markOf, e, e', ← j, Option.elim_some, Option.elim_some, getElem!_pos (s.marks.val.map (bytes ·.val)) _ lp,
    getElem!_pos (s'.marks.val.map (bytes ·.val)) _ lp'] at own
  refine ⟨b, funext fun l => ?_⟩
  rw [markOf, markOf, e, e', Option.elim_some, Option.elim_some, ← List.insertIdx_eraseIdx_getElem lp, ← List.insertIdx_eraseIdx_getElem lp',
    c3, own, ← j]

theorem agreesSealed_holds : AgreesSealed := by
  refine fun t k hk => ⟨fun l ⟨sid, g, e, H⟩ C => ?_, fun d s h => ?_, fun setup seed k' A e => ?_⟩
  · obtain rfl := Except.ok.inj e
    have C (j) (hj : j < t.n.val) : Carries (k j) (g j) := by
      have := C j (by simpa using hj)
      rwa [List.getElem_map, List.getElem_range] at this
    obtain ⟨setup, seed, A⟩ := agree_stocked (t := t) (k := fun j => bareKeys (k j)) (sid := sid) (g := fun j => { g j with mark := fun _ => [] })
      (fun j hj => let c := C j hj; ⟨⟨c.bare, c.terms, c.me, c.sid, c.pairs, c.keys, c.run, marked_of_plain rfl, fun _ _ => rfl⟩, rfl⟩)
      fun j hj => ⟨(H j hj).1, (H j hj).2.1, (H j hj).2.2.1, fun l hl => ⟨((H j hj).2.2.2 l hl).1, ((H j hj).2.2.2 l hl).2.2⟩⟩
    refine ⟨setup, seed, hk, A, fun j hj l hl ne => ?_⟩
    rw [(C j hj).marks.2 l (by rw [Stock.n, (H j hj).1]; exact hl), (C l hl).marks.2 j (by rw [Stock.n, (H l hl).1]; exact hj)]
    exact ((H j hj).2.2.2 l (Setup.mem_others.2 ⟨hl, ne⟩)).2.1
  · obtain ⟨setup, seed, A⟩ := agree_dealt (k := fun j => bareKeys (k j)) fun j hj => (h j hj).1
    exact ⟨setup, seed, hk, A, fun j hj l hl _ => ((h j hj).2 l hl).trans ((h l hl).2 j hj).symm⟩
  · have m (j) (hj : j < t.n.val) := marks_of_form (hk j hj) (A.sealed j hj) (e j hj)
    obtain ⟨cover, hc⟩ := A.bare.covers
    refine ⟨hk, ⟨fun j hj => (m j hj).1 ▸ A.bare.fit j hj, fun j hj l hl ne => ?_, fun j hj => (m j hj).1 ▸ A.bare.seeds j hj,
      cover, fun j hj => (m j hj).1 ▸ hc j hj⟩, fun j hj l hl ne => ?_⟩
    · rw [(m j hj).1, (m l hl).1]; exact A.bare.pairs j hj l hl ne
    · rw [(m j hj).2, (m l hl).2]; exact A.marks j hj l hl ne

end Refine.SeedEngine.Batch.Proof
