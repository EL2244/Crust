import Graupel.Resets.Keys.Witness.Base
/-! # The runs after a fixed choice and change -/
noncomputable section
namespace Graupel.Resets.After.Control
open Classical Finset Function Common Graupel.Control
open Graupel.Resets.Control (unsigned plays_twins altered_ne plays_request)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {g : (z : Oracle) → z.Ans}
  {r : Rule E} {κ : Keys} {w : World E} {msg : Bytes}

theorem Late.answered (h : Late F C r) (u : r κ w msg) : w.Signed F C .answered msg := by
  rcases h with rfl | ⟨test, rfl⟩
  · exact u
  · obtain ⟨q, y, a, b, all⟩ := u
    exact ⟨q, y, a, b, fun j m => (all j m).imp fun _ v => ⟨v.1, v.2.1, v.2.2.imp fun _ e => e.1⟩⟩
theorem Counted.opened (h : Counted F C r) (u : r κ w msg) : w.Signed F C .opened msg := by
  rcases h with rfl | h
  · exact u
  · obtain ⟨q, y, a, b, all⟩ := h.answered u
    exact ⟨q, y, a, b, fun j m => (all j m).imp fun _ v => ⟨v.1, v.2.1, v.2.2.imp fun _ e => e.1⟩⟩
/-- On a message that does not count as signed, the forger wins exactly within the budget and the caps. -/
theorem sure_goal (o : ∃ s, Opens w.table.pk s) (h : ¬ r κ w msg) {P : Prop} (e : w.Within C ↔ P) :
    Sure g (goal C r κ (msg, (forged T N g w.table.pk msg).sig) w) (· ↔ P) :=
  sure_map.2 ((forged_accepted (T := T) (N := N) o).mono fun a (v : a) => by simp [e, h, v])
theorem breaks (T N : ℕ) {pk} {s : World E × Unit} : Sure g ((Resets.Control.breaker pk msg).serve (Resets.Control.host F C) s)
    (· = ((msg, (forged T N g pk msg).sig), s)) := Resets.Control.plays_breaker ..
theorem serve_probe (c c' d d' x) : (probe S c c' d d' x).serve (host S F T N C) (⟨false, false, κ, w⟩, ()) =
    sample (S.draw c κ) >>= fun z => (fun r => ((.refused, .refused, none, r.1), ⟨true, true, d.moved (withParts κ z), r.2.1⟩, ())) <$>
      Resets.Control.host F C (.start x) (changed F T N C d (withParts κ z) w, ()) :=
  congrArg (Prog.draw _) (funext fun z => Tamper.bm
    (fun r : Output × World E × Unit => (r.1, (⟨true, true, d.moved (withParts κ z), r.2.1⟩ : Play E), ()))
    (Resets.Control.host F C (.start x) (changed F T N C d (withParts κ z) w, ()))
    fun r => pure ((Output.refused, Output.refused, (none : Option Bodies), r.1), r.2))
theorem served : Served := fun S E F T N C c c' d d' x out m room most => chance_one _ fun g => by
  rw [opening_eq]
  refine sure_bind.2 (sure_skip fun κ => sure_skip fun a => sure_skip fun K => sure_pure.2 (sure_bind.2 ?_))
  refine (congrArg (Sure g · _) (serve_probe c c' d d' x)).mpr fun z drawn => ?_
  let D := after F T N C d (withParts κ z) (Tamper.Control.dealt F T N κ a K)
  have one : Sure g (Resets.Control.host F C (.start x) (world E T N D, ())) fun y => ∃ o u, y = (.coinCommitment u, ⟨D.table, D.state E T N,
      [⟨x, (D.state E T N x.party).put 0 (.coinCommitted x.task x.string (F.hash (.task D.handle x.task)) o u), []⟩]⟩, ()) := by
    simp only [hosting, if_neg out, begin]
    erw [if_pos ⟨m, room, most⟩]
    exact ⟨_, _, congrArg (_, ·, ()) (if_neg (by nofun))⟩
  rw [← changed_world] at one
  refine sure_map.2 (one.mono ?_)
  rintro _ ⟨o, u, rfl⟩
  refine ⟨rfl, rfl, rfl, ⟨z, drawn, rfl⟩, rfl, _, rfl, rfl, rfl, rfl, rfl, fun k n => if_neg ?_, fun k n => if_pos ?_, o, u, rfl, rfl⟩ <;>
    rcases le_total x.party k with h | h <;> simp [h, n, out]
theorem won : Won := fun S E F T N C c d msg =>
  ⟨fun y => few_around c d _ (fun t => (Resets.Control.won E F T N C msg).1 (t, y.2)) _, fun r k =>
    (forge_around c d _ r True fun _ D _ o => (breaks T N).mono (by
      rintro _ rfl
      refine sure_goal (w := world E T N D) o (fun u => unsigned (fun _ m => (List.not_mem_nil m).elim) (k.opened u))
        (iff_true_intro ⟨fun t L j => ?_, by simp [World.blocks], by simp [World.attempts]⟩)
      obtain ⟨k, m⟩ := j.1
      obtain ⟨_, _, n, -⟩ := j.2 k m
      cases n)).trans (if_pos trivial)⟩
theorem copies : Copies := fun S E F T N C c d t i j z z' both msg n two room most => by
  have other {L : ByParty Digest} (a : (L i).isSome) : L = (if both then Resets.Control.altered L j else L) ↔ ¬ both := by
    cases both <;> simp [altered_ne n a]
  refine ⟨reach_around c d _ (P := fun w => (∃ L, w.Joined C t L) ∧ Resets.Control.Hit w ⟨i, z, t⟩ ∧
    (Resets.Control.Hit w ⟨j, z', t⟩ ↔ both) ∧ (w.Budget C ↔ ¬ both)) fun _ D => (plays_twins D n two room most).mono ?_,
    fun y => few_around c d _ (fun t' => (Resets.Control.copies E F T N C t i j z z' both msg n two room most).2.1 (t', y.2)) _,
    fun r k => (forge_around c d _ r (¬ both) fun _ D _ o => sure_serve_bind.2 ((plays_twins D n two room most).mono ?_)).trans
      (by cases both <;> simp)⟩
  · rintro _ ⟨-, L, a, b, h⟩
    exact ⟨⟨L, h.joined two⟩, (h.hit n).1.2 (altered_ne n.symm b), (h.hit n).2.trans (by simp [other a]),
      (h.budget n two (altered_ne n.symm b)).trans (other a)⟩
  · rintro u ⟨e, L, a, b, h⟩
    refine (breaks T N).mono ?_
    rintro _ rfl
    rw [← e] at o ⊢
    exact sure_goal o (fun v => unsigned h.unsigned (k.opened v))
      ((and_iff_left h.caps).trans ((h.budget n two (altered_ne n.symm b)).trans (other a)))
theorem counts : Counts := fun S E F T N C c d t z I msg any many good some has pass => by
  refine ⟨(forge_around c d _ _ False fun _ D _ _ => plays_request many good any (fun _ => pass ..) some has subset_rfl
      fun w P rid view _ sh _ yes _ => (breaks T N).mono ?_).trans (if_neg id),
    fun j m => (forge_around c d _ _ True fun _ D _ o => plays_request many good any (fun _ => pass ..) some has (erase_subset ..)
      fun w P _ _ _ sh ok _ no => (breaks T N).mono ?_).trans (if_pos trivial),
    fun r k => (forge_around c d _ r True fun _ D _ o => plays_request many good any (fun _ => pass ..) some has subset_rfl
      fun w P _ _ _ sh ok _ no => (breaks T N).mono ?_).trans (if_pos trivial)⟩
  · rintro _ rfl
    exact sure_map.2 (sure_all _ fun _ => iff_false_intro fun a => a.2.1 ⟨⟨t.signers, rid, I, msg⟩, _, rfl,
      any.imp fun j m => mem_sdiff.2 ⟨m, (good j m).2⟩,
      fun j m => ⟨P j, sh.mem.2 ⟨j, (mem_sdiff.1 m).1, rfl⟩, sh.party j, 1, yes j (mem_sdiff.1 m).1⟩⟩)
  · rintro _ rfl
    rw [← sh.table] at o ⊢
    refine sure_goal o ?_ (iff_true_intro ok)
    rintro ⟨q, y, -, ⟨i, n⟩, all⟩
    have seen {i} (n : i ∈ q.signers \ C) : q.signers = t.signers ∧ i ∈ t.signers.erase j := by
      obtain ⟨p, a, b, r, e, u, -, v, -⟩ := all i n
      obtain ⟨k, a', rfl⟩ := sh.mem.1 a
      rw [← b, sh.party k]
      exact (no k a' e u).2 _ _ _ _ v
    exact notMem_erase _ _ (seen (mem_sdiff.2 ⟨(seen n).1 ▸ m, (good j m).2⟩)).2
  · rintro _ rfl
    rw [← sh.table] at o ⊢
    refine sure_goal o (fun v => ?_) (iff_true_intro ok)
    obtain ⟨q, y, -, ⟨j, m⟩, all⟩ := k.answered v
    obtain ⟨p, n, -, _, a⟩ := all j m
    obtain ⟨i, n', rfl⟩ := sh.mem.1 n
    obtain ⟨e, u, -, v, -⟩ := a.2.2.1
    exact (no i n' e u).1 _ v
end Graupel.Resets.After.Control
