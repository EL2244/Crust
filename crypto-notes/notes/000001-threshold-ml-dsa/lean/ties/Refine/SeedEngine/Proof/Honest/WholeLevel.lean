import Refine.SeedEngine.Proof.Honest.WholeAfter
import Refine.SeedEngine.Proof.Honest.Forms
/-! # A round with a level -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator}

/-- A sharing over more holders than its degree fixes the value. -/
theorem shares_unique (h : OnFields P) {ring : Ring} {n s d : ℕ} {Y : ℕ → Vec} {v v' : Vec} (hd : d < (members (preparers P)).card)
    (a : Shares P ring n s (preparers P) d Y v) (b : Shares P ring n s (preparers P) d Y v') : v = v' := by
  have lt : ∀ j ∈ members (preparers P), j < P.terms.n.val := fun j hj => lt_of_member h.preparers_lt hj
  refine a.1.ext b.1 (fun i _ => ?_) (fun i _ => ?_) fun i _ => ?_
  · have e := fun a ha b hb => apartE h.terms (lt a ha) (lt b hb)
    exact ((a.2.2 i).1.interp e hd).symm.trans ((b.2.2 i).1.interp e hd)
  · have e := fun a ha b hb => apartF h.terms (lt a ha) (lt b hb)
    exact ((a.2.2 i).2.1.interp e hd).symm.trans ((b.2.2 i).2.1.interp e hd)
  · have e := fun a ha b hb => apartQ h.terms (lt a ha) (lt b hb)
    exact ((a.2.2 i).2.2.interp e hd).symm.trans ((b.2.2 i).2.2.interp e hd)

theorem there_left {a b : Vec} (h : (a.add b).There) : a.There := by
  rintro rfl
  exact h rfl

/-- With one slot, a wire that is not spread is shared in slot 0. -/
theorem shared_zero (h : OnFields P) (so : T.Sound P) (h1 : P.terms.slots.val = 1) {w : ℕ} {ring : Ring} {n : ℕ} (hw : IsWire P w ring n)
    (ns : ¬ Spread P w) : Shares P ring n 0 (preparers P) P.terms.f.val (T.points · w) (T.values w) := by
  have := so.shared w hw.1 ns
  have s : (node P w).slot.val = 0 := by have := (h.nodesF w hw.1).2.2.2.1; omega
  rwa [Table.Shares, hw.2.1, hw.2.2, s] at this

section Ring
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {f : Folds}

omit [CommRing R] in
/-- The factors of groups are shared wherever they are there. -/
theorem groups_on (h : OnFields P) (pl : Placed P) (so : T.Sound P) (hf : FoldsOk C P f) (h1 : P.terms.slots.val = 1) {l : ℕ} {y : ℕ → Mem}
    (cov : ∀ j ∈ members (preparers P), T.Covers j (y j) ∧ GroupsThere P f (y j) l) :
    GroupsOn C P f (preparers P) l (fun j => (y j).points) T.mem := by
  intro hw w hx
  obtain ⟨i, hi, p, hp, e⟩ := id hx
  have hi' := hf.small.subset hi
  rw [linesIn, List.mem_filter, List.mem_range] at hi'
  have ring : (line P i).ring = C.small := by simpa using hi'.2
  have mem : line P i ∈ P.lines.val := by rw [← line_eq hi'.1]; exact List.getElem_mem _
  have wm : w ∈ formWires (line P i).form := by
    simp only [formWires, List.mem_append, List.mem_flatMap]
    exact .inl ⟨p, hp, by simpa using e⟩
  have ok := (hf.lines i (List.mem_append_left _ hi)).2.2
  unfold RowOk at ok
  split at ok
  · next s es =>
    have wire := ok.2.2.1.2.2 w wm
    have ns := (pl.lines _ mem s es w (List.mem_append_left _ wm)).2
    rw [wire.2.2, ← ring]
    exact (shared_zero h so h1 wire ns).congr (fun j hj => ((cov j hj).1.points w ((cov j hj).2 hw w hx)).symm) rfl
  · rw [ok.2.2.1] at hp; cases hp

theorem level_step (ok : RunOk P) (pl : Placed P) (so : T.Sound P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y)
    (L : Sited C pt slot P) (hf : FoldsOk C P f) (hw : P.weighed.val ≤ done) {σ : ℕ → Side R}
    (tr : TrIn P T C pt slot f (level P f done) done σ) (hl : done - P.weighed.val < f.levels.val.length)
    (hands : ∀ j ∈ members (preparers P), GroupsThere P f (z j).mem (done - P.weighed.val) ∧ (P.parties.wide.val.testBit j →
      (z j).mem.handed (nats f.levels.val)[done - P.weighed.val]! = (σ j).values C f (z j).mem (done - P.weighed.val)))
    (there : ∀ j ∈ members (preparers P), GroupsThere P f (y j) (done - P.weighed.val) ∧ KeptThere P f (y j) (done - P.weighed.val))
    (t : Tape) (i : ℕ) (res : ℕ → Side R × ℕ)
    (e : ∀ j ∈ members (preparers P), (σ j).fold C P f (y j) (done - P.weighed.val) t i = some (some (res j).1, (res j).2)) :
    (∃ n, ∀ j ∈ members (preparers P), (res j).2 = n) ∧ ∃ σ', (∀ j ∈ members (preparers P), (res j).1 = σ' j) ∧
      TrIn P T C pt slot f (level P f (done + 1)) (done + 1) σ' := by
  have hP := h.sending.plain
  have hm := hP.degree
  have len := hf.levels.1
  generalize el : done - P.weighed.val = l at *
  have lb : l < f.blocks.val.length := len ▸ hl
  have l0 : level P f done = l := by rw [level, el]; omega
  have l1 : level P f (done + 1) = l + 1 := by rw [level]; omega
  rw [l0] at tr
  rw [l1]
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h1 : P.terms.slots.val = 1 := ok.check.1 (blocks_facts hf.counts h0).1
  obtain ⟨τ, tk, hist, -⟩ := tr
  have lev := level_in (S := preparers P) L hf ok.check.1 l lb
  obtain ⟨⟨hp, kind, ring, count, senders, form⟩, round⟩ := hf.levels.2.2 l lb
  have hw := hf.levels.2.1 ok.batch
  rw [hw] at round
  rw [if_neg (by simp [ok.batch])] at senders
  unfold KeptThere at there
  generalize ep : (nats f.levels.val)[l]! = p at *
  have pm : p ∈ places P (done + 1) := (hP.mem_places (by omega) h.round).2 ⟨hp, by omega⟩
  obtain ⟨n, hn, en⟩ := List.getElem_of_mem pm
  have en : (places P (done + 1))[n]! = p := by rw [getElem!_pos (places P (done + 1)) n hn, en]
  have st := hP.stepsF p hp
  obtain ⟨-, -, -, -, -, -, sub, sl, -, -, -, -, hmask, hout, -, -, -, -, st⟩ := st
  simp only [kind] at st
  obtain ⟨⟨a, o, u, ea, eo, -, op, -⟩, -⟩ := st
  obtain ⟨wa, r, b, da⟩ := hmask a ea
  have wo := hout o eo
  have na : ¬ Spread P a.val := fun c => by have := (pl.sums _ wa.1).2.2.1 c; rw [da] at this; cases this
  have no : ¬ Spread P o.val := fun c => by have := (pl.sums _ wo.1).2.2.1 c; rw [op] at this; cases this
  have sa := shared_zero hP so h1 wa na
  have so' := shared_zero hP so h1 wo no
  have at' : ∀ x, keptAt P x p = x.points o.val := fun x => by rw [keptAt, eo]; rfl
  have aft : ∀ j ∈ members (preparers P), (y j).points o.val = ((z j).mem.points a.val).add (partSum P z p) := fun j hj => by
    have := (after_place ok pl h hn (.inl (en ▸ kind)) (en ▸ form) (target_of hj)).1
    rw [en] at this
    exact this a ea o eo
  have mask : ∀ j ∈ members (preparers P), (z j).mem.points a.val = T.points j a.val := fun j hj =>
    (h.before j (target_of hj)).points _ (there_left (aft j hj ▸ at' (y j) ▸ (there j hj).2))
  have wide : members (step P p).senders.val ⊆ members (preparers P) := fun j hj => by
    simp only [members, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hP.sender_prepares hp hj.2⟩
  have vals := (lev (fun j => (z j).mem) T.mem σ τ tk
    (groups_on hP pl so hf h1 fun j hj => ⟨h.before j (target_of hj), (hands j hj).1⟩)).1
  rw [← ring, ← count] at vals
  have s0 : (step P p).slot.val = 0 := by omega
  have sum : partSum P z p = (τ.values C f T.mem l).sub (T.values a.val) := by
    refine termsAdd_holds P z _ (2 * P.terms.f.val) hP p hp (.inl kind)
      (fun j hj => ⟨(h.sending.state j (target_of (wide hj))).1, h.sending.me (target_of (wide hj))⟩) (senders ▸ pl.panels.1) ?_
    rw [s0]
    refine (((vals.sub hm (sa.mono (by omega))).subset wide).congr (fun j hj => ?_) rfl)
    have : P.parties.wide.val.testBit j := by
      rw [← senders]; simp only [members, Finset.mem_filter] at hj; exact hj.2
    simp only [masked, form, ea, Option.elim, mask j (wide hj), (hands j (wide hj)).2 this]
  have now : Shares P (step P p).ring (step P p).count.val 0 (preparers P) P.terms.f.val (fun j => (y j).points o.val)
      (τ.values C f T.mem l) :=
    (sa.add hm (.const hm (vals.1.sub hm (.inl rfl) sa.1) _ _ _)).congr (fun j hj => by rw [aft j hj, mask j hj, sum])
      (add_sub_self hm sa.1 vals.1)
  have val : T.values o.val = τ.values C f T.mem l :=
    shares_unique hP (by have := hP.parties.2.2.1; omega)
      (so'.congr (fun j hj => ((h.after j (target_of hj)).1.points _ (at' (y j) ▸ (there j hj).2)).symm) rfl) now
  have nxt := (lev y T.mem σ τ tk (groups_on hP pl so hf h1 fun j hj => ⟨(h.after j (target_of hj)).1, (there j hj).1⟩)).2 t i
    (by rw [at']; exact val) (by rw [← ring, ← count]; exact now.congr (fun j _ => (at' (y j)).symm) rfl)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hP.preparers_card)
  split at nxt
  · exact absurd (e j0 hj0) (by rw [nxt j0]; nofun)
  · exact absurd (e j0 hj0) (by rw [nxt j0]; nofun)
  · next τ' n' et =>
    obtain ⟨σ', e', tk'⟩ := nxt
    have same : ∀ j ∈ members (preparers P), (res j).1 = σ' j ∧ (res j).2 = n' := fun j hj => by
      have := (e j hj).symm.trans (e' j)
      simpa using this
    refine ⟨⟨n', fun j hj => (same j hj).2⟩, σ', fun j hj => (same j hj).1, τ', tk', ?_, fun a ha hr => ?_⟩
    · obtain ⟨ts, is, js, ss, b0, bs, be⟩ := hist
      refine ⟨Function.update ts (l + 1) t, Function.update is (l + 1) i, Function.update js (l + 1) n', Function.update ss (l + 1) τ',
        by simpa using b0, fun q hq => ?_, by simp⟩
      by_cases c : q = l
      · subst c; simpa [be] using et
      · have c1 : q + 1 ≠ l + 1 := by omega
        have c2 : q ≠ l + 1 := by omega
        simp only [Function.update_of_ne c1, Function.update_of_ne c2]
        exact bs q (by omega)
    · have := hf.last
      rw [ha] at this
      have := hw ▸ this.2.2.2
      omega
end Ring

theorem tr_level (ok : RunOk P) (pl : Placed P) (so : T.Sound P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y)
    {f : Folds} (hf : f ∈ P.folds.val) (hw : P.weighed.val ≤ done) {cl : ℕ → Claimed} (tr : Tr P T f done cl)
    (hands : ∀ j ∈ members (preparers P), HandsIn P f done j (z j).mem (cl j)) (hl : done - P.weighed.val < f.levels.val.length)
    (there : ∀ j ∈ members (preparers P), GroupsThere P f (y j) (done - P.weighed.val) ∧ KeptThere P f (y j) (done - P.weighed.val))
    (t : Tape) (i : ℕ) (res : ℕ → Claimed × ℕ)
    (e : ∀ j ∈ members (preparers P), foldAt P f (y j) (done - P.weighed.val) t i (cl j) = some (some (res j).1, (res j).2)) :
    (∃ n, ∀ j ∈ members (preparers P), (res j).2 = n) ∧ Tr P T f (done + 1) fun j => (res j).1 := by
  unfold Tr at tr ⊢
  split
  · next r =>
    rw [if_pos r] at tr
    have fo := foldsK ok.check hf r
    obtain ⟨σ, es, tr⟩ := tr
    have pick : ∀ j, ∃ s : Side K, j ∈ members (preparers P) → (res j).1 = .k s ∧
        (σ j).fold checkK P f (y j) (done - P.weighed.val) t i = some (some s, (res j).2) := fun j => by
      by_cases hj : j ∈ members (preparers P)
      · have := e j hj
        rw [es j hj, foldAt] at this
        obtain ⟨⟨a, b⟩, e1, e2⟩ := Option.map_eq_some_iff.1 this
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        obtain ⟨s, e4, e5⟩ := Option.map_eq_some_iff.1 e2
        exact ⟨s, fun _ => ⟨e5.symm, by rw [e1, ← e3, ← e4]⟩⟩
      · exact ⟨σ j, fun c => absurd c hj⟩
    choose s hs using pick
    obtain ⟨a, σ', b, d⟩ := level_step ok pl so h (sitedK h.sending.plain.simple) fo hw tr hl
      (fun j hj => ⟨(hands j hj).1, fun w => by rw [(hands j hj).2.1 hl w, es j hj]; rfl⟩) there t i (fun j => (s j, (res j).2))
      fun j hj => (hs j hj).2
    exact ⟨a, σ', fun j hj => (hs j hj).1.trans (by rw [← b j hj]), d⟩
  · next r =>
    rw [if_neg r] at tr
    have fo := foldsF ok.check hf ((h.sending.plain.rings_whole (List.mem_map_of_mem hf)).resolve_left r)
    obtain ⟨σ, es, tr⟩ := tr
    have pick : ∀ j, ∃ s : Side F, j ∈ members (preparers P) → (res j).1 = .f s ∧
        (σ j).fold checkF P f (y j) (done - P.weighed.val) t i = some (some s, (res j).2) := fun j => by
      by_cases hj : j ∈ members (preparers P)
      · have := e j hj
        rw [es j hj, foldAt] at this
        obtain ⟨⟨a, b⟩, e1, e2⟩ := Option.map_eq_some_iff.1 this
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        obtain ⟨s, e4, e5⟩ := Option.map_eq_some_iff.1 e2
        exact ⟨s, fun _ => ⟨e5.symm, by rw [e1, ← e3, ← e4]⟩⟩
      · exact ⟨σ j, fun c => absurd c hj⟩
    choose s hs using pick
    obtain ⟨a, σ', b, d⟩ := level_step ok pl so h (sitedF h.sending.plain.simple) fo hw tr hl
      (fun j hj => ⟨(hands j hj).1, fun w => by rw [(hands j hj).2.1 hl w, es j hj]; rfl⟩) there t i (fun j => (s j, (res j).2))
      fun j hj => (hs j hj).2
    exact ⟨a, σ', fun j hj => (hs j hj).1.trans (by rw [← b j hj]), d⟩

end Refine.SeedEngine.Batch.Proof.Whole
