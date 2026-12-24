import Refine.Serac.Statement.Calls
import Refine.Serac.Proof.Labels.Fixed
import Refine.Serac.Proof.Honest.Release
/-! # Calls are named and distinct -/
noncomputable section
namespace Refine.Serac.Proof
open Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Common (Bytes)

theorem called_holds : Called :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun sh d => by simp only [keyTapes, ownQuery]; cases sealedKid sh.group <;> rfl, fun kid _ _ _ _ _ => by cases kid <;> rfl⟩

theorem three_inj {k k' : K × F × Six} (e : three k = three k') : k = k' := Option.some.inj ((Honest.Rel.parseThree_three k).symm.trans (e ▸ Honest.Rel.parseThree_three k'))
theorem kBytes_inj {k k' : K} (e : kBytes k = kBytes k') : k = k' := (Batch.Proof.Terms.kOf_kBytes k).symm.trans (e ▸ Batch.Proof.Terms.kOf_kBytes k')
theorem sixBytes_inj {y y' : Six} (e : sixBytes y = sixBytes y') : y = y' :=
  (Prod.mk.inj (Prod.mk.inj (three_inj (k := (0, 0, y)) (k' := (0, 0, y')) (by simp only [three, e]))).2).2
theorem head_inj {d d' x x' : Bytes} {j j' : ℕ} (h : d.length = 64 ∧ j < 256) (h' : d'.length = 64 ∧ j' < 256) (e : d ++ le 1 j ++ x = d' ++ le 1 j' ++ x') :
    d = d' ∧ j = j' ∧ x = x' := by
  obtain ⟨a, b⟩ := List.append_inj e (by simp [h.1, h'.1])
  obtain ⟨c, f⟩ := List.append_inj a (h.1.trans h'.1.symm)
  exact ⟨c, Trails.le_inj (by simpa using h.2) (by simpa using h'.2) f, b⟩
theorem label_inj {y y' : Lot} {h h' l l' : ℕ} (a : y.Formed) (a' : y'.Formed) (b : h < 256) (b' : h' < 256) (c : l < 256) (c' : l' < 256)
    (e : y.label h l = y'.label h' l') : y = y' ∧ h = h' ∧ l = l' := by
  have parts {g g' : Bytes} {s s' i i' : ℕ} (u : g.length = 64) (u' : g'.length = 64) (v : s < 256) (v' : s' < 256) (w : i < 2 ^ 16) (w' : i' < 2 ^ 16)
      (e : g ++ le 1 h ++ le 1 l ++ le 1 s ++ le 2 i = g' ++ le 1 h' ++ le 1 l' ++ le 1 s' ++ le 2 i') : g = g' ∧ h = h' ∧ l = l' ∧ s = s' ∧ i = i' := by
    obtain ⟨e₁, e₂⟩ := List.append_inj' e (by simp)
    obtain ⟨e₃, e₄⟩ := List.append_inj' e₁ (by simp)
    obtain ⟨e₅, e₆, e₇⟩ := head_inj ⟨u, b⟩ ⟨u', b'⟩ e₃
    exact ⟨e₅, e₆, Trails.le_inj (by simpa using c) (by simpa using c') e₇, Trails.le_inj (by simpa using v) (by simpa using v') e₄,
      Trails.le_inj (by simpa using w) (by simpa using w') e₂⟩
  have z : (List.replicate 64 (0 : Fin 256)).length = 64 := List.length_replicate
  have form (y : Lot) (a : y.Formed) : ∃ g s i, g.length = 64 ∧ s < 256 ∧ i < 2 ^ 16 ∧ (∀ h l, y.label h l = g ++ le 1 h ++ le 1 l ++ le 1 s ++ le 2 i) ∧
      y = if s = 0 then .pool else if s = 1 then .kit i else .nonce g i := by
    cases y
    exacts [⟨_, 0, 0, z, by norm_num, by norm_num, fun _ _ => rfl, rfl⟩, ⟨_, 1, _, z, by norm_num, a, fun _ _ => rfl, rfl⟩,
      ⟨_, 2, _, a.1, by norm_num, a.2, fun _ _ => rfl, rfl⟩]
  obtain ⟨g, s, i, u, v, w, x, t⟩ := form y a
  obtain ⟨g', s', i', u', v', w', x', t'⟩ := form y' a'
  rw [x, x'] at e
  obtain ⟨rfl, e₁, e₂, rfl, rfl⟩ := parts u u' v v' w w' e
  exact ⟨t.trans t'.symm, e₁, e₂⟩

theorem distinct_holds : Distinct := by
  refine ⟨fun u u' h h' e => ?_, fun u t => ?_, fun kid b b' d d' j j' h h' e => ?_, fun kid b b' pool pool' y y' h h' l l' n a a' c c' f f' e => ?_,
    fun kid b pool y h l sh S d n s e i => ?_⟩
  · cases u <;> cases u' <;> simp only [Use.query, Prod.mk.injEq, String.reduceEq, false_and, true_and] at e
    · rw [e]
    · obtain ⟨rfl, rfl, z⟩ := head_inj h h' e; rw [three_inj z]
    · obtain ⟨rfl, rfl, z⟩ := head_inj h h' e
      obtain ⟨z₁, z₂⟩ := List.append_inj z (by simp [Honest.Rel.three_len])
      rename_i k k'
      obtain ⟨a, b, c, g⟩ := k; obtain ⟨a', b', c', g'⟩ := k'
      cases three_inj z₁; cases kBytes_inj z₂; rfl
    · obtain ⟨rfl, rfl, z⟩ := head_inj h h' e; rw [sixBytes_inj z]
    · rw [List.append_assoc, List.append_assoc (_ ++ _)] at e
      obtain ⟨rfl, rfl, z⟩ := head_inj h h' e
      obtain ⟨z₁, z₂⟩ := List.append_inj z (by simp [Honest.Rel.sixBytes_len])
      rw [Prod.ext (sixBytes_inj z₁) (kBytes_inj z₂)]
    · obtain ⟨rfl, rfl⟩ := List.append_inj' e (h.trans h'.symm); rfl
  · induction t <;> cases u <;> simp_all [Use.query, Trail.queries]
  · have tail {d d' : Bytes} (e : d ++ le 1 j = d' ++ le 1 j') : d = d' ∧ j = j' :=
      (List.append_inj' e (by simp)).imp_right (Trails.le_inj (by simpa using h) (by simpa using h'))
    cases kid <;> cases b <;> cases b' <;> simp [ownQuery] at e ⊢ <;> exact tail (by simpa using e)
  · have tail (e : pool ++ y.label h l = pool' ++ y'.label h' l') : pool = pool' ∧ y = y' ∧ h = h' ∧ l = l' :=
      (List.append_inj e n).imp_right (label_inj a a' c c' f f')
    cases kid <;> cases b <;> cases b' <;> simp [handQuery] at e ⊢ <;> exact tail (by simpa using e)
  · unfold uses padsUsed
    cases kid <;> cases b <;> dsimp only <;> split_ifs <;> simp [handQuery, numbered, plain, tagInput]

end Refine.Serac.Proof
