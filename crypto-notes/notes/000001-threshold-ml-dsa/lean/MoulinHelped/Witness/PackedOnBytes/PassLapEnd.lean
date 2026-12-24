import MoulinHelped.Witness.PackedOnBytes.PassLapDefs
import MoulinHelped.Witness.PackedOnBytes.Quiet
import MoulinHelped.Witness.PackedOnBytes.ReachZWalkLogic
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit)
open MoulinHelped.ByteMove.PkWit (Qu qu_walk qu_bind qu_get qu_need qu_failure)

theorem refused_stop {G : Setup} {k : Kit G} {g : Wit.Tab k} {s : Wit.St k} {c : ℕ} {l : Link G}
    (hl : s.1.1.links[c]? = some l) (ho : l.isOpen = false) :
    ∀ r s', Wit.Answers k g s (.abort c) r s' → r = none ∧ s' = s := by
  have h : Qu k g s.1.1 (fun _ : Bytes => False) (MoulinHelped.act k (.abort c) s.1.1) := by
    unfold MoulinHelped.act
    refine qu_bind qu_get fun w e => ?_
    subst e
    rw [hl]
    refine qu_bind (qu_need _) fun _ hc => ?_
    rw [ho] at hc
    exact absurd hc (by simp)
  intro r s' a
  unfold Wit.Answers at a
  rw [host_serve] at a
  erw [raise_map, ← bind_pure_comp, fixed_bind, PMF.mem_support_bind_iff] at a
  obtain ⟨⟨⟨r', w'⟩, st'⟩, m, e⟩ := a
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 e) with ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := qu_walk h m
  subst e1
  rcases e2 with e2 | ⟨_, -, f⟩
  · rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact f.elim
variable {S : PkScript} {h : Bytes → Dig} {L : Low2 R5.Below S.g h} {parts : List Bytes}

theorem stop_shows {T₁ : Table Tri} {rid₁ : Dig} {wd : Sit → MoulinMajority.Vals} {tab : Wit.Tab kit} (ok : S.Ok) (Sp : PkStop)
    (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L) {pk ro rc K lv w m} (M : MidP S L parts pk ro rc K lv w m) (i : Sit)
    (h16 : lv i = 16) : ∃ l y s', w.links[cP i]? = some l ∧ Wit.Answers kit tab ((w, m.1), m.2) (.abort (cP i)) (some y) s' ∧
      y.length = 64 * (l.seeds.length + (l.task.partners l.party).length) := by
  obtain ⟨l, hl, W, ea, ef, elast, eo, es, ens, enr⟩ := M.links i
  rw [h16] at W eo enr
  have op : l.isOpen = true := by rw [eo]; simp
  have ra := M.core.2.2 i
  rw [h16] at ra
  obtain ⟨keys, d, z', does⟩ := Sp S (L.core m) i (cP i) ok ra
  obtain ⟨y, m', act, len⟩ := mach.2.2.2.2.2.2.2.2 l m (cP i) keys d z' ea does ens
    (fun j hj => enr (by norm_num) j (by rw [W.2.1, W.1] at hj; exact hj))
  have can : R5.Walk.Can L.toLow (MoulinHelped.act kit (.abort (cP i))) w m fun b _ _ => b = y := by
    unfold MoulinHelped.act
    refine R5.Walk.can_get ?_
    rw [hl]
    dsimp only
    refine R5.Walk.can_need op (R5.Walk.can_modify (R5.Walk.can_down act ?_))
    exact R5.Walk.can_pure rfl
  obtain ⟨b, w', s', p, rfl⟩ := can
  exact ⟨l, b, _, hl, R5.OnBytes.answers (L := L.toLow) mach.2.2.1 trivial (w' := w') (m' := s') p, len⟩
end MoulinHelped.ByteMove.PkWit.Pass
