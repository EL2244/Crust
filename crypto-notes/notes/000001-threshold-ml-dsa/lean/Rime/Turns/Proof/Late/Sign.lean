import Rime.Turns.Proof.Late.Step
/-! # Rime in turns: Sign under the layer late, and one request -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {form : Form} {pts : Pts ρ W T} {S S' : Sh ρ W T}
  {a : Above ρ W T} {d : DS ρ W} {g : Group (setting ρ W)} {L : Place ρ → Link ρ W T} {C' : PieceSet (setting ρ W)}
  {k : Fin ρ.n → Key} {i : Fin ρ.n} {l : ℕ × ℕ} {E}
theorem mid_tags {s : Link ρ W T} {u salt c Q} (o : s.base.other = some ((u, salt), some c)) (hS : s.S = some Q) (A room sd ak) :
    midStep .tags g A k room (.sign u sd ak) s = (·, []) <$> (toGates (.send (.ap g.gid c.mu)) >>= fun ap =>
      toGates (.look (.test { blank g A k Q c ap with keys := (ak ·) })) >>= fun ok : Bool =>
        if Gate.fill { blank g A k Q c ap with keys := (ak ·) } 0 = blank g A k Q c ap ∧ ok then midRime g A k room (.sign u sd) s
        else pure (none, { s with base := { s.base with other := none } }, [])) := by
  obtain ⟨⟨of, _⟩, us, _⟩ := s
  cases o; cases hS; exact congrArg (Functor.map _) (if_pos rfl)
theorem Good.blank_eq {b : Held ρ W T} {salt ks} (q : Good t ts g i k b salt) :
    Turns.blank g ⟨i, ks, E⟩ k b.x.S b.session (ts (.ap g.gid b.session.mu)) = b.x := by
  obtain ⟨u, Q, Wk, cms, sum, ctx, M, rfl⟩ : ∃ u S Wk cms sum ctx M, b = heldAt t ts g i k u S Wk cms sum ctx M := ⟨_, _, _, _, _, _, _, q.eq⟩
  rfl
theorem late_sign (h : Base t ts L a d) (X : Extra t ts form pts S a d S') (hg : d.group = some g) (hs : d.shares i = some (E, k))
    (lost : ¬ d.lost) (free room u sd ak) :
    Cpl (lawWith (semL t ts) (midStep form g ⟨i, d.ks i, E⟩ k room (.sign u sd ak) (L (i, l))) (a.sent, S))
      (lawWith (semR C' t ts) (lateStep form g i l free k a (.sign u sd ak)) (d, S')) (LatePost form t ts L pts a d i l) := by
  have rim (s : Link ρ W T) : lawWith (semL t ts) ((·, ([] : Pts ρ W T)) <$> midRime g ⟨i, d.ks i, E⟩ k room (.sign u sd) s) (a.sent, S) =
      ((rimeAt t g ⟨i, d.ks i, E⟩ k room (.sign u sd) s.base).map fun r => (r.1, { s with base := r.2.1 }, r.2.2)).map
        fun r => ((r, []), a.sent, S) := by
    rw [lawWith_map, left_midRime, PMF.map_comp, PMF.map_comp]; rfl
  have idle (e : ∀ salt c, (L (i, l)).base.other ≠ some ((u, salt), some c)) : lawWith (semL t ts)
      (midStep form g ⟨i, d.ks i, E⟩ k room (.sign u sd ak) (L (i, l))) (a.sent, S) = .pure (((none, L (i, l), []), []), a.sent, S) := by
    have z := (rim (L (i, l))).trans (by rw [rime_sign_none _ _ _ _ _ e, PMF.pure_map, PMF.pure_map])
    generalize L (i, l) = s at e z ⊢
    obtain ⟨⟨of, _ | ⟨y, _ | c⟩⟩, us, _ | Q⟩ := s <;> cases form <;> try exact z
    exact congrArg (fun p => lawWith (semL t ts) ((·, ([] : Pts ρ W T)) <$> p) (a.sent, S)) (if_neg fun q : y.1 = u => e y.2 c (by rw [← q]))
  rw [lateStep]
  rcases m : (a.slots (i, l)).held with _ | b
  · rw [idle fun _ _ => held_none h m _ _]; exact Cpl.pure ((Passes.idle h).late X)
  obtain ⟨-, g', k', salt, st, G, o, hS, nb, o'⟩ := (h.slot _).held b m
  obtain ⟨rfl, rfl⟩ := st.eq ⟨hg, E, hs⟩
  dsimp only
  by_cases e : b.u = u
  swap
  · rw [if_neg e, idle fun _ _ z => e (by rw [o] at z; cases z; rfl)]; exact Cpl.pure ((Passes.idle h).late X)
  subst e
  rw [if_pos rfl]
  by_cases wt : (i, l) ∈ a.waiting.map (·.1)
  · obtain ⟨w, hw, -⟩ := List.mem_map.1 wt
    obtain rfl := (X.1.wait w hw).1
    rw [if_pos wt] at o' ⊢
    refine (congrArg₂ (Cpl · · _) (rim _) (law_then_map (run_s _) _)).mpr ?_
    by_cases c : (t (.s (.commit g.gid i (sd i)))).1 = b.cms i
    · refine Cpl.any fun _ _ => .inr (.inl ⟨rfl, ((i, l), sd i), g, k, b.u, salt, if_pos c, st, o', c.trans G.cm, lost, h.named (by simp [hg])⟩)
    · rw [rime_sign_wrong t g ⟨i, d.ks i, E⟩ k room o G.mem c, PMF.pure_map, PMF.pure_map, if_neg c, ← X.1.early]
      exact Cpl.pure ((Passes.drop h (.inr (by simp [m]))).late X)
  rw [if_neg wt]
  have go (ok : form = .tags → SentAll ts a.sent b.x) : Cpl (lawWith (semL t ts) ((·, ([] : Pts ρ W T)) <$>
      midRime g ⟨i, d.ks i, E⟩ k room (.sign b.u sd) (L (i, l))) (a.sent, S)) (lawWith (semR C' t ts)
        ((·, a.put i l none) <$> below (.request i l free (.sign b.u sd))) (d, S')) (LatePost form t ts L pts a d i l) := by
    rw [rim, ← PMF.map_id (lawWith (semR C' t ts) _ _)]
    refine (cpl_sign (S := S') h hg hs m wt free room sd).map fun r ⟨⟨y, a'⟩, d', S₁⟩ ⟨e₁, e₂, e₃, e₄, ns, B⟩ => ?_
    cases e₁; cases e₂; cases e₃; cases e₄
    refine .inr (.inr ⟨rfl, rfl, B, rfl, X.1.step (fun _ => id) (List.subset_append_right ..) X.1.early (fun _ => id) (fun _ => .inl) rfl rfl
      (fun _ => id) (fun _ _ _ => id) (fun y hy => after_keep d _ _ fun e => wt (e ▸ hy)) (fun y b' q => X.1.held y b' (held_put q))
      (fun _ _ _ _ z => .inl ((List.mem_append.1 z).resolve_left ?_)) fun f j ct p z => (List.mem_append.1 z).symm.imp_right fun z => ?_, X.2⟩)
    · rcases ns with z | ⟨_, z⟩ <;> simp [z]
    · rcases ns with q | ⟨_, q⟩ <;> rw [q] at z
      · cases z
      · cases List.mem_singleton.1 z
        exact ⟨g, b, hg, ⟨k, salt, G, List.mem_append_right _ nb, X.1.held _ b m g hg, h.seated st⟩, rfl, ok f⟩
  cases form
  · rw [if_pos (by simp)]; exact go (by simp)
  · have ap := G.note.2.2.2.2.1; have gid := G.note.2.1
    rw [mid_tags o hS, lawWith_map, law_then (left_ap ..), G.blank_eq, law_then (left_test _)]
    have iff : (Gate.fill { b.x with keys := (ak ·) } 0 = b.x ∧ decide (Gates.Right a.sent { b.x with keys := (ak ·) } (ts (.ap b.x.gid b.x.mu))) = true) ↔
        (Form.tags = .tags → (b.given ak).fill 0 = b.x ∧ a.Right (b.given ak) b.ap) := by
      rw [gid, ← ap, decide_eq_true_eq]; exact ⟨fun z _ => z, fun z => z rfl⟩
    by_cases c : Form.tags = .tags → (b.given ak).fill 0 = b.x ∧ a.Right (b.given ak) b.ap
    · rw [if_pos (iff.2 c), if_pos c]
      exact (congrArg (Cpl · _ _) (lawWith_map ..)).mp (go fun _ => SentAll.of_right (x := b.given ak) (of_decide_eq_true (iff.2 c).2))
    · rw [if_neg (mt iff.1 c), if_neg c, lawWith_pure, PMF.pure_map]
      exact Cpl.pure ((Passes.drop h (.inr (by simp [m]))).late X)
theorem late_step (h : Base t ts L a d) (X : Extra t ts form pts S a d S') (hg : d.group = some g) (hs : d.shares i = some (E, k))
    (lost : ¬ d.lost) (free x) :
    Cpl (lawWith (semL t ts) (midStep form g ⟨i, d.ks i, E⟩ k (roomAt a.log g.gid free) x (L (i, l))) (a.sent, S))
      (lawWith (semR C' t ts) (lateStep form g i l free k a x) (d, S')) (LatePost form t ts L pts a d i l) := by
  have pass {Y : Type} {μ μ'} (c : Cpl μ μ' (Passes t ts L a d S' i l (Y := Y))) :
      Cpl (μ.map fun r => ((r, []), a.sent, S)) μ' (LatePost form t ts L pts a d i l) := by
    rw [← PMF.map_id μ']; exact c.map fun _ _ p => p.late X
  cases x with
  | offer =>
    refine (congrArg (Cpl · _ _) ?_).mpr (pass (cpl_offer h hg hs free))
    rw [midStep, lawWith_map, left_midRime, PMF.map_comp, PMF.map_comp]; rfl
  | commit u salt =>
    refine (congrArg (Cpl · _ _) ?_).mpr (pass (cpl_commit h hg hs free u salt))
    rw [midStep]
    split_ifs
    · rw [PMF.pure_map]; rfl
    · rw [lawWith_map, left_midRime, PMF.map_comp, PMF.map_comp]; rfl
  | approve Wk ctx M => exact late_approve h X hg _ _ _ _ _
  | reveal u Q Wk cms sum ctx M => exact late_reveal h X hg hs _ _ _ _ _ _ _ _
  | sign u sd ak => exact late_sign h X hg hs lost _ _ _ _ _
end Rime.Turns
