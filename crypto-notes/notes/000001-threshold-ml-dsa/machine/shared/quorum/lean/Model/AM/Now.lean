import Model.AM.UEmu
import Model.AM.UCount
import Model.AM.View
set_option exponentiation.threshold 700
/-! One run with adaptive corruption; the guard at the present set. -/
namespace E2E.AD
open MM Fields Classical Skel Skel.Dist E2E.AD.UB
attribute [local irreducible] Par.step unifT

abbrev NS := Option ((Nat × Nat) × ES)
noncomputable def stN (nC : Nat) : Step NS NQ EA := fun s q => match s, q with
    | none, .init R N => if R.Ok ∧ Start nC N R then (unifT Om).map fun ω => (.out .quiet, some (N, R, ω, .init)) else .zero
    | some (N, s), .act x => .pure (.out (s.1.step s.2.1 s.2.2 x).1, some (N, nxt s x))
    | some (N, R, ω, t), .corruption i =>
      if Can N R i then .pure (.opened (shows R i ω), some (N, R.addC i, ω, release R.C ω t i)) else .zero
    | _, _ => .zero
def top (R : Par) (j : Id) : Bool := R.C j || far R j
def BadNow (s : ES) (x : RunIn) : Prop := BadC (top s.1) (s.1, wipe s.1.C s.2.1, s.2.2) x
noncomputable def stH (nC : Nat) : Step NS NQ EA := fun s q =>
  if ∃ N e x, s = some (N, e) ∧ q = .act x ∧ BadNow e x then .zero else stN nC s q
noncomputable def engN (nC : Nat) : Sys NQ EA := ⟨NS, .pure none, stN nC⟩
noncomputable def engH (nC : Nat) : Sys NQ EA := ⟨NS, .pure none, stH nC⟩
def StmtE1 : Prop := ∀ nC : Nat, SysClose (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) (engN nC) (engH nC)

theorem stepH {nC : Nat} {s : NS} {q : NQ} (nb : ¬ ∃ N e x, s = some (N, e) ∧ q = .act x ∧ BadNow e x) :
    (stH nC) s q = (stN nC) s q := if_neg nb
theorem stepN_act (nC N R ω t x) : (stN nC) (some (N, R, ω, t)) (.act x) =
    .pure (.out (R.step ω t x).1, some (N, R, ω, (R.step ω t x).2)) := rfl
theorem stepN_corruption (nC N R ω t i) : (stN nC) (some (N, R, ω, t)) (.corruption i) =
    if Can N R i then .pure (.opened (shows R i ω), some (N, R.addC i, ω, release R.C ω t i)) else .zero := rfl
theorem stepN_init (nC N R) : (stN nC) none (.init R N) =
    if R.Ok ∧ Start nC N R then (unifT Om).map fun ω => (.out .quiet, some (N, R, ω, .init)) else .zero := rfl
noncomputable def toE (N : Nat × Nat) {α : Type} : Par → Prog NQ EA α → Prog EQ EA α
  | _, .ret x => .ret x
  | R, .coin d k => .coin d fun b => toE N R (k b)
  | _, .ask (.init ..) _ => Prog.fail
  | R, .ask (.act x) k => .ask (.run (.act x)) fun a => toE N R (k a)
  | R, .ask (.corruption i) k => if Can N R i then .ask (.expose i) fun a => toE N (R.addC i) (k (if far R i then .opened Om.zero else a))
    else Prog.fail
def lows (n : Nat) : List Id := olds.filter (·.val < n)
noncomputable def setsN (N : Nat × Nat) (R : Par) : List (Id → Bool) :=
  if R.kind = .reshare then sets R else (subs (lows N.1) (R.f - R.cOld.length)).map fun a j =>
    if j.val < 128 then decide (j ∈ a) || R.C j else true
theorem B_mono {n m : Nat} (h : n ≤ m) (k : Nat) : B n k ≤ B m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by cases k; rw [B_zero, B_zero]; exact Nat.le_refl _; exact Nat.le_add_right _ _)
theorem lows_len (n : Nat) : (lows n).length ≤ n := by
  have nd : ((lows n).map Fin.val).Nodup := List.pairwise_map.2
    ((((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist).imp fun ne e => ne (Fin.ext e))
  have := nd.length_le_of_subset (l₂ := List.range n) fun m hm => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    exact List.mem_range.2 (of_decide_eq_true (List.mem_filter.1 hj).2)
  rwa [List.length_map, List.length_range] at this
theorem sub_top (R : Par) : Sub R.C (top R) := fun j h => by simp [top, h]
theorem top_near {R : Par} {j : Id} (h : j.val < 128 ∨ R.kind = .reshare) : top R j = R.C j := by
  rcases h with h | h
  · simp [top, far, show ¬ 128 ≤ j.val by omega]
  · simp [top, far, h]
theorem ok_top {R : Par} (h : R.Ok) : (withC R (top R)).Ok :=
  ⟨h.f_pos, h.f_le, h.S_sorted, h.S_old, h.S_len, Nat.le_trans ((cOld_nodup _).length_le_of_subset fun _ z =>
    have m := mem_cOld_iff.1 z; mem_cOld_iff.2 ⟨m.1, top_near (.inl m.1) ▸ m.2⟩) h.S_cor, h.K_ok, h.N_nil, h.P_ok, fun k => by
    rw [show top R = R.C from funext fun _ => top_near (.inr k)]; exact h.N_ok k⟩
def Grown (R₀ : Par) (s : ES) : Prop := s.1 = withC R₀ s.1.C ∧ Sub R₀.C s.1.C
theorem keeps_grown (R₀ : Par) : Keeps (Grown R₀) :=
  ⟨fun _ _ h => h, fun s i h => ⟨by show s.1.addC i = _; rw [addC_eq, h.1]; rfl, fun j x => sub_upd j (h.2 j x)⟩⟩
def Now (N : Nat × Nat) (R₀ R : Par) : Prop := (R = withC R₀ R.C ∧ Sub R₀.C R.C) ∧ R.Ok ∧ ∀ j ∈ R.cOld, j.val < N.1
theorem Now.mem {N : Nat × Nat} {R₀ R : Par} (h : Now N R₀ R) : top R ∈ setsN N R₀ := by
  obtain ⟨⟨a, sb⟩, ok, m⟩ := h
  have f : R.f = R₀.f ∧ R.kind = R₀.kind := by rw [a]; exact ⟨rfl, rfl⟩
  unfold setsN; split
  · rename_i k
    rw [show top R = R.C from funext fun _ => top_near (.inr (f.2.trans k))]
    exact sets_mem R₀ R.C (fun n => absurd k n) (show (withC R₀ R.C).Ok from a ▸ ok)
  · rename_i k
    have l1 := (List.filter_append_perm R₀.C R.cOld).length_eq
    rw [List.length_append] at l1
    have l2 := (cOld_nodup R₀).length_le_of_subset (l₂ := R.cOld.filter R₀.C) fun j z => have y := mem_cOld_iff.1 z
      List.mem_filter.2 ⟨mem_cOld_iff.2 ⟨y.1, sb j y.2⟩, y.2⟩
    have l3 : ((lows N.1).filter fun j => !R₀.C j && R.C j).length ≤ (R.cOld.filter fun j => !R₀.C j).length := by
      rw [← List.filter_filter]; exact ((List.filter_sublist.filter _).filter _).length_le
    have l4 := ok.S_cor
    refine List.mem_map.2 ⟨_, filter_mem (fun j => !R₀.C j && R.C j) _ _ (by omega), funext fun j => ?_⟩
    split
    · rename_i e
      have o : j ∈ olds := by simp [olds, e]
      rw [top_near (.inl e)]
      cases d : R.C j
      · rw [sb.false d, Bool.or_false]
        exact decide_eq_false fun z => by have := (List.mem_filter.1 z).2; simp [d] at this
      · cases c : R₀.C j
        · rw [Bool.or_false]
          exact decide_eq_true (List.mem_filter.2 ⟨List.mem_filter.2 ⟨o, decide_eq_true (m j (mem_cOld_iff.2 ⟨e, d⟩))⟩, by rw [c, d]; rfl⟩)
        · exact Bool.or_true _
    · simp [top, far, f.2, k, show 128 ≤ j.val by omega]
theorem Now.corruption {N : Nat × Nat} {R₀ R : Par} (h : Now N R₀ R) {i : Id} (c : Can N R i) : Now N R₀ (R.addC i) :=
  ⟨⟨by rw [addC_eq, h.1.1]; rfl, fun j z => addC_sub R i j (h.1.2 j z)⟩, c.1.2, fun j e => (mem_cOld_addC.1 e).elim (h.2.2 j) fun z => z.1 ▸ c.2 z.2⟩

theorem gapN {nC : Nat} {N : Nat × Nat} {R₀ : Par} {α : Type} {g : α → Rat} (hg : Test g) (T : Prog NQ EA α) (R : Par) (ω : Om)
    (t : RunSt) (H : Hon R t) (h : Now N R₀ R) :
    (T.run (stN nC) (some (N, R, ω, t))).E (fun r => g r.1) ≤ (T.run (stH nC) (some (N, R, ω, t))).E (fun r => g r.1) +
      Skel.lsum (setsN N R₀) fun D => hit (BadC D) (toE N R T) (R, wipe R.C ω, t) := by
  have nn : ∀ T s, 0 ≤ Skel.lsum (setsN N R₀) fun D => hit (α := α) (BadC D) T s := fun _ _ => lsum_nonneg fun _ _ => (hit_test _ _).1
  induction T generalizing R t with
  | ret x => have := nn (toE N R (.ret x)) (R, wipe R.C ω, t); simp only [Prog.run, E_pure]; grind
  | coin d k ih => simp only [Prog.run, E_bind, toE, hit]; rw [← E_lsum, ← E_add]; exact E_mono _ fun b => ih b R t H h
  | ask q k ih =>
    match q with
    | .init R' N' => have := nn (toE N R (.ask (.init R' N') k)) (R, wipe R.C ω, t); simpa [Prog.run, stN, stH] using this
    | .act x =>
      have e : R.step (wipe R.C ω) t x = R.step ω t x := step_same (sameV_wipe _ _) H x
      by_cases b : BadNow (R, ω, t) x
      · refine Rat.le_trans (E_test_le_one _ fun r => hg r.1) (Rat.le_trans ?_
          (Rat.add_le_add_right.2 (E_nonneg _ fun r => (hg r.1).1)))
        rw [Rat.zero_add]
        refine Rat.le_trans ?_ (le_lsum_of_mem (fun D _ => (hit_test _ _).1) h.mem)
        simp only [toE, hit]; rw [if_pos (show BadC (top R) (R, wipe R.C ω, t) x from b)]; exact Rat.le_refl
      · have nb : ¬ ∃ N' e y, (some (N, R, ω, t) : NS) = some (N', e) ∧ NQ.act x = .act y ∧ BadNow e y := by
          rintro ⟨_, _, _, a, c, d⟩; cases a; cases c; exact b d
        have := ih (.out (R.step ω t x).1) R _ (hon_step H ω x) h
        simp only [Prog.run, E_bind, toE, hit]
        rw [stepH nb, stepN_act, E_pure, E_pure]
        simp only [nxt, e]
        refine Rat.le_trans this (Rat.add_le_add_left.2 (lsum_le fun D _ => ?_))
        split
        · exact (hit_test _ _).2
        · exact Rat.le_refl
    | .corruption i =>
      have nb : ¬ ∃ N' e y, (some (N, R, ω, t) : NS) = some (N', e) ∧ NQ.corruption i = .act y ∧ BadNow e y := by
        rintro ⟨_, _, _, _, c, _⟩; cases c
      by_cases c : Can N R i
      · have := ih (.opened (shows R i ω)) (R.addC i) (release R.C ω t i) (hon_release H) (h.corruption c)
        simp only [Prog.run, E_bind, toE, if_pos c, hit]
        rw [stepH nb, stepN_corruption, if_pos c, E_pure, E_pure]
        simp only [expo, UB.slice_wipe c.1.1, release_wipe H, ← apply_ite EA.opened,
          show wipe (R.addC i).C (wipe R.C ω) = wipe (R.addC i).C ω from UB.wipe_wipe sub_upd]
        exact this
      · have := nn (toE N R (.ask (.corruption i) k)) (R, wipe R.C ω, t)
        simp only [Prog.run, E_bind]
        rw [stepH nb, stepN_corruption, if_neg c, E_zero_dist, E_zero_dist, Rat.zero_add]
        exact this
theorem all_now {nC : Nat} {N : Nat × Nat} {R : Par} (s : Start nC N R) {α : Type} (T : Prog EQ EA α) :
    (unifT Om).E (fun ω => Skel.lsum (setsN N R) fun D => hit (BadC D) T (R, wipe R.C ω, .init)) ≤ ((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384 := by
  have d0 : 0 ≤ dl R := by unfold dl; split <;> decide +kernel
  have b : Skel.lsum (setsN N R) (fun D => (unifT Om).E fun ω => hit (BadC D) T (R, wipe R.C ω, .init)) ≤
      Skel.lsum (setsN N R) fun _ => dl R := lsum_le fun D _ => by
    by_cases c : Sub R.C D ∧ (withC R D).Ok
    · exact one_set R c.1 c.2 T
    · exact E_le_const _ d0 fun ω _ => Rat.le_trans (hit_never (keeps_grown R)
        (fun s x h z => c ⟨fun j y => z.2.1.1 j (h.2 j y), by have := z.2.1.2; rw [h.1] at this; exact this⟩) T _ ⟨rfl, fun _ x => x⟩) d0
  rw [Skel.lsum_const] at b
  rw [E_lsum]
  refine Rat.le_trans b ?_
  have one : 2 ^ 110 ≤ nC + 2 ^ 110 := Nat.le_add_left ..
  have l := sets_len R
  unfold setsN dl at *; split
  · rename_i k; rw [if_pos k] at l d0
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 l) d0) (Rat.le_trans
      (show _ ≤ ((2 ^ 110 : Nat) : Rat) * ((2 : Rat) ^ 384)⁻¹ by decide +kernel) ?_)
    rw [Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 one) (by decide +kernel)
  · rw [List.length_map, subs_len, Rat.div_def, Rat.div_def, Rat.one_mul]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_trans (B_mono (lows_len _) _) (Nat.le_trans s.2 (Nat.le_add_right ..)))) (by decide +kernel)
theorem hopE1 : StmtE1 := by
  intro nC α T g hg
  have d0 : (0 : Rat) ≤ ((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384 := div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))
  have al := fun N R s T => all_now (nC := nC) (N := N) (R := R) s (α := α) T
  generalize ((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384 = δ at d0 al ⊢
  have nn : ∀ (T : Prog NQ EA α) s, 0 ≤ (T.run (stH nC) s).E (fun r => g r.1) + δ := fun T s =>
    Rat.add_nonneg (E_nonneg _ fun r => (hg r.1).1) d0
  have top : ∀ T : Prog NQ EA α, (T.run (stN nC) none).E (fun r => g r.1) ≤ (T.run (stH nC) none).E (fun r => g r.1) + δ := by
    intro T
    induction T with
    | ret x => simp only [Prog.run, E_pure]; grind
    | coin d k ih =>
      simp only [Prog.run, E_bind]
      have a := E_mono d fun b => ih b
      rw [E_add, E_const] at a
      have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one d0
      grind
    | ask q k _ =>
      match q with
      | .init R N =>
        by_cases ok : R.Ok ∧ Start nC N R
        · have nb : ¬ ∃ N' e y, (none : NS) = some (N', e) ∧ NQ.init R N = .act y ∧ BadNow e y := by
            rintro ⟨_, _, _, c, _⟩; cases c
          have a := E_mono (unifT Om) fun ω => gapN (nC := nC) (N := N) (R₀ := R) hg (k (.out .quiet)) R ω .init (fun _ _ e => nomatch e)
            ⟨⟨rfl, fun _ z => z⟩, ok.1, ok.2.1⟩
          rw [E_add] at a
          simp only [Prog.run, E_bind]
          rw [stepH nb, stepN_init, if_pos ok, E_map, E_map]
          exact Rat.le_trans a (Rat.add_le_add_left.2 (al N R ok.2 _))
        · refine Rat.le_trans (le_of_eq' ?_) (nn _ _)
          simp [Prog.run, stN, if_neg ok]
      | .act x => refine Rat.le_trans (le_of_eq' ?_) (nn _ _); simp [Prog.run, stN]
      | .corruption i => refine Rat.le_trans (le_of_eq' ?_) (nn _ _); simp [Prog.run, stN]
  have := top T
  simp only [Prog.out, E_map, E_bind]
  show (Dist.pure none).E (fun s => (T.run (stN nC) s).E fun r => g r.1) ≤
    (Dist.pure none).E (fun s => (T.run (stH nC) s).E fun r => g r.1) + δ
  rw [E_pure, E_pure]; exact this

end E2E.AD
