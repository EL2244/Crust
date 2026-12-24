import Model.PH.ShutA
import Model.PH.FitI
set_option exponentiation.threshold 400
namespace E2E.PB
open MM Fields Classical Skel Skel.Dist Skel.Prog Tr
attribute [local irreducible] unifT Par.step Par.stepKB Par.stepR Par.fresh form stored verifyProg
variable {E : Env} {cap : Caps} {α : Type}

/-- As never, for an event that reads the vault. -/
theorem neverV (j : Nat) (B : VH → VSt → Prop) (hB : ∀ k s s', Inv E cap k j s' → Ra.Link k s s' → ¬ B s.1 s.2.v) (T : Prog VQ VA α) :
    ((T.run (gR E cap) ([], (.init, ([], List.replicate cap.run none)))).E fun r => ind (decide (B r.2.1 r.2.2.1))) ≤ 0 := by
  refine Rat.le_trans (le_of_eq' (run_congr (guard_eqv E cap) T _ _)) ?_
  have e := E_run_via (guarded E cap (core1 E none j)) lz T ([], {}) [] fun r => ind (decide (B r.2.1.1 r.2.1.2.v))
  refine Rat.le_trans (run_sim FlatRel (flat_step E cap j) T _ (([], {}), []) ⟨rfl, rfl, rfl, ⟨cap.run, rfl⟩, rfl, rfl⟩ _
    (fun r => ind (decide (B r.2.1.1 r.2.1.2.v))) (fun x t t' h => by rw [← h.h, ← h.v]; exact Rat.le_refl) fun r => ind_nonneg _) ?_
  refine Rat.le_trans (le_of_eq' (e.symm.trans (val_early E cap j (fun s _ => ind (decide (B s.1 s.2.v))) T ([], {}) []))) ?_
  refine E_le_const _ Rat.le_refl fun k _ => Rat.le_trans ?_ (le_of_eq' (val_zero _ (fun s _ => ind (decide (¬ Inv E cap k j s))) _
    (inv_keeps E cap k j) (fun s _ I => by rw [decide_eq_false (not_not_intro I)]; rfl) T _ [] (inv_init E cap k j)))
  refine val_le_right _ _ _ _ (fun s => Base E cap k j s.1 s.2) (Ra.Link k) (base_keeps E cap k j) (fun _ _ => ind_le_one _)
    (fun _ _ => ind_nonneg _) (fun s s' τ c => ?_) ?_ T _ _ [] (base_init E cap k j)
    ⟨rfl, rfl, rfl, rfl, fun n _ _ _ _ c => (by simp at c), fun _ _ => ⟨rfl, rfl⟩, fun p => by simp [G2.disk]⟩
  · by_cases i : Inv E cap k j s'
    · rw [decide_eq_false (hB k s s' i c)]; exact ind_nonneg _
    · rw [decide_eq_true i]; exact ind_le_one _
  rintro ⟨h, s⟩ ⟨h', g⟩ τ q f f' B ⟨e, L⟩ hf h0
  obtain rfl : h = h' := e
  rw [ex_guarded, ex_guarded]
  split
  · exact Ra.step_link B L ‹_› τ _ _ (fun a t t' τ c => hf a _ _ τ ⟨rfl, c⟩) fun _ _ => h0 _ _
  · exact Rat.le_refl
theorem safe_state {S : Sys VQ VA} {I : VH → S.σ → Prop}
    (hI : ∀ h s q r, I h s → Legal E h cap q → (S.step s q).Supp r → SaneStep h q r.1 ∧ I ((q, r.1) :: h) r.2)
    (st : Step (VH × S.σ) VQ VA) (hst : ∀ s q, st s q =
      if Legal E s.1 cap q then (S.step s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero)
    (T : Prog VQ VA α) (h : VH) (s : S.σ) (hs : I h s) {P : α → VH → Prop} (H : PA.Safe E cap T h P)
    (g : α × S.σ → Rat) (g' : α × (VH × S.σ) → Rat) (hg : ∀ x h' t, P x h' → g (x, t) ≤ g' (x, (h', t))) :
    (T.run S.step s).E g ≤ (T.run st (h, s)).E g' := by
  induction T generalizing h s with
  | ret x => simp only [Prog.run, E_pure]; exact hg x h s H
  | ask q k ih =>
    simp only [Prog.run, E_bind, hst, if_pos H.1, E_map]
    exact E_mono_supp fun r hr => ih r.1 _ r.2 (hI h s q r hs H.1 hr).2 (H.2 r.1 (hI h s q r hs H.1 hr).1)
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono_supp fun b hb => ih b h s hs (H b hb)
def OffV (j : Nat) (h : VH) (v : VSt) : Prop :=
  Func h ∧ ∃ n, (∃ m, (h.firsts .keygen)[j]? = some m ∧ h.Root n m) ∧ ¬ HShut h (v.out n) (fun i => (v.key n i).sec) n
theorem offV_of {U : Setup} {s : World} {h : VH} {w : VSt} (I : PA.Inv U E s h cap) (b : AllLegal E cap h ∧ Func h) (c : ¬ FitShut U s w) :
    ∃ j, j < cap.kg ∧ OffV j h w := by
  have ex : ∃ n, ¬ HShut h (w.out n) (fun i => (w.key n i).sec) n := Classical.byContradiction fun z => c fun n r p a hr =>
    let ⟨⟨fam, x, u, v⟩, m, fam', x', u', v'⟩ := Classical.byContradiction (fun y => z ⟨n, y⟩) _ p a (I.1.par hr)
    ⟨⟨fam, x, u, fun i l ⟨_, _, _, _, _, _, _, f, g⟩ => v i l ⟨_, _, _, _, _, _, _, I.1.said _ _ _ _ f, g⟩⟩,
      m, fam', x', u', fun i l ⟨_, _, _, _, f, g⟩ => v' i l ⟨_, _, _, _, I.1.said _ _ _ _ f, g⟩⟩
  obtain ⟨n, no⟩ := ex
  have fv : ∃ i st J L v, h.Formed n i (.v st J L) v := Classical.byContradiction fun z => no fun R p a _ =>
    ⟨onLineQ_none fun i l ⟨_, _, _, _, _, _, _, f, _⟩ => z ⟨_, _, _, _, _, f⟩, onLine_none fun i l ⟨_, _, _, _, f, _⟩ => by
      obtain ⟨h', R', cs, sf, -, -, -, -, vs, -, ⟨e, H, -, -, len, al, -⟩, -⟩ := formed_facts b.1 f
      obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (show 0 < H.length by omega)
      obtain ⟨_, ⟨st, L', rfl⟩, y⟩ := al u hu
      exact z ⟨_, _, _, _, _, formed_mono sf y⟩⟩
  obtain ⟨i, st, J, L, v, f⟩ := fv
  obtain ⟨h', R, cs, sf, -, -, -, -, m, k, d, -, -, -, -, -, -, -, pa, -⟩ := formed_facts b.1 f
  have pa := parent_mono sf pa
  obtain ⟨_, p, u, -, st⟩ := id pa
  obtain ⟨_, _, _, -, -, -, -, -, -, -, n0, r, -, hr, rt, hk, i0, c0, ps⟩ := I.1.diskFact st
  obtain ⟨j, lt, e⟩ := I.index hr hk ps
  exact ⟨j, lt, b.2, n, ⟨n0, e, .step pa rt⟩, no⟩
theorem offV_never (j : Nat) (k : FKey) (s : VH × SSt) (s' : VH × G2) (i : Inv E cap k j s') (l : Ra.Link k s s') : ¬ OffV j s.1 s.2.v := by
  obtain ⟨h, s⟩ := s
  obtain ⟨h', g⟩ := s'
  obtain ⟨e, L⟩ := l
  obtain rfl : h = h' := e
  exact fun ⟨a, n, b, c⟩ => c (hshut i a ((i.1.lin n).2 b) fun _ _ _ pr ps kb => Ra.true_link i.1 L pr ps kb)
end E2E.PB

namespace E2E
open MM Fields Classical Skel Skel.Dist Skel.Prog PB PC

theorem playV_le (U : Setup) (cap : Caps) {α : Type} (A : Adv α) (G : α → World → VSt → Prop)
    (hG : ∀ a s v, G a s v → Rooted s → ¬ FitShut U s v) : playV U cap A G eng ≤ cap.run * (1 / 2 ^ 384) := by
  have cl : SysClose (1 / 2 ^ 384) eng engI := PG.eng_close (PG.inv_pow_nonneg 384) (fun R ok hk => by
    cases h : R.kind with
    | batch => exact if p : R.pk then hopEP R ok p else hopEB R ok h p
    | keygen => exact hopEK R ok h
    | reshare => exact absurd h hk) hopER
  have lo := SysClose.par (PG.sysClose_refl (oracleH RunOut)) (PG.sysClose_ansR (cl.vec cap.run))
  rw [Rat.zero_add] at lo
  refine E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg (PG.inv_pow_nonneg 384)) fun E _ => ?_
  refine Rat.le_trans (lo _ _ _ (test_ind _)) (Rat.le_trans (Rat.add_le_add_right.2 ?_) (le_of_eq' (Rat.zero_add _)))
  have H := safe_hist (PA.Safe.via (E := E) (cap := cap) (I := fun s h => PA.Inv U E s h cap ∧ Wr s)
    (fun _ _ q I => PC.safe_all (PA.safe_ctrl false I.1 q) (wr_ctrl U cap E false I.2 q)) (A E) {} [] ⟨PA.inv_init, Wr.init⟩)
    ⟨trivial, fun _ _ m => nomatch m⟩
  generalize (A E).via (ctrl U cap E false) {} = T at H ⊢
  obtain ⟨I, h0, hI⟩ := hopA1 E cap
  have i0 : ∀ G : LS → Rat, (low engI cap.run).init.E G = G ([], List.replicate cap.run none) := fun G =>
    ((E_bind _ _ _).trans (E_pure _ _)).trans ((E_map _ _ _).trans (E_iid_det (d := engI.init) (x := none) (fun G => E_pure _ G) _ _))
  have i1 : ∀ G : VSt × LS → Rat, (vaultSys E engI cap.run).init.E G = G (.init, [], List.replicate cap.run none) := fun G =>
    (E_map _ _ _).trans (i0 _)
  have z := Skel.lsum_le (u := List.range cap.kg) fun j _ => neverV (E := E) (cap := cap) j (OffV j) (offV_never j) T
  rw [Skel.lsum_zero, ← E_lsum] at z
  have a := E_run_via (vault E) (lowR cap.run) T .init ([], List.replicate cap.run none)
    fun r : (α × World) × VSt × LS => ind (decide (G r.1.1 r.1.2 r.2.1))
  refine Rat.le_trans (le_of_eq' (((E_map _ _ _).trans ((E_bind _ _ _).trans (i0 _))).trans a)) (Rat.le_trans ?_ z)
  have b := E_mono_supp (d := (vaultSys E engI cap.run).init) fun s hs => safe_state hI (gR E cap) (fun _ _ => rfl) T [] s (h0 s hs) H
    (fun r : (α × World) × VSt × LS => ind (decide (G r.1.1 r.1.2 r.2.1)))
    (fun r : (α × World) × VH × VSt × LS => Skel.lsum (List.range cap.kg) fun j => ind (decide (OffV j r.2.1 r.2.2.1))) fun x h t p => by
      by_cases y : G x.1 x.2 t.1
      · obtain ⟨j, hj, hw⟩ := offV_of p.1.1 p.2 (hG _ _ _ y (rooted p.1.1.1 p.1.2))
        have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (OffV j h t.1))) (fun _ _ => ind_nonneg _)
          (List.mem_range.2 hj)
        simp only [decide_eq_true hw] at this
        exact Rat.le_trans (ind_le_one _) this
      · exact Rat.le_trans (le_of_eq' (congrArg ind (decide_eq_false y))) (lsum_nonneg fun _ _ => ind_nonneg _)
  have i2 : ∀ F F' : VSt × LS → Rat, (vaultSys E engI cap.run).init.E F ≤ (vaultSys E engI cap.run).init.E F' →
      F (.init, [], List.replicate cap.run none) ≤ F' (.init, [], List.replicate cap.run none) := fun F F' h =>
    Rat.le_trans (le_of_eq' (i1 F).symm) (Rat.le_trans h (le_of_eq' (i1 F')))
  have c := i2 _ _ b
  exact c
theorem fits_shut (U : Setup) (cap : Caps) {α : Type} (A : Adv α) :
    playV U cap A (fun _ s v => ¬ (FitShut U s v ∧ Rooted s)) eng ≤ cap.run * (1 / 2 ^ 384) :=
  playV_le U cap A _ fun _ _ _ a b c => a ⟨c, b⟩
end E2E
