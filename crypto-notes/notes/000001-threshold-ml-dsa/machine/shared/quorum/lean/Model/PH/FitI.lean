import Model.PH.FitA
import Model.TheoremC
import Model.Theorem
set_option exponentiation.threshold 400
namespace E2E.PB
open MM Fields Classical Skel Skel.Dist Skel.Prog Tr
attribute [local irreducible] unifT Par.step Par.stepKB Par.stepR Par.fresh form stored verifyProg
variable {E : Env} {cap : Caps} {α : Type}

/-- An event on histories that the invariant excludes has no chance. -/
theorem never (j : Nat) (B : VH → Prop) (hB : ∀ k s, Inv E cap k j s → ¬ B s.1) (T : Prog VQ VA α) :
    ((guard E cap (vaultSys E engI cap.run)).init.E fun s =>
      (T.run (guard E cap (vaultSys E engI cap.run)).step s).E fun r => ind (decide (B r.2.1))) ≤ 0 := by
  have i0 : ∀ G : VH × (VSt × LS) → Rat, (guard E cap (vaultSys E engI cap.run)).init.E G
      = G ([], (.init, ([], List.replicate cap.run none))) := fun G =>
    ((E_map _ _ _).trans (E_map _ _ _)).trans (((E_bind _ _ _).trans (E_pure _ _)).trans
      ((E_map _ _ _).trans (E_iid_det (d := engI.init) (x := none) (fun G => E_pure _ G) _ _)))
  refine Rat.le_trans (le_of_eq' ((i0 _).trans (run_congr (guard_eqv E cap) T _ _))) ?_
  have e := E_run_via (guarded E cap (core1 E none j)) lz T ([], {}) [] fun r => ind (decide (B r.2.1.1))
  refine Rat.le_trans (run_sim FlatRel (flat_step E cap j) T _ (([], {}), []) ⟨rfl, rfl, rfl, ⟨cap.run, rfl⟩, rfl, rfl⟩ _
    (fun r => ind (decide (B r.2.1.1))) (fun x t t' h => by rw [← h.h]; exact Rat.le_refl) fun r => ind_nonneg _) ?_
  refine Rat.le_trans (le_of_eq' (e.symm.trans (val_early E cap j (fun s _ => ind (decide (B s.1))) T ([], {}) []))) ?_
  refine E_le_const _ Rat.le_refl fun k _ => Rat.le_trans ?_ (le_of_eq' (val_zero _ (fun s _ => ind (decide (B s.1))) _ (inv_keeps E cap k j)
    (fun s _ I => by rw [decide_eq_false (hB k s I)]; rfl) T _ [] (inv_init E cap k j)))
  refine val_le_right _ _ _ _ (fun s => Base E cap k j s.1 s.2) (Ra.Link k) (base_keeps E cap k j) (fun _ _ => ind_le_one _)
    (fun _ _ => ind_nonneg _) (fun s s' τ c => by rw [c.1]; exact Rat.le_refl) ?_ T _ _ [] (base_init E cap k j)
    ⟨rfl, rfl, rfl, rfl, fun n _ _ _ _ c => (by simp at c), fun _ _ => ⟨rfl, rfl⟩, fun p => by simp [G2.disk]⟩
  rintro ⟨h, s⟩ ⟨h', g⟩ τ q f f' B ⟨e, L⟩ hf h0
  obtain rfl : h = h' := e
  rw [ex_guarded, ex_guarded]
  split
  · exact Ra.step_link B L ‹_› τ _ _ (fun a t t' τ c => hf a _ _ τ ⟨rfl, c⟩) fun _ _ => h0 _ _
  · exact Rat.le_refl
theorem safe_hist {T : Prog VQ VA α} {h : VH} {P : α → VH → Prop} (a : PA.Safe E cap T h P) (b : AllLegal E cap h ∧ Func h) :
    PA.Safe E cap T h fun x h' => P x h' ∧ AllLegal E cap h' ∧ Func h' := by
  induction T generalizing h with
  | ret x => exact ⟨a, b⟩
  | coin d k ih => exact fun y hy => ih y (a y hy) b
  | ask q k ih =>
    refine ⟨a.1, fun y hy => ih y (a.2 y hy) ⟨⟨a.1, b.1⟩, fun x z m => ?_⟩⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; rw [PA.tbl_hash, look, if_pos rfl]
    · exact (PA.ext_cons hy).tbl _ _ (b.2 _ _ m)
def Off (j : Nat) (h : VH) : Prop := Func h ∧ ∃ n, (∃ m, (h.firsts .keygen)[j]? = some m ∧ h.Root n m) ∧ ¬ HFit h n
theorem off_of {U : Setup} {s : World} {h : VH} (I : PA.Inv U E s h cap) (b : AllLegal E cap h ∧ Func h) (c : ¬ FitSaid U s) :
    ∃ j, j < cap.kg ∧ Off j h := by
  have ex : ∃ n, ¬ HFit h n := Classical.byContradiction fun z => c fun n r p a hr =>
    let ⟨m, fam, x, u, v⟩ := Classical.byContradiction (fun y => z ⟨n, y⟩) _ p a (I.1.par hr)
    ⟨m, fam, x, u, fun i l ⟨w, e, f, g⟩ => v i l ⟨w, e, I.1.said _ _ _ _ f, g⟩⟩
  obtain ⟨n, no⟩ := ex
  have fv : ∃ i st J L v, h.Formed n i (.v st J L) v := Classical.byContradiction fun z => no fun R p a _ =>
    onLine_none fun i l ⟨w, v, f, g⟩ => by
      obtain ⟨st, J, L, rfl, -⟩ | ⟨G, J, L, rfl, -⟩ := share_cases g
      · exact z ⟨_, _, _, _, _, f⟩
      · obtain ⟨h', R', cs, sf, -, -, -, -, vs, -, ⟨e, H, -, -, len, al, -⟩, -⟩ := formed_facts b.1 f
        obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (show 0 < H.length by omega)
        obtain ⟨_, ⟨st, L', rfl⟩, y⟩ := al u hu
        exact z ⟨_, _, _, _, _, formed_mono sf y⟩
  obtain ⟨i, st, J, L, v, f⟩ := fv
  obtain ⟨h', R, cs, sf, -, -, -, -, m, k, d, -, -, -, -, -, -, -, pa, -⟩ := formed_facts b.1 f
  have pa := parent_mono sf pa
  obtain ⟨_, p, u, -, st⟩ := id pa
  obtain ⟨_, _, _, -, -, -, -, -, -, -, n0, r, -, hr, rt, hk, i0, c0, ps⟩ := I.1.diskFact st
  obtain ⟨j, lt, e⟩ := I.index hr hk ps
  exact ⟨j, lt, b.2, n, ⟨n0, e, .step pa rt⟩, no⟩
end E2E.PB

namespace E2E
open MM Fields Classical Skel Skel.Dist PB PC

theorem fits_said (U : Setup) (cap : Caps) {α : Type} (A : Adv α) : play U cap false A (unfit U) eng ≤ cap.run * (1 / 2 ^ 384) := by
  refine Rat.le_trans (hopE hopEB hopEP hopEK hopER U cap false α A _) (Rat.le_trans (Rat.add_le_add_right.2 ?_) (le_of_eq' (Rat.zero_add _)))
  refine E_le_const _ Rat.le_refl fun E _ => ?_
  have H := PA.Safe.via (E := E) (cap := cap) (I := fun s h => PA.Inv U E s h cap ∧ Wr s)
    (fun _ _ q I => PC.safe_all (PA.safe_ctrl false I.1 q) (wr_ctrl U cap E false I.2 q)) (A E) {} [] ⟨PA.inv_init, Wr.init⟩
  have H' : PA.Safe E cap (((A E).via (ctrl U cap E false) {}).bind fun r => unfit U E r.1 r.2) []
      fun x h => x = true → ∃ j, j < cap.kg ∧ Off j h := (safe_hist H ⟨trivial, fun _ _ m => nomatch m⟩).bind fun r _ I c =>
    off_of I.1.1 I.2 fun z => of_decide_eq_true c ⟨z, rooted I.1.1.1 I.1.2⟩
  generalize ((A E).via (ctrl U cap E false) {}).bind (fun r => unfit U E r.1 r.2) = T at H' ⊢
  obtain ⟨I, h0, hI⟩ := hopA1 E cap
  have z := Skel.lsum_le (u := List.range cap.kg) fun j _ =>
    never (E := E) (cap := cap) j (Off j) (fun k s i ⟨a, n, b, c⟩ => c (Tr.hfit (h := s.1) (g := s.2) i a ((i.1.lin n).2 b))) T
  rw [Skel.lsum_zero] at z
  refine Rat.le_trans ?_ z
  generalize vaultSys E engI cap.run = S at *
  have e : Skel.lsum (List.range cap.kg) (fun j => (guard E cap S).init.E fun s => (T.run (guard E cap S).step s).E fun r => ind (decide (Off j r.2.1))) =
      S.init.E fun s => (T.run (guard E cap S).step ([], s)).E fun r => Skel.lsum (List.range cap.kg) fun j => ind (decide (Off j r.2.1)) := by
    simp only [guard, E_map, E_lsum]
  rw [e]
  simp only [Prog.out, Pr, E_map, E_bind]
  refine E_mono_supp fun s hs => PA.Safe.run hI (guard E cap S).step (fun _ _ => rfl) T [] s (h0 s hs) H' (fun x => ind (id x)) _ fun x h' t hx => ?_
  cases x with
  | false => exact lsum_nonneg fun _ _ => ind_nonneg _
  | true =>
    obtain ⟨j, hj, hw⟩ := hx rfl
    have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (Off j h'))) (fun _ _ => ind_nonneg _) (List.mem_range.2 hj)
    simp only [decide_eq_true hw] at this
    exact this
end E2E
