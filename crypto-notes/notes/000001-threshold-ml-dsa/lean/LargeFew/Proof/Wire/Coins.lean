import LargeFew.Proof.Wire.Coins.Clash

/-! # Coins and MACs: from the true messages to those of the translator -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical Toss
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Signer} {B : Rec p} {M : Coins p} {T : Cells R} {G : Aims p}

def isHash : Post R → Bool := (· matches .hash ..)
def isMove : Post R → Bool := fun | .draw .. | .take .. | .list .. | .test .. => true | _ => false
theorem spots_le (h : Inv Cs B M T G) {x : Post R} (a : B.Allows C Cs x) : #(spots x) ≤ (isHash x).toNat + (p.most + p.T + 1) * (isMove x).toNat := by
  cases x <;> simp only [spots, isHash, isMove, card_empty, card_singleton, Bool.toNat_true, Bool.toNat_false, zero_le, mul_one, mul_zero]
  case hash => rfl
  case draw => exact card_image_le.trans (by rw [card_univ, Fintype.card_fin]; omega)
  case list => exact card_image_le.trans ((card_insert_le _ _).trans (by rw [a.2.1]; omega))
  case test => exact card_image_le.trans (by rw [(h.left _ _ _ _ _ (seedOn_left a.1)).2.2]; omega)
theorem aim_le (x : Post R) : (aim M Cs x).length ≤ (isMove x).toNat := by
  cases x <;> simp only [aim, List.length_nil, zero_le]
  exact Option.length_toList_le
theorem cut_run {D : Prog (Post R) Post.Reply Prop} {g u n : ℕ} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D B) (c : Law.Calls isHash D g ∧ Law.Calls isMove D u)
    (h : Inv Cs B M T G) (s : size T + (g + (p.most + p.T + 1) * u : ℕ) ≤ n) (a : G.length + u ≤ n) :
    mean (lawWith (under (ro Table.law) (mid C Cs False)) D (M, T)) (fun r => ind r.1) ≤ mean (lawWith (under (ro Table.law) (mid C Cs True)) D (M, T)) (fun r => ind r.1) +
      (ind (Bad T G) + (g + (p.most + p.T + 1) * u : ℕ) * (((2 * n : ℕ) : ℝ≥0∞) / 2 ^ 512)) := by
  induction D generalizing B M T G g u with
  | ret a => exact le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; rw [← mean_add_const]; exact mean_mono _ fun b hb => ih b (f b hb) ⟨c.1 b hb, c.2 b hb⟩ h s a
  | ask x k ih =>
    have sp := spots_le h f.1
    have bd := budget _ c.1.1 c.2.1 sp
    have am := aim_le (M := M) (Cs := Cs) x
    have c2 := c.2.1
    let G' := aim M Cs x ++ G
    have room : size T + unread (spots x) T + G'.length ≤ (2 * n : ℕ) := by
      have : unread (spots x) T ≤ g + (p.most + p.T + 1) * u := (card_filter_le _ _).trans (le_self_add.trans bd)
      rw [two_mul, Nat.cast_add]
      refine add_le_add (le_trans (by gcongr) s) (Nat.cast_le.2 ?_)
      rw [List.length_append]; omega
    obtain ⟨w, b⟩ := bad_run (G := G') (only_mid (C := C) (Cs := Cs) False x M) (mem_spots f.1) room
    let δ : ℝ≥0∞ := ((2 * n : ℕ) : ℝ≥0∞) / 2 ^ 512
    let F (cut : Prop) (r : (x.Reply × Coins p) × Cells R) := mean (lawWith (under (ro Table.law) (mid C Cs cut)) (k r.1.1) (r.1.2, r.2)) fun r => ind r.1
    let left : ℕ := g - (isHash x).toNat + (p.most + p.T + 1) * (u - (isMove x).toNat)
    have next (r) (hr : r ∈ (lawWith (ro Table.law) (mid C Cs False x M) T).support) (i : Inv Cs (B.after Cs x r.1.1) r.1.2 r.2 G') :
        F False r ≤ F True r + (ind (Bad r.2 G') + left * δ) := by
      refine ih r.1.1 (f.2 _ trivial) ⟨c.1.2 _, c.2.2 _⟩ i (le_trans ?_ s) (by rw [List.length_append]; omega)
      refine (add_le_add_left (w r hr) _).trans ?_
      rw [add_assoc, ← Nat.cast_add]; gcongr
    have close (F' : (x.Reply × Coins p) × Cells R → ℝ≥0∞) (e : ∀ r ∈ (lawWith (ro Table.law) (mid C Cs False x M) T).support, F False r ≤ F' r + (ind (Bad r.2 G') + left * δ)) :
        mean (lawWith (ro Table.law) (mid C Cs False x M) T) (F False) ≤ mean (lawWith (ro Table.law) (mid C Cs False x M) T) F' +
          (ind (Bad T G) + (g + (p.most + p.T + 1) * u : ℕ) * δ) := by
      refine (mean_mono _ e).trans ?_
      rw [mean_add, mean_add_const]
      refine add_le_add_right ((add_le_add_left (b.trans (add_le_add_left (ind_mono (aim_fresh h x)) _)) _).trans ?_) _
      rw [add_assoc, ← add_mul, ← Nat.cast_add]; gcongr
    simp only [lawWith, mean_bind, under, mean_map]
    by_cases t : ∃ j l own e ok, x = .test j l own e ok
    · obtain ⟨j, l, own, e, ok, rfl⟩ := t
      refine (close (fun r => F True ((r.1.1 ∧ ok, r.1.2), r.2)) fun r hr => ?_).trans (le_of_eq ?_)
      · have o := (only_mid (C := C) (Cs := Cs) False (.test j l own e ok) M).wp T r hr
        have hr' := hr
        simp only [mid, onCells_map] at hr'
        obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr'
        obtain ⟨c, e', got⟩ := wp_test M j l own e T v hv
        obtain ⟨i, bad⟩ := h.test f.1 o.1 o.2 got
        by_cases q : v.1.1 → ok
        · have : (v.1.1 ∧ (False → ok)) = ((v.1.1 ∧ (False → ok)) ∧ ok) := propext ⟨fun z => ⟨z, q z.1⟩, And.left⟩
          dsimp only; rw [← this]
          exact next _ hr (by rw [e']; exact i _ And.left)
        · have z : Bad v.2 G' := bad (by rw [e'] at q; exact of_not_imp q) (not_of_not_imp q)
          dsimp only; rw [ind_pos z]
          exact (mean_ind_le_one ..).trans (le_self_add.trans le_add_self)
      · simp only [mid, onCells_map, mean_lawWith_map, IsEmpty.forall_iff, and_true, forall_const, F, δ]
    · have e : mid C Cs True x M = mid C Cs False x M := by cases x <;> first | rfl | exact (t ⟨_, _, _, _, _, rfl⟩).elim
      rw [e]
      exact close (F True) fun r hr => next r hr (h.next f.1 (fun _ _ _ _ _ z => t ⟨_, _, _, _, _, z⟩) r hr)

/-- The seed of a List is unread, so it is a fresh draw. -/
theorem mid_le {D : Prog (Post R) Post.Reply Prop} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D {}) :
    win (mid C Cs True) {} D ≤ win (lean C Cs) {} D := by
  rw [win_eq, win_eq]
  let P : Table R → Prop := fun | .seed .. => False | _ => True
  refine fair_le (fun B s t => s.1 = t.1 ∧ (∀ z, P z → s.2 z = t.2 z) ∧ ∀ j n i, B.left (j, n, i) = none → s.2 (.seed j n i) = none)
    (fun B ⟨M, T⟩ ⟨_, T'⟩ x a ⟨e, r, u⟩ => ?_) f ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  cases e
  refine Coupled.map ?_
  by_cases t : ∃ j l last, x = .list j l last
  · obtain ⟨j, l, last, rfl⟩ := t
    have tail (b : Option p.Signer) {T T' : Cells R} (r : ∀ z, P z → T z = T' z) (u : ∀ j n i, B.left (j, n, i) = none → T (.seed j n i) = none) :
        Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = r'.1.2 ∧ (∀ z, P z → r.2 z = r'.2 z) ∧
          ∀ j' n i, (B.after Cs (R := R) (.list j l last) r.1.1).left (j', n, i) = none → r.2 (.seed j' n i) = none) 1 0
        (lawWith (ro Table.law) (onCells do
          let e : Word ← look (.seed j (l.coin.1.salt j) l.coin.2)
          (fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> M.tie j (l.coin.1.salt j) l.coin.2 e) T)
        (lawWith (ro Table.law) (onCells do
          let e ← sample (unif Word)
          (fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> M.tie j (l.coin.1.salt j) l.coin.2 e) T') := by
      rw [onCells_bind, onCells_bind, onCells_sample, lawWith_sample_seq]
      erw [onCells_look, lawWith_call_seq, ro_none _ (u _ _ _ a.2.2.2.1), PMF.bind_map]
      refine bind_rel (Coupled.refl _) fun e _ w => ?_
      subst w
      have o : Only P (onCells ((fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> M.tie j (l.coin.1.salt j) l.coin.2 e)) := ⟨trivial, fun _ => trivial⟩
      refine (o.coupled fun z pz => ?_).mono (fun s s' ⟨a, b, c, _⟩ => ⟨by rw [a], by rw [a], b, fun j' n i w => ?_⟩) le_rfl le_rfl
      · dsimp only; rw [update_of_ne (by rintro rfl; exact pz), r z pz]
      · simp only [Rec.after, update_apply] at w
        split_ifs at w with d
        rw [c _ id]; dsimp only
        rw [update_of_ne fun q => by cases q; exact d rfl, u _ _ _ w]
    simp only [mid, lean, onCells_ite]
    split_ifs
    · rw [onCells_bind, onCells_bind (M.barred ..), lawWith_seq, lawWith_seq]
      refine bind_rel ((only_barred (P := P) M j fun _ _ => trivial).coupled r) fun s s' ⟨a, b, c, _⟩ => ?_
      rw [← a]; exact tail _ b fun j n i w => (c _ id).trans (u j n i w)
    · exact tail none r u
  · have e : lean C Cs x M = mid C Cs True x M := by
      cases x <;> first | rfl | exact (t ⟨_, _, _, rfl⟩).elim | simp only [mid, lean, forall_const]
    have o : Only P (mid C Cs True x M) := by
      have mono {α : Type} {c : OnCells R α} {Q : Table R → Prop} (h : Only Q c) (i : ∀ z, Q z → P z) : Only P c := by
        induction c with
        | ret => trivial
        | draw l k ih => exact fun b => ih b (h b)
        | ask y k ih => exact ⟨i _ h.1, fun b => ih b (h.2 b)⟩
      refine mono (only_mid True x M) fun z w => ?_
      cases x with
      | other y => cases w; cases z <;> first | trivial | exact a trivial
      | list => exact (t ⟨_, _, _, rfl⟩).elim
      | hash => exact w.2 ▸ trivial
      | draw | macs | take => exact w.choose_spec ▸ trivial
      | test => exact w.choose_spec.2.2 ▸ trivial
    rw [e]
    refine (o.coupled r).mono (fun s s' ⟨a, b, c, _⟩ => ⟨by rw [a], by rw [a], b, fun j n i w => (c _ id).trans (u j n i ?_)⟩) le_rfl le_rfl
    rwa [(left_after x _).resolve_right t] at w

theorem _root_.LargeFew.Wire.stepCoins : StepCoins := fun p R C Cs D g u f c => by
  intro n
  have a := cut_run (M := {}) (T := fun _ => none) (G := []) (n := g + (p.most + p.T + 1) * u) f c ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    (by rw [show size (R := R) (fun _ => none) = 0 from Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun s w => w (by cases s <;> rfl)), zero_add])
    (by rw [List.length_nil, add_mul, add_mul]; omega)
  rw [← win_eq, ← win_eq, ind_neg, zero_add] at a
  swap
  · rintro (⟨s, _, _, _, w, _⟩ | ⟨_, w, _⟩)
    · cases s <;> cases w
    · cases w
  refine (real_le C Cs D).trans ((first_le C Cs f).trans ((second_le C Cs f).trans ((add_le_add (a.trans (add_le_add_left (mid_le f) _)) (guess_le f c)).trans ?_)))
  rw [add_assoc]
  refine add_le_add_right ?_ _
  rw [add_comm]
  refine add_le_add (le_trans ?_ le_add_self) ?_
  · rw [mul_one_div]; refine ENNReal.div_le_div_right ?_ _
    simp only [n]; push_cast; gcongr; exact le_add_self
  · rw [← mul_div_assoc]; refine ENNReal.div_le_div_right ?_ _
    simp only [n]; push_cast
    rw [mul_left_comm, ← pow_two]; gcongr; norm_num

end LargeFew.Wire.Coins'
