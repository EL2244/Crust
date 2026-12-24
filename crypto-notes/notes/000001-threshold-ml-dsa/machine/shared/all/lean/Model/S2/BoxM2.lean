import Model.S2.BoxM1
namespace E2E.S2.Bx.Mw
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {W : ISt K → Rat}

noncomputable def un (x : Call K) (s : ISt K) : Rat := I (look s.ro x = none)
theorem I_mono {p q : Prop} (h : p → q) : I p ≤ I q := by
  by_cases c : p
  · rw [I_pos c, I_pos (h c)]; exact Rat.le_refl
  · rw [I_neg c]; exact I_nonneg _
theorem reveal_le (L : List (KN K × Bytes)) (Bd : List (KN K × Bytes) → ISt K → Rat) (h0 : ∀ L s, 0 ≤ Bd L s) (h1 : ∀ s, W s ≤ Bd [] s)
    (h2 : ∀ e L (s : ISt K), (¬ ∃ c b, c.kind = e.1.opens ∧ (Call.key e.2 c, b) ∈ s.ro) → Bd L { s with opened := e :: s.opened } ≤ Bd (e :: L) s)
    (s : ISt K) (f : ISt K → Out K) (hf : ∀ o, Bn nk cm W (f { s with opened := o }) (W { s with opened := o })) :
    Bn nk cm W (ISt.reveal L s f) (Bd L s) := by
  induction L generalizing s with
  | nil => exact (hf s.opened).mono (h1 s)
  | cons e L ih =>
    unfold ISt.reveal
    exact .ite (fun _ => .fail (h0 _ _)) fun c => (ih { s with opened := e :: s.opened } hf).mono (h2 e L s fun z => c (.inl z))

theorem pot_un (x : Call K) : Pot False nk cm (un x) where
  nn _ := I_nonneg _
  mono _ _ m := I_mono (m.ro x)
  rev _ L _ st _ _ _ hs f hf := .coin (I_nonneg _) fun b _ =>
    (reveal_le (L b) (fun _ s => un x s) (fun _ _ => I_nonneg _) (fun _ => Rat.le_refl) (fun _ _ _ _ => Rat.le_refl) (st b) (f b) (hf b)).mono
      (I_mono ((hs b).1.ro x))

theorem owner_cons (s : ISt K) (e : KN K × Bytes) (v : Bytes) (c : KCall K) : ISt.owner { s with opened := e :: s.opened } v c =
    if e.2 = v ∧ e.1.opens ≠ none ∧ e.1.opens = c.kind then some e.1 else s.owner v c := by
  unfold ISt.owner
  by_cases p : e.2 = v ∧ e.1.opens ≠ none ∧ e.1.opens = c.kind
  · rw [if_pos p, List.find?_cons_of_pos (by exact decide_eq_true p)]; rfl
  · rw [if_neg p, List.find?_cons_of_neg (by simpa using p)]
theorem unread_mv {s s' : ISt K} (m : Mv s s') {x : Call K} (h : Unread s' x) : Unread s x := by
  obtain ⟨y, a, b⟩ := h
  refine ⟨y, ?_, m.priv y b⟩
  cases x with
  | pub c => cases a
  | key v c =>
    have e : s'.owner v c = s.owner v c := by
      rcases m.op with e | ⟨n, u, hn, e⟩
      · unfold ISt.owner; rw [e]
      · have := owner_cons s (n, u) v c
        rw [if_neg fun p => p.2.1 hn] at this
        rw [← this]; unfold ISt.owner; rw [e]
    show (s.owner v c).map _ = _
    rw [← e]; exact a
theorem len_mv {s s' : ISt K} (m : Mv s s') : s.opened.length ≤ s'.opened.length := by
  rcases m.op with e | ⟨n, u, _, e⟩ <;> rw [e]
  · exact Nat.le_refl _
  · exact Nat.le_succ _
theorem wgt_eq (M : Nat) (s : ISt K) (x : Call K) :
    wgt M s x = I (Unread s x ∧ s.opened.length ≤ M) + ((M - s.opened.length : Nat) : Rat) * w384 * un x s := by
  unfold wgt un I; congr
def hitB (x : Call K) (z : Bytes) : Prop := ∃ c, x = .key z c
noncomputable def RB (M : Nat) (x : Call K) (L : List (KN K × Bytes)) (s : ISt K) : Rat :=
  if s.opened.length + L.length ≤ M then
    un x s * Skel.lsum L (fun e => I (hitB x e.2)) + (I (Unread s x) + ((M - s.opened.length - L.length : Nat) : Rat) * w384 * un x s) else 0
theorem un_nn (x : Call K) (s : ISt K) : 0 ≤ un x s := I_nonneg _
theorem rest_nn (n : Nat) (x : Call K) (s : ISt K) : 0 ≤ (n : Rat) * w384 * un x s := Rat.mul_nonneg (cast_nn _ w384_nn) (un_nn x s)
theorem RB_nn (M x L) (s : ISt K) : 0 ≤ RB M x L s := by
  unfold RB; split
  · exact Rat.add_nonneg (Rat.mul_nonneg (un_nn x s) (Skel.lsum_nonneg fun _ _ => I_nonneg _)) (Rat.add_nonneg (I_nonneg _) (rest_nn ..))
  · exact Rat.le_refl
theorem RB_nil (M x) (s : ISt K) : wgt M s x ≤ RB M x [] s := by
  rw [wgt_eq]; unfold RB
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Skel.lsum_nil, Rat.mul_zero, Rat.zero_add]
  split
  · exact Rat.add_le_add_right.2 (I_mono fun h => h.1)
  · rename_i c
    rw [I_neg fun h => c h.2, show M - s.opened.length = 0 by omega]; simp
theorem le_add_l' {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem le_add_r' {a b : Rat} (h : 0 ≤ b) : a ≤ b + a := by grind
theorem ar1 {u a h S a' r : Rat} (h1 : a' ≤ a + u * h) : u * S + (a' + r) ≤ u * (h + S) + (a + r) := by grind
theorem RB_cons (M x) (e : KN K × Bytes) (L) (s : ISt K) (hn : ¬ ∃ c b, c.kind = e.1.opens ∧ (Call.key e.2 c, b) ∈ s.ro) :
    RB M x L { s with opened := e :: s.opened } ≤ RB M x (e :: L) s := by
  unfold RB
  simp only [List.length_cons]
  by_cases c : s.opened.length + (L.length + 1) ≤ M
  · rw [if_pos (by omega), if_pos c, Skel.lsum_cons, show M - (s.opened.length + 1) - L.length = M - s.opened.length - (L.length + 1) by omega]
    refine ar1 (u := un x s) ?_
    have z := Rat.mul_nonneg (un_nn x s) (I_nonneg (hitB x e.2))
    by_cases u : Unread { s with opened := e :: s.opened } x
    · rw [I_pos u]
      obtain ⟨y, a, b⟩ := u
      cases x with
      | pub c => cases a
      | key v c =>
        have a' : (ISt.owner { s with opened := e :: s.opened } v c).map (fun n => (n, c)) = some y := a
        rw [owner_cons] at a'
        split at a'
        · rename_i p
          have n0 : look s.ro (.key v c) = none := look_none fun z m => hn ⟨c, z, p.2.2.symm, p.1 ▸ m⟩
          have := I_nonneg (Unread s (.key v c))
          have e1 : un (.key v c) s = 1 := I_pos n0
          have e2 : I (hitB (.key v c) e.2) = 1 := I_pos ⟨c, p.1 ▸ rfl⟩
          rw [e1, e2, Rat.one_mul]; exact le_add_r' this
        · rw [I_pos (show Unread s (.key v c) from ⟨y, a', b⟩)]; exact le_add_l' z
    · rw [I_neg u]; exact Rat.add_nonneg (I_nonneg _) z
  · rw [if_neg (by omega), if_neg c]; exact Rat.le_refl
theorem ar2 {u S n w a a' r : Rat} (h : S ≤ n * w) (hu : 0 ≤ u) (ha : a' ≤ a) : u * S + (a' + r * w * u) ≤ a + (r + n) * w * u := by
  have := Rat.mul_le_mul_of_nonneg_left h hu; grind

theorem pot_wgt (M : Nat) (x : Call K) : Pot True nk cm fun s => wgt M s x where
  nn s := by rw [wgt_eq]; exact Rat.add_nonneg (I_nonneg _) (rest_nn ..)
  mono s s' m := by
    have := len_mv m
    rw [wgt_eq, wgt_eq]
    refine add_le' (I_mono fun h => ⟨unread_mv m h.1, by omega⟩) (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (I_mono (m.ro x)) (cast_nn _ w384_nn)) (Rat.mul_le_mul_of_nonneg_right (cast_le (by omega) w384_nn) (un_nn x s)))
  rev d L s st n hL hP hs f hf k := by
    rw [IV_coin]
    refine Rat.le_trans (E_mono _ fun b => (reveal_le (L b) (RB M x) (RB_nn M x) (RB_nil M x) (RB_cons M x) (st b) (f b) (hf b)).out k) ?_
    have hH : d.E (fun b => Skel.lsum (L b) fun e => I (hitB x e.2)) ≤ n * w384 := by
      cases x with
      | pub c =>
        exact E_le_const _ (cast_nn _ w384_nn) fun b _ => by
          rw [Skel.lsum_congr (g := fun _ => 0) fun e _ => I_neg fun ⟨_, z⟩ => (nomatch z), Skel.lsum_zero]; exact cast_nn _ w384_nn
      | key v c => exact Rat.le_trans (E_mono _ fun b => Skel.lsum_le fun e _ => I_mono fun ⟨_, z⟩ => by cases z; rfl) (hP trivial v)
    rw [wgt_eq]
    by_cases c : s.opened.length + n ≤ M
    · have one : ∀ b, RB M x (L b) (st b) ≤ un x s * Skel.lsum (L b) (fun e => I (hitB x e.2)) +
          (I (Unread s x) + ((M - s.opened.length - n : Nat) : Rat) * w384 * un x s) := fun b => by
        have e : un x (st b) = un x s := by unfold un; rw [(hs b).2.2]
        unfold RB
        rw [(hs b).2.1, hL b, if_pos c, e]
        exact Rat.add_le_add_left.2 (Rat.add_le_add_right.2 (I_mono (unread_mv (hs b).1)))
      refine Rat.le_trans (E_le_add d (Rat.add_nonneg (I_nonneg _) (rest_nn ..)) fun b _ => one b) ?_
      rw [E_mul_left, show M - s.opened.length = (M - s.opened.length - n) + n by omega, Rat.natCast_add, Nat.add_sub_cancel]
      exact ar2 hH (un_nn x s) (I_mono fun h => ⟨h, by omega⟩)
    · refine E_le_const _ (Rat.add_nonneg (I_nonneg _) (rest_nn ..)) fun b _ => ?_
      unfold RB
      rw [(hs b).2.1, hL b, if_neg c]; exact Rat.add_nonneg (I_nonneg _) (rest_nn ..)

theorem supp_le {α : Type} {d : Dist α} {f : α → Rat} (h0 : ∀ a, 0 ≤ f a) {y : α} (hy : d.Supp y) (h : d.E f ≤ 0) : f y ≤ 0 := by
  obtain ⟨w, hw, p⟩ := hy
  have t : ∀ l : List (α × Rat), (∀ z ∈ l, 0 ≤ z.2) → (y, w) ∈ l → w * f y ≤ Skel.lsum l fun z => z.2 * f z.1 := fun l => by
    induction l with
    | nil => exact fun _ m => nomatch m
    | cons z l ih =>
      intro n m
      have a := Rat.mul_nonneg (n z List.mem_cons_self) (h0 z.1)
      have b : 0 ≤ Skel.lsum l fun z => z.2 * f z.1 := Skel.lsum_nonneg fun u hu => Rat.mul_nonneg (n u (List.mem_cons_of_mem _ hu)) (h0 _)
      rw [Skel.lsum_cons]
      rcases List.mem_cons.1 m with e | m
      · subst e; grind
      · have := ih (fun u hu => n u (List.mem_cons_of_mem _ hu)) m; grind
  have a := Rat.le_trans (t _ d.nn hw) h
  apply Classical.byContradiction; intro c
  have := Rat.mul_pos p (Rat.not_le.1 c); grind

end E2E.S2.Bx.Mw
