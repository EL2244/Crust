import LargeFew.Proof.Wire.Sampled.Alter

/-! # A sampler costs its factor for each draw, and a helper draws once for an attempt -/
noncomputable section
namespace LargeFew.Wire.Sampling
open Common Common.KeyOnly Function Classical Finset Ends
open MoulinTables (Name Shares)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} (g : Bytes → Out) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (key : Key)

abbrev Ans (R : Rings p) := Two (fun _ : Bytes => Out) (Move.Reply (R := R))
def wiredBy (ν : Shares → PMF Pair) : (x : Bytes ⊕ Move R) → Stand R → OnCells R (Ans R x × Stand R)
  | .inl z, u => pure (g z, u)
  | .inr x, u => hashed g (moveBy ν C C' Cs Q key x u)
/-- The game with the sampler, as a host. -/
def late (ν : Shares → PMF Pair) : (x : Bytes ⊕ Move R) → Stand R × Cells R → PMF (Ans R x × Stand R × Cells R) := under (ro Table.law) (wiredBy g C C' Cs Q key ν)
/-- The state after a hand-off. -/
def handed (u : Stand R) (a : p.Helper) (x : p.Req) (y : Named R) (V : Vault p) : Stand R :=
  (⟨u.1.book.handing a x, update u.1.named x (some ((u.1.named x).getD y)), V⟩, update u.2 x (some ((u.2 x).getD u.1.vault.nonces)))
variable {g C C' Cs Q key} {ν ν' : Shares → PMF Pair}
theorem hashed_message (V : Vault p) (y : Named R) (x a) (f : Handed R → α) :
    hashed g (hand C C' Cs key V y x a >>= fun u => (fun c => f ⟨u.1, u.2, c⟩) <$> macs Cs x a) = f <$> message C C' Cs key V y x a := by
  rw [← lift_hand, ← lift_macs, message, ← onCells_map, ← hashed_lift (g := g)]
  simp only [_root_.map_bind, Functor.map_map, lift_bind, lift_map]
theorem late_hand (a x y) (u : Stand R) (T : Cells R) : late g C C' Cs Q key ν (.inr (.hand a x y)) (u, T) = if Goes Q u.1.book a x then
      (drawing ν C ((u.1.named x).getD y) ((u.2 x).getD u.1.vault.nonces) x a u.1.vault).bind fun V =>
        (lawWith (ro Table.law) (message C C' Cs key V ((u.1.named x).getD y) x a) T).map fun r => (some r.1, handed u a x y V, r.2)
    else .pure (none, u, T) := by
  obtain ⟨D, seen⟩ := u
  simp only [late, under, wiredBy, moveBy, booked_hand, pure_bind]
  by_cases c : Goes Q D.book a x
  · simp only [if_pos c, if_true]
    rw [hashed_bind, hashed, via_sample, lawWith_sample_seq, PMF.map_bind]
    refine congrArg _ (funext fun V => ?_)
    erw [hashed_message (f := fun m => (some m, handed (D, seen) a x y V))]
    rw [lawWith_map, PMF.map_comp]; rfl
  · simp only [if_neg c, if_false]; exact PMF.pure_map ..
theorem late_other {x : Bytes ⊕ Move R} (hx : ∀ y, x = .inr y → ¬ Hands y) (u : Stand R) (T : Cells R) : late g C C' Cs Q key ν x (u, T) =
    (under (ro Table.law) (wired g C C' Cs Q key) x (u.1, T)).map fun r => (r.1, (r.2.1, u.2), r.2.2) := by
  obtain ⟨D, seen⟩ := u
  rcases x with z | x
  · simp only [late, under, wiredBy, wired, lawWith_pure, PMF.pure_map]
  · have e : moveBy ν C C' Cs Q key x (D, seen) = (fun r => (r.1, r.2, seen)) <$> move C C' Cs Q key x D := by
      cases x <;> first | exact (hx _ rfl trivial).elim | rfl
    simp only [late, under, wiredBy, wired, e, hashed, via_map, lawWith_map, PMF.map_comp]; rfl
theorem wired_later {x : Bytes ⊕ Move R} (hx : ∀ y, x = .inr y → ¬ Hands y) (D : Desk R) (T : Cells R) :
    ∀ r ∈ (under (ro Table.law) (wired g C C' Cs Q key) x (D, T)).support, Later C Q D r.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_leaves (P := fun r : _ × Desk R => Later C Q D r.2) ?_ T y hy
  rcases x with z | x
  exacts [Later.rfl, leaves_via (move_later (hx x rfl)) _]
theorem cases_move (x : Bytes ⊕ Move R) : (∃ a y z, x = .inr (.hand a y z)) ∨ ∀ y, x = .inr y → ¬ Hands y := by
  rcases x with z | x
  · exact .inr nofun
  · cases x <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr (by rintro _ ⟨⟩; exact id)

theorem ratio_fold {γ σ : Type} {F : ℝ≥0∞} (c : γ → Prop) {f f' : σ → γ → PMF σ} (h : ∀ s z, RatioLe (if c z then F else 1) (f s z) (f' s z)) (l : List γ) (s : σ) :
    RatioLe (F ^ l.countP (c ·)) (l.foldlM f s) (l.foldlM f' s) := by
  induction l generalizing s with
  | nil => exact .of_eq rfl (by simp)
  | cons z l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    refine ((h s z).bind fun s _ => ih s).mono (le_of_eq ?_)
    by_cases e : c z <;> simp [e, pow_succ, mul_comm]
theorem nameOf_inj {b g s g' s' : ℕ} (h : nameOf b g s = nameOf b g' s') : g = g' ∧ s = s' := by simpa [Nat.pair_eq_pair] using h
abbrev Place (R : Rings p) := Fin p.most × Slot R × Fin p.T₂
def nm (x : p.Req) (z : Place R) : Name := nameOf x.attempts z.1 z.2.1
def Mine (x : p.Req) (a : p.Helper) (z : Place R) : Prop := nm x z ∈ x.allAttempts ∧ p.maker x (nm x z) z.2.2 = a
def trim (t : Fin p.T₂) (u : Pair) : Pair := (if t.val < p.T₁ then u.1 else 0, u.2)
def put (x : p.Req) (n : Name) (t : Fin p.T₂) (V : Vault p) (u : Pair) : Vault p :=
  { V with noise := update V.noise x (update (V.noise x) n (update (V.noise x n) t (trim t u))) }
variable (C) in
def shareOf (y : Named R) (X : Name → Pair) (x : p.Req) (n : Name) (t : Fin p.T₂) : Shares := ((y.split n).fixed (corrupt C x n) n).shares n X t
theorem drawing_eq (y : Named R) (X x a V) : drawing ν C y X x a V = (univ : Finset (Place R)).toList.foldlM (fun V z =>
    if Mine x a z then put x (nm x z) z.2.2 V <$> ν (shareOf C y X x (nm x z) z.2.2) else pure V) V := by
  unfold drawing; congr 1; funext V z
  by_cases c : Mine x a z
  · rw [if_pos c]; exact if_pos c
  · rw [if_neg c]; exact if_neg c
theorem nm_inj {x : p.Req} {z z' : Place R} (e : nm x z = nm x z') (t : z.2.2 = z'.2.2) : z = z' :=
  Prod.ext (Fin.ext (nameOf_inj e).1) (Prod.ext (Fin.ext (nameOf_inj e).2) t)
theorem drawing_ratio {F : ℝ≥0∞} (h : ∀ a, RatioLe F (ν a) (ν' a)) (ok : p.Ok) (y : Named R) (X x a V) :
    RatioLe (F ^ #x.allAttempts) (drawing ν C y X x a V) (drawing ν' C y X x a V) := by
  rw [drawing_eq, drawing_eq]
  refine (ratio_fold (Mine x a) (fun s z => ?_) _ V).mono (pow_le_pow_right₀ (h default).one_le ?_)
  · by_cases c : Mine x a z
    · simp only [if_pos c]; exact (h _).map _
    · simp only [if_neg c]; exact .refl _
  · rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
    refine card_le_card_of_injOn (nm x) (fun z hz => ?_) fun z hz z' hz' e => ?_
    · exact (by simpa using hz : Mine x a z).1
    · have a₁ := (by simpa using hz : Mine x a z).2
      have a₂ := (by simpa using hz' : Mine x a z').2
      rw [← e] at a₂
      exact nm_inj e (ok.distinct _ _ (a₁.trans a₂.symm))
/-- The attempts that a has handed. -/
def given (B : Book p) (a : p.Helper) : Finset Name := {n ∈ B.begun | ∃ x, (a, x) ∈ B.handed ∧ n ∈ x.allAttempts}
/-- The draws that may still come. -/
def room (Q : ℕ) (B : Book p) : ℕ := ∑ a, (Q - #(given B a))
theorem given_mono {B B' : Book p} (h : B'.Stocked C Q) (s : B.handed ⊆ B'.handed) (a) : given B a ⊆ given B' a := fun n hn => by
  obtain ⟨-, x, m, e⟩ := mem_filter.1 hn
  exact mem_filter.2 ⟨(h.handed a x (s m)).begun e, x, s m, e⟩
theorem room_le {B B' : Book p} (h : B'.Stocked C Q) (s : B.handed ⊆ B'.handed) : room Q B' ≤ room Q B :=
  sum_le_sum fun a _ => Nat.sub_le_sub_left (card_le_card (given_mono h s a)) _
theorem fresh_hand {B : Book p} (h : B.Stocked C Q) {a x} (t : B.Hands Q a x) : (a, x) ∉ B.handed := fun m => by
  obtain ⟨z, hz⟩ := t.1.2.1
  exact ((h.handed a x m).gone _ (.inl ⟨z, hz, rfl⟩)).1 (t.2.2.2.1 (.inl ⟨z, hz, rfl⟩))
theorem handing_stocked {B : Book p} (h : B.Stocked C Q) {a x} (t : B.Hands Q a x) : (B.handing a x).Stocked C Q :=
  h.next (Cs := ∅) (G := fun _ => True) (.quiet (.hand t))
theorem room_hand {B : Book p} (h : B.Stocked C Q) {a x} (t : B.Hands Q a x) : room Q (B.handing a x) + #x.allAttempts ≤ room Q B := by
  have h' := handing_stocked h t
  have sub : B.handed ⊆ (B.handing a x).handed := Set.subset_insert ..
  have big : #(given B a) + #x.allAttempts ≤ #(given (B.handing a x) a) := by
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset (given_mono h' sub a) fun n hn => mem_filter.2 ⟨mem_union_right _ hn, x, .inl rfl, hn⟩)
    · refine disjoint_left.2 fun n hn hx => ?_
      obtain ⟨-, x', m, e⟩ := mem_filter.1 hn
      obtain ⟨z, u, u'⟩ := common_bundle (y := .attempt n) e hx
      exact ((h.handed a x' m).gone z u).1 (t.2.2.2.1 u')
  have cap : #(given (B.handing a x) a) ≤ Q := (card_le_card (filter_subset ..)).trans h'.cap
  unfold room
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase univ (fun a => Q - #(given B a)) (mem_univ a)]
  have := sum_le_sum fun b (_ : b ∈ univ.erase a) => Nat.sub_le_sub_left (card_le_card (given_mono h' sub b)) Q
  omega
theorem late_ratio {F : ℝ≥0∞} (h : ∀ a, RatioLe F (ν a) (ν' a)) (ok : p.Ok) (A : Player R α) (u : Stand R × Cells R) (hu : u.1.1.book.Stocked C Q)
    (φ : α × Stand R × Cells R → ℝ≥0∞) :
    mean (lawWith (late g C C' Cs Q key ν) A u) φ ≤ F ^ room Q u.1.1.book * mean (lawWith (late g C C' Cs Q key ν') A u) φ := by
  have one := (h default).one_le
  induction A generalizing u with
  | ret a => exact le_mul_of_one_le_left' (one_le_pow₀ one)
  | draw l k ih => simp only [lawWith, mean_bind]; rw [← mean_mul]; exact mean_mono _ fun b _ => ih b u hu
  | ask x k ih =>
    obtain ⟨u, T⟩ := u
    simp only [lawWith, mean_bind]
    rcases cases_move x with ⟨a, x, y, rfl⟩ | hx
    · rw [late_hand, late_hand]
      split_ifs with c
      · simp only [mean_bind, mean_map]
        refine (mean_mono _ fun V _ => mean_mono _ fun r _ => ih _ _ (handing_stocked hu c.2)).trans ?_
        simp only [mean_mul, show ∀ V, (handed u a x y V).1.book = u.1.book.handing a x from fun _ => rfl]
        refine (mul_le_mul_right (RatioLe.mean_le (drawing_ratio h ok _ _ _ _ _) _) _).trans ?_
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_left (pow_le_pow_right₀ one (room_hand hu c.2)) _
      · simp only [mean_pure]; exact ih _ _ hu
    · rw [late_other hx, late_other hx, mean_map, mean_map, ← mean_mul]
      refine mean_mono _ fun r hr => ?_
      have := (wired_later hx _ _ r hr).1 hu
      exact (ih _ _ this.1).trans (mul_le_mul_left (pow_le_pow_right₀ one (room_le this.1 this.2)) _)
theorem room_first : room Q ({} : Book p) = Q * p.N := by simp [room, given, mul_comm]

end LargeFew.Wire.Sampling
