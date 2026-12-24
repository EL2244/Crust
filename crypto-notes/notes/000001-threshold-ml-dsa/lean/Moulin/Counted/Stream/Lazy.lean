import Moulin.Counted.Stream.LazyBase
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit.Lazy
open Cost.Val Cost.Circuit.Shape Cost.Circuit.Ab'

def Good' (o : Option Laid) (B : Ab') (F : Need → ℕ) (N : Need → Need) : Prop :=
  ∃ x, o = some x ∧ B.Has x.out ∧ ∀ d D : Need, d.Le' D → x.pre + (x.back d).1 ≤ F D ∧ (x.back d).2.Le' (N D)
class Lz' (L : Lent) (a g : ℕ) (c : Code) (A : Ab') (B : outParam Ab') (F : outParam (Need → ℕ)) (N : outParam (Need → Need)) : Prop where
  out : ∀ t, A.Has t → Good' (lay L a g c t) B F N
variable {L : Lent} {a g : ℕ} {b c c' : Code} {A A' B B' U X Y S : Ab'} {F F' G : Need → ℕ} {N N' M : Need → Need} {i k p q s s' w r n : ℕ}
theorem good_laid' {u : Shape} {m : ℕ} {f : Need → ℕ × Need} (h : B.Has u) (h0 : ∀ D, m + 1 ≤ F D)
    (h1 : ∀ d D : Need, d.Le' D → d ≠ .none → u.value = none → m + 1 + (f d).1 ≤ F D ∧ (f d).2.Le' (N D)) : Good' (laid u m f) B F N := by
  refine ⟨_, rfl, h, fun d D e => ?_⟩
  dsimp only
  cases v : u.value with
  | some _ => exact ⟨h0 D, none_le' _⟩
  | none => cases d; exacts [⟨h0 D, none_le' _⟩, h1 _ D e nofun v, h1 _ D e nofun v]
theorem Lz'.into (h : Lz' L a g c A B F N) (e : B.Sub B') : Lz' L a g c A B' F N :=
  ⟨fun t p => let ⟨x, h1, h2, h3⟩ := h.out t p; ⟨x, h1, e _ h2, h3⟩⟩
theorem Lz'.«from» (h : Lz' L a g c A B F N) (e : A'.Sub A) : Lz' L a g c A' B F N := ⟨fun t p => h.out t (e t p)⟩
theorem Lz'.sh (h : Lz' L a g c A B F N) : Sh' L a g c A B := ⟨fun t p => let ⟨x, h1, h2, _⟩ := h.out t p; ⟨x, h1, h2⟩⟩
theorem back_none' {t : Shape} {x : Laid} (h : lay L a g c t = some x) : x.back .none = (0, .none) := by
  have l {u m f} (e : laid u m f = some x) : x.back .none = (0, .none) := by cases e; dsimp only; split <;> first | rfl | (rename_i e; exact (e rfl).elim)
  cases c <;> simp only [lay, called, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq] at h
  case op o =>
    split at h
    · cases h
    · exact l h
    · unfold wired at h; dsimp only at h
      split at h <;> first | exact l h | cases h | (split at h <;> first | exact l h | cases h | (split at h <;> first | exact l h | cases h))
  case ite => obtain ⟨k, -, h⟩ := h; split at h <;> simp only [Option.bind_eq_some_iff] at h
              · obtain ⟨_, -, _, -, h⟩ := h; exact l h
              all_goals obtain ⟨_, -, h⟩ := h; exact l h
  case pair => obtain ⟨_, -, _, -, h⟩ := h; exact l h
  case comp => obtain ⟨_, -, _, -, h⟩ := h; exact l h
  case ask => obtain ⟨_, -, h⟩ := h; exact l h
  case keep => obtain ⟨_, -, h⟩ := h; exact l h
  all_goals exact l h
theorem Lz'.of (h : Gt' L a g c A B n) : Lz' L a g c A B (fun _ => n) (ask' · .all) := ⟨fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h.out t p
  refine ⟨x, h1, h2, fun d D e => ⟨h3 d, ?_⟩⟩
  by_cases z : d = .none
  · rw [z, back_none' h1]; exact none_le' _
  · exact ask_le' e z (Need.le_all' _)⟩

instance lz_num : Lz' L a g (.num i) A (kn (num i)) (fun _ => 1) fun _ => .none :=
  ⟨fun _ _ => good_laid' rfl (fun _ => le_rfl) fun _ _ _ _ v => nomatch v⟩
instance lz_fst [h : Parts A X Y k] : Lz' L a g .fst A X (fun _ => k + 1) fun D => ask' D (.part 1 D .none) := ⟨fun t p =>
  have q := h.out t p
  good_laid' q.1 (fun _ => Nat.succ_le_succ q.2.2.1) fun _ _ e z _ => ⟨Nat.succ_le_succ q.2.2.1, ask_le' e z ⟨le_rfl, e, trivial⟩⟩⟩
instance lz_snd [h : Parts A X Y k] : Lz' L a g .snd A Y (fun _ => k + 1) fun D => ask' D (.part 1 .none D) := ⟨fun t p =>
  have q := h.out t p
  good_laid' q.2.1 (fun _ => Nat.succ_le_succ q.2.2.2) fun _ _ e z _ => ⟨Nat.succ_le_succ q.2.2.2, ask_le' e z ⟨le_rfl, trivial, e⟩⟩⟩
instance lz_pair [h : Lz' L a g c A X F N] [h' : Lz' L a g c' A Y F' N'] :
    Lz' L a g (.pair c c') A (Ab'.node X Y) (fun D => F D.fst + F' D.snd + 1) fun D => (N D.fst).union (N' D.snd) := ⟨fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h.out t p; obtain ⟨y, k1, k2, k3⟩ := h'.out t p
  rw [lay, h1, k1]
  refine good_laid' (has_both h2 k2) (fun D => ?_) fun d D e _ _ => ?_
  · have := (h3 _ _ (none_le' D.fst)).1; have := (k3 _ _ (none_le' D.snd)).1; omega
  · have u := h3 _ _ (fst_le' e); have v := k3 _ _ (snd_le' e)
    exact ⟨by have := u.1; have := v.1; dsimp only; omega, union_mono' u.2 v.2⟩⟩
instance lz_comp [h' : Lz' L a g c' A X F' N'] [h : Lz' L a g c X Y F N] :
    Lz' L a g (.comp c c') A Y (fun D => F D + F' (N D) + 1) fun D => N' (N D) := ⟨fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h'.out t p; obtain ⟨y, k1, k2, k3⟩ := h.out _ h2
  rw [lay, h1]; change Good' ((lay L a g c x.out).bind _) _ _ _; rw [k1]
  refine good_laid' k2 (fun D => ?_) fun d D e _ _ => ?_
  · have := (h3 _ _ (none_le' (N D))).1; have := (k3 _ _ (none_le' D)).1; omega
  · have v := k3 _ _ e; have u := h3 _ _ v.2
    exact ⟨by have := u.1; have := v.1; dsimp only; omega, u.2⟩⟩

class Br (L : Lent) (a g : ℕ) (S : Ab') (b c c' : Code) (A : Ab') (G : Need → ℕ) (M : Need → Need) (U : outParam Ab')
    (F : outParam (Need → ℕ)) (N : outParam (Need → Need)) : Prop where
  out : Lz' L a g b A S G M → Lz' L a g (.ite b c c') A U F N
instance lz_ite [h : Lz' L a g b A S G M] [h' : Br L a g S b c c' A G M U F N] : Lz' L a g (.ite b c c') A U F N := h'.out h
instance br_no [h : Lz' L a g c' A U F N] : Br L a g (kn (num 0)) b c c' A G M U (fun D => G .none + F D + 1) N := ⟨fun hb => ⟨fun t p => by
  obtain ⟨k, e1, e2, e3⟩ := hb.out t p; obtain ⟨y, k1, k2, k3⟩ := h.out t p
  rw [lay, e1]; change Good' (match k.out with | .cell w .. => _ | .known (.num 0) | .table (.num 0) _ => _ | _ => _) _ _ _
  rw [show k.out = .known (num 0) from e2]; dsimp only; rw [k1]
  have := (e3 _ _ (none_le' .none)).1
  refine good_laid' k2 (fun D => ?_) fun d D e _ _ => ⟨?_, (k3 _ _ e).2⟩
  · have := (k3 _ _ (none_le' D)).1; omega
  · have := (k3 _ _ e).1; omega⟩⟩
theorem br_either (hx : Lz' L a g c A X F N) (hy : Lz' L a g c' A Y F' N') (o : Cover X Y U) (hw : S.wid ≤ w) (hk : U.txt ≤ k) :
    Br L a g S b c c' A G M U (fun D => G (ask' D (.part (w + 1) .none .none)) + F (up' D) + F' (up' D) + D.gate' (w + 1) + U.rd D + 2 * k + 1)
      fun D => (M (ask' D (.part (w + 1) .none .none))).union ((N (up' D)).union (N' (up' D))) := ⟨fun hb => ⟨fun t p => by
  obtain ⟨z, e1, e2, e3⟩ := hb.out t p; obtain ⟨x, h1, h2, h3⟩ := hx.out t p; obtain ⟨y, k1, k2, k3⟩ := hy.out t p
  have z0 (D) := (e3 _ _ (none_le' (ask' D (.part (w + 1) .none .none)))).1
  have x0 (D) := (h3 _ _ (none_le' (up' D))).1
  have y0 (D) := (k3 _ _ (none_le' (up' D))).1
  have hx' := o.out.1 _ h2; have hy' := o.out.2.1 _ k2
  rw [lay, e1]; change Good' (match z.out with | .cell w .. => _ | .known (.num 0) | .table (.num 0) _ => _ | _ => _) _ _ _
  have no := good_laid' (f := y.back) (m := z.pre + y.pre) hy'
    (F := fun D => G (ask' D (.part (w + 1) .none .none)) + F (up' D) + F' (up' D) + D.gate' (w + 1) + U.rd D + 2 * k + 1)
    (N := fun D => (M (ask' D (.part (w + 1) .none .none))).union ((N (up' D)).union (N' (up' D))))
    (fun D => by have := z0 D; have := y0 D; omega) fun d D e _ _ => have u := k3 _ _ (le_trans' e (le_up' D))
      ⟨by have := z0 D; have := u.1; omega, le_trans' u.2 (le_trans' (le_right' ..) (le_right' ..))⟩
  have yes := good_laid' (f := x.back) (m := z.pre + x.pre) hx'
    (F := fun D => G (ask' D (.part (w + 1) .none .none)) + F (up' D) + F' (up' D) + D.gate' (w + 1) + U.rd D + 2 * k + 1)
    (N := fun D => (M (ask' D (.part (w + 1) .none .none))).union ((N (up' D)).union (N' (up' D))))
    (fun D => by have := z0 D; have := x0 D; omega) fun d D e _ _ => have u := h3 _ _ (le_trans' e (le_up' D))
      ⟨by have := z0 D; have := u.1; omega, le_trans' u.2 (le_trans' (le_left' ..) (le_right' ..))⟩
  split
  · rename_i w' _ _ ez
    have hw' : w' ≤ w := by have := (has_width' e2).1; rw [ez] at this; exact this.trans hw
    have j := o.out.2.2.out _ _ hx' hy'
    have t1 := (has_text j).1; have t2 := (has_text hx').1
    rw [h1, k1]
    refine good_laid' j (fun D => by have := z0 D; have := x0 D; have := y0 D; omega) fun d D e nz _ => ?_
    have u := e3 (.part (w' + 1) .none .none) _ (ask_le' e nz (Y := .part (w + 1) .none .none) ⟨by omega, trivial, trivial⟩)
    have q := trim_up' (x.out.join y.out) e
    have := has_reads' j e; have := gate_le' e nz (show w' + 1 ≤ w + 1 by omega); have := u.1; have := (h3 _ _ q).1; have := (k3 _ _ q).1
    exact ⟨by dsimp only; omega, union_mono' u.2 (union_mono' (h3 _ _ q).2 (k3 _ _ q).2)⟩
  exacts [by rw [k1]; exact no, by rw [k1]; exact no, by rw [h1]; exact yes]⟩⟩
end Cost.Circuit.Lazy
