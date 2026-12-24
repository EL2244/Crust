import Aggregate.Outer.Proof.Reader.RefWalk
import Aggregate.Outer.Proof.Reader.WitRun

namespace Aggregate.Reader.Wit
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

theorem y0_row (i j : ℕ) {depth : ℕ} (h : depth ≤ 28) : (y0 i).val / 2 ^ (32 * j) % 2 ^ depth = 0 := by
  unfold y0
  split
  · rename_i hi
    have h1 : i / 4 * 2 ^ 28 < 2 ^ 32 := by omega
    have h2 : (Fin.ofNat (2 ^ 64) (i / 4 * 2 ^ 28)).val = i / 4 * 2 ^ 28 := Nat.mod_eq_of_lt (by omega)
    rw [h2]
    rcases j with _ | j
    · rw [Nat.mul_zero, pow_zero, Nat.div_one]
      exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 h).mul_left _)
    · rw [Nat.div_eq_of_lt (h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega))), Nat.zero_mod]
  · simp

theorem distinct_zero {t n : ℕ} (ht : 0 < t) {x : Fin t → Fin n} (h : ∀ q, (x q).val = 0) : distinct x = [0] := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold distinct
  simp only [h]
  rw [image_const univ_nonempty, sort_singleton]

theorem pt0_zero (n : ℕ) : pt0 (0 : Fin n → E2) = 0 := by
  funext k
  unfold pt0
  split <;> rfl

theorem rowAt_zeros (cols i n j : ℕ) : rowAt cols i (List.replicate n 0) j = 0 := by
  unfold rowAt
  simp only [getD_zeros, e2_zero]
  simp [Fields.word]

def Fine (n : ℕ) (lv : Lv) : Prop := 0 < lv.t ∧ lv.t ≤ 36 ∧ lv.gq / 64 < 8 ∧ n + lv.rate ≤ 28

theorem z_lastLevel (cols : ℕ) (om0 : (ℕ → E2) → E2) (i before : ℕ) (lv : Lv) (st : St E2 5)
    (hf : Fine (before - lv.k) lv) (h1 : st.claim = 0) (h2 : st.hv = 0) :
    let n := before - lv.k
    Z (Ref.lastLevel cols om0 i before lv 0 st)
      (8 + (lv.k - 1) * 28 + (2 ^ n + 2 ^ n + lv.k * 2 + (2 * 2 ^ lv.k - 2 + ((n + lv.rate) * 4 + n * 4))))
      (foldBits (lv.k - 1) + (width lv.gq + n * width (powG 2))) fun _ => True := by
  intro n
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine Z.bind _ _ (z_folds _ st h1 h2) (fun s hs => ?_) rfl rfl
  refine Z.bind _ _ (z_recv _) (fun Go hG => ?_) rfl (Nat.zero_add _).symm
  have hG0 : Go = 0 := hG.trans (Prod.ext ((congrArg pt0 (list_zero _)).trans (pt0_zero _))
    ((congrArg pt0 (reads_zero _)).trans (pt0_zero _)))
  subst hG0
  refine Z.bind _ _ (z_ground _ f3 (show 1 + ((lv.t + 1) / 2 + 10) ≤ 102 by omega)) (fun d hd => ?_)
    (Nat.zero_add _).symm rfl
  rw [distinct_zero f1 fun q => by subst hd; exact y0_row _ _ f4, List.mapM_cons, List.mapM_nil]
  refine Z.bind (P := fun l => ∃ w, l = [(0, w)]) (n := 2 * 2 ^ lv.k - 2) (w := 0) _ _ ?_ ?_ rfl
    (Nat.zero_add _).symm
  · refine Z.bind (P := fun a => a.1 = 0) 0 0 (Z.bind 0 0 (z_hint _) (fun _ _ => Z.ret rfl) rfl rfl)
      (fun a ha => ?_) rfl rfl
    rw [pure_bind]
    exact Z.ret ⟨a.2, by rw [← ha]⟩
  rintro _ ⟨w, rfl⟩
  refine Z.bind _ _ (z_climb _ _ w) (fun _ _ => z_final om0 n n _ ?_) rfl (Nat.zero_add _).symm
  simp [St.close, St.merge, above, hs.1, hs.2]

theorem z_nextLevel (cols i before : ℕ) (lv : Lv) (st : St E2 5)
    (hf : Fine (before - lv.k) lv) (h1 : st.claim = 0) (h2 : st.hv = 0) :
    Z (Ref.nextLevel cols i before lv 0 st)
      (8 + (lv.k - 1) * 28 + (4 + lv.k * 2 + (20 + ((if i = 0 then cols else 2 * 2 ^ lv.k) +
        (before - lv.k + lv.rate) * 4))))
      (foldBits (lv.k - 1) + width lv.gq) fun x => x.1 = 0 ∧ x.2.claim = 0 ∧ x.2.hv = 0 := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine Z.bind _ _ (z_folds _ st h1 h2) (fun s hs => ?_) rfl rfl
  refine Z.bind _ _ (z_recv _) (fun ro hr => ?_) rfl (Nat.zero_add _).symm
  have hr0 : ro = 0 := hr.trans (Prod.ext rfl (reads_zero _))
  subst hr0
  refine Z.bind _ _ z_points (fun pt _ => ?_) (Nat.zero_add _).symm (Nat.zero_add _).symm
  refine Z.bind _ _ (z_recv _) (fun hv hh => ?_) rfl (Nat.zero_add _).symm
  rw [hh, points_zero]
  refine Z.bind _ 0 (z_ground _ f3 (show 1 + ((lv.t + 1) / 2 + (10 + lv.t * 2)) ≤ 102 by omega)) (fun d hd => ?_)
    (Nat.zero_add _).symm rfl
  have hx : ∀ q, (d.1 q).val = 0 := fun q => by subst hd; exact y0_row _ _ f4
  rw [distinct_zero f1 hx, List.mapM_cons, List.mapM_nil]
  refine Z.bind (P := fun l => ∃ m, l = [(0, List.replicate m 0)]) (n := if i = 0 then cols else 2 * 2 ^ lv.k)
    (w := 0) _ 0 ?_ ?_ rfl rfl
  · refine Z.bind (P := fun a => ∃ m, a = (0, List.replicate m 0)) 0 0
      (Z.bind 0 0 (z_hint _) (fun _ h => Z.ret ⟨_, congrArg _ h⟩) rfl rfl) (fun a ⟨m, ha⟩ => ?_) rfl rfl
    rw [pure_bind]
    exact Z.ret ⟨m, by rw [ha]⟩
  rintro _ ⟨m, rfl⟩
  refine Z.bind 0 0 (z_climb _ _ _) (fun _ _ => Z.ret ⟨rfl, ?_, rfl⟩) rfl rfl
  simp [St.close, St.merge, above, hs.1, hs.2, hx, rowAt_zeros, pt0_zero]

def Ends (bits : ℕ) (a : Act Unit) (n w : ℕ) : Prop :=
  ∀ t, t.rest = List.replicate n 0 → t.taken + w = bits → bits ≤ 64 * t.block.length →
    ∃ t', a.on g0 t = some ((), t') ∧ Took w t t'

theorem Ends.bind {A : Type} {bits n w m v : ℕ} {a : Act A} {k : A → Act Unit} {P : A → Prop} (n' w' : ℕ)
    (ha : Z a n w P) (hk : ∀ x, P x → Ends bits (k x) n' w') (hn : m = n + n') (hw : v = w + w') :
    Ends bits (a >>= k) m v := by
  intro t ht hb hl
  rw [hn, List.replicate_add] at ht
  obtain ⟨x, t1, h1, h2, h3, h4⟩ := ha t _ ht (by omega)
  obtain ⟨t2, h5, h6⟩ := hk x h2 t1 h3 (by rw [h4.1]; omega) (by rw [h4.2.1]; exact hl)
  exact ⟨t2, by rw [Act.on_bind, h1]; exact h5, hw ▸ h4.trans h6⟩

theorem ends_finish (bits : ℕ) : Ends bits (Ref.finish bits) 0 0 := fun t h1 h2 _ =>
  ⟨t, (on_need _ g0 t).trans (if_pos ⟨h2, h1⟩), .zero rfl rfl rfl⟩

def ly17 : Layout := ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩
def kd17 : Kind := ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩

def words17 : ℕ := 1 + (4 + (20 + (words3 ly17 + (words6 ly17 + 1672))))

theorem ends17 (S : Sys K E2 E4) (h1 : S.ly = ly17) (h2 : S.gm = 401) :
    Ends (nonceBits ly17 kd17) (Ref.afterStatement S kd17 40) words17 (nonceBits ly17 kd17) := by
  unfold Ref.afterStatement
  rw [h1]
  refine Ends.bind _ _ (z_recv _) (fun _ _ => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun root hr => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ z_points (fun pt _ => ?_) (Nat.zero_add _).symm (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun hv hh => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ (nonceBits ly17 kd17 - bits3 ly17) (z_step3 ly17 (by decide +kernel) (by decide +kernel))
    (fun o ho => ?_) rfl (by decide +kernel)
  rw [show o.2 = 0 from ho]
  have h6 := z_steps456 S o.1 (by rw [h1]; decide +kernel) (by rw [h1]; decide) (by rw [h2]; decide)
    (by rw [h1]; decide) (by rw [h1]; decide)
  rw [h1, h2] at h6
  refine Ends.bind 1672 (nonceBits ly17 kd17 - bits3 ly17 - bits6 ly17 401) h6 (fun c hc => ?_) rfl (by decide +kernel)
  rw [hr, hh, points_zero]
  refine Ends.bind (P := fun _ => True) 0 0 ?_ (fun _ _ => ends_finish _) (Nat.add_zero _).symm
    (Nat.add_zero _).symm
  exact Z.bind _ _ (z_nextLevel 40 0 20 ⟨6, 11, 411, 21, 772707, 538⟩ _ (by unfold Fine; decide) hc rfl)
    (fun x hx => hx.1 ▸ z_lastLevel 40 c.2 1 14 ⟨5, 15, 86, 16, 93175, 63839⟩ x.2 (by unfold Fine; decide)
      hx.2.1 hx.2.2) (by decide +kernel) (by decide +kernel)

end Aggregate.Reader.Wit
