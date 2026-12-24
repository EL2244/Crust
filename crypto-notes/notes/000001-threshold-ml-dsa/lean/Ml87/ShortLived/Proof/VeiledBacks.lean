import Ml87.ShortLived.Proof.VeiledDefer
-- A copy of `ShortLived.Proof.VeiledBacks` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Deferring one secret, when only some labels' pads may be seen

`ShortLived.Veiled.defer_step` lets the pads that the early world knows and the late world does not be any. Here they must
carry labels in a set `X`: the caller may then read the pads known under other labels, which agree in the two worlds. The
same call may also leave handles other than `a` deferred in both worlds, whatever its set. -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W Z : Type} {Pd : St → Type} {V : Z → Type}

variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)]
/-- The early world's state `t.back a o (K o) (L o)` knows the pads that `t` knows and, while `a` is not shown, the pad of
`a` with the secret `o`, under a label in `X`; it is lost when `t` is; and a handle that is made is used. -/
def Backs (X : Set St) (a : H) (t : Late H Sd D W Pd) (K : Option W → List ((x : St) × D × Pd x)) (L : Option W → Prop) : Prop :=
  (∀ o, ∀ e ∈ t.known, e ∈ K o) ∧ (∀ o, ∀ e ∈ K o, e ∈ t.known ∨ ∃ x d body p f w, t.made a = some ⟨x, d, body, p, f⟩ ∧
    o = some w ∧ e = ⟨x, d, body - f w⟩) ∧ (∀ o, t.lost → L o) ∧ ((t.made a).isSome → a ∈ t.used) ∧
    ∀ m, t.made a = some m → m.1 ∈ X
variable (g : (z : Z) → V z) (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) {J J' : Set H} {a : H} {X : Set St}
/-- **One call.** The late world defers `a` where the early world does not, and treats every other handle alike. -/
theorem backs_step (same : ∀ k ≠ a, k ∈ J ↔ k ∈ J') (c : Call H Sd D W Pd)
    (here : ∀ x p f, c = .commit a x p f → a ∉ J ∧ a ∈ J' ∧ x ∈ X) (F F' : c.Reply × Late H Sd D W Pd → ℝ≥0∞)
    (h : ∀ r (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop), Backs X a t K L →
      mean (t.secret a) (fun o => F (r, t.back a o (K o) (L o))) ≤ F' (r, t))
    (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop) (hb : Backs X a t K L) :
    mean (t.secret a) (fun o => mean (fixed g (lateOn base J true c (t.back a o (K o) (L o)))) F) ≤
      mean (fixed g (lateOn base J' true c t)) F' := by
  obtain ⟨hK, hX, hL, hU, hM⟩ := hb
  have same' {r} : mean (t.secret a) (fun o => mean (PMF.pure (r, t.back a o (K o) (L o))) F) ≤ mean (PMF.pure (r, t)) F' := by
    simp only [mean_pure]; exact h r t K L ⟨hK, hX, hL, hU, hM⟩
  rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
  · show mean _ (fun o => mean (fixed g ((·, t.back a o (K o) (L o)) <$> (t.cells (x, n)).elim (base (x, n)) pure)) F) ≤ _
    simp only [lateOn, fixed_map, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun v _ => h v t K L ⟨hK, hX, hL, hU, hM⟩
  · show mean _ (fun o => mean (fixed g ((fun v => (v, t.back a o (K o) (L o ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ K o ∧ pad ≠ v.2))) <$>
      (t.cells (x, n)).elim (base (x, n)) pure)) F) ≤ _
    simp only [lateOn, fixed_map, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun v _ => h v { t with lost := t.lost ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ t.known ∧ pad ≠ v.2 } K _
      ⟨hK, hX, fun o => Or.imp (hL o) fun ⟨pad, y, z⟩ => ⟨pad, hK o _ y, z⟩, hU, hM⟩
  · show mean _ (fun o => mean (PMF.pure _) F) ≤ mean (PMF.pure _) F'
    simp only [mean_pure]
    exact h () { t with noted := (x, d) :: t.noted } K L ⟨hK, hX, hL, hU, hM⟩
  · have u (o) : (t.back a o (K o) (L o)).used = t.used := rfl
    simp only [lateOn, u]
    by_cases hu : k ∈ t.used
    · simp only [if_pos hu]; exact same'
    simp only [if_neg hu]
    by_cases e : k = a
    · subst e
      obtain ⟨ha, ha', hx⟩ := here x p f rfl
      simp only [if_neg ha, if_pos ha']
      refine mean_le _ fun o ho => ?_
      have none : ∀ y ∈ K o, y ∈ t.known := fun y hy => (hX o y hy).resolve_right fun ⟨_, _, _, _, _, _, m, _⟩ =>
        hu (hU (by rw [m]; rfl))
      let t' (v : D × Pd x) : Late H Sd D W Pd := ⟨k :: t.used, update t.made k (some ⟨x, v.1, v.2, p, f⟩), t.known, t.noted,
        t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
      let G (v : D × Pd x) (o' : Option W) := F (some v, (t' v).back k o'
        (o'.elim (K o) fun w => ⟨x, v.1, v.2 - f w⟩ :: K o) (L o ∨ (x, v.1) ∈ t.noted))
      show mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F ≤ mean ((unif (D × Pd x)).bind fun v => .pure (some v, t' v)) F'
      simp only [mean_bind, mean_pure]
      refine le_of_eq_of_le (b := mean p fun w => mean (unif (D × Pd x)) fun v => G v (some w)) (congrArg _ (funext fun w => ?_)) ?_
      · rw [← mean_unif_equiv (Equiv.prodCongr (Equiv.refl D) (Equiv.addLeft (f w))) fun v => G v (some w)]
        refine congrArg _ (funext fun v => congrArg F (congrArg _ ?_))
        simp [t', Late.back]
      rw [mean_comm]
      refine mean_mono _ fun v _ => le_of_eq_of_le ?_ (h (some v) (t' v)
        (fun o' => o'.elim (K o) fun w => ⟨x, v.1, v.2 - f w⟩ :: K o) (fun _ => L o ∨ (x, v.1) ∈ t.noted) ⟨fun o' y hy => ?_,
          fun o' y hy => ?_, fun _ => Or.imp_left (hL o), fun _ => List.mem_cons_self, fun m hm => ?_⟩)
      · simp only [Late.secret, t', update_self, mean_map]; rfl
      · cases o'
        · exact hK o y hy
        · exact List.mem_cons_of_mem _ (hK o y hy)
      · cases o' with
        | none => exact .inl (none y hy)
        | some w =>
          rcases List.mem_cons.1 hy with rfl | hy
          · exact .inr ⟨x, v.1, v.2, p, f, w, by simp [t'], rfl, rfl⟩
          · exact .inl (none y hy)
      · simp only [t', update_self, Option.some.injEq] at hm; exact hm ▸ hx
    have ij := same k e
    have hm (y) : update t.made k y a = t.made a := update_of_ne (Ne.symm e) y t.made
    by_cases j : k ∈ J
    · simp only [if_pos j, if_pos (ij.1 j)]
      show mean _ (fun o => mean ((unif (D × Pd x)).bind fun v => .pure _) F) ≤ mean ((unif (D × Pd x)).bind fun v => .pure _) F'
      simp only [mean_bind, mean_pure]
      rw [mean_comm]
      refine mean_mono _ fun v _ => ?_
      let t' : Late H Sd D W Pd := ⟨k :: t.used, update t.made k (some ⟨x, v.1, v.2, p, f⟩), t.known, t.noted,
        t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
      refine le_of_eq_of_le ?_ (h (some v) t' K (fun o => L o ∨ (x, v.1) ∈ t.noted)
        ⟨hK, fun o y hy => by simpa only [t', hm] using hX o y hy, fun o => Or.imp_left (hL o),
          fun h' => List.mem_cons_of_mem _ (hU (by simpa only [t', hm] using h')), fun m' h' => hM m' (by simpa only [t', hm] using h')⟩)
      rw [secret_put t t' e _ rfl]
      refine congrArg _ (funext fun o => congrArg F (congrArg _ ?_))
      rw [← back_put t t' e _ rfl o (K o) (L o) (K o) (L o)]; rfl
    · simp only [if_neg j, if_neg (fun c => j (ij.2 c))]
      show mean _ (fun o => mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F) ≤
        mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F'
      simp only [mean_bind, mean_pure]
      rw [mean_comm]
      refine mean_mono _ fun w _ => ?_
      rw [mean_comm]
      refine mean_mono _ fun v _ => ?_
      let t' : Late H Sd D W Pd := ⟨k :: t.used, update t.made k (some ⟨x, v.1, f w + v.2, PMF.pure w, f⟩), ⟨x, v⟩ :: t.known,
        t.noted, t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
      refine le_of_eq_of_le ?_ (h (some (v.1, f w + v.2)) t' (fun o => ⟨x, v⟩ :: K o) (fun o => L o ∨ (x, v.1) ∈ t.noted)
        ⟨fun o y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK o y)), fun o y hy => ?_,
          fun o => Or.imp_left (hL o), fun h' => List.mem_cons_of_mem _ (hU (by simpa only [t', hm] using h')),
          fun m' h' => hM m' (by simpa only [t', hm] using h')⟩)
      · rw [secret_put t t' e _ rfl]
        refine congrArg _ (funext fun o => congrArg F (congrArg _ ?_))
        rw [← back_put t t' e _ rfl o (K o) (L o) (K o) (L o)]; rfl
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl List.mem_cons_self
        · simpa only [t', hm, List.mem_cons] using (hX o y hy).imp_left Or.inr
  · by_cases e : k = a
    · subst e
      rcases hmk : t.made k with _ | ⟨x, d, body, p, f⟩
      · have m (o) : (t.back k o (K o) (L o)).made k = none := by simp [Late.back, hmk]
        simp only [lateOn, m, hmk]; exact same'
      have m (w) : (t.back k (some w) (K (some w)) (L (some w))).made k = some ⟨x, d, body, PMF.pure w, f⟩ := by
        simp [Late.back, hmk]
      simp only [Late.secret, hmk, mean_map, lateOn, m]
      show (mean p fun w => mean ((PMF.pure w).bind fun w => (unif Sd).bind fun n => .pure _) F) ≤
        mean (p.bind fun w => (unif Sd).bind fun n => .pure _) F'
      simp only [mean_bind, mean_pure]
      refine mean_mono _ fun w _ => mean_mono _ fun n _ => ?_
      let t' : Late H Sd D W Pd := ⟨t.used, update t.made k none, ⟨x, d, body - f w⟩ :: t.known, t.noted,
        update t.cells (x, n) (some (d, body - f w)), t.lost⟩
      refine le_of_eq_of_le ?_ (h (some (n, w)) t' (fun _ => ⟨x, d, body - f w⟩ :: K (some w)) (fun _ => L (some w))
        ⟨fun o y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK _ y)), fun o y hy => ?_, fun _ => hL _,
          fun h' => by simp [t'] at h', fun m' h' => by simp [t'] at h'⟩)
      · simp only [Late.secret, t', update_self, mean_pure]
        refine congrArg F (congrArg _ ?_)
        simp [Late.back]
      · left
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · rcases hX _ y hy with hy | ⟨x', d', body', p', f', w', hm', hw, rfl⟩
          · exact List.mem_cons_of_mem _ hy
          · rw [hmk] at hm'
            obtain ⟨⟩ := hm'
            obtain rfl := Option.some.inj hw
            exact List.mem_cons_self
    have hm (y) : update t.made k y a = t.made a := update_of_ne (Ne.symm e) y t.made
    have m (o) : (t.back a o (K o) (L o)).made k = t.made k := update_of_ne e ..
    simp only [lateOn, m]
    rcases t.made k with _ | ⟨x, d, body, p, f⟩
    · exact same'
    show mean _ (fun o => mean (p.bind fun w => (unif Sd).bind fun n => .pure _) F) ≤
      mean (p.bind fun w => (unif Sd).bind fun n => .pure _) F'
    simp only [mean_bind, mean_pure]
    rw [mean_comm]
    refine mean_mono _ fun w _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun n _ => ?_
    let t' : Late H Sd D W Pd := ⟨t.used, update t.made k none, ⟨x, d, body - f w⟩ :: t.known, t.noted,
      update t.cells (x, n) (some (d, body - f w)), t.lost⟩
    refine le_of_eq_of_le ?_ (h (some (n, w)) t' (fun o => ⟨x, d, body - f w⟩ :: K o) L
      ⟨fun o y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK o y)), fun o y hy => ?_, hL,
        fun h' => hU (by simpa only [t', hm] using h'), fun m' h' => hM m' (by simpa only [t', hm] using h')⟩)
    · rw [secret_put t t' e _ rfl]
      refine congrArg _ (funext fun o => congrArg F (congrArg _ ?_))
      rw [← back_put t t' e _ rfl o (K o) (L o) (K o) (L o)]; rfl
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl List.mem_cons_self
      · simpa only [t', hm, List.mem_cons] using (hX o y hy).imp_left Or.inr
end ShortLived.Veiled
