import Sylvanite.Proof.Impl.ReduceSpongeLaw
import Sylvanite.Spec.Sponge.TimedClaims
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
/-!
Lemmas for the timed claims in the permutation model from those in the random-oracle model: `Twin` laws, cost bounds,
and the effort of the emulated adversary.
-/
open ENNReal Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model Scheme Sim _root_.Sylvanite.Comp

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c c' : Comp Q R α}

/-- One law under every oracle. -/
def Twin (c c' : Comp Q R α) : Prop := ∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) x, c.run h x = c'.run h x

theorem Twin.sim (e : Twin c c') (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : Twin (c.sim k s) (c'.sim k s) :=
  fun _ h x => by rw [run_sim, run_sim, e]
theorem Twin.bind (e : Twin c c') (f : α → Comp Q R β) : Twin (c >>= f) (c' >>= f) :=
  fun _ h x => by rw [run_bind, run_bind, e]
theorem Twin.map (e : Twin c c') (f : α → β) : Twin (f <$> c) (f <$> c') := e.bind _
theorem Twin.run {M : Model Q R} {c c' : M.Prog α} (e : Twin c c') : M.run c = M.run c' := by
  simp only [run_def, e _]

theorem bound_add {w v w' : Q → ℕ} {n m P} (h : c.Bound w n P) (h' : c.Cost v m)
    (e : ∀ q, w q ≤ n → w' q ≤ w q + v q) : c.Bound w' (n + m) P := by
  induction c generalizing n m with
  | pure a => exact h
  | sample p k ih => exact fun b => ih b (h b) (h'.of_sample b) e
  | query q k ih =>
    have ⟨a, b⟩ := h'.of_query
    have := h.1
    have := e q h.1
    exact ⟨by omega, fun r => (ih r (h.2 r) (b r) fun q x => e q (by omega)).mono (by omega) fun _ h => h⟩

theorem cost_of_silent {G} {RG : G → Type} {M : Model Q R} {w : M.E ⊕ Q → ℕ} {p : G → ℕ}
    {A : (ticking M).Adv G RG α} {n} (h : ((dropTicks M).adv A).Cost (Sum.elim w p) n) :
    A.Cost (Sum.elim (free w) p) n := by
  unfold Emul.adv at h
  induction A generalizing n with
  | pure a => exact .pure ..
  | sample q k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    rcases q with ((_ | e) | q) | g
    · exact Cost.query' (fun r => ih r h) (Nat.zero_add _).le
    all_goals exact Cost.query' (fun r => ih r (h.of_query.2 r)) (Nat.add_sub_cancel' h.of_query.1).le
end

private theorem words_bind {Q α β} {R : Q → Type} {τ} {c : Comp Q R α} {f : α → Comp Q R β} (h : Words τ c)
    (hf : ∀ a, Words τ (f a)) : Words τ (c >>= f) := by
  induction h with
  | pure a => exact hf a
  | query q k _ ih => exact .query _ _ ih
  | word q k t _ ih => exact .word q _ t ih

/-- If the coins of `A` are words, so are those of the adversary with the code built in. -/
theorem words_adv {G α : Type} {RG : G → Type} (d : Usize) {A : timedP.Adv G RG α}
    (h : Words isTickP A) : Words isTick (coded d A) := by
  let τ := @isTick G
  have hτ : τ (.inl (.inl (1 : ℕ))) := le_rfl
  let W := fun {β} (c : timed.Prog β) => Words τ (alone c : timed.Adv G RG β)
  have bd : ∀ {β γ} {c : timed.Prog β} {f : β → timed.Prog γ}, W c → (∀ a, W (f a)) → W (c >>= f) :=
    fun a b => (congrArg (Words τ) (alone_bind ..)).mpr (words_bind a b)
  have tk : ∀ {β} n (a : β), W ((fun _ => a) <$> tick n) := fun _ _ => .query _ _ fun _ => .pure _
  have dr : ∀ n, W (draw n) := fun n => by
    induction n with
    | zero => exact .pure _
    | succ n ih => exact .word _ _ hτ fun _ w => bd (c := draw n) ih fun _ => .pure _
  have an : ∀ q s, W (answer q s) := by
    rintro (x | y) s <;> refine bd (tk _ ()) fun _ => bd (tk ..) ?_
    · rintro (y | _ | ⟨p, _ | m⟩)
      · exact .pure _
      · exact bd (dr _) fun _ => tk ..
      · exact bd (dr _) fun _ => bd (dr _) fun _ => tk ..
      · exact .query _ _ fun _ => .query _ _ fun _ => bd (c := draw 8) (dr _) fun _ => tk ..
    · rintro (_ | x)
      exacts [bd (dr _) fun _ => tk .., .pure _]
  refine words_bind ?_ fun _ => .pure _
  generalize (emul d).init = s
  induction h generalizing s with
  | pure a => exact .pure _
  | query q k _ ih =>
    refine words_bind ?_ fun o => ih o.1 o.2
    rcases q with ((n | q) | b) | g
    · exact .query _ _ fun _ => .pure _
    · exact bd (by cases s; exacts [tk .., .pure _]) fun s => bd (an q s) fun _ => .pure _
    all_goals exact .query _ _ fun _ => .pure _
  | word q k t _ ih =>
    rcases q with ((n | q) | b) | g
    exacts [.word (.inl (.inl n)) _ t fun r w => ih r w s, t.elim, t.elim, t.elim]

variable {G α : Type} {RG : G → Type} {d : Usize} (hd : 136 * d.val < 2 ^ 30) {A : timedP.Adv G RG α}
include hd

theorem twin : Twin (untimed ((emul d).adv A)) (viaSim d.val (silent A)) :=
  fun _ h x => same_run d (by scalar_tac) A h x

omit hd in
theorem hashes_of {s c n} (a : Within (silent A) s c n) : Model.Hashes A n.hash :=
  (cost_of_silent a.hash).mono_weight (by rintro (((_ | _) | _) | _) <;> exact le_rfl)

omit hd in
theorem within_of {s c n} (a : Within (silent A) s c n) : Within ((emul d).adv A) s c n :=
  have k : ∀ {w m}, Calls (silent A) w m → Calls ((emul d).adv A) w m := fun h => Emul.calls _
    ((cost_of_silent (w := fun _ => 0) h).mono_weight (by rintro (((_ | _) | _) | _) <;> exact le_rfl))
  ⟨one_mul n.hash ▸ (cheap d).hashes le_rfl (hashes_of a), k a.key, k a.upkeep, k a.eval,
    k a.value, k a.check, k a.session, k a.close, k a.load, k a.start, k a.finish⟩

theorem EffortP.adv {nums strs out t l n} (e : EffortP A nums strs out t l) (h : Model.Hashes A n) :
    Effort ((emul d).adv A) nums strs out (t + (330000 + 748 * d.val) * n)
      (l + (136 * d.val + 1) * n) where
  ticks := time_adv (U := 0) d (by scalar_tac) (fun _ _ => le_rfl)
    ((e.ticks.add (h.smul (330000 + 748 * d.val))).mono_weight (by rintro (((_ | _) | _) | _) <;> simp; rfl))
  writes := by
    intro w
    have := bound_adv (a := 0) (u := fun b => w [b]) (U := 136 * d.val + 1) d (by scalar_tac)
      (fun b hb => by simp only [w, size]; rw [if_pos (by simp; omega)]; simp; omega)
      (bound_add e.writes (h.smul (136 * d.val + 1)) (w' := Sum.elim (Sum.elim (Sum.elim (0 * ·)
        fun _ => 0 * steps d.val + (136 * d.val + 1)) fun b => w [b]) fun q =>
        if ∀ i ∈ nums q, i < 2 ^ 128 then w (strs q) else l + (136 * d.val + 1) * n + 1) ?_)
    · simp only [wT, zero_mul] at this
      exact this.mono le_rfl fun _ h => ⟨h.1, h.2.trans (Nat.le_add_right ..)⟩
    rintro (((_ | _) | b) | g) x
    · simp
    · show 0 * _ + (136 * d.val + 1) ≤ 0 + (136 * d.val + 1) * 1
      omega
    · refine le_trans ?_ (Nat.le_add_right ..)
      change (if _ then _ else _) ≤ _ at x
      change (if _ then _ else _) ≤ (if _ then _ else _)
      split_ifs at x ⊢ <;> first | exact le_rfl | exact absurd x (Nat.not_succ_le_self l)
    · refine le_trans ?_ (Nat.le_add_right ..)
      change (if _ then (if _ then _ else _) else _) ≤ _ at x
      change (if _ then (if _ then _ else _) else _) ≤ (if _ then (if _ then _ else _) else _)
      split_ifs at x ⊢ <;> first | exact le_rfl | exact absurd x (Nat.not_succ_le_self l)

omit hd in
theorem coded_drawn {Leak} (A : timedP.Adv Pw (Pw.Ans Leak) α) :
    coded d (drawnP A) = drawn (coded d A) := by
  simp only [Emul.adv, drawnP, drawn, sim_subst, subst_map, subst_sim]
  congr 2; funext q s
  rcases q with q | q
  · refine (sim_ask ..).trans ?_
    simp only [Emul.onAdv, alone, subst_subst]; rfl
  · cases q <;> rfl

end Sylvanite.Cost
