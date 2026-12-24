import Sylvanite.Spec.Math.Passwords.Rom
import Sylvanite.Proof.Math.Passwords.LawsMore
import Sylvanite.Proof.Math.Passwords.PeekDefs
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Passwords.WorldMap
/-! The laws for classical adversaries. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open _root_.Sylvanite.Comp hiding pure

section
variable {Q S K : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {ι : S → Q} {lam : ℝ≥0∞} {T : ℕ}

theorem pr_list {A B : Type} (p : PMF A) (E : B → A → Prop) (l : List B) (h : ∀ b ∈ l, Pr p (E b) ≤ lam) :
    Pr p (fun a => ∃ b ∈ l, E b a) ≤ l.length * lam := by
  induction l with
  | nil => simp [Privacy.Pr_false]
  | cons b l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (Privacy.Pr_or ..).trans ((add_le_add (h b (by simp))
      (ih fun b hb => h b (by simp [hb]))).trans_eq (add_comm ..))

theorem out_search (hι : Function.Injective ι) (good : ∀ s, R (ι s) → Prop)
    (hg : ∀ s, Pr (unif R (ι s)) (good s) ≤ lam) {c : Comp Q R S} (hc : c.QBound T) :
    Pr (out (unif R) (c >>= fun s => Comp.ask (ι s) >>= fun b => pure (⟨s, b⟩ : Σ s, R (ι s))) [])
      (fun o => good o.1 o.2) ≤ (T + 1) * lam := by
  have hb : QBound (c >>= fun s => Comp.ask (ι s) >>= fun b => pure (⟨s, b⟩ : Σ s, R (ι s))) (T + 1) :=
    hc.bind fun s => (Cost.ask (w := fun _ => 1) (ι s)).bind (m := 0) fun _ => .pure _ _
  have := hazard_nil (unif R) (fun L => ∃ s r, ⟨ι s, r⟩ ∈ L ∧ good s r) lam (T + 1) (fun L q _ hn _ => by
    by_cases hq : ∃ s, ι s = q
    · obtain ⟨s, rfl⟩ := hq
      refine (Privacy.Pr_mono _ ?_).trans (hg s)
      rintro r - ⟨s', r', hm, hr⟩
      rcases List.mem_cons.1 hm with e | e
      · obtain ⟨e1, e2⟩ := Sigma.mk.inj e
        cases hι e1; cases e2; exact hr
      · exact absurd ⟨_, _, e, hr⟩ hn
    · refine (pr_eq_zero ?_).trans_le zero_le
      rintro r - ⟨s', r', hm, hr⟩
      rcases List.mem_cons.1 hm with e | e
      · exact hq ⟨s', (Sigma.mk.inj e).1⟩
      · exact hn ⟨_, _, e, hr⟩) hb (by simp)
  rw [out, Privacy.Pr_map]
  refine (Privacy.Pr_mono _ fun o ho h => ⟨o.2, List.suffix_refl _, o.1.1, o.1.2, ?_, h⟩).trans
    (this.trans_eq (by norm_cast))
  simp only [run_bind, run_ask, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, -, b, hb, ho⟩ := ho
  cases (PMF.mem_support_pure_iff ..).1 ho
  exact Log.mem_of_get (ro_get _ hb)

theorem out_coll (hι : Function.Injective ι) (f : ∀ s, R (ι s) → K)
    (hf : ∀ s k, Pr (unif R (ι s)) (f s · = k) ≤ lam) {c : Comp Q R (S × S)} (hc : c.QBound T) :
    Pr (out (unif R) (c >>= fun s => (f s.1 <$> Comp.ask (ι s.1)) >>= fun a =>
      (f s.2 <$> Comp.ask (ι s.2)) >>= fun b => pure (s, a, b)) [])
      (fun o => o.1.1 ≠ o.1.2 ∧ o.2.1 = o.2.2) ≤ (T + 2) ^ 2 * lam := by
  classical
  have hb : QBound (c >>= fun s => (f s.1 <$> Comp.ask (ι s.1)) >>= fun a =>
      (f s.2 <$> Comp.ask (ι s.2)) >>= fun b => pure (s, a, b)) (T + 2) :=
    hc.bind fun s => ((Cost.ask (w := fun _ => 1) (ι s.1)).map _).bind (m := 1) fun _ =>
      ((Cost.ask (w := fun _ => 1) (ι s.2)).map _).bind (m := 0) fun _ => .pure _ _
  have := hazard_nil (unif R) (fun L => ∃ s r s' r', s ≠ s' ∧ ⟨ι s, r⟩ ∈ L ∧ ⟨ι s', r'⟩ ∈ L ∧ f s r = f s' r')
    ((T + 2 : ℕ) * lam) (T + 2) (fun L q hl hn _ => by
    by_cases hq : ∃ s, ι s = q
    · obtain ⟨s, rfl⟩ := hq
      refine (Privacy.Pr_mono _ (F := fun r => ∃ e ∈ L, ∃ s' r', e = ⟨ι s', r'⟩ ∧ f s r = f s' r')
        ?_).trans ((pr_list (lam := lam) _ _ L fun e _ => ?_).trans (by gcongr))
      · rintro r - ⟨s₁, r₁, s₂, r₂, hs, h₁, h₂, hr⟩
        rcases List.mem_cons.1 h₁ with e | e <;> rcases List.mem_cons.1 h₂ with e' | e'
        · exact absurd ((hι (Sigma.mk.inj e).1).trans (hι (Sigma.mk.inj e').1).symm) hs
        · obtain ⟨e1, e2⟩ := Sigma.mk.inj e
          cases hι e1; cases e2; exact ⟨_, e', _, _, rfl, hr⟩
        · obtain ⟨e1, e2⟩ := Sigma.mk.inj e'
          cases hι e1; cases e2; exact ⟨_, e, _, _, rfl, hr.symm⟩
        · exact absurd ⟨_, _, _, _, hs, e, e', hr⟩ hn
      · by_cases he : ∃ s' r', e = ⟨ι s', r'⟩
        · obtain ⟨s', r', rfl⟩ := he
          refine (Privacy.Pr_mono _ ?_).trans (hf s (f s' r'))
          rintro r - ⟨s₂, r₂, e, h⟩
          obtain ⟨e1, e2⟩ := Sigma.mk.inj e
          cases hι e1; cases e2; exact h
        · rw [pr_eq_zero fun r _ ⟨s₂, r₂, e, _⟩ => he ⟨_, _, e⟩]; exact zero_le
    · refine (pr_eq_zero ?_).trans_le zero_le
      rintro r - ⟨s₁, r₁, s₂, r₂, hs, h₁, h₂, hr⟩
      rcases List.mem_cons.1 h₁ with e | e
      · exact hq ⟨_, (Sigma.mk.inj e).1⟩
      rcases List.mem_cons.1 h₂ with e' | e'
      · exact hq ⟨_, (Sigma.mk.inj e').1⟩
      · exact hn ⟨_, _, _, _, hs, e, e', hr⟩) hb (by simp)
  rw [out, Privacy.Pr_map]
  refine (Privacy.Pr_mono _ fun o ho h => ⟨o.2, List.suffix_refl _, ?_⟩).trans
    (this.trans_eq (by push_cast; ring))
  simp only [run_bind, run_map, run_ask, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨a, -, _, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, ho⟩ := ho
  cases (PMF.mem_support_pure_iff ..).1 ho
  exact ⟨_, b.1, _, b'.1, h.1, Log.mem_of_get (ro_le _ hb' _ _ (ro_get _ hb)),
    Log.mem_of_get (ro_get _ hb'), h.2⟩

theorem coll_rom (hι : Function.Injective ι) (f : ∀ s, R (ι s) → K)
    (hf : ∀ s k, Pr (unif R (ι s)) (f s · = k) ≤ lam) :
    Coll (rom Q R) ι f fun T => (T + 2) ^ 2 * lam := fun c T hc => by
  rw [rom_run]
  refine le_of_eq_of_le ?_ (out_coll hι f hf (c := plain c) (T := T) (Cost.subst ?_ hc))
  · unfold plain; erw [subst_bind]; rfl
  · rintro (e | q); exacts [e.elim, Cost.ask (w := fun _ => 1) q]
end

theorem pr_first48 (k : Bytes) : Pr (PMF.uniformOfFintype Block) (first num(digestBytes) · = k) ≤ 1 / 2 ^ num(digestBits) :=
  pr_first (n := num(digestBytes)) (by norm_num) k

theorem collB_rom : CollB (rom Bytes H) Loss.rom.coll := by
  have := coll_rom (R := H) (ι := id) Function.injective_id (fun _ => first num(digestBytes)) fun _ => pr_first48
  simpa only [Loss.rom, mul_one_div] using this

variable (O : Type) [Fintype O] [Nonempty O]

variable {O} {blank : O}

theorem concave_rom : Concave (fun _ τ a => a + τ) fun _ τ => τ where
  mono _ _ _ _ _ h h' := add_le_add h' h
  avg _ _ _ _ _ _ _ _ ha := (lintegral_add_left ha _).le
  le _ _ _ _ := min_le_right ..

omit [Fintype O] [Nonempty O] in
theorem peeks_rom : (Effect.rom O).Peeks fun _ τ a => a + τ := by
  classical
  refine ⟨fun e => e.elim, fun e => e.elim, fun {I α} Ω Ω' S w hS _ c T _ E => ?_⟩
  generalize (Effect.rom O).t₀ = t
  clear ‹Cost ..›
  induction c generalizing t with
  | pure a => simp
  | sample p k ih =>
    simp only [run_sample, pr_bind_ex, totJ, ← ex_add]
    exact ⟨ex_mono _ fun b _ => (ih b t).1, ex_mono _ fun b _ => (ih b t).2⟩
  | query q k ih =>
    rcases q with ⟨e, _⟩ | ⟨x, i⟩
    · exact e.elim
    simp only [run_query, stepJ, PMF.pure_bind, totJ, looks, ex_pure, ISig.idx, Sum.elim_inr]
    by_cases h : S i x
    · have : ∀ a b d : ℝ≥0∞, a ≤ 1 → a ≤ b + (((List.countP (fun y => decide (S i y)) [x] : ℕ) : ℝ≥0∞) + d) :=
        fun a b d ha => ha.trans (by simp [h, le_add_left])
      exact ⟨this _ _ _ (Privacy.Pr_le_one ..), this _ _ _ (Privacy.Pr_le_one ..)⟩
    · rw [hS i x h]
      exact ⟨(ih _ t).1.trans (add_le_add le_rfl le_add_self), (ih _ t).2.trans (add_le_add le_rfl le_add_self)⟩

/-- A program without its empty effect. -/
def bare {I Q : Type} {R : Q → Type} {RE : Empty × I → Type} :
    ∀ q : (Empty × I) ⊕ Q, Comp Q R (SumR RE R q)
  | .inl e => e.1.elim
  | .inr q => Comp.ask q

theorem cost_bare {I Q α : Type} {R : Q → Type} {RE : Empty × I → Type} {w : Empty × I → ℕ}
    {c : Comp ((Empty × I) ⊕ Q) (SumR RE R) α} {T : ℕ} (h : c.Cost (Sum.elim w fun _ => 1) T) :
    (c.subst bare).QBound T :=
  Cost.subst (by rintro (e | q); exacts [e.1.elim, Cost.ask (w := fun _ => 1) q]) h

omit [Fintype O] [Nonempty O] in
theorem hrun_rom {α} (c : Comp (HSig (Effect.rom O)) (HAns (Effect.rom O)) α) :
    hrun (Effect.rom O) c = out (unif H) (c.subst bare) [] := by
  rw [hrun]; congr 1
  generalize (Effect.rom O).t₀ = t
  induction c generalizing t with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b t)
  | query q k ih =>
    rcases q with e | s
    · exact e.1.elim
    · exact congrArg (Comp.query s) (funext fun b => ih b t)

omit [Fintype O] [Nonempty O] in
theorem hlaws_rom : HLaws (Effect.rom O) Loss.rom where
  coll c T hc := by
    have := out_coll (R := H) (ι := id) Function.injective_id (fun _ => first num(digestBytes)) (fun _ => pr_first48)
      (cost_bare hc)
    rw [mul_one_div] at this
    refine le_of_eq_of_le ?_ this
    rw [hrun_rom, ← pr_true_eq, pr_out, pr_out]
    refine lintegral_congr fun F => ?_
    erw [subst_bind, eval_bind, eval_bind, pr_bind_ex, pr_bind_ex]
    refine ex_congr _ fun s _ => ?_
    show Pr (PMF.pure _) _ = Pr (PMF.pure _) _
    simp only [Privacy.Pr_pure, decide_eq_true_eq]
    congr
  search good lam hg c T hc := by
    refine le_of_eq_of_le ?_ (out_search (R := H) (ι := id) Function.injective_id good hg (cost_bare hc))
    rw [hrun_rom, pr_out, pr_out]
    refine lintegral_congr fun F => ?_
    erw [subst_bind, eval_bind, eval_bind, pr_bind_ex, pr_bind_ex]
    refine ex_congr _ fun s _ => ?_
    show Pr (PMF.pure _) _ = Pr (PMF.pure _) _
    simp only [Privacy.Pr_pure]
    congr

theorem collP_rom {bytes : O → Bytes} {lam : ℝ≥0∞} (h : ∀ k, Pr (PMF.uniformOfFintype O) (bytes · = k) ≤ lam) :
    CollP ((Effect.rom O).model blank) bytes fun T => (T + 2) ^ 2 * lam := fun c T hc => by
  rw [run_downRom]
  refine le_of_eq_of_le ?_ (coll_rom (R := RX O) Sum.inr_injective (fun _ => bytes) (fun _ => h)
    (c.subst downRom) T (Cost.subst ?_ hc))
  · erw [subst_bind]; rfl
  · rintro (e | q); exacts [e.1.elim, Cost.ask (R := SumR (rom X (RX O)).RE (RX O)) (.inr q)]

variable {M₀ : Model Bytes H} {Leak α : Type} {bytes : O → Bytes}

theorem upSimRom_cost (S : Simulator M₀ (World.rom Bytes H bytes) Leak) {q s n}
    {u : (World.rom Bytes H bytes).M.E → ℕ} {u' : (romWorld bytes).M.E → ℕ} {v : X → ℕ} {w : Triple → ℕ}
    (h : (S.step q s).Cost (Sum.elim (Sum.elim u v) w) n) :
    ((upSimRom S).step q s).Cost (Sum.elim (Sum.elim u' v) w) n :=
  Cost.subst (by
    rintro ((e | x) | t)
    · exact e.elim
    all_goals exact Cost.ask (R := SumR (SumR (romWorld bytes).M.RE (RX O)) _) _) h

theorem ideal_upRom (S : Scheme Bytes H Leak) (X₀ : Simulator M₀ (World.rom Bytes H bytes) Leak)
    {free : Bytes → Prop} (v lim) (Z : Env M₀ free Leak α) :
    ideal S (upSimRom X₀) v lim Z = ideal S X₀ v lim Z := carryRom.ideal X₀ S v lim Z

end Sylvanite.Pw
