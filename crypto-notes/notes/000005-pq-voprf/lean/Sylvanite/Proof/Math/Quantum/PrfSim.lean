import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PhysAlg
/-! On fixed functions, the simulator runs the ideal game with gates. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)
  {M : Reg (Q S QR)} [DecidableEq QR] [∀ q, Nonempty (RR q)]
  (X : Points (R1 S u) (Grp S u) S.P.F) (Z : Outs S u) (H : ∀ q, R S RR q) {α : Type}

def ans : ∀ y : Y S u QR, RY S u RR y
  | .inl y => joinH H (some ∘ Z) y
  | .inr p => Z p

/-- The simulator on the functions `H` and `Z`. -/
noncomputable def run4 (B : Adv S u RR M α) :=
  (B.sim (sim4 K G M X).step ({}, {})).run
    (stepAt (fun _ => joinH H (some ∘ Z)) fun y (t : Unit) => PMF.pure (ans Z H y, t))
    ((reg₂ u M).init, ())

noncomputable abbrev Hf : ∀ q, R₂ S u RR q := joinH H (some ∘ Z)

variable (M) in
noncomputable abbrev kf := kstep (M := reg₂ u M) (R := R₂ S u RR)
  (fun q => ask (Q := Y S u QR) (R := RY S u RR) (.inl q)) fun y (t : Unit) => PMF.pure (ans Z H y, t)

abbrev V (u : ℕ) (M : Reg (Q S QR)) := Vec (Bas (R1 S u) (reg1 u M))

noncomputable def wk {β : Type} (m : SP u RR M β) (F : β → V u M → ℝ≥0∞) (ψ : V u M) : ℝ≥0∞ :=
  wp (m.sim (kf M Z H) ()) (fun o => F o.1) ψ

noncomputable def wi {β : Type} (c : GG u M β) (op : List (Tri S u × S.P.F))
    (L : Log (Tri S u) (R1 S u))
    (F : β → List (Tri S u × S.P.F) → Log (Tri S u) (R1 S u) → V u M → ℝ≥0∞) (ψ : V u M) : ℝ≥0∞ :=
  wp ((c.sim X.ideal op).sim coX L) (fun o => F o.1.1 o.1.2 o.2) ψ

section
variable {β γ : Type}
theorem wk_pure (b : β) (F ψ) : wk (M := M) Z H (pure b) F ψ = F b ψ := rfl
theorem wk_bind (m : SP u RR M β) (k : β → SP u RR M γ) (F ψ) :
    wk Z H (m >>= k) F ψ = wk Z H m (fun b φ => wk Z H (k b) F φ) ψ := wp_sim_bind ..
theorem wk_map (m : SP u RR M β) (f : β → γ) (F ψ) :
    wk Z H (f <$> m) F ψ = wk Z H m (fun b => F (f b)) ψ := wp_sim_map ..
theorem wi_pure (b : β) (op L F ψ) : wi (M := M) X (pure b) op L F ψ = F b op L ψ := rfl
theorem wi_bind (m : GG u M β) (k : β → GG u M γ) (op L F ψ) :
    wi X (m >>= k) op L F ψ = wi X m op L (fun b o l φ => wi X (k b) o l F φ) ψ := by
  simp only [wi, sim_bind, wp_bind]
theorem wi_map (m : GG u M β) (f : β → γ) (op L F ψ) :
    wi X (f <$> m) op L F ψ = wi X m op L (fun b => F (f b)) ψ := wi_bind ..
end

theorem wk_ycall (y F ψ) : wk (M := M) Z H (ycall y) F ψ = F (ans Z H y) ψ := by
  rw [wk, ycall, sim_ask, kf, kstep, wp_coin, ex_pure]

theorem ex_read (m : Mix u RR M) (f : Query (R1 S u) (reg1 u M) → Unit → ℝ≥0∞) :
    (Ex ((readAll (fun q => ask (Q := Y S u QR) (R := RY S u RR) (.inl q)) (dom₂ u M).toList).run
      (fun y (t : Unit) => PMF.pure (ans Z H y, t)) ()) fun o => f (m.q o.1) o.2) =
      f (m.q (Hf Z H)) () := by
  obtain ⟨H', e, hH⟩ := run_readAll (R := R₂ S u RR)
    (hash := fun q => ask (Q := Y S u QR) (R := RY S u RR) (.inl q))
    (h := fun y (t : Unit) => PMF.pure (ans Z H y, t)) (s := ()) (H := Hf Z H)
    (fun q => by rw [run_ask]; rfl) (dom₂ u M).toList
  rw [e, ex_pure, m.q_congr fun c hc => hH c (Finset.mem_toList.2 hc)]

theorem wk_orc (L) (m : Mix u RR M) (F ψ) :
    wk Z H (orc L m) F ψ = F () (ctrl L (m.q (Hf Z H)) ψ) :=
  (wp_run_cop ..).trans ((ex_congr _ fun _ _ => (wp_map ..).trans (wp_apply ..)).trans
    (ex_read Z H m fun q _ => F () (ctrl L q ψ)))

theorem wk_mix (L) (m : Mix u RR M) (F ψ) :
    wk Z H (mix L m) F ψ = F () (cquery L (m.q (Hf Z H)) ψ) := by
  rw [wk, mix, wp_run, wp_mixed, Mixed.co]
  split_ifs with h
  · have h₁ := m.same (fun _ => Classical.arbitrary _) (Hf Z H)
    have h₂ : (m.q fun _ => Classical.arbitrary _).σ = (m.q (Hf Z H)).σ :=
      funext fun G => Equiv.ext fun w => m.reads G _ _ w fun c e => by rw [h w] at e; cases e
    have : m.any = m.q (Hf Z H) := by
      unfold Mixed.any
      generalize m.q (fun _ => Classical.arbitrary _) = a at *
      generalize m.q (Hf Z H) = b at *
      cases a; cases b; cases h₁; cases h₂; rfl
    rw [wp_map, wp_apply, this]
  · exact (ex_congr _ fun _ _ => (wp_map ..).trans (wp_apply ..)).trans
      (ex_read Z H m fun q _ => F () (cquery L q ψ))

theorem ctrl_blank (L) (e : Equiv.Perm (M.W × S.H.RT)) (ψ : V u M) (j) :
    onW ((Instr.perm (W := (reg1 u M).W) e).K j) ψ = ctrl L (blank e) ψ := by
  funext b
  show ∑ w, (if b.1 = e w then 1 else 0) * ψ (w, b.2) = ψ (e.symm b.1, b.2)
  rw [Finset.sum_eq_single (e.symm b.1) (fun w _ h => by
    rw [if_neg fun h' => h (by simp [h']), zero_mul]) (by simp)]
  simp

theorem wi_perm (e : Equiv.Perm (M.W × S.H.RT)) (op L F ψ) :
    wi X (gperm e) op L F ψ = F () op L (ctrl L (blank e) ψ) := by
  rw [← ctrl_blank L e ψ (0 : Fin 1)]; exact Fin.sum_univ_one fun j => F () op L (onW ((Instr.perm (W := (reg1 u M).W) e).K j) ψ)

theorem wi_query (q : Query (R1 S u) (reg1 u M)) (op L F ψ) :
    wi X (gcall (.inl (.inl (.query q)))) op L F ψ = F () op L (cquery L q ψ) :=
  Fin.sum_univ_one fun _ => F () op L (cquery L q ψ)

theorem wi_gate (q : Query (fun _ => Option S.P.F) (reg1 u M)) (op L F ψ) :
    wi X (gcall (.inr (.query q))) op L F ψ =
      F () op L (ctrl L (blank (q.σ fun c => @List.lookup _ _ instBEqOfDecidableEq c op)) ψ) := by
  rw [← ctrl_blank L _ ψ (0 : Fin 1)]; exact Fin.sum_univ_one fun j => F () op L (onW ((Instr.perm (W := (reg1 u M).W) _).K j) ψ)

theorem wi_ask (p op L F ψ) : wi (M := M) X (gcall (.inl (.inr p))) op L F ψ =
    wp (cread (R := R1 S u) (M := reg1 u M) p L) (fun o => F o.1 op o.2) ψ := by
  simp only [wi, gcall, sim_ask, Points.ideal, Points.opX, sim_map, wp_map]; rfl

theorem wi_test (p op L F ψ) : wi (M := M) X (gcall (.inr (.test p))) op L F ψ =
    wp (cread (R := R1 S u) (M := reg1 u M) p L) (fun o => F (@List.lookup _ _ instBEqOfDecidableEq p op) op o.2) ψ := by
  simp only [wi, gcall, sim_ask, Points.ideal, Points.opX, sim_map, wp_map]; rfl

theorem wi_reveal (g a op L F ψ) : wi (M := M) X (gcall (.inr (.reveal g a))) op L F ψ =
    wp (cmeas (M := reg1 u M) (X.find g a) L) (fun o => F () (o.toList.map (·, a) ++ op) L) ψ := by
  simp only [wi, gcall, sim_ask, Points.ideal, Points.opX, sim_map, wp_map, coX]

theorem wk_sread {β : Type} [Nonempty β] (t : SS S u RR) (p) (k : S.H.R1 → SP u RR M β)
    (F : β × SS S u RR → V u M → ℝ≥0∞) (hF : ∀ b t, t.ok = false → F (b, t) = 0) (ψ) :
    wk Z H (sread t p k) F ψ = wp (cread (R := R1 S u) (M := reg1 u M) p t.L)
      (fun o φ => wk Z H (k o.1) (fun b => F (b, { t with L := o.2 })) φ) ψ := by
  rw [sread, wk_bind, wk, wp_run]
  refine Eq.trans (congrArg (wp _ · ψ) ?_) (wp_ap _ _ (.ask p) t.L ()
    (fun o φ => wk Z H (k o.1) (fun b => F (b, { t with L := o.2.1 })) φ) ψ)
  funext o φ
  rcases o with ⟨_ | o, _⟩
  · exact congrFun (hF _ _ rfl) φ
  · exact wk_map ..

/-- No read has failed, the open inputs are paid for, and the side table holds entries of H1, H2 and the check hash
only. -/
structure Good (t : SS S u RR) : Prop where
  ok : t.ok = true
  paid : ∀ p, (t.look p).isSome → t.z p = some (Z p)
  tab : ∀ q, plain q → t.side.1.get q = none

theorem gated_eq {t : SS S u RR} (h : Good Z t) (s : St S u) {b : Tri S u → Option S.P.F} {p}
    (hb : b p = t.look p) (v) : gated s t.z b p v = gated s (some ∘ Z) b p v := by
  unfold gated
  split_ifs with e
  · obtain ⟨a, e, -⟩ := e; exact h.paid p (by rw [← hb, e]; rfl)
  · rfl

theorem hit_eq (q : Query (R S RR) M) (cor) : (mHit K G q cor).q (Hf Z H) =
    (reads_hit K G q cor (some ∘ Z) H).query := by
  have : σHit K G q cor (rgt (Hf Z H)) (fun _ => Classical.arbitrary _) =
      σHit K G q cor (some ∘ Z) H := by
    funext η
    refine Equiv.ext fun w => Prod.ext (on_congr q w.1 Iff.rfl fun ⟨p, v, e, _⟩ c ec => ?_) rfl
    rw [ec, Option.bind_some] at e
    rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try cases e
    · obtain ⟨i, -, e⟩ := Option.map_eq_some_iff.1 e; cases e
    · obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.1 e
      simp only [Keys.over, hi, Option.bind_some]; rfl
  simp only [mHit, Reads.query, this]

theorem query_eq {t : SS S u RR} (h : Good Z t) (s) (q : Query (R S RR) M) (F) (ψ) :
    wk Z H (squery K G s t q) (fun _ => F t.op t.L) ψ =
      wi X (gquery K G Z H s t.side.1 q) t.op t.L (fun _ => F) ψ := by
  have : gated s t.z t.look = gated s (some ∘ Z) t.look :=
    funext₂ fun p v => gated_eq Z h s rfl v
  simp only [squery, gquery, wk_bind, wi_bind, wk_orc, wk_mix, wi_perm, hit_eq, mGate, σGate, this]
  exact ((wi_query ..).trans ((wi_query ..).trans (wi_gate ..))).symm

/-- A step of the simulator and a step of the game with gates agree. -/
def Agree {β : Type} (z : Prop) (t : SS S u RR) (m : SP u RR M (β × SS S u RR))
    (c : GG u M (β × Side S u RR)) : Prop :=
  ∀ F F', (z → ∀ b t, t.ok = false → F (b, t) = 0) →
    (∀ b t, Good Z t → F (b, t) = F' (b, t.side) t.op t.L) →
    ∀ ψ, wk Z H m F ψ = wi X c t.op t.L F' ψ

theorem get_overlay (T : Log (Q S QR) (R S RR)) (q) : (T.get q).getD (H q) = T.overlay H q := rfl

theorem hash_agree {t : SS S u RR} (h : Good Z t) (s q) : Agree (M := M) X Z H True t
    (shash K G s t q) ((·, t.side) <$> ghash K G Z H s t.side.1 q) := by
  classical
  intro F F' hz hF ψ
  have hL : ∀ b L, F (b, { t with L := L }) = F' (b, t.side) t.op L := fun b L =>
    hF b { t with L := L } ⟨h.ok, h.paid, h.tab⟩
  rw [wi_map]
  unfold shash ghash
  rcases e : K.tri q with _ | ⟨p, _ | v⟩ <;> dsimp only
  · rw [wk_map, wk_ycall, wi_pure]; exact congrFun (hF _ _ h) ψ
  · rw [wk_sread Z H _ _ _ _ (hz trivial), wi_map, wi_ask]
    refine congrArg (wp _ · ψ) (funext₂ fun o φ => ?_)
    rw [wk_pure, hL]
    rcases q with (_ | _ | ⟨kid, t, x⟩ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try cases e
    · obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.1 e
      simp only [Keys.join, hi, Option.elim]
    · obtain ⟨i, -, e⟩ := Option.map_eq_some_iff.1 e; cases e
  · rw [wk_sread Z H _ _ _ _ (hz trivial)]
    split_ifs with hc
    · rw [wi_map, wi_ask]
      refine congrArg (wp _ · ψ) (funext₂ fun o φ => ?_)
      refine (wk_bind ..).trans ((wk_ycall ..).trans ((wk_bind ..).trans ((wk_ycall ..).trans
        ((wk_bind ..).trans ((wk_ycall ..).trans ((congrFun (hL _ _) φ).trans ?_))))))
      exact congrArg (fun b => F' (b, t.side) t.op o.2 φ)
        (over_congr K (z := fun _ _ => if Correct G p.1 (H (K.htIn (p.1, p.2.1))) o.1 v then
          some (Z p) else none) (H := Function.update (fun _ => Classical.arbitrary _) q (H q)) (H' := H)
          (Function.update_self ..))
    · rw [wi_map, wi_test]
      refine congrArg (wp _ · ψ) (funext₂ fun o φ => ?_)
      refine (wk_bind ..).trans ((wk_ycall ..).trans ((congrFun (hL _ _) φ).trans ?_))
      refine congrArg (fun b => F' (b, t.side) t.op o.2 φ)
        ((over_congr K (H' := H) (Function.update_self ..)).trans ?_)
      rcases q with (_ | _ | ⟨kid, t, x⟩ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
      obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      simp only [Keys.over, hi, Option.bind_some]
      exact congrArg (Option.getD · _) (gated_eq Z h s rfl _)

theorem world_agree (c : IQ S u) {t : SS S u RR} (h : Good Z t) : Agree (M := M) X Z H False t
    (sworld K G X c t) (gworld K G Z H c t.side) := by
  intro F F' _ hF ψ
  cases c with
  | ht => exact (wk_map ..).trans ((wk_ycall ..).trans (congrFun (hF _ _ h) ψ))
  | sym => exact congrFun (hF _ _ h) ψ
  | out => exact (wk_map ..).trans ((wk_ycall ..).trans (congrFun (hF _ _ h) ψ))
  | hc => exact (wk_map ..).trans ((wk_ycall ..).trans (congrFun (hF _ _ h) ψ))
  | hide _ x =>
    exact ex_congr (PMF.uniformOfFintype S.H.Dig) fun d _ =>
      congrFun (hF d { t with side := (t.side.1, (x, d) :: t.side.2) } ⟨h.ok, h.paid, h.tab⟩) ψ
  | unveil x c =>
    refine congrFun (hF () { t with side := t.side.unveil K x c } ⟨h.ok, h.paid, fun q hq => ?_⟩) ψ
    simp only [Side.unveil]
    split
    · exact (Log.get_cons_ne (by rintro rfl; cases hq) _ _).trans (h.tab q hq)
    · exact h.tab q hq
  | reveal g a =>
    rw [gworld, wi_map, wi_reveal, sworld, wk_bind, wk, wp_run_cop, kop, wp_map, cmeas, wp_map,
      wp_map, wp_measure, wp_measure]
    refine Finset.sum_congr rfl fun ⟨o, ho⟩ _ => ?_
    rcases o with _ | p
    · exact congrFun (hF _ _ h) _
    obtain ⟨db, -, e⟩ := (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).1 ho
    have hg : X.grp p = g := (X.pick_mem _ _ e).1
    simp only [Option.filter_some, hg, decide_true, if_true]
    refine (wk_bind ..).trans ((wk_ycall ..).trans (congrFun (hF ()
      { t with op := (p, a) :: t.op, paid := (p, some (Z p)) :: t.paid }
      ⟨h.ok, fun p' hp => ?_, h.tab⟩) _))
    by_cases e : p' = p
    · subst e; simp [SS.z]
    · have e' : (p' == p) = false := by simpa using e
      have e'' : @BEq.beq _ instBEqOfDecidableEq p' p = false := by simpa using e
      simp only [SS.z, SS.look, List.lookup_cons, e', e''] at hp ⊢
      exact h.paid p' hp

theorem server_agree {β : Type} (c : IM S u β) {t : SS S u RR} (h : Good Z t) :
    Agree (M := M) X Z H False t (c.sim (sworld K G X) t) (c.sim (gworld K G Z H) t.side) := by
  induction c generalizing t with
  | pure a => exact fun F F' _ hF ψ => congrFun (hF _ _ h) ψ
  | sample p k ih => exact fun F F' hz hF ψ => ex_congr p fun b _ => ih b h F F' hz hF ψ
  | query x k ih =>
    intro F F' hz hF ψ
    rw [sim_query, sim_query, wk_bind, wi_bind]
    exact world_agree K G X Z H x h _ _ False.elim (fun b t ht => funext (ih b ht F F' hz hF)) ψ

noncomputable def step4 : ∀ x : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u), St S u × SS S u RR →
    SP u RR M (SumR OpR (SumR (R S RR) (PR S u)) x × (St S u × SS S u RR))
  | .inl (.act I), s => (sim4 K G M X).step (.inl (.act I)) s
  | .inl (.query q), s =>
      ((), ·) <$> if s.2.ok then (fun _ => s) <$> squery K G s.1 s.2 q else pure s
  | .inr x, s => scall K G X x s

theorem step4_eq : (sim4 K G M X).step = step4 (RR := RR) K G X := by
  funext x s; rcases x with (_ | _) | _ <;> rfl

theorem wk_act (I : Instr M.W) (s F ψ) : wk Z H (step4 K G X (.inl (.act I)) s) F ψ =
    ∑ j, F (j, s) (onW ((I.onLeft (W' := (reg1 u M).W) (Equiv.refl _)).K j) ψ) :=
  Finset.sum_congr (s₁ := Finset.univ (α := Fin I.n)) rfl fun j _ => congrArg (F (j, s))
    ((congrArg (Matrix.mulVec · ψ) (onLeft_e₂ (i := Classical.decEq _))).trans (onDb_mulVec ψ))

variable (g : α → ℝ≥0∞)

noncomputable abbrev fin4 (o : α × St S u × SS S u RR) : V u M → ℝ≥0∞ :=
  Quantum.out (fun o : α × St S u × SS S u RR => if o.2.2.ok then g o.1 else 0) o

theorem dead (B : Adv S u RR M α) (s) {t : SS S u RR} (h : t.ok = false) (ψ) :
    wk Z H (B.sim (step4 K G X) (s, t)) (fin4 g) ψ = 0 := by
  induction B generalizing ψ with
  | pure a => exact (congrArg (· * nsq ψ) (if_neg (by simp [h]))).trans (zero_mul _)
  | sample p k ih => exact (ex_congr p fun b _ => ih b ψ).trans (ex_const ..)
  | query x k ih =>
    rw [sim_query, wk_bind]
    rcases x with (I | q) | q | q
    · rw [wk_act]; exact Finset.sum_eq_zero fun j _ => ih ..
    · simp only [step4, h, Bool.false_eq_true, if_false]; exact ih ..
    · simp only [step4, scall, h, Bool.false_eq_true, if_false]
      split_ifs
      · rw [wk_map, wk_ycall]; exact ih ..
      · exact ih ..
    · simp only [step4, scall, h, Bool.false_eq_true, if_false]; exact ih ..

theorem run_agree (B : Adv S u RR M α) (s) {t : SS S u RR} (h : Good Z t) (ψ) :
    wk Z H (B.sim (step4 K G X) (s, t)) (fin4 g) ψ =
      wi X (B.sim (gstep K G Z H) (s, t.side)) t.op t.L (fun o _ _ => Quantum.out g o.1) ψ := by
  induction B generalizing s t ψ with
  | pure a => exact congrArg (· * nsq ψ) (if_pos h.ok)
  | sample p k ih => exact ex_congr p fun b _ => ih b s h ψ
  | query x k ih =>
    rw [sim_query, sim_query, wk_bind, wi_bind]
    rcases x with (I | q) | q | q
    · rw [wk_act]; exact Finset.sum_congr rfl fun j _ => ih j s h _
    · simp only [step4, h.ok, if_true, gstep, wk_map, wi_map]
      rw [← query_eq K G X Z H h s q fun o l φ => wi X ((k ()).sim (gstep K G Z H) (s, t.side)) o l
        (fun o _ _ => Quantum.out g o.1) φ]
      exact congrArg (wk Z H _ · ψ) (funext₂ fun _ φ => ih () s h φ)
    · simp only [step4, scall, h.ok, if_true, gstep]
      split_ifs with hp
      · have : K.tri q = none := by
          rcases q with (_ | _ | _ | _ | _ | _) | _ <;> first | rfl | cases hp
        rw [wk_map, wk_ycall, wi_map, ghash, this, wi_pure, ← get_overlay, h.tab q hp]
        exact ih _ s h ψ
      · rw [wk_map, hash_agree K G X Z H h s q _
          (fun o l L φ => wi X ((k o.1).sim (gstep K G Z H) (s, o.2)) l L (fun o _ _ => Quantum.out g o.1) φ)
          (fun _ b t ht => funext (dead K G X Z H g _ s ht)) fun b t ht => funext (ih b s ht),
          wi_map, wi_map]
    · simp only [step4, scall, h.ok, if_true, gstep, wk_map, wi_map]
      exact server_agree K G X Z H _ h _ _ False.elim (fun b t ht => funext (ih b.1 b.2 ht)) ψ

/-- **The simulator runs R4.** -/
theorem ideal_eq_run4 (B : Adv S u RR M α) :
    X.idealVal (gateProg K G Z H B) g =
      Ex (run4 K G X Z H B) fun o => if o.1.2.2.ok then g o.1.1 else 0 := by
  have h := ex_den (M := reg₂ u M) (fun q => ask (Q := Y S u QR) (R := RY S u RR) (.inl q))
    (fun y (t : Unit) => PMF.pure (ans Z H y, t)) (B.sim (sim4 K G M X).step ({}, {})) ()
    fun o => if o.1.2.2.ok then g o.1.1 else 0
  rw [run_den (H := fun _ => Hf Z H) (fun q s => by rw [run_ask]; rfl), ex_map] at h
  refine Eq.trans ?_ h.symm
  rw [step4_eq]
  refine Eq.trans ?_ (run_agree K G X Z H g B {} ⟨rfl, by simp [SS.look], fun _ _ => rfl⟩ _).symm
  exact wi_map X _ _ [] [] (fun a _ _ => Quantum.out g a) _

end Sylvanite.Suite.QPrf
