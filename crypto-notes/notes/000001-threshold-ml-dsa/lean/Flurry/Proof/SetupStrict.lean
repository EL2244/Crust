import Flurry.Proof.SetupEuf
/-! # With no forged signature and no failure of the KEM, a party joins on its peers' own ciphertexts and keys -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} {α β σ : Type}
  {S : Strings G K} {g : Ora G} {a : Rho × Mat} {sk : Party G → I.SK} {dk : Party G → K.DK} {ek : Party G → K.EK}
  {own : Party G → PairKey}

/-! ## Bad states -/
/-- The ciphertext does not give its key. -/
def Fails (g : Ora G) (dk : K.DK) (n : Bytes) (i j : Party G) (c : K.CT × PairKey) : Prop :=
  (onH g (K.decaps dk c.1)).map (g.key · n i j) ≠ .pure c.2
def Desk.Fail (g : Ora G) (dk : Party G → K.DK) (d : Desk G I K) : Prop :=
  ∃ n ∈ d.h, ∃ x ∈ pairs G, ∃ c ∈ d.sent x.1 x.2, Fails g (dk x.2) n x.1 x.2 c
/-- A signature of an honest party passed on a pair message that it did not sign, or a ciphertext fails. -/
def Desk.Bad (S : Strings G K) (g : Ora G) (dk : Party G → K.DK) (d : Desk G I K) : Prop :=
  (∃ n ∈ d.h, ∃ x ∈ d.passed, x.1 ∉ G.C ∧ (∃ y, x.2.1 = S.pair n y) ∧ (x.1, x.2.1) ∉ d.signed) ∨ d.Fail g dk
abbrev Any : List (Party G × Bytes) → Unit → Prop := fun _ _ => True
variable {d : Desk G I K} {m : Mem G} {s : St G I K Unit}
theorem Mild.fail (h : Mild S g Any d m s) : s.1.Fail g dk ↔ d.Fail g dk := by simp only [Desk.Fail, h.h, h.sent]
theorem Mild.bad (ap : S.Apart) (h : Mild S g Any d m s) (b : d.Bad S g dk) : s.1.Bad S g dk := by
  refine b.imp (fun ⟨n, hn, x, hx, c, ⟨y, e⟩, u⟩ => ⟨n, h.h ▸ hn, x, h.passed.1 hx, c, ⟨y, e⟩, fun v => ?_⟩) h.fail.2
  obtain ⟨r, e', -⟩ := ((h.signed.2 _ v).resolve_left u n hn).resolve_left fun v => v (.inr ⟨y, e⟩)
  exact (ap n).2.2 r y (e'.symm.trans e)
/-- The game's kernel on the parties' own keys. -/
abbrev ownK (g : Ora G) (a : Rho × Mat) (sk : Party G → I.SK) (dk : Party G → K.DK) := lowK g a (still g (keyed sk dk))
theorem bad_stays (ap : S.Apart) (strict : Prop) (x : Move G I K) (b : s.1.Bad S g dk) :
    ∀ r ∈ (moveK S strict ek own (ownK g a sk dk) x s).support, r.2.1.Bad S g dk := fun r hr =>
  (reach_host (logs_still _) strict ek own x s trivial s rfl r (moveK_eq S strict ek own _ x s ▸ hr)).elim (·.bad ap b)
    fun l => b.elim (fun ⟨_, hn, _⟩ => by rw [l.before] at hn; cases hn) fun ⟨_, hn, _⟩ => by rw [l.before] at hn; cases hn

/-! ## A join -/
theorem same_act {B : Option α → σ → Prop} (p : Act σ Nothing α) : ALe nil nil Eq p p (fun _ => Eq) B := by
  rintro x _ rfl F F' - h
  exact mean_mono _ fun r _ => h _ _ _ rfl
theorem join_le (ap : S.Apart) {vk} (hI : Inv S g Any vk s) (nf : ¬ s.1.Fail g dk) (j : Party G) (c) :
    ALe nil nil (fun x y => x = s ∧ y = s) (onK (ownK g a sk dk) (host S False ek own (.join j c)))
      (onK (ownK g a sk dk) (host S True ek own (.join j c))) (fun _ => Eq) fun _ x => x.1.Bad S g dk := by
  have z : ∀ x y : St G I K Unit, x = s ∧ y = s → x = y := fun _ _ h => h.1.trans h.2.symm
  have start {f f' : Desk G I K → Act (Desk G I K) (Below G I K) Unit} {Post Bad}
      (h : ALe nil nil (fun x y => x = s ∧ y = s) (onK (ownK g a sk dk) (f s.1)) (onK (ownK g a sk dk) (f' s.1)) Post Bad) :
      ALe nil nil (fun x y => x = s ∧ y = s) (onK (ownK g a sk dk) (get >>= f)) (onK (ownK g a sk dk) (get >>= f')) Post Bad := by
    rintro _ _ ⟨rfl, rfl⟩; exact h _ _ ⟨rfl, rfl⟩
  refine start ?_
  simp only [onK_bind, onK_need, onK_test, onK_modify]
  refine .need_bind _ (fun n hn => .test_bind _ (fun t => ?_) fun _ => z) fun _ => z
  refine ALe.bind_bad (B := fun _ x => x.1.Bad S g dk)
    (Mid := fun r x y => x = y ∧ (r ≠ none → ∀ i < j, i ∉ G.C → (s.1.sent i j).map (·.1) = some (c i).1))
    (((same_act (B := fun _ _ => False) _).and_left (reach_tests (S := S) (Lg := Any) (d := s.1) (m := s.2.1.1) _ _ _
      (fun _ => True) fun _ _ _ => trivial)).conseq (fun x y h => ⟨z x y h, h.1 ▸ .refl trivial, trivial⟩) (fun r x y h => ?_)
      fun _ _ h => h.elim)
    (fun _ x y h => ?_) (fun _ _ h => h.1) (fun _ x b r hr => ?_) fun _ h => h
  · by_contra u
    rw [not_or] at u
    refine u.1 ⟨h.1, fun e i l hi => ?_⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e
    have p := h.2.2.2 v hv i l
    exact h.2.1.sent ▸ (hI.mild ap h.2.1).pair n (h.2.1.h ▸ hn) i (i, j, (c i).1)
      (by_contra fun ns => u.2 (.inl ⟨n, h.2.1.h ▸ hn, _, p, hi, ⟨_, rfl⟩, ns⟩))
  · have ok := h.2 (by simp)
    have pass {c : Prop} (hc : c) (f : Unit → Act (St G I K Unit) Nothing Unit) : test c >>= f = f () := by
      rw [test, if_pos hc]; exact pure_bind ..
    rw [pass False.elim, pass fun _ => ok]
    refine ALe.bind (Pre := Eq) (Mid := fun _ => Eq) ?_ (fun _ => same_act _) (fun _ _ h => h) x y h.1
    rw [onK_each, onK_each]
    refine ALe.each fun i => ?_
    simp only [false_and, if_false, true_and]
    split_ifs with e1 e2 e3
    iterate 3 exact same_act _
    have l : i < j := lt_of_le_of_ne (not_lt.1 e2) e1
    obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 (ok i l e3)
    have dec : (onH g (K.decaps (dk j) k.1)).map (fun r => (g.key r n i j, ())) = .pure (k.2, ()) := by
      have : (onH g (K.decaps (dk j) k.1)).map (g.key · n i j) = .pure k.2 := by_contra fun f =>
        nf ⟨n, hn, (i, j), by simp [pairs, l, e3, t.1], k, hk, f⟩
      rw [← PMF.pure_map (·, ()), ← this, PMF.map_comp]; rfl
    rintro x _ rfl F F' - h
    rw [ext, fixed_onK_up, run_call, ownK, lowK, still, keyed, ← e]
    simp only [Ext.at]
    rw [dec, hk, PMF.pure_map, PMF.pure_map, mean_pure]
    exact (h _ _ _ rfl).trans_eq (mean_pure _ _).symm
  · have bl (y : Call G) : AReach nil (Mild S g Any x.1 x.2.1.1) (onK (ownK g a sk dk) (below y)) fun _ => Mild S g Any x.1 x.2.1.1 :=
      (reach_below y fun _ => True).conseq (fun _ h => ⟨h, trivial⟩) fun _ _ h => h.1
    have md : AReach nil (Mild S g Any x.1 x.2.1.1) (modify fun u : St G I K Unit => ({ u.1 with joined := insert j u.1.joined }, u.2) :
        Act _ Nothing PUnit) fun _ => Mild S g Any x.1 x.2.1.1 := (ALeaves.modify _ fun s h => { h with }).reach
    exact (reach_test (Post := fun _ => Mild S g Any x.1 x.2.1.1) _ (fun _ => (reach_row (logs_still _) False own j c s.1 n).bind
      (fun _ => (bl _).bind (fun _ => md) fun _ h => h) fun _ h => h) (fun _ h => h) x (.refl trivial) r hr).bad ap b
theorem certified_mild (o : Output G I w) (s : St G I K Unit) :
    ∀ r ∈ (Flurry.run (ownK g a sk dk) ((certified S o).run s.1) s.2).support, Mild S g Any s.1 s.2.1.1 (r.1.2, r.2) :=
  fun r hr => (reach_certified o s trivial s rfl (r.1.1, r.1.2, r.2)
    (by rw [fixed_onK, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩)).1
/-- Until a bad state, the game and the strict game run alike. -/
theorem strict_le (ap : S.Apart) (vk) (𝒜 : Adversary G I K w) (W : Many G w → Mem G → Prop) :
    worth (ownK g a sk dk) (fun y s => ind ((y.2.2.Sound ∧ W y.1 s.1.1) ∧ ¬ y.2.2.Fail g dk)) (front S False ek own vk 𝒜 a) (first, ()) ≤
      worth (ownK g a sk dk) (fun y s => ind (W y.1 s.1.1)) (front S True ek own vk 𝒜 a) (first, ()) := by
  rw [worth_front, worth_front]
  refine (worth_le_bad (fun x y : St G I K Unit => x = y ∧ Inv S g Any vk x) (fun x => x.1.Bad S g dk)
    (fun x s => bad_stays ap False x) (fun o x b => ?_) ?_ ?_ _).2 _ _ ⟨rfl, .first trivial⟩
  · refine mean_zero fun r hr => ind_neg fun h => ?_
    exact ((certified_mild o x r hr).bad ap b).elim (fun ⟨_, _, y, hy, c, _, u⟩ => u (h.1.1 y hy c)) h.2
  · rintro o x _ ⟨rfl, -⟩
    exact mean_mono _ fun _ _ => ind_mono fun h => h.1.2
  · rintro x s _ F F' ⟨rfl, i⟩ h0 hF
    have keep := i.step (a := a) ap (logs_still (g := g) (keyed sk dk)) False ek own x
    by_cases f : s.1.Fail g dk
    · exact (mean_zero fun r hr => h0 r.1 r.2 (bad_stays ap False x (.inr f) r hr)).trans_le zero_le
    cases x with
    | join j c =>
      rw [moveK_eq] at keep ⊢; rw [moveK_eq]
      exact ((join_le ap i f j c).and_left (P := (· = s)) (E := fun _ x => Inv S g Any vk x) (by rintro _ rfl; exact keep)) s s
        ⟨⟨rfl, rfl⟩, rfl⟩ F F' h0 hF
    | _ => exact mean_mono _ fun r hr => hF r.1 _ _ ⟨rfl, keep r hr⟩

/-! ## Failures of the KEM -/
/-- The act never refuses, and its value meets E with probability at most c. -/
def Risk (p : Act σ Nothing α) (c : ℝ≥0∞) (E : α → Prop) : Prop :=
  ∀ s, mean (fixed nil (p.run s)) (fun r => r.1.elim ⊤ fun v => ind (E v)) ≤ c
theorem Risk.each {n : ℕ} {f : Fin n → Act σ Nothing α} {c : Fin n → ℝ≥0∞} {E : Fin n → α → Prop}
    (h : ∀ i, Risk (f i) (c i) (E i)) : Risk (each n f) (∑ i, c i) fun v => ∃ i, E i (v i) := by
  induction n with
  | zero => exact fun s => (mean_pure _ _).trans_le (by simp)
  | succ n ih =>
    intro s
    rw [each_succ, act_run_bind, fx_bind, mean_bind, Fin.sum_univ_succ]
    refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add_const _ _ _).trans_le (add_le_add (h 0 s) le_rfl))
    obtain ⟨_ | v, s'⟩ := r
    · exact le_top.trans (by simp)
    · dsimp only
      rw [act_run_bind, fx_bind, mean_bind]
      refine le_of_le_of_eq ?_ (add_comm _ _)
      refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add_const _ _ (ind (E 0 v))).trans_le
        (add_le_add (ih (fun i => h i.succ) s') le_rfl))
      obtain ⟨_ | u, s''⟩ := r
      · exact le_top.trans (by simp)
      · exact (mean_pure _ _).trans_le ((ind_mono fun e => (Fin.exists_fin_succ.1 e).symm).trans (ind_or_le _ _))
/-- The probability that a ciphertext under the key k fails. -/
def failing (g : Ora G) (ek : K.EK) (dk : K.DK) : ℝ≥0∞ := mean (onH g (K.encaps ek)) fun c => ind (onH g (K.decaps dk c.1) ≠ .pure c.2)
theorem list_risk (n : Bytes) (ek' : Party G → K.EK) : Risk (onK (ownK g a sk dk) (each G.N fun i => each G.N fun j =>
      if i ∉ G.C ∧ i < j then do
        let c ← ext (.encaps n i j (if j ∈ G.C then ek' j else ek j)); pure (some (c, ← signs i (S.pair n (i, j, c.1))))
      else pure none)) (∑ x ∈ pairs G, failing g (ek x.2) (dk x.2))
    fun out => ∃ i j, (i, j) ∈ pairs G ∧ ∃ y ∈ out i j, Fails g (dk j) n i j y.1 := by
  have e : ∑ x ∈ pairs G, failing g (ek x.2) (dk x.2) = ∑ i, ∑ j, if (i, j) ∈ pairs G then failing g (ek j) (dk j) else 0 := by
    rw [← sum_product', univ_product_univ, sum_ite_mem, univ_inter]
  simp only [e, onK_each]
  refine Risk.each (E := fun i (v : Party G → Option ((K.CT × PairKey) × Option I.Sig)) =>
    ∃ j, (i, j) ∈ pairs G ∧ ∃ y ∈ v j, Fails g (dk j) n i j y.1) fun i => Risk.each (E := fun j v => (i, j) ∈ pairs G ∧ ∃ y ∈ v, Fails g (dk j) n i j (Prod.fst y)) fun j s => ?_
  by_cases u : i ∉ G.C ∧ i < j
  · simp only [if_pos u, onK_bind, onK_pure, signs, onK_modify, ext, act_run_bind, fx_bind, fixed_onK_up, run_call, lowK, still,
      keyed, mean_bind, mean_map, modify_run, fx_pure, mean_pure, pure_bind, act_run_pure, Option.elim]
    by_cases v : (i, j) ∈ pairs G
    · rw [if_pos v, if_neg (mem_filter.1 v).2.2.2]
      exact mean_mono _ fun _ _ => mean_le _ fun _ _ => ind_mono fun ⟨_, _, e, f⟩ u => by
        cases e; exact f (by simp only [Ext.at]; rw [u, PMF.pure_map])
    · rw [if_neg v]
      exact (mean_zero fun _ _ => mean_zero fun _ _ => ind_neg fun h => v h.1).le
  · rw [if_neg u]; exact (mean_pure _ _).trans_le ((ind_neg (by simp)).trans_le zero_le)
theorem worth_le_potential {Q : Type} {R : Q → Type} (h : Kernel R σ) (fin : α → σ → ℝ≥0∞) (Ψ : σ → ℝ≥0∞)
    (last : ∀ a s, fin a s ≤ Ψ s) (step : ∀ x s, mean (h x s) (fun r => Ψ r.2) ≤ Ψ s) (p : Prog Q R α) (s : σ) :
    worth h fin p s ≤ Ψ s := by
  induction p generalizing s with
  | ret a => rw [worth_ret]; exact last a s
  | draw q k ih => rw [worth_draw]; exact mean_le _ fun b _ => ih b s
  | ask x k ih => rw [worth_ask]; exact (mean_mono _ fun r _ => ih _ _).trans (step x s)
theorem fail_le (vk) (𝒜 : Adversary G I K w) :
    worth (ownK g a sk dk) (fun y _ => ind (y.2.2.Fail g dk)) (front S False ek own vk 𝒜 a) (first, ()) ≤
      ∑ x ∈ pairs G, failing g (ek x.2) (dk x.2) := by
  let Ψ (d : Desk G I K) := if d.h = none then ∑ x ∈ pairs G, failing g (ek x.2) (dk x.2) else ind (d.Fail g dk)
  have mild {d m s} (h : Mild S g Any d m s) : Ψ s.1 = Ψ d := by simp only [Ψ, h.h, h.fail]
  rw [worth_front]
  refine (worth_le_potential _ _ (fun s => Ψ s.1) (fun o x => mean_le _ fun r hr => ?_) (fun x s => ?_) _ _).trans_eq (if_pos rfl)
  · rw [← mild (certified_mild o x r hr)]
    simp only [Ψ]; split_ifs with e
    exacts [(ind_neg fun ⟨_, hn, _⟩ => by rw [e] at hn; cases hn).trans_le zero_le, le_rfl]
  · rw [moveK_eq]
    have re := reach_move (S := S) (g := g) (a := a) (logs_still (g := g) (keyed sk dk)) False ek own x s trivial s rfl
    by_cases l : s.1.h = none ∧ ∃ n vk' ek', x = .list n vk' ek'
    swap; · exact mean_le _ fun r hr => (mild ((re r hr).resolve_right fun u => l ⟨u.2.before, u.1⟩)).le
    obtain ⟨hn, n, vk', ek', rfl⟩ := l
    show mean (fixed nil ((onK _ (test _ >>= _)).run s)) _ ≤ _
    simp only [onK_bind, onK_test, onK_modify, onK_pure]
    rw [act_run_bind, test_run, pure_bind]
    split_ifs
    · dsimp only
      rw [act_run_bind, fx_bind, mean_bind]
      refine le_trans (mean_mono _ fun r _ => ?_) ((list_risk n ek' s).trans_eq (if_pos hn).symm)
      obtain ⟨_ | out, s'⟩ := r
      · exact le_top
      · refine (mean_pure _ _).trans_le ((if_neg (by simp)).trans_le (ind_mono ?_))
        rintro ⟨_, ⟨⟩, x, hx, c, hc, f⟩
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
        exact ⟨x.1, x.2, hx, y, hy, f⟩
    · exact (mean_pure _ _).le

/-! ## The step -/
theorem mixed_none (u : Party G → Party G → PairKey) (e : (x : Ext G K) → P (x.Ans I)) : mixed (fun _ => False) u e = e := by
  funext x; cases x <;> simp [mixed]
theorem mean_diagonal (F : (Party G → PairKey) → ℝ≥0∞) :
    mean (unif (Party G → Party G → PairKey)) (fun u => F fun j => u j j) = mean (unif _) F := by
  calc _ = mean (unif (Party G → PairKey)) fun v => mean (unif (Party G → Party G → PairKey)) fun u => F ((fun j => u j j) + v) :=
        (mean_const _ _).symm.trans (mean_congr _ fun v _ => (mean_unif_equiv (Equiv.addRight fun _ => v) _).symm)
    _ = _ := (mean_comm ..).trans ((mean_congr _ fun u _ => mean_unif_equiv (Equiv.addLeft fun j => u j j) F).trans (mean_const _ _))
theorem stricts : Stricts := by
  intro G I K S qI w 𝒜 ap bd
  have h0 : At (G := G) _ _ := At.front (each G.N fun _ => I.keygen) fun id => At.front (each G.N fun _ => K.keygen) fun kem =>
    At.front (sample (unif (Party G → Party G → PairKey))) fun u =>
      at_run_call (mixed (fun _ => False) u (keyed (fun i => (id i).2) fun i => (kem i).2))
        (front S True (fun i => (kem i).1) (fun j => u j j) (fun i => (id i).1) 𝒜) fun y => Beyond y.1
  refine le_of_le_of_eq ((at_played False 𝒜 _).le_add_sum h0 (pairs G) (fun _ => At.plain (do
    let k ← K.keygen; let c ← K.encaps k.1; pure ((← K.decaps k.2 c.1) ≠ c.2))) fun g => ?_)
    (congrArg _ (by rw [sum_const, nsmul_eq_mul]; rfl))
  simp only [mean_bind, onH_each, fx_sample, mixed_none]
  have one (id : Party G → I.PK × I.SK) (kem : Party G → K.EK × K.DK) (own) :
      mean (played S g False 𝒜 id kem own fun y ok m => y.2.2.Sound ∧ Beyond y.1 ok m) ind ≤
        mean (played S g True 𝒜 id kem own fun y => Beyond y.1) ind + ∑ x ∈ pairs G, failing g (kem x.2).1 (kem x.2).2 := by
    simp only [played, mean_map, mean_ran]
    refine le_trans (mean_mono _ fun a _ => ?_) (mean_add_const _ _ _).le
    refine le_trans ?_ (add_le_add (strict_le ap _ 𝒜 fun f m => Beyond f (allBy g.h a.1 a.2 f) m) (fail_le (S := S) (g := g) (a := a)
      (sk := fun i => (id i).2) (dk := fun i => (kem i).2) (ek := fun i => (kem i).1) (own := own) (fun i => (id i).1) 𝒜))
    simp only [worth, ← mean_add]
    exact mean_mono _ fun r _ => (ind_mono fun h => (Classical.em _).symm.imp (⟨h, ·⟩) fun f => f).trans (ind_or_le _ _)
  refine le_trans (mean_mono _ fun id _ => mean_mono _ fun kem _ => mean_mono _ fun own _ => one id kem own) ?_
  simp only [mean_add, mean_const, mean_sum]
  refine add_le_add (mean_mono _ fun id _ => mean_mono _ fun kem _ => (mean_diagonal _).ge) (sum_le_sum fun x _ => ?_)
  rw [mean_each_update _ x.2]
  simp only [update_self, mean_const, fx_bind, mean_bind, fx_pure, mean_pure]
  refine mean_mono _ fun k _ => mean_mono _ fun c _ => ?_
  obtain ⟨b, hb⟩ := noDraw_value (bd.2.2.2.2.2 k.2 c.1).2 g.h
  rw [onH, hb, mean_pure]
  exact ind_mono fun h e => h (e ▸ rfl)
end Flurry.Setup
