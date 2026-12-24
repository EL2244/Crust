import Common.Ladder.Proof.StockHybrid
import Common.Ladder.Proof.Forgery
/-! # A forgery under the simulator, and the bounds for stock ML-DSA-65 -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
namespace Sim
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- Each written point comes from a logged signature, with its hash values in the table. -/
def Good (k : PK) (l : Log) (T : Written) (G : Tab ν) : Prop := ∀ e ∈ T, ∃ m tr om o', (m, some e.2.2) ∈ l ∧
  cell G k.encode = some tr ∧ cell G (take 64 tr ++ m) = some om ∧ cell G (take 48 e.2.1) = some o' ∧
  e.2.2.ct = take 48 e.2.1 ∧ size (centred e.2.2.z) < 524288 - 196 ∧ e.1 = take 64 om ++ w1Encode (w1At k e.2.2 o')
variable {k : PK} {l l' : Log} {T : Written} {G : Tab ν}
theorem Good.keeps (g : Good k l T G) (p : (World.romWith ν).Prog α) {r : α × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer p G).support) (hl : l ⊆ l') : Good k l' T r.2 := fun e he =>
  let ⟨m, tr, om, o', a, b, c, d, f⟩ := g e he
  ⟨m, tr, om, o', hl a, cell_keeps p b hr, cell_keeps p c hr, cell_keeps p d hr, f⟩
theorem mem_of_lookup {x e} (h : T.lookup x = some e) : (x, e) ∈ T := by
  induction T with
  | nil => cases h
  | cons y T ih =>
    rw [List.lookup_cons] at h
    by_cases c : x = y.1
    · simp only [c, beq_self_eq_true] at h; exact c ▸ Option.some.inj h ▸ List.mem_cons_self
    · rw [beq_false_of_ne c] at h; exact List.mem_cons_of_mem _ (ih h)
theorem Good.length (g : Good k l T G) {x e} (h : T.lookup x = some e) : x.length = 832 := by
  obtain ⟨m, tr, om, o', -, -, -, -, -, -, c⟩ := g _ (mem_of_lookup h)
  rw [show x = _ from c, List.length_append, take_length _ (by omega), w1Encode_length]
theorem Good.overlay (g : Good k l T G) {x : Bytes} (h : x.length ≠ 832) : overlay ν T x = (World.romWith ν).hash x := by
  cases e : T.lookup x with
  | none => exact overlay_of_none e
  | some v => exact absurd (g.length e) h
/-- The input of `μ` is no written point, unless `tr` collides. -/
theorem Good.bad_of_tr (g : Good k l T G) {tr m e} (htr : cell G k.encode = some tr)
    (h : T.lookup (take 64 tr ++ m) = some e) : Bad k.encode G := by
  obtain ⟨m', tr', om, o', -, a, b, -, -, -, c⟩ := g _ (mem_of_lookup h)
  obtain rfl : tr' = tr := Option.some.inj (a.symm.trans htr)
  have e := (List.append_inj c (by rw [take_length _ (by omega), take_length _ (by omega)])).1
  refine ⟨_, _, htr, ?_⟩
  by_cases q : take 64 tr' ++ m' = k.encode
  · exact .inr ⟨rfl, by rw [← q, List.take_left' (take_length _ (by omega))]⟩
  · exact .inl ⟨_, _, q, b, e⟩
theorem one_le_bad (b : Bad k.encode G) (p : (World.romWith ν).Prog α) (φ : α → ℝ≥0∞) :
    1 ≤ run ν p G fun a G' => φ a + ind (Bad k.encode G') :=
  le_mean _ fun _ hr => le_add_left (ind_pos (b.keeps p hr)).ge
theorem run_le_add (p : (World.romWith ν).Prog α) {φ φ' φ'' : α → Tab ν → ℝ≥0∞}
    (h : ∀ r ∈ (lawWith (World.romWith ν).env.answer p G).support, φ r.1 r.2 ≤ φ' r.1 r.2 + φ'' r.1 r.2) :
    run ν p G φ ≤ run ν p G φ' + run ν p G φ'' := by
  rw [← run_add]; exact run_mono _ h
/-- A forgery under the forger's view passes under the oracle, or collides, or meets a written point of its own message. -/
theorem final_le {ω : ℕ} (g : Good k l T G) (m : Bytes) (s : Sig) (fresh : Prop) (S : Bytes → Vec 6 (ZMod 16) → Prop)
    (hS : ∀ mu o' e, T.lookup (mu ++ w1Encode (w1At k s o')) = some e → (m, some e.2) ∈ l → s.ct = e.2.ct →
      size (centred s.z) < 524288 - 196 → size (centred e.2.z) < 524288 - 196 → w1At k s o' = w1At k e.2 o' → fresh →
      S mu (w1At k s o')) :
    run ν (accepts (overlay ν T) ω k m s) G (fun v _ => ind (v ∧ fresh)) ≤
      run ν (accepts (World.romWith ν).hash ω k m s) G (fun v G' => ind v + ind (Bad k.encode G')) +
      run ν (recompute (overlay ν T) k m s) G fun r _ => ind (S r.1 r.2.1) := by
  simp only [accepts_eq, recompute_eq, digest_eq, bind_assoc, pure_bind]
  rw [g.overlay (x := k.encode) (by rw [encode_length]; omega), run_bind, run_bind, run_bind]
  refine run_le_add _ fun tr htr => ?_
  replace g := g.keeps _ htr (List.Subset.refl _)
  have ctr := (cell_hash htr).1
  cases e : T.lookup (take 64 tr.1 ++ m) with
  | some v => exact (run_le _ fun _ _ => ind_le_one _).trans ((one_le_bad (g.bad_of_tr ctr e) _ _).trans le_self_add)
  | none =>
    rw [overlay_of_none e, run_bind, run_bind, run_bind]
    refine run_le_add _ fun om hom => ?_
    replace g := g.keeps _ hom (List.Subset.refl _)
    replace ctr := cell_keeps _ ctr hom
    have com := (cell_hash hom).1
    by_cases len : s.ct.length = 832
    · refine le_trans (le_of_eq ?_) zero_le
      simp only [run_bind, run_pure]
      refine nonpos_iff_eq_zero.1 (run_le _ fun _ _ => run_le _ fun o _ => (ind_neg fun c => ?_).le)
      rw [c.1.1.2, take_length _ (by omega)] at len; omega
    rw [g.overlay len, run_bind, run_bind, run_bind]
    refine run_le_add _ fun o' ho' => ?_
    replace g := g.keeps _ ho' (List.Subset.refl _)
    replace ctr := cell_keeps _ ctr ho'
    replace com := cell_keeps _ com ho'
    have co' := (cell_hash ho').1
    cases e' : T.lookup (take 64 om.1 ++ w1Encode (w1At k s o'.1)) with
    | none =>
      rw [overlay_of_none e']
      exact le_add_right (run_mono _ fun r _ => le_add_right (ind_mono And.left))
    | some v =>
      rw [overlay, e', Option.elim_some, pure_bind, run_pure, run_pure]
      by_cases w : ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 v.1) ∧ weight s.h ≤ ω) ∧ fresh
      swap
      · rw [ind_neg w]; exact zero_le
      rw [ind_pos w]
      obtain ⟨m', tr', om', o'', a, b, c, d, f, hz, p⟩ := g _ (mem_of_lookup e')
      obtain rfl : tr' = tr.1 := Option.some.inj (b.symm.trans ctr)
      obtain ⟨p1, p2⟩ := List.append_inj p (by rw [take_length _ (by omega), take_length _ (by omega)])
      by_cases q : m' = m
      · subst q
        obtain rfl : o'' = o'.1 := Option.some.inj (d.symm.trans (w.1.1.2 ▸ co'))
        exact le_add_left (ind_pos (hS _ _ v e' a (w.1.1.2.trans f.symm) w.1.1.1 hz (w1Encode_injective p2) w.2)).ge
      · exact le_add_right (one_le_bad ⟨_, _, com, .inl ⟨_, _, fun e => q (List.append_cancel_left e), c, p1⟩⟩ _ _)

/-! ## The simulator keeps its written points in order -/
theorem w1At_eq (k : PK) (s : Sig) (o : Out) :
    w1At k s o = fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)) i) := rfl
theorem w1At_sigOf {a : Rho × Mat} {t o o' z} (h : Passes a.2 t o' z) :
    w1At (.of a t) (sigOf a.2 t o o' z) o' = highBits (a.2.app z - scale (sampleInBall o') t) := by
  have e : a.2.app z - scale (sampleInBall o') (scaleUp (high t)) =
      a.2.app z - scale (sampleInBall o') t + scale (sampleInBall o') (modq (low t)) := by
    rw [scaleUp_eq, scale_sub, ← sub_add]
  rw [w1At_eq]
  simp only [PK.of, sigOf]
  rw [e]; exact hint_back h
theorem mem_simAttempts (g : Good k l T G) {A t mu L} {r : (Option Sig × Written) × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer (simAttempts ν A t mu T L) G).support) :
    r.1.2 = T ∨ ∃ o o' z, Passes A t o' z ∧ cell r.2 (take 48 o) = some o' ∧
      r.1 = (some (sigOf A t o o' z), (point A t mu o' z, o, sigOf A t o o' z) :: T) := by
  induction L generalizing G with
  | zero => rw [mem_pure.1 hr]; exact .inl rfl
  | succ L ih =>
    rw [simAttempts_succ] at hr
    obtain ⟨o, ho, hr⟩ := mem_bind.1 hr
    replace g := g.keeps _ ho (List.Subset.refl _)
    rw [g.overlay (by rw [take_length _ (by omega)]; omega)] at hr
    obtain ⟨o', ho', hr⟩ := mem_bind.1 hr
    obtain ⟨z, hz, hr⟩ := mem_bind.1 hr
    split_ifs at hr with c
    · rw [mem_pure.1 hr]; exact .inr ⟨o.1, o'.1, z.1, c, cell_keeps (r := z) _ (cell_hash ho').1 hz, rfl⟩
    · exact ih ((g.keeps _ ho' (List.Subset.refl _)).keeps _ hz (List.Subset.refl _)) hr
theorem step_keeps {a : Rho × Mat} {t L} (g : Bad (PK.of a t).encode G ∨ Good (.of a t) l T G) (x : Ask Z)
    {r : (Reply V x × Written) × Tab ν} (hr : r ∈ (lawWith (World.romWith ν).env.answer (simHost ν L (a, t) x T) G).support) :
    Bad (PK.of a t).encode r.2 ∨ Good (.of a t) (note x r.1.1 l) r.1.2 r.2 := by
  obtain g | g := g
  · exact .inl (g.keeps _ hr)
  obtain (y | z) | m := x
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 hr; exact .inr (g.keeps (r := u) _ hu (List.Subset.refl _))
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 hr; exact .inr (g.keeps (r := u) _ hu (List.Subset.refl _))
  obtain ⟨mu, hmu, hr⟩ := mem_bind.1 hr
  have g' := g.keeps _ hmu (List.Subset.refl _)
  rw [digest_eq, g.overlay (by rw [encode_length]; omega)] at hmu
  obtain ⟨tr, htr, hmu⟩ := mem_bind.1 hmu
  have ctr := (cell_hash htr).1
  cases e : T.lookup (take 64 tr.1 ++ m) with
  | some v => exact .inl ((((g.keeps _ htr (List.Subset.refl _)).bad_of_tr ctr e).keeps _ hmu).keeps _ hr)
  | none =>
    rw [overlay_of_none e] at hmu
    obtain ⟨om, hom, hmu⟩ := mem_bind.1 hmu
    obtain rfl := mem_pure.1 hmu
    have g'' := g'.keeps _ hr (List.subset_cons_self (m, r.1.1) l)
    rcases mem_simAttempts g' hr with e | ⟨o, o', z, c, d, e⟩
    · exact .inr (e ▸ g'')
    · refine .inr fun u hu => ?_
      rw [e] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨m, tr.1, om.1, o', List.mem_cons.2 (.inl (congrArg (m, ·) (congrArg Prod.fst e).symm)),
          cell_keeps _ (cell_keeps _ ctr hom) hr, cell_keeps _ (cell_hash hom).1 hr, d, by simp only [sigOf], ?_,
          congrArg (fun w => take 64 om.1 ++ w1Encode w) (w1At_sigOf c).symm⟩
        simp only [sigOf]; exact And.left c
      · exact g'' u hu
theorem val_le {a : Rho × Mat} {t L} {φ φ' φ'' : α → Log → Written → Tab ν → ℝ≥0∞}
    (h : ∀ b l T G, Bad (PK.of a t).encode G ∨ Good (.of a t) l T G → φ b l T G ≤ φ' b l T G + φ'' b l T G)
    (p : Prog (Ask Z) (Reply V) α) (g : Bad (PK.of a t).encode G ∨ Good (.of a t) l T G) :
    val L (a, t) φ p l T G ≤ val L (a, t) φ' p l T G + val L (a, t) φ'' p l T G := by
  induction p generalizing l T G with
  | ret b => exact h b l T G g
  | draw p f ih => exact (mean_mono _ fun b _ => ih b g).trans (mean_add _ _ _).le
  | ask x f ih => exact run_le_add _ fun r hr => ih _ (step_keeps g x hr)

/-! ## Counts -/
theorem calls_overlay (T : Written) (x : Bytes) : (overlay ν T x).Calls Sum.isLeft 1 := by
  unfold overlay; cases T.lookup x
  · exact calls_hash x
  · trivial
theorem calls_simAttempts (A t mu T L) : (simAttempts ν A t mu T L).Calls Sum.isLeft L := by
  induction L with
  | zero => trivial
  | succ L ih =>
    rw [simAttempts_succ]
    refine Prog.Calls.sample_bind fun o => calls_mono (n := 1 + L) (calls_bind (calls_overlay T _) fun o' =>
      Prog.Calls.sample_bind fun z => ?_) (by omega)
    split_ifs
    · trivial
    · exact ih
theorem calls_sim {L qh qs : ℕ} {k} {p : Prog (Ask Z) (Reply V) α} (h1 : p.Calls (· matches .inl (.inl _)) qh)
    (h2 : p.Calls Sum.isRight qs) (T : Written) : (p.serve (simHost ν L k) T).Calls Sum.isLeft (qh + (L + 2) * qs) := by
  induction p generalizing qh qs T with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b (h1 b) (h2 b) T
  | ask x f ih =>
    obtain (y | z) | m := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      exact calls_mono (calls_bind (Prog.Calls.map (calls_overlay T y)) fun r =>
        ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) r.2) (by omega)
    · exact ⟨Nat.zero_le _, fun v => ih v (qh := qh) (qs := qs) (h1.2 v) (h2.2 v) T⟩
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      exact calls_mono (calls_bind (calls_bind (calls_digest _ _ (calls_overlay T)) fun mu => calls_simAttempts _ _ mu T L)
        fun r => ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) r.2) (by rw [mul_add (L + 2)]; omega)

/-! ## One key -/
/-- The empty table. -/
def empty : Tab ν := fun _ => none
theorem pr_eq_run (p : (World.romWith ν).Prog Prop) :
    (World.romWith ν).env.Pr p = (run ν p empty fun v _ => ind v).toReal := by
  rw [pr_eq, run, mean_ind, ← win_eq_measure]
  exact congrArg _ (mean_pure _ _)
theorem smooth_accepts {ω : ℕ} (k : PK) (m : Bytes) (s : Sig) (fresh : Prop) :
    Smooth (ν := ν) 4 fun T G => run ν (accepts (overlay ν T) ω k m s) G fun v _ => ind (v ∧ fresh) := by
  simp only [accepts_eq, run_bind, run_pure]
  exact Smooth.digest (n := 2) (fun mu => Smooth.read (fun o => Smooth.read (n := 0)
    (fun o' => Smooth.const (ind_le_one _)) _) _) k m
theorem overlay_nil : overlay ν [] = (World.romWith ν).hash := rfl
theorem join {x y a b c e e' : ℝ≥0∞} (h : x ≤ y + e) (v : y ≤ a + b + c) (hb : b ≤ e') : x ≤ a + c + (e + e') :=
  h.trans (calc y + e ≤ a + e' + c + e := by gcongr; exact v.trans (by gcongr)
    _ = _ := by ring)
/-- For a regular matrix and a short key: the real game against the key-only game, the problem `S` and two small terms. -/
theorem one_key {a : Rho × Mat} {s : Pair} (χ : PMF Pair) (hA : Regularity.fine a.2 ≤ 1) (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4)
    {L qh qs N ω : ℕ} (hN : qh + (2 * L + 2) * qs + 4 = N) {p : Prog (Ask Z) (Reply V) (Bytes × Sig)}
    (h1 : p.Calls (· matches .inl (.inl _)) qh) (h2 : p.Calls Sum.isRight qs) (fresh : Bytes × Sig → Log → Prop)
    (S : Sig → Written → Bytes → Vec 6 (ZMod 16) → Prop)
    (hS : ∀ (f : Bytes × Sig) l (T : Written) mu o' e, T.lookup (mu ++ w1Encode (w1At (.of a (image a.2 s)) f.2 o')) = some e →
      (f.1, some e.2) ∈ l → f.2.ct = e.2.ct → size (centred f.2.z) < 524288 - 196 → size (centred e.2.z) < 524288 - 196 →
      w1At (.of a (image a.2 s)) f.2 o' = w1At (.of a (image a.2 s)) e.2 o' → fresh f l →
      S f.2 T mu (w1At (.of a (image a.2 s)) f.2 o')) :
    run ν (p.serve (((World.romWith ν).mldsa true χ L 55).oracle (a, s)) []) empty (fun r G =>
      run ν (accepts (World.romWith ν).hash ω (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind (v ∧ fresh r.1 r.2)) ≤
    run ν (p.serve (simHost ν L (a, image a.2 s)) []) empty (fun r G =>
      run ν (accepts (World.romWith ν).hash ω (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind v) +
    run ν (p.serve (simHost ν L (a, image a.2 s)) []) empty (fun r G =>
      run ν (recompute (overlay ν r.2) (.of a (image a.2 s)) r.1.1 r.1.2) G fun y _ => ind (S r.1.2 r.2 y.1 y.2.1)) +
    (qs * (L * (2 * N * tiny)) + (N * N : ℕ) / 2 ^ 512) := by
  have small : Small 0 (empty : Tab ν) := by simp [Small, cell, empty]
  generalize hk : PK.of a (image a.2 s) = k at hS ⊢
  have h := hybrid χ hA hs (N := N) (L := L) (m := 4)
    (φ := fun (f : Bytes × Sig) l T G => run ν (accepts (overlay ν T) ω k f.1 f.2) G fun v _ => ind (v ∧ fresh f l))
    (fun f l => smooth_accepts k f.1 f.2 (fresh f l)) h1 h2 [] small (by omega)
  rw [overlay_nil] at h
  have v := val_le (a := a) (t := image a.2 s) (L := L) (l := []) (T := []) (G := (empty : Tab ν))
    (φ := fun f l T G => run ν (accepts (overlay ν T) ω k f.1 f.2) G fun v _ => ind (v ∧ fresh f l))
    (φ' := fun f _ _ G => run ν (accepts (World.romWith ν).hash ω k f.1 f.2) G fun v G' => ind v + ind (Bad k.encode G'))
    (φ'' := fun f _ T G => run ν (recompute (overlay ν T) k f.1 f.2) G fun y _ => ind (S f.2 T y.1 y.2.1))
    (fun f l T G g => by
      rw [hk] at g
      exact g.elim (fun b => (run_le _ fun _ _ => ind_le_one _).trans ((one_le_bad b _ _).trans le_self_add))
        fun g => final_le g f.1 f.2 (fresh f l) (S f.2 T) (hS f l T)) p (.inr fun _ h => absurd h List.not_mem_nil)
  rw [val_eq (φ := fun (f : Bytes × Sig) _ G => run ν (accepts (World.romWith ν).hash ω k f.1 f.2) G
    fun v G' => ind v + ind (Bad k.encode G')), val_eq (φ := fun (f : Bytes × Sig) T G =>
      run ν (recompute (overlay ν T) k f.1 f.2) G fun y _ => ind (S f.2 T y.1 y.2.1))] at v
  simp only [run_add] at v
  have bad := bad_le k.encode (calls_bind (calls_sim (L := L) (k := (a, image a.2 s)) h1 h2 [])
    fun r => calls_accepts k r.1.1 r.1.2 calls_hash ω) small
  replace bad := (run_bind _ _).ge.trans bad
  rw [ind_neg (p := Bad _ empty) (by rintro ⟨x, o, e, -⟩; cases e), zero_add] at bad
  have le : qh + (L + 2) * qs + 4 * 1 ≤ N := by
    have : (L + 2) * qs ≤ (2 * L + 2) * qs := Nat.mul_le_mul_right _ (by omega)
    omega
  exact join h v (bad.trans (ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul le (by simpa using le))) _))
theorem loss_eq (L qh qs : ℕ) : ((qs * (L * (2 * (qh + (2 * L + 2) * qs + 4 : ℕ) * tiny)) +
    ((qh + (2 * L + 2) * qs + 4) * (qh + (2 * L + 2) * qs + 4) : ℕ) / 2 ^ 512 : ℝ≥0∞)) =
    .ofReal (stockLoss L qh qs - 1 / 2 ^ 395) := by
  unfold tiny stockLoss
  generalize 6142 = j, 512 = k, 395 = i
  rw [← ENNReal.ofReal_toReal (a := _ + _) (by finiteness)]
  congr 1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  push_cast; ring
theorem loss_nonneg (L qh qs : ℕ) : 0 ≤ stockLoss L qh qs - 1 / 2 ^ 395 := by
  unfold stockLoss
  generalize 6142 = j, 512 = k, 395 = i
  simp only [add_right_comm _ (1 / (2 : ℝ) ^ i), add_sub_cancel_right]; positivity
/-- The mean over matrix and key, where irregular matrices count as lost. -/
theorem over_keys (μ : PMF (Rho × Mat)) (χ : PMF Pair) {x y y' : Rho × Mat → Pair → ℝ≥0∞} {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ a s, x a s ≤ 1) (hy : ∀ a s, y a s ≤ 1) (hy' : ∀ a s, y' a s ≤ 1)
    (h : ∀ a, Regularity.fine a.2 ≤ 1 → ∀ s ∈ χ.support, x a s ≤ y a s + y' a s + .ofReal e) :
    (mean μ fun a => mean χ (x a)).toReal ≤ (mean μ fun a => mean χ (y a)).toReal + (mean μ fun a => mean χ (y' a)).toReal +
      e + (mean μ fun a => ind (1 < Regularity.fine a.2)).toReal := by
  have ne {z : Rho × Mat → Pair → ℝ≥0∞} (hz : ∀ a s, z a s ≤ 1) : mean μ (fun a => mean χ (z a)) ≠ ⊤ :=
    mean_ne_top _ fun a => mean_le_one _ (hz a)
  have := mean_le_add_bad μ (g := fun a => mean χ (x a)) (g' := fun a => mean χ (y a) + mean χ (y' a) + .ofReal e)
    (B := fun a => 1 < Regularity.fine a.2) (fun a => mean_le_one _ (hx a)) fun a _ c => by
      rw [← mean_add, ← mean_add_const]; exact mean_mono _ (h a (not_lt.1 c))
  rw [mean_add_const, mean_add] at this
  refine (toReal_le_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ne hy, ne hy'⟩, ENNReal.ofReal_ne_top⟩)
    (mean_ind_ne_top _ _) this).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ne hy, ne hy'⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add (ne hy) (ne hy'),
    ENNReal.toReal_ofReal he]
theorem over_keys' (μ : PMF (Rho × Mat)) (χ : PMF Pair) {x y : Rho × Mat → Pair → ℝ≥0∞} {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ a s, x a s ≤ 1) (hy : ∀ a s, y a s ≤ 1)
    (h : ∀ a, Regularity.fine a.2 ≤ 1 → ∀ s ∈ χ.support, x a s ≤ y a s + 0 + .ofReal e) :
    (mean μ fun a => mean χ (x a)).toReal ≤ (mean μ fun a => mean χ (y a)).toReal +
      e + (mean μ fun a => ind (1 < Regularity.fine a.2)).toReal := by
  simpa only [mean_const, ENNReal.toReal_zero, add_zero] using over_keys μ χ (y' := fun _ _ => 0) he hx hy (fun _ _ => zero_le) h
end Sim
open Sim
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
abbrev Sim.Host := (Rho × Mat) × Pair → (x : Ask Z) → Log → (World.romWith ν).Prog (Reply V x × Log)
/-- The signing oracle, written out. -/
def Sim.signer (L : ℕ) : Host ν
  | _, .inl y, l => (·, l) <$> call (R := Two (fun _ => Out) V) y
  | k, .inr m, l => (fun s => (s, (m, s) :: l)) <$> Stock.sign (World.romWith ν).hash 55 L k.1 k.2 m
/-- The claim for any distribution `μ` of the seed and the matrix. -/
theorem chosen_at (μ : PMF (Rho × Mat)) (χ : PMF Pair) (L qh qs : ℕ) (B : Chosen (V := V))
    (hχ : ∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hB : B.Counts qh qs) :
    let W : World := { World.romWith ν with matrix := sample μ }
    let e := stockLoss L qh qs - 1 / 2 ^ 395 + (mean μ fun a => ind (1 < Regularity.fine a.2)).toReal
    (W.mldsa true χ L 55).euf W.env B ≤ W.nma true χ 55 (toKeyOnly ν L B) + e ∧
    (W.mldsa true χ L 55).suf W.env B ≤ W.nma true χ 55 (toKeyOnly ν L B) + W.msis65 (toMsisStrong ν χ L B) + e := by
  intro W e
  have game (fresh : Bytes × Sig → Log → Prop) : W.env.Pr (do
      let k ← (W.mldsa true χ L 55).keygen; let r ← (B k.1).serve ((W.mldsa true χ L 55).oracle k.2) []
      pure ((← (W.mldsa true χ L 55).verify k.1 r.1.1 r.1.2) ∧ fresh r.1 r.2)) = (mean μ fun a => mean χ fun s =>
      run ν ((B (a, image a.2 s)).serve (((World.romWith ν).mldsa true χ L 55).oracle (a, s)) []) empty fun r G =>
        run ν (accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind (v ∧ fresh r.1 r.2)).toReal := by
    have h1 : @Eq (Host ν) (W.mldsa true χ L 55).oracle (signer ν L) := by funext k x l; cases x <;> rfl
    have h2 : @Eq (Host ν) ((World.romWith ν).mldsa true χ L 55).oracle (signer ν L) := by funext k x l; cases x <;> rfl
    have ho := h1.trans h2.symm
    refine (congrArg (fun o : Host ν =>
      (World.romWith ν).env.Pr (sample μ >>= fun a => sample χ >>= fun s => (B (a, image a.2 s)).serve (o (a, s)) [] >>= fun r =>
        accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) r.1.1 r.1.2 >>= fun v => pure (v ∧ fresh r.1 r.2))) ho).trans
      ((pr_eq_run _).trans ?_)
    simp only [run_bind, run_sample, run_pure]
    rfl
  have nma : W.nma true χ 55 (toKeyOnly ν L B) = (mean μ fun a => mean χ fun s =>
      run ν ((B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) empty fun r G =>
        run ν (accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) r.1.1 r.1.2) G fun v _ => ind v).toReal := by
    refine (pr_eq_run (ν := ν) (sample μ >>= fun a => sample χ >>= fun s =>
      (Prod.fst <$> (B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) >>= fun f =>
        accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) f.1 f.2)).trans ?_
    simp only [run_bind, run_sample, run_map]
  let S (a : Rho × Mat) (s : Sig) (T : Written) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Prop :=
    let x := s.z - ((T.lookup (mu ++ w1Encode w1)).elim s.z fun e => e.2.z)
    (x, -a.2.app x) ≠ 0 ∧ a.2.app x + -a.2.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-a.2.app x)) ≤ 1047554
  have msis : W.msis65 (toMsisStrong ν χ L B) = (mean μ fun a => mean χ fun s =>
      run ν ((B (a, image a.2 s)).serve (simHost ν L (a, image a.2 s)) []) empty fun r G =>
        run ν (recompute (overlay ν r.2) (.of a (image a.2 s)) r.1.1 r.1.2) G fun y _ => ind (S a r.1.2 r.2 y.1 y.2.1)).toReal := by
    refine (pr_eq_run (ν := ν) (sample μ >>= fun a => toMsisStrong ν χ L B a >>= fun x => pure ((x.1, x.2) ≠ 0 ∧
      a.2.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554))).trans ?_
    simp only [toMsisStrong, run_bind, run_sample, run_pure, S]
  have one {α β : Type} (p : (World.romWith ν).Prog α) (f : α → (World.romWith ν).Prog β) (P : α → β → Prop) :
      run ν p empty (fun r G => run ν (f r) G fun v _ => ind (P r v)) ≤ 1 := run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _
  refine ⟨(game fun f l => f.1 ∉ l.map Prod.fst).le.trans ?_, (game fun f l => (f.1, some f.2) ∉ l).le.trans ?_⟩
  · rw [nma, ← add_assoc]
    refine over_keys' μ χ (loss_nonneg L qh qs) (fun _ _ => one _ _ _) (fun _ _ => one _ _ _) fun a ha s hs => ?_
    have := one_key (ν := ν) (ω := 55) χ ha (hχ s hs) rfl (hB (a, image a.2 s)).1 (hB _).2 (L := L) (fun f l => f.1 ∉ l.map Prod.fst)
      (fun _ _ _ _ => False) fun f l T mu o' e _ c _ _ _ _ fr => fr (List.mem_map.2 ⟨_, c, rfl⟩)
    rw [loss_eq] at this
    exact this.trans (add_le_add_left (add_le_add_right
      (run_le _ fun _ _ => run_le _ fun _ _ => ind_false.le) _) _)
  · rw [nma, msis, ← add_assoc]
    refine over_keys μ χ (loss_nonneg L qh qs) (fun _ _ => one _ _ _) (fun _ _ => one _ _ _) (fun _ _ => one _ _ _)
      fun a ha s hs => ?_
    have := one_key (ν := ν) (ω := 55) χ ha (hχ s hs) rfl (hB (a, image a.2 s)).1 (hB _).2 (L := L) (fun f l => (f.1, some f.2) ∉ l)
      (S a) fun f l T mu o' e look c ct hz hz' w fr => by
        simp only [S, look, Option.elim_some]
        exact msis_of_two (k := .of a (image a.2 s)) hz hz' (fun q => fr (q ▸ c)) ct w
    rwa [loss_eq] at this
theorem anyMatrix : AnyMatrix := fun Z V ν μ χ L qh qs B hχ hB => by
  have h := chosen_at ν μ χ L qh qs B hχ hB
  rw [mean_ind] at h
  exact ⟨h.1, h.2, (keyOnlyForgery _ true χ 55 _).1 fun x b s r hr => (worlds.2.1 Z V ν).1 x b s r hr⟩
theorem mean_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : β → ℝ≥0∞) :
    mean (unif (α × β)) (fun a => g a.2) = mean (unif β) g := by
  rw [mean_unif_prod]; exact mean_const (unif α) (mean (unif β) g)
theorem irregular_le : (mean (unif (Rho × Mat)) fun a => ind (1 < Regularity.fine a.2)).toReal ≤ 1 / 2 ^ 395 := by
  refine (ENNReal.toReal_mono (by finiteness) ((mean_snd fun A => ind (1 < Regularity.fine A)).le.trans irregular)).trans_eq ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
theorem chosenMessage : ChosenMessage := fun Z V ν χ L qh qs B hχ hB => by
  obtain ⟨h1, h2⟩ := chosen_at ν (unif _) χ L qh qs B hχ hB
  have e := (add_le_add_right irregular_le _).trans_eq (sub_add_cancel (stockLoss L qh qs) _)
  exact ⟨h1.trans (add_le_add_right e _), h2.trans (add_le_add_right e _),
    fun k => Prog.Calls.map (calls_sim (hB k).1 (hB k).2 [])⟩
theorem key_short : ∀ s ∈ Stock.key.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4 := by
  have box n (v : Vec n ℤ) (hv : v ∈ (boxInt n (-4) 8).support) : size v ≤ 4 := by
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact size_le_iff.2 fun i => by have := (x i).isLt; omega
  intro s hs
  obtain ⟨u, hu, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain ⟨v, hv, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  rw [(PMF.mem_support_pure_iff _ _).1 hs]
  exact ⟨box _ _ hu, box _ _ hv⟩
theorem stockFromLattices : StockFromLattices := fun Z V ν L qh qs B hB => by
  obtain ⟨h1, h2, -⟩ := chosenMessage Z V ν Stock.key L qh qs B key_short hB
  have h := (keyOnlyForgery (.romWith ν) true Stock.key 55 (toKeyOnly ν L B)).1 (worlds.2.1 Z V ν).1
  exact ⟨h1.trans (add_le_add_left h _), h2.trans (add_le_add_left (add_le_add_left h _) _)⟩
set_option exponentiation.threshold 600 in
theorem stockSize : StockSize := by
  unfold StockSize stockLoss
  have h : (2 : ℝ) ^ 600 ≤ 2 ^ 6142 := pow_le_pow_right₀ one_le_two (by omega)
  generalize (2 : ℝ) ^ 6142 = D at h
  refine (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h) _) _).trans ?_
  push_cast; norm_num
end Common.Ladder
