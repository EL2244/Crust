import LowerBounds.Resharing.Bytes.Proof.Hybrid
/-! # The final verifier meets no written point, but for a collision -/
noncomputable section
namespace LowerBounds.Resharing.Bytes
open Classical Function Common Common.Ladder Common.Ladder.Sim
open scoped ENNReal
variable {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f L : ℕ}

/-- Two points share the first 64 bytes of their values, or some value begins with a string of `P`. -/
def Clash (P : Set Bytes) (G : Tab ν) : Prop := ∃ x o, cell G x = some o ∧
  ((∃ x' o', x' ≠ x ∧ cell G x' = some o' ∧ take 64 o = take 64 o') ∨ take 64 o ∈ P)
variable {P : Set Bytes} {G : Tab ν} {T : Written} {k : Shown f}

theorem Clash.keeps (b : Clash P G) (p : (World.romWith ν).Prog α) {r : α × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer p G).support) : Clash P r.2 := by
  obtain ⟨x, o, e, c⟩ := b
  exact ⟨x, o, cell_keeps p e hr, c.imp_left fun ⟨x', o', a, b, c⟩ => ⟨x', o', a, cell_keeps p b hr, c⟩⟩

theorem clash_put (hP : P.encard ≤ f) {h : ℕ} (a : Small h G) (x : Bytes) :
    mean (unif Out) (fun o => ind (Clash P (put G x o))) ≤ ind (Clash P G) + (h + f : ℕ) / 2 ^ 512 := by
  let S : Set Bytes := ((fun y => ((cell G y).map (take 64)).getD []) '' {y | cell G y ≠ none}) ∪ P
  have hS : S.encard ≤ (h + f : ℕ) := (Set.encard_union_le _ _).trans (by
    push_cast; gcongr; exact (Set.encard_image_le _ _).trans a)
  have mem {y o' o} (e : cell G y = some o') (c : take 64 o = take 64 o') : take 64 o ∈ S :=
    .inl ⟨y, by simp [e], by simp [e, c]⟩
  refine le_trans (mean_mono _ (g' := fun o => ind (Clash P G) + ind (take 64 o ∈ S)) fun o _ =>
    (ind_mono ?_).trans (ind_or_le _ _)) ?_
  · rintro ⟨y, v, e, c⟩
    simp only [cell_put] at e c
    by_cases hy : y = x
    · subst hy
      rw [update_self] at e; obtain rfl := Option.some.inj e
      rcases c with ⟨x', o', ne, e', c⟩ | c
      · rw [update_of_ne ne] at e'; exact .inr (mem e' c)
      · exact .inr (.inr c)
    · rw [update_of_ne hy] at e
      rcases c with ⟨x', o', ne, e', c⟩ | c
      · by_cases hx : x' = x
        · subst hx; rw [update_self] at e'; obtain rfl := Option.some.inj e'; exact .inr (mem e c.symm)
        · rw [update_of_ne hx] at e'; exact .inl ⟨y, v, e, .inl ⟨x', o', ne, e', c⟩⟩
      · exact .inl ⟨y, v, e, .inr c⟩
  · rw [mean_add, mean_const]; gcongr; exact mean_take_set 64 (by omega) S _ hS

theorem clash_le (hP : P.encard ≤ f) {p : (World.romWith ν).Prog α} {n h : ℕ} (hp : p.Calls Sum.isLeft n)
    (a : Small h G) : run ν p G (fun _ G' => ind (Clash P G')) ≤ ind (Clash P G) + (n * (h + n + f) : ℕ) / 2 ^ 512 := by
  induction p generalizing n h G with
  | ret b => exact (run_pure b).le.trans le_self_add
  | draw p k ih => exact (mean_lawWith_sample_seq _ _ p k G).le.trans (mean_le _ fun b _ => ih b (hp b) a)
  | ask x k ih =>
    obtain x | z := x
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hp.1; omega⟩
      refine (run_bind ((World.romWith ν).hash x) k).le.trans ?_
      rw [run_hash]
      cases e : cell G x with
      | some o => exact (ih o (n := n) (hp.2 o) a).trans (by gcongr <;> omega)
      | none =>
        refine (mean_mono _ fun o _ => ih o (n := n) (hp.2 o) (a.put x o)).trans ?_
        refine (mean_add_const (unif Out) _ _).le.trans ((add_le_add_left (clash_put hP a x) _).trans ?_)
        rw [add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
        gcongr
        nlinarith
    · refine (mean_lawWith_call_seq _ _ _ k G).le.trans (mean_le _ fun r hr => ?_)
      have := ih r.1 (n := n) (hp.2 r.1) (h := h) (G := r.2) (by rw [Sim.Small, mem_side hr]; exact a)
      rwa [show Clash P r.2 = Clash P G by simp only [Clash, mem_side hr]] at this

/-- The encoding of late party `i`'s public key. -/
abbrev code (k : Shown f) (i : Fin f) : Bytes := (PK.of (k i).1 (k i).2).encode
/-- The first 64 bytes of the late parties' public keys. -/
def heads (k : Shown f) : Set Bytes := Set.range fun i => (code k i).take 64
theorem heads_card : (heads k).encard ≤ f := by
  rw [heads, ← Set.image_univ]
  exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ])

/-- Each written point begins with a value `μ` of a late party's key, whose hash values are in the table. -/
def Fits (k : Shown f) (T : Written) (G : Tab ν) : Prop := ∀ e ∈ T, ∃ i m tr om w,
  cell G (code k i) = some tr ∧ cell G (take 64 tr ++ m) = some om ∧ e.1 = take 64 om ++ w1Encode w

theorem Fits.keeps (g : Fits k T G) (p : (World.romWith ν).Prog α) {r : α × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer p G).support) : Fits k T r.2 := fun e he =>
  let ⟨i, m, tr, om, w, a, b, c⟩ := g e he
  ⟨i, m, tr, om, w, cell_keeps p a hr, cell_keeps p b hr, c⟩
theorem Fits.overlay (g : Fits k T G) {x : Bytes} (h : x.length ≠ 832) : overlay ν T x = (World.romWith ν).hash x := by
  cases e : T.lookup x with
  | none => exact overlay_of_none e
  | some v =>
    obtain ⟨i, m, tr, om, w, -, -, c⟩ := g _ (mem_of_lookup e)
    exact absurd (by rw [show x = _ from c, List.length_append, take_length _ (by omega), w1Encode_length]) h
theorem Fits.clash_of_tr (g : Fits k T G) {i tr m e} (htr : cell G (code k i) = some tr)
    (h : T.lookup (take 64 tr ++ m) = some e) : Clash (heads k) G := by
  obtain ⟨j, m', tr', om, w, a, b, c⟩ := g _ (mem_of_lookup h)
  have e := (List.append_inj c (by rw [take_length _ (by omega), take_length _ (by omega)])).1
  by_cases q : take 64 tr' ++ m' = code k i
  · exact ⟨_, _, a, .inr ⟨i, by simp only [← q]; rw [List.take_left' (take_length _ (by omega))]⟩⟩
  · exact ⟨_, _, htr, .inl ⟨_, _, q, b, e⟩⟩

theorem mem_attempts {A t mu} {r : (Option Sig × Written) × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer (simAttempts ν A t mu T L) G).support) :
    r.1.2 = T ∨ ∃ w e, r.1.2 = (mu ++ w1Encode w, e) :: T := by
  induction L generalizing G with
  | zero => rw [mem_pure.1 hr]; exact .inl rfl
  | succ L ih =>
    rw [simAttempts_succ] at hr
    obtain ⟨o, -, hr⟩ := mem_bind.1 hr
    obtain ⟨o', -, hr⟩ := mem_bind.1 hr
    obtain ⟨z, -, hr⟩ := mem_bind.1 hr
    split_ifs at hr with c
    · rw [mem_pure.1 hr]; exact .inr ⟨_, _, rfl⟩
    · exact ih hr

theorem step_fits (g : Clash (heads k) G ∨ Fits k T G) (x : Ask Z f) {r : (Reply V f x × Written) × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer (player ν L k x T) G).support) :
    Clash (heads k) r.2 ∨ Fits k r.1.2 r.2 := by
  obtain g | g := g
  · exact .inl (g.keeps _ hr)
  obtain (y | z) | ⟨i, m⟩ := x
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 hr; exact .inr (g.keeps (r := u) _ hu)
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 hr; exact .inr (g.keeps (r := u) _ hu)
  obtain ⟨mu, hmu, hr⟩ := mem_bind.1 hr
  have g' := g.keeps _ hmu
  rw [digest_eq, g.overlay (by rw [encode_length]; omega)] at hmu
  obtain ⟨tr, htr, hmu⟩ := mem_bind.1 hmu
  have ctr := (cell_hash htr).1
  cases e : T.lookup (take 64 tr.1 ++ m) with
  | some v => exact .inl ((((g.keeps _ htr).clash_of_tr ctr e).keeps _ hmu).keeps _ hr)
  | none =>
    rw [overlay_of_none e] at hmu
    obtain ⟨om, hom, hmu⟩ := mem_bind.1 hmu
    obtain rfl := mem_pure.1 hmu
    have g'' := g'.keeps _ hr
    rcases mem_attempts hr with e | ⟨w, v, e⟩
    · exact .inr (e ▸ g'')
    · refine .inr fun u hu => ?_
      rw [e] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨i, m, tr.1, om.1, w, cell_keeps _ (cell_keeps _ ctr hom) hr, cell_keeps _ (cell_hash hom).1 hr, rfl⟩
      · exact g'' u hu

theorem val_mono {φ φ' : α → Written → Tab ν → ℝ≥0∞}
    (h : ∀ b T G, Clash (heads k) G ∨ Fits k T G → φ b T G ≤ φ' b T G) (p : Prog (Ask Z f) (Reply V f) α)
    (g : Clash (heads k) G ∨ Fits k T G) : val L k φ p T G ≤ val L k φ' p T G := by
  induction p generalizing T G with
  | ret b => rw [val_ret, val_ret]; exact h b T G g
  | draw p c ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b g
  | ask x c ih => rw [val_ask, val_ask]; exact run_mono _ fun r hr => ih _ (step_fits g x hr)

theorem one_le_clash (b : Clash P G) (p : (World.romWith ν).Prog α) (φ : α → ℝ≥0∞) :
    1 ≤ run ν p G fun a G' => φ a + ind (Clash P G') :=
  le_mean _ fun _ hr => le_add_left (ind_pos (b.keeps p hr)).ge

/-- A string that passes under the played hash, for another key, passes under the true hash, or values collide. -/
theorem final_le (g : Fits k T G) (pk : PK) {m : Bytes} (hm : m.length ≠ 768) (s : Sig) :
    run ν (accepts (overlay ν T) 55 pk m s) G (fun v _ => ind (v ∧ ∀ i, pk.encode ≠ code k i)) ≤
      run ν (accepts (World.romWith ν).hash 55 pk m s) G fun v G' => ind v + ind (Clash (heads k) G') := by
  simp only [accepts_eq, digest_eq, bind_assoc, pure_bind]
  rw [g.overlay (x := pk.encode) (by rw [encode_length]; omega), run_bind, run_bind]
  refine run_mono _ fun tr htr => ?_
  replace g := g.keeps _ htr
  have ctr := (cell_hash htr).1
  rw [g.overlay (by rw [List.length_append, take_length _ (by omega)]; omega), run_bind, run_bind]
  refine run_mono _ fun om hom => ?_
  replace g := g.keeps _ hom
  replace ctr := cell_keeps _ ctr hom
  have com := (cell_hash hom).1
  by_cases len : s.ct.length = 832
  · refine le_trans (le_of_eq ?_) zero_le
    simp only [run_bind, run_pure]
    refine nonpos_iff_eq_zero.1 (run_le _ fun _ _ => run_le _ fun o _ => (ind_neg fun c => ?_).le)
    rw [c.1.1.2, take_length _ (by omega)] at len; omega
  rw [g.overlay len, run_bind, run_bind]
  refine run_mono _ fun o' ho' => ?_
  replace g := g.keeps _ ho'
  replace ctr := cell_keeps _ ctr ho'
  replace com := cell_keeps _ com ho'
  cases e' : T.lookup (take 64 om.1 ++ w1Encode (w1At pk s o'.1)) with
  | none =>
    rw [overlay_of_none e']
    exact run_mono _ fun r _ => le_add_right (ind_mono And.left)
  | some v =>
    by_cases hk : ∀ i, pk.encode ≠ code k i
    swap
    · exact (run_le _ fun _ _ => (ind_neg fun c => hk c.2).le).trans zero_le
    refine (run_le _ fun _ _ => ind_le_one _).trans (one_le_clash ?_ _ _)
    obtain ⟨i, m', tr', om', w, a, b, p⟩ := g _ (mem_of_lookup e')
    have p1 := (List.append_inj p (by rw [take_length _ (by omega), take_length _ (by omega)])).1
    by_cases q : take 64 tr' ++ m' = take 64 tr.1 ++ m
    · exact ⟨_, _, a, .inl ⟨_, _, hk i, ctr,
        (List.append_inj q (by rw [take_length _ (by omega), take_length _ (by omega)])).1⟩⟩
    · exact ⟨_, _, com, .inl ⟨_, _, q, b, p1⟩⟩

end LowerBounds.Resharing.Bytes
