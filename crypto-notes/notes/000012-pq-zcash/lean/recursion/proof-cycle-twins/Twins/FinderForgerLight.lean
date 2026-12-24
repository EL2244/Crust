import Twins.UnfoldingSmallParts
import Twins.JoinFurtherTables
/-! The finder and forger theorems for light twins with set-up and uniform τ; the table lemma at every node; clashes among drawn keys. -/
open Classical
namespace LazyTwins
/-- n cells each give r keys; a key meets a fixed word, or another key of its cell, with density at most p -/
theorem keys_clash {C V K α : Type} [Fintype V] [Nonempty V] {r n : ℕ} {p : ℝ} (key : C → V → Fin r → K) (p0 : 0 ≤ p)
    (h1 : ∀ c i x, dens (fun v => key c v i = x) ≤ p) (h2 : ∀ c i j, i ≠ j → dens (fun v => key c v i = key c v j) ≤ p)
    (P : Prog C V α) (l : ∀ a E, Ends P [] a E → E.length ≤ n) :
    pr P [] (fun E => ∃ x ∈ E, ∃ y ∈ E, ∃ i j, (x, i) ≠ (y, j) ∧ key x.1 x.2 i = key y.1 y.2 j) ≤ (n * r) ^ 2 / 2 * p := by
  let ev := fun (D : Log C V) c v => (∃ q ∈ (List.finRange r).sigma fun i => (List.finRange r).take i, q.1 ≠ q.2 ∧ key c v q.1 = key c v q.2) ∨
    ∃ y ∈ D, ∃ i ∈ List.finRange r, ∃ j ∈ List.finRange r, key c v i = key y.1 y.2 j
  have s : ∀ m : ℕ, (((List.finRange r).take m).map fun i : Fin r => (((List.finRange r).take i).length : ℝ)).sum ≤ m ^ 2 / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.take_add_one, List.map_append, List.sum_append]
      have : ((List.finRange r)[m]?.toList.map fun i : Fin r => (((List.finRange r).take i).length : ℝ)).sum ≤ m := by
        cases e : (List.finRange r)[m]? with
        | none => simp
        | some i =>
          obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e
          simp
      push_cast; nlinarith
  refine le_trans (pr_mono fun a E x w => ⟨E, List.suffix_rfl, (List.countP_le_length).trans (l a E x), fun f => ?_⟩)
    ((budget (ev := ev) (D := []) (fun _ => true) (fun D => (D.length * r) ^ 2 / 2 * p) n ((n * r) ^ 2 / 2 * p) (fun D c v _ _ => ?_)
      (fun D h => by simp only [List.countP_true] at h; gcongr) trivial (by simp; positivity)).trans_eq (by simp))
  swap
  · clear x; induction E with
    | nil => simp at w
    | cons z E ih =>
      obtain ⟨x, hx, y, hy, i, j, d, e⟩ := w
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · have d : i ≠ j := fun q => d (q ▸ rfl)
        have m : ∀ i j : Fin r, j < i → (⟨i, j⟩ : Σ _ : Fin r, Fin r) ∈ (List.finRange r).sigma fun i => (List.finRange r).take i := fun i j h =>
          List.mem_sigma.2 ⟨List.mem_finRange _, List.mem_take_iff_getElem.2 ⟨j, by simp; omega, by simp⟩⟩
        exact f.2.1 (.inl ((lt_or_gt_of_ne d).elim (fun h => ⟨_, m _ _ h, d.symm, e.symm⟩) fun h => ⟨_, m _ _ h, d, e⟩))
      · exact f.2.1 (.inr ⟨y, hy', i, List.mem_finRange _, j, List.mem_finRange _, e⟩)
      · exact f.2.1 (.inr ⟨x, hx', j, List.mem_finRange _, i, List.mem_finRange _, e.symm⟩)
      · exact ih ⟨x, hx', y, hy', i, j, d, e⟩ f.2.2
  have a := dens_list ((List.finRange r).sigma fun i => (List.finRange r).take i) (fun q v => q.1 ≠ q.2 ∧ key c v q.1 = key c v q.2)
    (fun _ => p) fun q _ => if e : q.1 = q.2 then (dens_false fun _ x => x.1 e).trans_le p0 else (dens_mono fun _ x => x.2).trans (h2 c _ _ e)
  have b := dens_list D (fun y v => ∃ i ∈ List.finRange r, ∃ j ∈ List.finRange r, key c v i = key y.1 y.2 j) (fun _ => r * (r * p)) fun y _ => by
    simpa using dens_list (List.finRange r) (fun i v => ∃ j ∈ List.finRange r, key c v i = key y.1 y.2 j) (fun _ => r * p) fun i _ => by
      simpa using dens_list (List.finRange r) (fun j v => key c v i = key y.1 y.2 j) (fun _ => p) fun j _ => h1 c i _
  have t := s r
  rw [List.take_of_length_le (by simp)] at t
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_sigma, Nat.cast_list_sum, List.map_map, Function.comp_def] at a b
  have := dens_or_le (G := ev D c) (fun _ => id) (a.trans (mul_le_mul_of_nonneg_right t p0)) b
  simp only [List.length_cons]; push_cast; nlinarith
namespace Sys
variable {T : Ty} {U : HTy} {S : Sys T} {Hs : List (HSys T U)} {D : L T}
/-- **Table lemma** at any logged step with a table -/
theorem anchor_older_node (h : Free S.LastPair D) {z v i W} (m : (z, v) ∈ D) (e : S.endTab (older D z) (z, v) = some (i, W))
    (t : S.Opened (get D) i (S.Lam i W)) : S.Opened (get ((z, v) :: older D z)) i (S.Lam i W) := by
  cases l : (S.pairs i (S.Lam i W)).find? fun q => get ((z, v) :: older D z) q.1 = none with
  | none =>
    intro q hq
    obtain ⟨w, a, b⟩ := t q hq
    obtain ⟨w', e⟩ := Option.ne_none_iff_exists'.1 (by simpa using List.find?_eq_none.1 l q hq)
    cases (h.get_mono (older_cons (h.get m)) _ _ e).symm.trans a
    exact ⟨_, e, b⟩
  | some q =>
    obtain ⟨w, a, b⟩ := t q (List.mem_of_find?_eq_some l)
    have n := get_none (by simpa using List.find?_some l) w
    rcases h.tri (get_mem a) m with x | x | x
    · exact (n (x ▸ List.mem_cons_self)).elim
    · exact (n (List.mem_cons_of_mem _ x)).elim
    · refine (h.at (get_mem a) ⟨q, regL_suf (G := (z, v) :: older D z) ?_ (by simp [regL, e, l]), rfl, b⟩).elim
      rw [h.older_eq (older_suffix D q.1) x]
      exact older_cons ((h.suffix (older_suffix D q.1)).get x)
variable [Fintype T.V] [Nonempty T.V] {J α Sec Tau : Type} [Fintype J] [Fintype Sec] [Fintype Tau] [Nonempty Tau]
  {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a Q : ℕ} (F : Sec → Tau) (sec : T.Id → T.W → Sec)
  (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include e0 RH
/-- a loss g that a twin bounds by κ plus machine terms m: τ uniform, set-up, δ_K -/
theorem light_whole (su : Tau → P T α) (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T)
    (hyp : ∀ τ D, (Sy τ D).Light (bd τ D) Hs (fun i W => F (sec i W) = τ) ∧ (Sy τ D).RareRows fam p ε t εf a)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → ∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none)
    (g m : Tau → L T → ℝ) (g1 : ∀ τ D, g τ D ≤ 1) (m0 : ∀ τ D, 0 ≤ m τ D)
    (h : ∀ τ r D κ, Ends (su τ) [] r D → (Sy τ D).Keys D → Free ((Sy τ D).EvL Hs) D → (Sy τ D).SoundBoth (bd τ D) →
      (Sy τ D).TwinX ((Sy τ D).AccBoth (bd τ D)) ((Sy τ D).EvL Hs) ((Sy τ D).sizeH Hs) (fun E H => H.tab (Sy τ D) E)
        ((Sy τ D).HRows Hs) Q κ → g τ D ≤ κ + m τ D) :
    (avg fun τ => ex (fun _ D => g τ D) (su τ) []) ≤ kapLt p ε t εf a Hs.length εh Q + Fintype.card Sec / Fintype.card Tau +
      (avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D) + avg fun τ => ex (fun _ D => m τ D) (su τ) [] := by
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh Q := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›
    exact pr_nonneg.trans (eventL_le (P := .ret ()) (D0 := []) (hyp τ []).1 (hyp τ []).2 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  rw [add_assoc (_ + _), ← avg_add]
  refine avg_share F _ _ k0 (fun τ => ex_le fun _ _ _ => g1 _ _) (fun τ => add_nonneg pr_nonneg (ex_nonneg fun _ _ => m0 _ _)) fun τ n => ?_
  have := two_phase (su τ) (fun D => (Sy τ D).Keys D) (fun D => g τ D + -1 * m τ D) k0 (fun D => by linarith [g1 τ D, m0 τ D]) fun r D x K => by
    obtain ⟨Z, R⟩ := hyp τ D
    linarith [h τ r D _ x K (freeL Z R (x.nodup trivial) (h0 τ r D x)) (Z.soundBoth fun _ _ => n _) (twinL Z R e0 RH fun _ _ => n _)]
  rw [ex_add, ex_mul] at this
  linarith
/-- **Finder theorem, light, whole**: κ(Q) with its ledger row and δ_K, the two break terms. -/
theorem supply_light {Γ I K I' K' : Type} (su : Tau → P T α) (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T)
    (hyp : ∀ τ D, (Sy τ D).Light (bd τ D) Hs (fun i W => F (sec i W) = τ) ∧ (Sy τ D).RareRows fam p ε t εf a)
    (Gm : Tau → L T → P T Γ) (h0 : ∀ τ r D, Ends (su τ) [] r D → (∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) ∧
      ((Sy τ D).SoundBoth (bd τ D) → (Sy τ D).Keys D → UptoX ((Sy τ D).sizeH Hs) ((Sy τ D).EvL Hs) (Gm τ D) D Q))
    (blocks : Γ → List (Node T)) (lose : Γ → Prop) (h : I → K) (z : K) (h' : I' → K') (z' : K')
    (f : Γ → List (Row T) → (HSys T U → HNode T U → Option U.W) → List I)
    (f' : Γ → List (Row T) → (HSys T U → HNode T U → Option U.W) → List I')
    (A : ∀ τ D B γ l x, (Sy τ D).Graph B (blocks γ) l → (Sy τ D).HRows Hs B l x → ¬ Break h z (f γ l x) →
      ¬ Break h' z' (f' γ l x) → ¬ lose γ) :
    let ch := fun X : Sys T → Com T → Γ → L T → Prop =>
      avg fun τ => ex (fun _ D => prr (Gm τ D) D (X (Sy τ D) (bd τ D))) (su τ) []
    ch (fun S b γ E => (∀ u ∈ blocks γ, S.AccBoth b E u) ∧ lose γ) ≤ kapLt p ε t εf a Hs.length εh Q +
      Fintype.card Sec / Fintype.card Tau + (avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D) +
      ch (fun S _ γ E => Break h z (f γ (S.gr E Q (blocks γ)) fun H => H.tab S E)) +
      ch (fun S _ γ E => Break h' z' (f' γ (S.gr E Q (blocks γ)) fun H => H.tab S E)) := by
  intro ch
  rw [add_assoc (_ + _), ← avg_add]
  simp only [← ex_add]
  exact light_whole F sec e0 RH su Sy bd hyp (fun τ r D x => (h0 τ r D x).1) _ _ (fun _ _ => prr_le_one)
    (fun _ _ => add_nonneg prr_nonneg prr_nonneg) fun τ r D κ x K fr Z Y => (supplyX Y (fun c i => ((hyp τ D).1.noapp c i).elim)
      blocks (fun γ _ => lose γ) h z f h' z' f' (fun B γ l y _ g w _ => A τ D B γ l y g w) K fr ((h0 τ r D x).2 Z K)).trans_eq (add_assoc ..)
/-- **Forger theorem, light, whole.** The public part b of the set-up holds its log V0 b. The terms after δ_K are the two break terms
and the forger's chance against the devices, which are code. -/
theorem authority_light {Γ Pub St Rq An Sk Fg : Type} [Fintype Sk] [Nonempty Sk] (su : Tau → Sk → P T (Pub × St))
    (dv : St → Rq → An × St) (Sy : Tau → Pub → Sys T) (bd : Tau → Pub → Com T) (V0 : Pub → L T)
    (hyp : ∀ τ b, (Sy τ b).Light (bd τ b) Hs (fun i W => F (sec i W) = τ) ∧ (Sy τ b).RareRows fam p ε t εf a)
    (A : Tau → Pub → Game T.C T.V Rq An Γ) (h0 : ∀ τ s o D, Ends (su τ s) [] (some o) D → V0 o.1 = D ∧
      (∀ x ∈ D, (Sy τ o.1).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) ∧ ((Sy τ o.1).SoundBoth (bd τ o.1) →
      UptoX ((Sy τ o.1).sizeH Hs) ((Sy τ o.1).EvL Hs) ((A τ o.1).play (fun s r => .ret (dv s r)) o.2 []) D Q)) [Nonempty Pub]
    (blocks : Γ → List (Node T)) (lose : Pub → Γ × List (Rq × An) → Prop)
    (brk brk' : Pub → Γ × List (Rq × An) → List (Row T) → (HSys T U → HNode T U → Option U.W) → Prop)
    (fg : Pub → Γ × List (Rq × An) → List (Row T) → Fg) (win : Pub → Fg × List (Rq × An) → Prop)
    (hread : ∀ τ b B x l y, (Sy τ b).Graph B (blocks x.1) l → (Sy τ b).HRows Hs B l y → ¬ brk b x l y → ¬ brk' b x l y →
      lose b x → win b (fg b x l, x.2)) :
    let dv' : St → Rq → P T (An × St) := fun s r => .ret (dv s r)
    (avg fun τ => game (su τ) dv' (A τ) fun b x E => (∀ u ∈ blocks x.1, (Sy τ b).AccBoth (bd τ b) E u) ∧ lose b x) ≤
      kapLt p ε t εf a Hs.length εh Q + Fintype.card Sec / Fintype.card Tau +
      avg fun τ => setup (su τ) (fun o D => if (Sy τ o.1).Keys D then 0 else 1) +
        (game (su τ) dv' (A τ) (fun b x E => brk b x ((Sy τ b).gr E Q (blocks x.1)) fun H => H.tab (Sy τ b) E) +
        game (su τ) dv' (A τ) fun b x E => brk' b x ((Sy τ b).gr E Q (blocks x.1)) fun H => H.tab (Sy τ b) E) +
        game (su τ) dv' (fun b => (A τ b).forger (fun γ tr W => fg b (γ, tr) ((Sy τ b).gr W Q (blocks γ))) [] (V0 b))
          fun b x _ => win b x := by
  intro dv'
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh Q := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›; obtain ⟨b⟩ := ‹Nonempty Pub›
    exact pr_nonneg.trans (eventL_le (P := .ret ()) (D0 := []) (hyp τ b).1 (hyp τ b).2 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  have z : ∀ {γ : Type} (s : Sk → P T γ), setup s (fun _ _ => 0) = 0 := fun s => by
    unfold setup; rw [Finset.sum_eq_zero fun _ _ => (ex_congr fun r _ _ => by cases r <;> rfl).trans ex_zero, zero_div]
  have mono : ∀ {γ : Type} (s : Sk → P T γ) {κ : ℝ} {g g' : γ → L T → ℝ}, 0 ≤ κ →
      (∀ k o D, Ends (s k) [] (some o) D → g o D ≤ κ + g' o D) → setup s g ≤ κ + setup s g' := fun s _ _ _ k h => by
    simpa [z] using setup_le s (g2 := fun _ _ => 0) (g3 := fun _ _ => 0) k (by simpa using h)
  have nn : ∀ {γ : Type} (s : Sk → P T γ) {g : γ → L T → ℝ}, (∀ o D, 0 ≤ g o D) → 0 ≤ setup s g := fun s _ h => by
    simpa [z] using mono s (g := fun _ _ => 0) le_rfl fun _ o D _ => by simpa using h o D
  refine avg_share F _ _ k0 (fun τ => (mono (su τ) (g' := fun _ _ => 0) zero_le_one fun _ _ _ _ => prr_le_one.trans_eq (add_zero _).symm).trans_eq (by rw [z, add_zero]))
    (fun τ => add_nonneg (add_nonneg (nn _ fun _ _ => by split_ifs <;> norm_num) (add_nonneg (nn _ fun _ _ => prr_nonneg)
      (nn _ fun _ _ => prr_nonneg))) (nn _ fun _ _ => prr_nonneg)) fun τ n => ?_
  have Y := fun b => twinL (Q := Q) (hyp τ b).1 (hyp τ b).2 e0 RH fun _ _ => n _
  refine (authorityX (su τ) dv' (Sy τ) V0 Y (fun _ _ _ _ _ _ x _ m => by cases x; exact .inl m) blocks (fun b x _ => lose b x)
    (fun b x E => brk b x ((Sy τ b).gr E Q (blocks x.1)) (fun H => H.tab (Sy τ b) E) ∨ brk' b x ((Sy τ b).gr E Q (blocks x.1)) fun H => H.tab (Sy τ b) E)
    fg (fun b x _ => win b x) (fun b x E _ _ g w _ l => (Classical.em _).imp_right fun u => hread τ b _ x _ _ g w (fun y => u (.inl y)) (fun y => u (.inr y)) l)
    (A τ) k0 fun s o D x => (h0 τ s o D x).2.2 ((hyp τ _).1.soundBoth fun _ _ => n _)).trans ?_
  rw [add_assoc, add_assoc, add_assoc]
  refine add_le_add le_rfl (add_le_add ?_ (add_le_add ((game_or (H := fun _ _ _ => False) (su τ) dv' (A τ) fun _ _ _ => .imp_right .inl).trans_eq
    (by rw [game_zero (su τ) dv' (A τ) fun _ _ _ => id, add_zero])) le_rfl))
  refine (mono (su τ) le_rfl fun s o D x => ?_).trans_eq (zero_add _)
  obtain ⟨v, w, -⟩ := h0 τ s o D x
  by_cases K : (Sy τ o.1).Keys D
  · rw [if_pos K, if_pos ⟨by rw [v]; exact ⟨K, fun _ => id, fun _ m _ => m⟩, freeL (hyp τ _).1 (hyp τ _).2 (x.nodup trivial) w⟩]; simp
  · rw [if_neg K]; split_ifs <;> norm_num
end Sys
end LazyTwins
