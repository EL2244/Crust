import Twins.FinderForgerLight
import Twins.SignedBranchFull
import Twins.EventBoundConsequences
/-! Forger-type theorems with Q asked only where keys are distinct, under the premise Keys. -/
open Classical
namespace LazyTwins.Sys
section
variable {T : Ty} [Fintype T.V] [Nonempty T.V] {Ξ Γ I J Rq An St Sec Pub Sd VK Ms Sg Fg : Type} [Fintype Sec] [Nonempty Sec]
theorem authorityK (su : Sec → P T (Pub × St)) (dv : St → Rq → P T (An × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (Y : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ) (av : ∀ b s r, (S b).Avoids (dv s r))
    (blocks : Γ → List (Node T)) (lose : Pub → Γ × List (Rq × An) → L T → Prop)
    (brk : Pub → Γ × List (Rq × An) → L T → Prop) (fg : Pub → Γ × List (Rq × An) → List (Row T) → Fg)
    (win : Pub → Fg × List (Rq × An) → L T → Prop)
    (HA : ∀ b x E, (S b).Keys E → Free (ev b) E → (S b).Graph (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) →
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) →
      (∀ u ∈ blocks x.1, acc b E u) → lose b x E → brk b x E ∨ win b (fg b x ((S b).gr E Q (blocks x.1)), x.2) E)
    (A : Pub → Game T.C T.V Rq An Γ) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Keys D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ lose b x E) ≤
      κ + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) + game su dv A brk +
      game su dv (fun b => (A b).forger (fun γ tr W => fg b (γ, tr) ((S b).gr W Q (blocks γ))) [] (V0 b)) win := by
  refine setup_le su h0 fun s o D x => ?_
  split_ifs with g
  swap
  · linarith [prr_le_one (P := (A o.1).play dv o.2 []) (D := D) (E := fun x E => (∀ u ∈ blocks x.1, acc o.1 E u) ∧ lose o.1 x E),
      prr_nonneg (P := (A o.1).play dv o.2 []) (D := D) (E := brk o.1),
      prr_nonneg (P := ((A o.1).forger (fun γ tr W => fg o.1 (γ, tr) ((S o.1).gr W Q (blocks γ))) [] (V0 o.1)).play dv o.2 [])
        (D := D) (E := win o.1)]
  rw [add_zero, add_assoc]
  have K := g.1.keys g.2
  refine (prr_or (G := fun x E => brk o.1 x E ∨ Free (ev o.1) E ∧ win o.1 (fg o.1 x ((S o.1).gr E Q (blocks x.1)), x.2) E)
    fun γ E y a => ?_).trans (add_le_add (prr_le_pr.trans ((Y _).rare _ _ _ g.2 (hb s o D x K))) ((prr_or fun _ _ _ => id).trans
      (add_le_add le_rfl (Game.cmp dv _ (fun W E => V0 o.1 ⊆ W ∧ W ⊆ E ∧ ∀ p ∈ E, (S o.1).parse p.1 ≠ none → p ∈ W)
        ?_ ?_ ?_ ?_ _ ⟨List.Subset.refl _, g.1.2⟩))))
  · by_cases n : Free (ev o.1) E ∧ (S o.1).size E ≤ Q
    · exact .inr ((HA _ γ E (K.ends y) n.1 ((Y _).graph _ _ _ (K.ends y) n.1 a.1 n.2).1
        ((Y _).graph _ _ _ (K.ends y) n.1 a.1 n.2).2.2 a.1 a.2).imp_right fun w => ⟨n.1, w⟩)
    · exact .inl n
  · exact fun W E c v i e => ⟨List.subset_cons_of_subset _ i.1, List.cons_subset.2 ⟨get_mem e, i.2.1⟩,
      fun p m n => List.mem_cons_of_mem _ (i.2.2 p m n)⟩
  · exact fun W E c v i e => ⟨List.subset_cons_of_subset _ i.1, List.cons_subset_cons _ i.2.1,
      fun p m n => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (i.2.2 p m n)⟩
  · exact fun W E s r y L i e => ⟨i.1, fun _ m => e.suf.subset (i.2.1 m),
      fun p m n => i.2.2 p ((av o.1 s r E y L e p m).resolve_right n) n⟩
  · intro γ tr W E i ⟨f, w⟩
    have v : (S o.1).View W E := by
      refine ⟨⟨K.inj, fun d => run_mono (fun c v e => ?_) (g.1.1.key d), fun _ m => i.1 (g.1.1.cst m)⟩, i.2⟩
      cases e' : get W c with
      | none => exact absurd (i.1 (get_mem e)) (get_none e' v)
      | some v' => exact (f.get (i.2.1 (get_mem e'))).symm.trans (f.get (i.2.1 (i.1 (get_mem e))))
    simpa only [v.gr (f.mono (Y _).covers)] using w
theorem signedK (su : Sec → P T (Pub × St)) (dv : St → T.Root → P T (Sg × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop}
    (Y : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ) (av : ∀ b s r, (S b).Avoids (dv s r))
    (blocks : Γ → List (Node T)) (A : Pub → Game T.C T.V T.Root Sg Γ) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Keys D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) ∧ (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) ≤
      κ + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) := by
  intro F
  have := authorityK su dv S V0 Y av blocks (fun b x E => ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) ∧ (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) (fun _ _ _ => False)
    (fun b x ts => (Z b).first ts (x.2.map (·.1)))
    (fun b x E => (Z b).Forge x (get E) ∨ Free (ev b) E ∧ (Z b).Second x.1 (get E)) (fun b x E k fr ds gx _ l => .inr ?_) A h0 hb
  · rw [game_zero su dv A fun _ _ _ => not_false, add_zero] at this
    have t := game_or su dv F (H := fun _ _ _ => False) fun b x E (h : (Z b).Forge x (get E) ∨ Free (ev b) E ∧
      (Z b).Second x.1 (get E)) => h.imp_right .inl
    rw [game_zero su dv F fun _ _ _ => not_false] at t
    linarith
  refine (Signed.forged (pl b) (k.const fr) ds.1 (by_contra fun n => l ⟨k, fr, gx, ds, fun t m => ?_⟩)).imp_right fun s => ⟨fr, s⟩
  have := Signed.node (pl b) ds.1 m
  cases e : (Z b).br t.id t.W with
  | none => simp only [e] at this; exact .inl this
  | some y =>
    simp only [e] at this
    exact .inr ⟨this.1, by_contra fun u => n (List.findSome?_isSome_iff.2 ⟨t, m, by rw [if_neg u, e]; rfl⟩)⟩
theorem signed_onlineK (su : Sec → P T (Pub × St)) (dv : St → T.Root → P T (Sg × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (Y : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ)
    (av : ∀ b s r, (S b).Avoids (dv s r)) (A : Pub → Game T.C T.V T.Root Sg Γ)
    (obj : Pub → List (T.Root × Sg) → L T → List (Node T)) (ho : ∀ b tr D, ∀ u ∈ obj b tr D, acc b D u) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Keys D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    let F := fun b => (A b).watch ((Z b).alarm (S b) (obj b) Q) [] (V0 b)
    game su dv F (fun _ x _ => x.1.isSome) ≤
      κ + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) := by
  intro F
  refine setup_le su h0 fun s o D x => ?_
  split_ifs with g
  swap
  · exact prr_le_one.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by linarith) prr_nonneg) prr_nonneg)
  rw [add_zero, add_assoc]
  have K := g.1.keys g.2
  refine (prr_or fun y E e a => ?_).trans (add_le_add (prr_le_pr.trans ((Y _).rare _ _ _ g.2 (hb s o D x K).watch)) (prr_or fun _ _ _ => id))
  refine (Classical.em _).symm.imp_right fun n => ?_
  obtain ⟨W, i, w⟩ := Game.watch_inv (fun W E => V0 o.1 ⊆ W ∧ W ⊆ E ∧ ∀ p ∈ E, (S o.1).parse p.1 ≠ none → p ∈ W)
    (fun W E c v i e => ⟨List.subset_cons_of_subset _ i.1, List.cons_subset.2 ⟨get_mem e, i.2.1⟩,
      fun p m n => List.mem_cons_of_mem _ (i.2.2 p m n)⟩)
    (fun W E c v i e => ⟨List.subset_cons_of_subset _ i.1, List.cons_subset_cons _ i.2.1,
      fun p m n => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (i.2.2 p m n)⟩)
    (fun W E s r y L i e => ⟨i.1, fun _ m => e.suf.subset (i.2.1 m),
      fun p m n => i.2.2 p ((av o.1 s r E y L e p m).resolve_right n) n⟩) _ ⟨List.Subset.refl _, g.1.2⟩ e
  have v : (S o.1).View W E := by
    refine ⟨⟨K.inj, fun d => run_mono (fun c v e => ?_) (g.1.1.key d), fun _ m => i.1 (g.1.1.cst m)⟩, i.2⟩
    cases e' : get W c with
    | none => exact absurd (i.1 (get_mem e)) (get_none e' v)
    | some v' => exact (n.1.get (i.2.1 (get_mem e'))).symm.trans (n.1.get (i.2.1 (i.1 (get_mem e))))
  obtain ⟨y, tr⟩ := y
  dsimp only at w a ⊢
  subst w
  refine (Signed.forged (pl _) ((K.ends e).const n.1) ?_ a).imp_right fun s => ⟨n.1, s⟩
  rw [v.gr (n.1.mono (Y _).covers)]
  exact ((Y _).graph _ _ _ (K.ends e) n.1 (fun u m => (Y _).mono _ _ _ (v.le n.1) (ho _ _ _ u m)) n.2).1.1
end
section
variable {T : Ty} [Fintype T.V] [Nonempty T.V]
theorem splice_signed_full_setup {Sec Pub St Γ Ξ Sd VK Sg : Type} [Fintype Sec] [Nonempty Sec] {n Q Q' : ℕ} {p κ : ℝ}
    (su : (_root_.Fin n → T.V) × Sec → P T (Pub × St)) (S : Pub → Sys T) (V0 : Pub → L T) (ev : Pub → L T → T.C → T.V → Prop)
    {acc : Pub → L T → Node T → Prop} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (h0 : 0 ≤ κ)
    (H : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ) (dv : St → T.Root → P T (Sg × St))
    (av : ∀ b s r, (S b).Avoids (dv s r)) (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    (A : Pub → Game T.C T.V T.Root Sg Γ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Keys D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q)
    (d : ∀ b c, (S b).isApp c → (S b).parse c = none) (blocks : Γ → List (Node T))
    (spl : Pub → Γ × List (T.Root × Sg) → (T.C → Option T.V) → Prop) (S0 : Sys T) (dg : ∀ g, dens (fun v => S0.dg v = g) ≤ p)
    (hn : Pub → _root_.Fin n → T.V) (hs : ∀ s o D, Ends (su s) [] (some o) D → hn o.1 = s.1)
    (hq : ∀ s r E, Ends ((su s).bind fun o => (A o.1).play dv o.2 []) [] r E → S0.size E ≤ Q')
    (Ap : ∀ b B x l y, (S b).Const B → G b B l y → (Z b).End (S b) B (blocks x.1) l (x.2.map (·.1)) → (S b).Clean B →
      spl b x B → S0.Hit (hn b) B) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ spl b x (get E)) ≤ κ +
      setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F (fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E)) +
      (n * Q' * p + n ^ 2 * p) :=
  (game_or su dv A (G := fun _ _ _ => False) fun b x E a => by_contra fun n => by
    simp only [not_or, not_and, not_forall, not_not] at n
    obtain ⟨k, fr, g, e⟩ := n.1 a.1
    exact n.2.2 (Ap b _ x _ _ (k.const fr) g e (clean (d b) (fr.mono (H b).covers)) a.2)).trans
    (add_le_add (add_le_of_le_of_nonpos (signedK su dv S V0 Z pl H av blocks A h0 hb) (div_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos fun _ _ => ex_le fun r _ _ => by cases r <;> simp [prr, ex_zero]) (Nat.cast_nonneg _)))
      (handles_signed S0 dg su dv A hn hs hq))
end
section
variable {T : Ty} {U : HTy} {Hs : List (HSys T U)} [Fintype T.V] [Nonempty T.V] {J α Sec Tau : Type} [Fintype J] [Fintype Sec] [Fintype Tau] [Nonempty Tau]
  {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a Q : ℕ} (F : Sec → Tau) (sec : T.Id → T.W → Sec)
  (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include e0 RH
/-- **Forger theorem, light, whole.** The public part b of the set-up holds its log V0 b. The terms after δ_K are the two break terms
and the forger's chance against the devices, which are code. -/
theorem authority_light_setup {Γ Pub St Rq An Sk Fg : Type} [Fintype Sk] [Nonempty Sk] (su : Tau → Sk → P T (Pub × St))
    (dv : St → Rq → An × St) (Sy : Tau → Pub → Sys T) (bd : Tau → Pub → Com T) (V0 : Pub → L T)
    (hyp : ∀ τ b, (Sy τ b).Light (bd τ b) Hs (fun i W => F (sec i W) = τ) ∧ (Sy τ b).RareRows fam p ε t εf a)
    (A : Tau → Pub → Game T.C T.V Rq An Γ) (h0 : ∀ τ s o D, Ends (su τ s) [] (some o) D → V0 o.1 = D ∧
      (∀ x ∈ D, (Sy τ o.1).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) ∧ ((Sy τ o.1).SoundBoth (bd τ o.1) → (Sy τ o.1).Keys D →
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
  refine (authorityK (su τ) dv' (Sy τ) V0 Y (fun _ _ _ _ _ _ x _ m => by cases x; exact .inl m) blocks (fun b x _ => lose b x)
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
end
end LazyTwins.Sys
open LazyTwins LazyTwins.Sys
namespace Keyed
variable {T : Ty} [Fintype T.V] [Nonempty T.V] {Q : ℕ} {Ξ Γ Wt I K I' K' Rq An St Sec Pub Sd VK Ms Sg : Type} [Fintype Sec] [Nonempty Sec] {κ : ℝ}
section
variable (su : Sec → Sys.P T (Pub × St)) (S : Pub → Sys T) (V0 : Pub → L T) (ev : Pub → L T → T.C → T.V → Prop)
  {acc : Pub → L T → Node T → Prop} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
  {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (h0 : 0 ≤ κ) (H : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ)
include h0 H
/-- δ: the chance that keys clash, an event shows in the set-up, or its public part V0 lacks a class entry -/
noncomputable abbrev δ : ℝ := setup su fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1
/-- The last term is the chance of one named machine: it runs the party, then the extractor on its own view. -/
theorem authority_bound (dv : St → Rq → Sys.P T (An × St)) (av : ∀ b s r, (S b).Avoids (dv s r))
    (d : ∀ b c, (S b).isApp c → (S b).parse c = none)
    (blocks : Γ → List (Node T)) (theft : Pub → Γ × List (Rq × An) → (T.C → Option T.V) → Prop)
    (h : I → K) (z : K) (f : Pub → Γ × List (Rq × An) → List (Row T) → Ξ → List I)
    (vf : Pub → VK → Ms → Sg → Sys.P T Unit) (fresh : Pub → List (Rq × An) → VK → Ms → Prop)
    (fg : Pub → Γ × List (Rq × An) → List (Row T) → Option (VK × Ms × Sg))
    (hread : ∀ b B x l y, (S b).Const B → G b B l y → (S b).Graph B (blocks x.1) l → (S b).Clean B → ¬ Break h z (f b x l y) →
      theft b x B → Forged (vf b) (fresh b) (fg b x l, x.2) B)
    (A : Pub → Game T.C T.V Rq An Γ) (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Keys D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ theft b x (get E)) ≤ κ + δ su S V0 ev +
      game su dv A (fun b x E => Break h z (f b x ((S b).gr E Q (blocks x.1)) (X b E))) +
      game su dv (fun b => (A b).forger (fun γ tr W => fg b (γ, tr) ((S b).gr W Q (blocks γ))) [] (V0 b))
        fun b x E => Forged (vf b) (fresh b) x (get E) :=
  authorityK su dv S V0 H av blocks _ _ fg _ (fun b x E k fr ds g _ l => (Classical.em _).imp_right fun n =>
    hread b _ x _ _ (k.const fr) g ds (clean (d b) (fr.mono (H b).covers)) n l) A h0 hb
variable (dv : St → T.Root → Sys.P T (Sg × St)) (av : ∀ b s r, (S b).Avoids (dv s r)) (Z : Pub → Signed T Sd VK Sg)
  (pl : ∀ b, (Z b).Plants (S b)) (A : Pub → Game T.C T.V T.Root Sg Γ)
  (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Keys D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q)
include av pl hb
theorem signed_branch (blocks : Γ → List (Node T)) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) ∧ (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) ≤ κ + δ su S V0 ev +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) :=
  signedK su dv S V0 Z pl H av blocks A h0 hb
/-- at some moment a node on the branch has a root that was not signed before; the machine halts there -/
theorem signed_branch_online (obj : Pub → List (T.Root × Sg) → L T → List (Node T)) (ho : ∀ b tr D, ∀ u ∈ obj b tr D, acc b D u) :
    let F := fun b => (A b).watch ((Z b).alarm (S b) (obj b) Q) [] (V0 b)
    game su dv F (fun _ x _ => x.1.isSome) ≤ κ + δ su S V0 ev +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) :=
  signed_onlineK su dv S V0 Z pl H av A obj ho h0 hb
theorem splice_signed (d : ∀ b c, (S b).isApp c → (S b).parse c = none)
    (blocks : Γ → List (Node T)) (spl : Pub → Γ × List (T.Root × Sg) → (T.C → Option T.V) → Prop)
    (h : I → K) (z : K) (f : Pub → Γ × List (T.Root × Sg) → List (Row T) → Ξ → List I)
    (pre : Pub → Γ × List (T.Root × Sg) → List (Row T) → Ξ → (T.C → Option T.V) → Prop)
    (Ap : ∀ b B x l y, (S b).Const B → G b B l y → (Z b).End (S b) B (blocks x.1) l (x.2.map (·.1)) → (S b).Clean B →
      ¬ Break h z (f b x l y) → spl b x B → pre b x l y B) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ spl b x (get E)) ≤ κ + δ su S V0 ev +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F (fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E)) +
      game su dv A (fun b x E => Break h z (f b x ((S b).gr E Q (blocks x.1)) (X b E))) +
      game su dv A (fun b x E => pre b x ((S b).gr E Q (blocks x.1)) (X b E) (get E)) :=
  (game_or su dv A fun b x E a => by_contra fun n => by
    simp only [not_or, not_and, not_forall, not_not] at n
    obtain ⟨k, fr, g, e⟩ := n.1 a.1
    exact n.2.2 (Ap b _ x _ _ (k.const fr) g e (clean (d b) (fr.mono (H b).covers)) n.2.1 a.2)).trans
    (add_le_add (add_le_add (signedK su dv S V0 Z pl H av blocks A h0 hb) le_rfl) le_rfl)
end
end Keyed
#print axioms Keyed.authority_bound
#print axioms Keyed.signed_branch
#print axioms Keyed.signed_branch_online
#print axioms Keyed.splice_signed
#print axioms LazyTwins.Sys.authority_light_setup
#print axioms LazyTwins.Sys.splice_signed_full_setup
