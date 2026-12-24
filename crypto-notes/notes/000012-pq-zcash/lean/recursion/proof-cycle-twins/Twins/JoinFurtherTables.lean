import Twins.OnlineWatch
import Twins.UnfoldingDefinitions
/-! The joins over a twin with further tables. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} [Fintype T.V] [Nonempty T.V] {Ξ Γ I J Rq An St Sec Pub Sd VK Ms Sg Fg : Type} [Fintype Sec] [Nonempty Sec]
omit [Nonempty T.V] in
theorem Twin.toX {S : Sys T} {acc ev Q κ} (Y : S.Twin acc ev Q κ) : S.TwinX acc ev S.size (fun _ => ()) (fun _ _ _ => True) Q κ :=
  ⟨Y.yields.1, fun D us n k f a l => ⟨(Y.graph D us n k f a l).1, (Y.graph D us n k f a l).2, trivial⟩, Y.mono, Y.rare⟩
omit [Nonempty T.V] in
theorem supplyX {I' J'} {S : Sys T} {acc ev sz} {X : L T → Ξ} {G Q κ} (Y : S.TwinX acc ev sz X G Q κ) (d : ∀ c, S.isApp c → S.parse c = none)
    (blocks : Γ → List (Node T)) (lose : Γ → (T.C → Option T.V) → Prop)
    (h : I → J) (z : J) (f : Γ → List (Row T) → Ξ → List I) (h' : I' → J') (z' : J') (f' : Γ → List (Row T) → Ξ → List I')
    (A : ∀ B γ ts x, S.Const B → S.Graph B (blocks γ) ts → G B ts x → S.Clean B → ¬ Break h z (f γ ts x) → ¬ Break h' z' (f' γ ts x) →
      ¬ lose γ B)
    {P : P T Γ} {D0} (K : S.Keys D0) (fr : Free ev D0) (hb : UptoX sz ev P D0 Q) :
    prr P D0 (fun γ E => (∀ u ∈ blocks γ, acc E u) ∧ lose γ (get E)) ≤
      κ + prr P D0 (fun γ E => Break h z (f γ (S.gr E Q (blocks γ)) (X E))) +
        prr P D0 (fun γ E => Break h' z' (f' γ (S.gr E Q (blocks γ)) (X E))) := by
  rw [add_assoc]
  refine (prr_or (G := fun γ E => Break h z (f γ (S.gr E Q (blocks γ)) (X E)) ∨ Break h' z' (f' γ (S.gr E Q (blocks γ)) (X E)))
    fun γ E x a => ?_).trans (add_le_add (prr_le_pr.trans (Y.rare _ _ _ fr hb)) (prr_or fun _ _ _ => id))
  by_contra n
  simp only [not_or, not_not] at n
  have k := K.ends x
  exact A _ γ _ _ (k.const n.1.1) (Y.graph _ _ _ k n.1.1 a.1 n.1.2).1 (Y.graph _ _ _ k n.1.1 a.1 n.1.2).2.2 (clean d (n.1.1.mono Y.covers)) n.2.1 n.2.2 a.2

theorem authorityX (su : Sec → P T (Pub × St)) (dv : St → Rq → P T (An × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (Y : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ) (av : ∀ b s r, (S b).Avoids (dv s r))
    (blocks : Γ → List (Node T)) (lose : Pub → Γ × List (Rq × An) → L T → Prop)
    (brk : Pub → Γ × List (Rq × An) → L T → Prop) (fg : Pub → Γ × List (Rq × An) → List (Row T) → Fg)
    (win : Pub → Fg × List (Rq × An) → L T → Prop)
    (HA : ∀ b x E, (S b).Keys E → Free (ev b) E → (S b).Graph (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) →
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) →
      (∀ u ∈ blocks x.1, acc b E u) → lose b x E → brk b x E ∨ win b (fg b x ((S b).gr E Q (blocks x.1)), x.2) E)
    (A : Pub → Game T.C T.V Rq An Γ) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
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
    fun γ E y a => ?_).trans (add_le_add (prr_le_pr.trans ((Y _).rare _ _ _ g.2 (hb s o D x))) ((prr_or fun _ _ _ => id).trans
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
theorem signedX (su : Sec → P T (Pub × St)) (dv : St → T.Root → P T (Sg × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop}
    (Y : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ) (av : ∀ b s r, (S b).Avoids (dv s r))
    (blocks : Γ → List (Node T)) (A : Pub → Game T.C T.V T.Root Sg Γ) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      G b (get E) ((S b).gr E Q (blocks x.1)) (X b E) ∧ (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) ≤
      κ + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) := by
  intro F
  have := authorityX su dv S V0 Y av blocks (fun b x E => ¬ ((S b).Keys E ∧ Free (ev b) E ∧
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
omit [Fintype T.V] in
theorem UptoX.watch {sz ev Rq An β} {dv : St → Rq → P T (An × St)} {A : Game T.C T.V Rq An Γ}
    {al : List (Rq × An) → L T → Option β} {s tr W D Q} (h : UptoX sz ev (A.play dv s tr) D Q) :
    UptoX sz ev ((A.watch al tr W).play dv s tr) D Q := fun _ _ x D' a b =>
  let ⟨r, L, y, z⟩ := A.watch_pre x; h r L y D' (a.trans z) b
theorem signed_onlineX (su : Sec → P T (Pub × St)) (dv : St → T.Root → P T (Sg × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (Y : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ)
    (av : ∀ b s r, (S b).Avoids (dv s r)) (A : Pub → Game T.C T.V T.Root Sg Γ)
    (obj : Pub → List (T.Root × Sg) → L T → List (Node T)) (ho : ∀ b tr D, ∀ u ∈ obj b tr D, acc b D u) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q) :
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
  refine (prr_or fun y E e a => ?_).trans (add_le_add (prr_le_pr.trans ((Y _).rare _ _ _ g.2 (hb s o D x).watch)) (prr_or fun _ _ _ => id))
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
end LazyTwins.Sys
