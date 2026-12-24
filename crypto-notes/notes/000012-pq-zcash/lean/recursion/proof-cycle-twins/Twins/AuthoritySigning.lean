import Twins.UnfoldingGraph
/-! The supply theorem with named breaks; the authority and signing theorems with named forgeries. -/
open Classical
namespace LazyTwins
variable {T : Ty}
namespace Sys
variable {S : Sys T}
theorem Lk.app {B l n} (d : S.Lk B l) (m : n ∈ l) :
    run B (S.app n.id n.W ((S.frame n.id n.W).kids.map (·.root))) = some n.root := by
  induction l with
  | nil => cases m
  | cons r l ih => exact (List.mem_cons.1 m).elim (fun e => e ▸ d.1.2.2.2.2) (ih d.2.2)
end Sys
namespace Signed
variable {Sd VK Sg : Type} {Z : Signed T Sd VK Sg} {S : Sys T}
theorem node (p : Z.Plants S) {B l n} (d : S.Lk B l) (m : n ∈ l) : match Z.br n.id n.W with
    | none => run B (Z.app0 n.id n.W ((S.frame n.id n.W).kids.map (·.root))) = some n.root
    | some x => n.id = Z.σ ∧ run B (Z.chk x.1) = some () ∧ ∃ k ∈ run B (Z.kf x.1), run B (Z.vf k n.root x.2) = some () := by
  have a := d.app m
  rw [p.app] at a
  split <;> rename_i e <;> simp only [e] at a
  · exact a
  · simp only [run_bind_some, run_test, run_ret, Option.some.injEq] at a
    obtain ⟨_, a1, _, a2, k, a3, _, a4, e⟩ := a
    exact ⟨a1, a2, k, a3, e ▸ a4⟩
theorem forged (p : Z.Plants S) {B l} {tr : List (T.Root × Sg)} (c : S.Const B) (d : S.Lk B l)
    (h : (Z.first l (tr.map (·.1))).isSome) :
    Z.Forge (Z.first l (tr.map (·.1)), tr) B ∨ Z.Second (Z.first l (tr.map (·.1))) B := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨n, m, x⟩ := List.exists_of_findSome?_eq_some e
  split_ifs at x with u
  obtain ⟨y, w, rfl⟩ := Option.map_eq_some_iff.1 x
  have := node p d m
  simp only [w] at this
  obtain ⟨-, a, k, b, v⟩ := this
  by_cases i : y.1 = Z.s
  · rw [i, run_mono (fun x v e => c _ (get_mem e)) p.key] at b
    cases b; exact .inl ⟨_, e, u, v⟩
  · exact .inr ⟨_, e, i, a⟩
end Signed

namespace Sys
variable [Fintype T.V] [Nonempty T.V] {Γ I J Rq An St Sec Pub Sd VK Ms Sg Fg : Type} [Fintype Sec] [Nonempty Sec]
omit [Nonempty T.V] in
theorem supplyG {I' J'} {S : Sys T} {acc ev Q κ} (Y : S.Twin acc ev Q κ) (d : ∀ c, S.isApp c → S.parse c = none)
    (blocks : Γ → List (Node T)) (lose : Γ → (T.C → Option T.V) → Prop)
    (h : I → J) (z : J) (f : Γ → List (Row T) → List I) (h' : I' → J') (z' : J') (f' : Γ → List (Row T) → List I')
    (A : ∀ B γ ts, S.Const B → S.Graph B (blocks γ) ts → S.Clean B → ¬ Break h z (f γ ts) → ¬ Break h' z' (f' γ ts) →
      ¬ lose γ B)
    {P : P T Γ} {D0} (K : S.Keys D0) (fr : Free ev D0) (hb : S.Upto ev P D0 Q) :
    prr P D0 (fun γ E => (∀ u ∈ blocks γ, acc E u) ∧ lose γ (get E)) ≤
      κ + prr P D0 (fun γ E => Break h z (f γ (S.gr E Q (blocks γ)))) +
        prr P D0 (fun γ E => Break h' z' (f' γ (S.gr E Q (blocks γ)))) := by
  rw [add_assoc]
  refine (prr_or (G := fun γ E => Break h z (f γ (S.gr E Q (blocks γ))) ∨ Break h' z' (f' γ (S.gr E Q (blocks γ))))
    fun γ E x a => ?_).trans (add_le_add (prr_le_pr.trans (Y.rare _ _ _ fr hb)) (prr_or fun _ _ _ => id))
  by_contra n
  simp only [not_or, not_not] at n
  have k := K.ends x
  exact A _ γ _ (k.const n.1.1) (Y.graph _ _ _ k n.1.1 a.1 n.1.2).1 (clean d (n.1.1.mono Y.yields.1)) n.2.1 n.2.2 a.2

theorem authority (su : Sec → P T (Pub × St)) (dv : St → Rq → P T (An × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} (Y : ∀ b, (S b).Twin (acc b) (ev b) Q κ) (av : ∀ b s r, (S b).Avoids (dv s r))
    (blocks : Γ → List (Node T)) (lose : Pub → Γ × List (Rq × An) → L T → Prop)
    (brk : Pub → Γ × List (Rq × An) → L T → Prop) (fg : Pub → Γ × List (Rq × An) → List (Row T) → Fg)
    (win : Pub → Fg × List (Rq × An) → L T → Prop)
    (HA : ∀ b x E, (S b).Keys E → Free (ev b) E → (S b).Graph (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) →
      (∀ u ∈ blocks x.1, acc b E u) → lose b x E → brk b x E ∨ win b (fg b x ((S b).gr E Q (blocks x.1)), x.2) E)
    (A : Pub → Game T.C T.V Rq An Γ) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Upto (ev o.1) ((A o.1).play dv o.2 []) D Q) :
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
    · exact .inr ((HA _ γ E (K.ends y) n.1 ((Y _).graph _ _ _ (K.ends y) n.1 a.1 n.2).1 a.1 a.2).imp_right fun w => ⟨n.1, w⟩)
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
    simpa only [v.gr (f.mono (Y _).yields.1)] using w
theorem game_or (su : Sec → P T (Pub × St)) (dv : St → Rq → P T (An × St)) (A : Pub → Game T.C T.V Rq An Γ)
    {E F G H : Pub → Γ × List (Rq × An) → L T → Prop} (h : ∀ b x D, E b x D → F b x D ∨ G b x D ∨ H b x D) :
    game su dv A E ≤ game su dv A F + game su dv A G + game su dv A H := by
  rw [← zero_add (game su dv A F)]
  refine setup_le su le_rfl fun s o D _ => ?_
  rw [zero_add, add_assoc]
  exact (prr_or fun x D _ => h _ x D).trans (add_le_add le_rfl (prr_or fun _ _ _ => id))
omit [Nonempty T.V] [Nonempty Sec] in
theorem game_zero (su : Sec → P T (Pub × St)) (dv : St → Rq → P T (An × St)) (A : Pub → Game T.C T.V Rq An Γ)
    {E : Pub → Γ × List (Rq × An) → L T → Prop} (h : ∀ b x D, ¬ E b x D) : game su dv A E = 0 := by
  have : ∀ s, ex (fun (r : Option (Pub × St)) _ => r.elim (0 : ℝ) fun _ => 0) (su s) [] = 0 := fun s =>
    (ex_congr fun r _ _ => by cases r <;> rfl).trans ex_zero
  simp [game, setup, prr, ex_zero, this, h]
theorem signed (su : Sec → P T (Pub × St)) (dv : St → T.Root → P T (Sg × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ}
    (Y : ∀ b, (S b).Twin (acc b) (ev b) Q κ) (av : ∀ b s r, (S b).Avoids (dv s r))
    (blocks : Γ → List (Node T)) (A : Pub → Game T.C T.V T.Root Sg Γ) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Upto (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) ≤
      κ + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) := by
  intro F
  have := authority su dv S V0 Y av blocks (fun b x E => ¬ ((S b).Keys E ∧ Free (ev b) E ∧
      (Z b).End (S b) (get E) (blocks x.1) ((S b).gr E Q (blocks x.1)) (x.2.map (·.1)))) (fun _ _ _ => False)
    (fun b x ts => (Z b).first ts (x.2.map (·.1)))
    (fun b x E => (Z b).Forge x (get E) ∨ Free (ev b) E ∧ (Z b).Second x.1 (get E)) (fun b x E k fr ds _ l => .inr ?_) A h0 hb
  · rw [game_zero su dv A fun _ _ _ => not_false, add_zero] at this
    have t := game_or su dv F (H := fun _ _ _ => False) fun b x E (h : (Z b).Forge x (get E) ∨ Free (ev b) E ∧
      (Z b).Second x.1 (get E)) => h.imp_right .inl
    rw [game_zero su dv F fun _ _ _ => not_false] at t
    linarith
  refine (Signed.forged (pl b) (k.const fr) ds.1 (by_contra fun n => l ⟨k, fr, ds, fun t m => ?_⟩)).imp_right fun s => ⟨fr, s⟩
  have := Signed.node (pl b) ds.1 m
  cases e : (Z b).br t.id t.W with
  | none => simp only [e] at this; exact .inl this
  | some y =>
    simp only [e] at this
    exact .inr ⟨this.1, by_contra fun u => n (List.findSome?_isSome_iff.2 ⟨t, m, by rw [if_neg u, e]; rfl⟩)⟩
end Sys
end LazyTwins
