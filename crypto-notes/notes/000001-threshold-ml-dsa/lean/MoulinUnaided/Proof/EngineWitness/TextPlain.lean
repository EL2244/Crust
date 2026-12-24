import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Placing.Run
import MoulinUnaided.Whole.Steps
import MoulinUnaided.Witness.EngineRun
open Moulin.Engine
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names
open Moulin.Engine (Task Form Cell Heard Layout OnePolynomial)
open MoulinUnaided.Engine.Witness (Plain All Runs)
variable {G : Engine.Setup} {P : Placing} {k : MoulinUnaided.Layout.Kind}

def weightAt (v : Var) : Form →ₗ[Fp] Fp := ⟨⟨fun f => f.1 v, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem weight_one {u v} (h : v ≠ u) : weightAt v (one u) = 0 := Pi.single_eq_of_ne h _
theorem at_sign (hP : P.Ok k) {s : Sign} (hs : s.Uses k) {p : Pr} (hp : p.Uses k) (e : P.at k p = P.at k (.sign s)) :
    p = .sign s := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨a1, a2⟩ := hP.paired p hp
  obtain ⟨-, b2⟩ := hP.paired (.sign s) ⟨hs, hs⟩
  rw [e1, b2] at a2
  obtain ⟨c1, c2⟩ := Prod.mk.inj (Option.some.inj a2)
  have d1 : (p.sides k).1 = .sign s := hP.apart hp.1 hs (Prod.ext c1.symm e2)
  have d2 : (p.sides k).2 = .sign s := hP.apart hp.2 hs (Prod.ext c2.symm (a1.symm.trans e2))
  cases p <;> first | exact congrArg _ (Name.sign.inj d1) | cases d2
theorem told_clear (hP : P.Ok k) {V : View} (hk : V.k = k) {x : Lab} (hx : V.Shows x) {s : Sign} (hs : s.Uses k) :
    (P.form k (V.told x)).1 (.inr (P.at k (.sign s))) = 0 := by
  let φ := weightAt (.inr (P.at k (.sign s))) ∘ₗ P.form k
  have hc (y) : φ (atom (.cell y)) = 0 := by
    rw [LinearMap.comp_apply, Placing.form, lift_atom]; dsimp only
    split_ifs
    exacts [weight_one nofun, map_zero _]
  refine Near.told (φ := φ) (φ' := 0) (s := V.sh) ⟨fun _ _ => rfl, ?_, fun y _ => hc y, fun p hp _ _ => ?_⟩ hx le_rfl
    fun m _ => hc _
  · rw [LinearMap.comp_apply, Placing.form, lift_one]; rfl
  · rw [LinearMap.comp_apply, Placing.form, prod, lift_atom]; dsimp only
    split_ifs with hu
    exacts [weight_one fun e => hp s (at_sign hP hs hu (Sum.inr.inj e).symm), map_zero _]
theorem all_steps {ok : Form → Prop} (h : ∀ V : View, V.k = k → ∀ x, V.Shows x → ok (P.form k (V.told x))) (dst) :
    ∀ f n (V : View), V.k = k → All ok (steps P dst f n V : Rounds G _)
  | 0, _, _, _ => trivial
  | f + 1, n, V, hk => ⟨fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [hk]; exact h V hk x (mem_order.1 hx).1, fun h' => by
      dsimp only
      split_ifs
      exacts [all_steps h dst f _ _ hk, trivial]⟩
theorem runs_steps (dst) : ∀ f n (V : View), Runs (steps P dst f n V : Rounds G _) f
  | 0, _, _ => fun _ => rfl
  | f + 1, n, V => ⟨f.succ_pos, fun h' => by
      dsimp only
      split_ifs
      exacts [runs_steps dst f _ _, nofun]⟩

theorem head_least {α β : Type} [LinearOrder β] {f : α → β} {l : List α} (hl : l.Pairwise fun x y => f x ≤ f y) {a : α}
    (ha : a ∈ l) (h : ∀ b ∈ l, f b ≤ f a → b = a) : ∃ l', l = a :: l' := by
  rcases l with _ | ⟨b, l⟩
  · cases ha
  · rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨l, rfl⟩
    · exact ⟨l, by rw [h b List.mem_cons_self ((List.pairwise_cons.1 hl).1 a ha')]⟩
theorem front_least {α β : Type} [LinearOrder β] {f : α → β} : ∀ {n : ℕ} (y : Fin n → α), Function.Injective y → ∀ {l : List α},
    (l.Pairwise fun x y => f x ≤ f y) → l.Nodup → (∀ i, y i ∈ l) → (∀ i, ∀ b ∈ l, f b ≤ f (y i) → ∃ i' ≤ i, b = y i') →
    ∃ l', l = List.ofFn y ++ l'
  | 0, _, _, l, _, _, _, _ => ⟨l, rfl⟩
  | n + 1, y, hy, l, hs, hn, hm, low => by
    obtain ⟨l₀, rfl⟩ := head_least hs (hm 0) fun b hb h => by obtain ⟨i, h', rfl⟩ := low 0 b hb h; rw [Fin.le_zero_iff.1 h']
    obtain ⟨l', e⟩ := front_least (fun i => y i.succ) (hy.comp (Fin.succ_injective n)) hs.of_cons hn.of_cons
      (fun i => (List.mem_cons.1 (hm i.succ)).resolve_left fun e => Fin.succ_ne_zero i (hy e)) fun i b hb h => by
        obtain ⟨i', h', rfl⟩ := low i.succ b (List.mem_cons_of_mem _ hb) h
        rcases i'.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
        exacts [absurd hb (List.nodup_cons.1 hn).1, ⟨j, Fin.succ_le_succ_iff.1 h', rfl⟩]
    exact ⟨l', by rw [List.ofFn_succ, List.cons_append, ← e]⟩
theorem later_item {V : View} (hk : V.k = .reshare) {x : Lab} (hx : V.Shows x) (h4 : x.round V.k = 4) :
    (∃ l, x = .Y l) ∨ ∃ a r, x.place P V.k = (a + 1) :: r := by
  have nb {b} : ¬ Kind.reshare.Block b := fun ⟨_, e, _⟩ => nomatch e
  rcases x with m | c | _ | l | _ | _
  · obtain ⟨hu, -⟩ := hx
    rw [hk] at hu h4 ⊢
    refine .inr ?_
    rcases m with _ | ⟨r, i⟩ | (_ | ⟨c, r, j, t⟩ | _ | _) | (_ | _) | (_ | _) | _ | _ | _
    · exact ⟨0, _, by simp only [Lab.place, Kind.Deals, or_true, if_true]; rfl⟩
    · cases r <;> simp only [Lab.round, Mask.round, RowId.at, Lab.place, reduceCtorEq, if_true, if_false] at h4 ⊢
      all_goals first | exact ⟨_, _, rfl⟩ | exact (nb hu).elim | (split_ifs at h4 ⊢ <;> first | omega | exact ⟨_, _, rfl⟩) | omega
    · exact ⟨6, _, by simp only [Lab.place, reduceCtorEq, if_false]; rfl⟩
    · rcases c with _ | (_ | _) | _ <;> simp only [Lab.round, Mask.round, Cmp.at] at h4 <;> omega
    · exact (nb hu.1).elim
    all_goals exact ⟨_, _, rfl⟩
  · cases h4
  · cases h4
  · exact .inl ⟨l, rfl⟩
  · cases h4
  · cases h4
theorem order_hand {V : View} (hk : V.k = .reshare) : ∃ l, V.order P 4 = List.ofFn Lab.Y ++ l := by
  have hs : (V.order P 4).Pairwise fun x y => x.place P V.k ≤ y.place P V.k := by
    unfold View.order
    refine List.Pairwise.imp of_decide_eq_true (List.pairwise_mergeSort ?_ ?_ _)
    · exact fun a b c h h' => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h'))
    · intro a b
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact le_total _ _
  have hn := nodup_order (P := P) (V := V) (n := 4)
  have hY (l) : Lab.Y l ∈ V.order P 4 := mem_order.2 ⟨by show V.k.Deals; rw [hk]; exact .inr rfl, rfl⟩
  have low (l : Fin 6) (b) (hb : b ∈ V.order P 4) (h : b.place P V.k ≤ (Lab.Y l).place P V.k) : ∃ l' ≤ l, b = .Y l' := by
    obtain ⟨l', rfl⟩ | ⟨a, r, e⟩ := later_item (P := P) hk (mem_order.1 hb).1 (mem_order.1 hb).2
    · exact ⟨l', not_lt.1 fun c => absurd h (not_le.2 (List.Lex.cons (List.Lex.rel c))), rfl⟩
    · rw [e] at h; exact absurd h (not_le.2 (List.Lex.rel a.succ_pos))
  exact front_least Lab.Y (fun _ _ h => Lab.Y.inj h) hs hn hY low
theorem told_Y {t : Engine.Task G} (ht : t.Ok) (r dst) {g : Engine.Coin} (val : Var → Fp)
    {V : View} (hk : V.k = kindOf t) (hg : V.g = fun l p => g l (spotNo p)) (l) :
    onL val (P.form (kindOf t) (V.told (.Y l))) = Engine.said g
      (fun p => (base (P.layout (kindOf t) r dst : Layout G) t p).on val, 0) l := by
  have b (p) : onL val (P.form (kindOf t) (V.base (p.map spotAt id))) =
      (base (P.layout (kindOf t) r dst : Layout G) t p).on val := by
    rw [View.base, Placing.form, lift_atom, hk]; dsimp only
    rw [if_pos (show Name.Uses _ ((kindOf t).base _) from base_uses ht _)]
    exact add_zero _
  have e : V.told (.Y l) = V.base (.inr l) + ∑ p, V.g l p • V.base (.inl p) := rfl
  have c := b (.inr l)
  rw [Sum.map_inr, id] at c
  rw [e, map_add, map_add, map_sum, map_sum, hg, c]
  rw [Engine.said]
  dsimp only
  rw [add_right_inj]
  refine Fintype.sum_bijective spotNo ⟨spotNo_inj, fun i => ⟨_, spotNo_at i⟩⟩ _ _ fun p => ?_
  have c := b (.inl (spotNo p))
  rw [Sum.map_inl, spotAt_no] at c
  rw [map_smul, map_smul, c, smul_eq_mul]
theorem vec_six {α : Type} (f : Fin 6 → α) (g : α → Fp) (L : List α) (l : Fin 6) :
    vec ((List.ofFn f ++ L).map g) l = g (f l) := by fin_cases l <;> rfl
theorem onL_apply (val) (f : Form) : onL val f = f.on val + f.2 := rfl
theorem run_eq (r dst cells g) : (P.layout k r dst : Layout G).run cells g =
    if (P.view k r cells g).Squares then steps P dst (k.last - 3) 4 (P.view k r cells g) else .done none := rfl
theorem steps_succ (dst f n) (V : View) : ∃ c, (steps P dst (f + 1) n V : Rounds G _) =
    .step false (n = 4 && dst.isSome) ((V.order P n).map (P.form V.k ∘ V.told)) c := ⟨_, rfl⟩
theorem plain {t : Engine.Task G} (ht : t.Ok) (hP : P.Ok (kindOf t)) (r) :
    Plain t (P.layout (kindOf t) r t.to) ((kindOf t).last - 3) := by
  refine ⟨fun cells g => ?_, ⟨by cases kindOf t <;> simp [Kind.last], fun cells g => ?_⟩, fun hN => ?_⟩
  · rw [run_eq]
    split_ifs
    · exact all_steps (fun V hk x hx p c ⟨s, hs, e⟩ => e ▸ told_clear hP hk hx hs) _ _ _ _ rfl
    · trivial
  · rw [run_eq]
    split_ifs
    exacts [runs_steps _ _ _ _, fun h => nomatch h]
  have hk : kindOf t = .reshare := by
    unfold kindOf
    cases e : t.kind <;> simp [Task.new, Task.old,
      Task.to, e] at hN ⊢
  have h2 : (kindOf t).last - 3 = 1 + 1 := by rw [hk]; rfl
  refine ⟨h2, fun cells g a b v c e val l => ?_⟩
  obtain ⟨L, hL⟩ := order_hand (P := P) (V := P.view (kindOf t) r cells g) hk
  obtain ⟨c', hc⟩ := steps_succ (G := G) (P := P) t.to 1 4 (P.view (kindOf t) r cells g)
  rw [run_eq, h2, hc, hL] at e
  split_ifs at e
  rw [← (Rounds.step.inj e).2.2.1, List.map_map, vec_six Lab.Y, comp_apply, comp_apply, ← onL_apply]
  exact told_Y (V := P.view (kindOf t) r cells g) ht r t.to val rfl rfl l
end Moulin.Proof.Wit
