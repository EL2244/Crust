import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
import Ml87.Glaze.Moulin.Proof.Engine.RedrawMateShow
-- A copy of `Moulin.Proof.Engine.RedrawMate`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ : Rules G} {s : Crs G} {u u' : Secrets}

variable {t : Task G} {j : Party G}

theorem nth_diff {n : ℕ} {ι K : Type} [AddGroup K] (a b : Fin n → ι → K) (e : ℕ) (p : ι) :
    nth (a - b) e p = nth a e p - nth b e p := by
  unfold nth; split <;> simp
theorem shift_neg (t : Task G) : shift ρ u' u t = -shift ρ u u' t := by
  funext o
  simp only [shift, Pi.neg_apply]
  cases t.to with
  | none => simp
  | some r =>
    have e : (Sum.elim (u.1 - u'.1) 0 : Var → Fq) = 0 - Sum.elim (u'.1 - u.1) 0 := by
      funext v; cases v <;> simp
    rw [Option.elim_some, Option.elim_some, e]
    refine Prod.ext (funext fun p => ?_) (funext fun l => ?_)
    · simp only [Prod.fst_neg, Pi.neg_apply, on_sub, on_zero, nth_diff, mul_sub, sum_sub_distrib]; ring
    · simp only [Prod.snd_neg, Pi.neg_apply, nth_diff, mul_sub, sum_sub_distrib]; ring
theorem Static.symm (h : Static ρ u u' t) : Static ρ u' u t :=
  ⟨fun p c hp => (h.1 p c hp).symm, fun c hc => by rw [shift_neg, Pi.neg_apply, h.2 c hc, neg_zero]⟩
theorem Agrees.symm {κ : Kept G} (h : Agrees ρ u u' t j κ) : Agrees ρ u' u t j κ := by
  refine ⟨fun hj => ?_, fun hj => ⟨(h.2 hj).1.symm, fun y hy => ((h.2 hj).2 y hy).symm⟩⟩
  have := said_add' κ.h.g (shift ρ u u' t (some j)) (shift ρ u' u t (some j))
  rw [h.1 hj, zero_add] at this
  rw [← this, shift_neg (u := u) (u' := u'), Pi.neg_apply, add_neg_cancel]
  funext l; simp [said]
theorem seals_shift {D : Scene G} (ht : D.t = t) (hL : D.L = ρ.lay t) (σ : Var → Fq) :
    D.dealing j (σ + Sum.elim (u'.1 - u.1) 0) u'.2 = D.dealing j σ u.2 + shift ρ u u' t := by
  funext o
  rw [Pi.add_apply]
  unfold Scene.dealing shift Scene.share
  rw [ht, hL]
  cases t.to with
  | none => rw [Option.elim_none, Option.elim_none, Option.elim_none, add_zero]
  | some r =>
    rw [Option.elim_some, Option.elim_some, Option.elim_some]
    refine Prod.ext (funext fun p => ?_) (funext fun l => ?_)
    · simp only [Prod.fst_add, Pi.add_apply, on_add, nth_diff, mul_sub, sum_sub_distrib]; ring
    · simp only [Prod.snd_add, Pi.add_apply, nth_diff, mul_sub, sum_sub_distrib]; ring
theorem mates_of {p p' : Steps G (Kept G)} (h : Tw (if (honest t.old).head? = some j then shift ρ u u' t else 0)
    (shift ρ u u' t (some j)) (Fails ρ u u' t j) (fun o o' => o' = o.map (move ρ u u' t j) ∧ ∀ κ ∈ o, Agrees ρ u u' t j κ)
    p p') : Mates ρ u u' t j p p' := h nofun ⟨rfl, nofun⟩

variable {Δ : Points G} {δ : Dealt} {N : Option (Kept G) → Prop} {W : Option (Kept G) → Option (Kept G) → Prop}
theorem gives_back (A : Front G) (x m mw me c) : Gives A.kept (A.back j x m mw me c) := by
  unfold Front.back
  iterate 7 refine .bind _ fun _ => ?_
  exact .bind _ fun _ => .pure _
theorem tw_back (A : Front G) (κ : Kept G) (x m mw me) (h : W (some A.kept) (some κ)) :
    Tw Δ δ N W (A.back j x m mw me toss) ({ A with kept := κ }.back j x m mw me toss) := by
  unfold Front.back
  refine tw_same (quiet_run_guard _) fun _ => ?_
  iterate 2 refine tw_same (quiet_run_lift (.family fun _ => .family fun _ => .elt _ (by first | exact .cube _ | exact .draw _))) fun _ => ?_
  refine tw_fly _ _ _ (alike_self fun h => by cases h) fun _ _ _ => ?_
  refine tw_same quiet_toss fun _ => tw_opening (e := .three) (by simp) _ fun _ => ?_
  exact tw_same (quiet_run_guard _) fun _ => tw_finish _ _ _ _ _ _ (tw_pure h)
theorem mates_member (ht : (ρ.lay t).Fits t) (hj : (honest t.old).head? ≠ some j) (x : FirstDraws G) :
    Mates ρ u u' t j ((scene ρ s t).party j x) ((scene ρ s t).party j x) := by
  refine mates_of ?_
  rw [if_neg hj]
  simp only [Scene.party, Scene.front, bind_assoc]
  refine tw_fly _ _ _ (alike_self fun _ => rfl) fun r1 _ _ => ?_
  dsimp only
  refine tw_same (quiet_run_lift (.family fun _ => .family fun _ => .elt _ (.draw _))) fun ga => ?_
  refine tw_same quiet_toss fun c1 => tw_fly _ _ _ (alike_self fun _ => rfl) fun r2 g hg => ?_
  obtain rfl := hg rfl
  dsimp only
  refine tw_same (quiet_run_guard _) fun _ => tw_same (quiet_run_lift (.unif _)) fun held => ?_
  refine tw_same (quiet_run_lift (.family fun _ => .elt _ (.draw _))) fun pm => tw_products _ _ _ _ fun r3 g3 => ?_
  dsimp only
  conv => arg 6; rw [← add_zero (Sum.elim _ _ : Var → Fq)]
  refine tw_middle _ j ht _ 0 _ _ _ r3 g3 (fun out h seen c hb => ?_) fun z hz b hb κ hκ hA => ?_
  · simp only [pure_bind]
    refine tw_same (quiet_run_lift (.secrets _ _)) fun y => tw_back _ _ _ _ _ _ ⟨?_, fun κ hκ => ?_⟩
    · simp only [Option.map, move, if_neg hj]
    · cases hκ
      exact ⟨fun hn => by_contra fun h0 => hb (.inr ⟨hn, h0⟩), fun h => absurd h hj⟩
  · cases hκ
    have : b = z.1 := by
      simp only [pure_bind] at hb
      rcases hb with hb | hb <;> exact Gives.bind _ (fun y => gives_back _ _ _ _ _ _) b hb
    subst this
    rcases hz with ⟨y, -, h0⟩ | ⟨hn, h0⟩
    exacts [h0 (on_zero _), h0 (hA.1 hn)]
theorem twin_idle {β : Type} {L : β → Prop} {T : β → β → Prop} : ∀ (n : ℕ) {f f' : (Fin n → Got G) → PartyProg G β},
    (∀ v v', Twin Δ δ L L T (f v) (f' v')) → Twin Δ δ L L T (each n (fun _ => Coin.call (Port.send {})) >>= f)
      (each n (fun _ => Coin.call (Port.send {})) >>= f')
  | 0, _, _, h => h _ _
  | n + 1, _, _, h => by
    simp only [each, bind_assoc, pure_bind]
    exact .fly (alike_self fun h => by cases h) fun _ _ _ => twin_idle n fun _ _ => h _ _
theorem tw_idle (n : ℕ) {f f' : (Fin n → Got G) → Steps G (Kept G)} (h : ∀ v v', Tw Δ δ N W (f v) (f' v')) :
    Tw Δ δ N W (OptionT.lift (each n fun _ => (Coin.call (Port.send {}) : PartyProg G _)) >>= f)
      (OptionT.lift (each n fun _ => (Coin.call (Port.send {}) : PartyProg G _)) >>= f') := fun hN hW => by
  simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind, Option.elim_some]
  exact twin_idle n fun v v' => h v v' hN hW
theorem mates_newcomer (hj : (honest t.old).head? ≠ some j) (hn : j ∈ t.new) (r : ℕ) :
    Mates ρ u u' t j (newcomer j r) (newcomer j r) := by
  refine mates_of ?_
  rw [if_neg hj]
  unfold newcomer
  refine tw_call (alike_self fun _ => rfl) fun _ _ _ => tw_call (alike_self fun _ => rfl) fun r2 g hg => ?_
  obtain rfl := hg rfl
  refine tw_call (alike_self fun _ => rfl) fun r4 _ _ => ?_
  by_cases h0 : said r4.g (shift ρ u u' t (some j)) = 0
  · dsimp only
    rw [said_add', h0, add_zero]
    refine tw_call (alike_self fun _ => rfl) fun r5 _ _ => ?_
    refine tw_same (quiet_run_guard _) fun _ => tw_idle 5 fun _ _ => tw_pure ⟨?_, fun κ hκ => ?_⟩
    · simp only [Option.map, move, if_neg hj, add_zero]
    · cases hκ
      exact ⟨fun _ => h0, fun h => absurd h hj⟩
  · refine tw_apart (fun b hb κ hκ hA => ?_) fun b hb κ hκ hA => ?_ <;> cases hκ
    all_goals
      obtain ⟨_, -, hb⟩ := leaf_some hb; obtain ⟨_, -, hb⟩ := leaf_some hb; obtain ⟨_, -, hb⟩ := leaf_some hb
      cases leaf_some_pure hb
      exact h0 (hA.1 hn)

theorem gives_closing (D : Scene G) (a m res R D3 c3 lf ko pr sums N' lane) (κ : Kept G) :
    Gives κ (closing D j a m res R D3 c3 lf ko pr sums N' lane κ) := by
  unfold closing
  iterate 7 refine .bind _ fun _ => ?_
  exact .bind _ fun _ => .pure _
theorem tw_closing (D : Scene G) (a m res R D3 c3 lf ko pr sums N') {lane lane'} {κ κ' : Kept G} (hl : lane' = lane)
    (h : W (some κ) (some κ')) : Tw Δ δ N W (closing D j a m res R D3 c3 lf ko pr sums N' lane κ)
      (closing D j a m res R D3 c3 lf ko pr sums N' lane' κ') := by
  subst hl
  unfold closing
  refine tw_same (quiet_hintℤ' _ _ _ _) fun _ => tw_same (quiet_hint' _ _ _ _ _) fun _ => ?_
  refine tw_same (quiet_times _ _ _) fun _ => tw_same (quiet_times _ _ _) fun _ => ?_
  refine tw_same (quiet_hint' _ _ _ _ _) fun _ => tw_fly _ _ _ (alike_self fun h => by cases h) fun _ _ _ => ?_
  exact tw_opening (e := .three) (by simp) _ fun _ => tw_finish _ _ _ _ _ _ (tw_pure h)
theorem values_veil (D : Scene G) (z : Spot → Fq) (R : Slot G → O) :
    D.values (Sum.elim (fun v => z v - cell (R (.ph v.1)) v.2) 0) R = D.L.exact z := by
  have e (σ : Var → Fq) : D.values σ R = D.L.exact fun x => σ (.inl x) + cell (R (.ph x.1)) x.2 := rfl
  rw [e]
  exact congrArg _ (funext fun x => by rw [Sum.elim_inl, sub_add_cancel])
theorem mixed_congr (D : Scene G) {val val' : Var → Fq} (h : ∀ p c, D.L.Shown D.t p c → val (.inr (p, c)) = val' (.inr (p, c)))
    (held) : mixed D val held = mixed D val' held := by
  funext p
  refine congrArg uncell (funext fun c => ?_)
  split
  · exact h p c ‹_›
  · rfl
theorem exact_inl' (L : Layout G) (z : Spot → Fq) (v : Spot) : L.exact z (.inl v) = z v := rfl
theorem fresh_shift (a : Spot → Fq) : (Sum.elim (fun v => u'.1 v - a v) 0 : Var → Fq) =
    Sum.elim (fun v => u.1 v - a v) 0 + Sum.elim (u'.1 - u.1) 0 := by
  funext v
  rw [Pi.add_apply]
  cases v with
  | inl v => rw [Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, Pi.sub_apply]; ring
  | inr z => rw [Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, Pi.zero_apply, add_zero]
theorem elim_shift (L : Layout G) (a : Spot → Fq) (b c : Fin 192 × Cell → Fq) :
    (Sum.elim ((Sum.elim (fun v => u'.1 v - a v) 0 : Var → Fq) ∘ .inl) fun z => L.exact u'.1 (.inr z) - b z + c z : Var → Fq) =
      Sum.elim ((Sum.elim (fun v => u.1 v - a v) 0 : Var → Fq) ∘ .inl) (fun z => L.exact u.1 (.inr z) - b z + c z) +
        (L.exact u'.1 - L.exact u.1) := by
  funext v
  rw [Pi.add_apply, Pi.sub_apply]
  cases v with
  | inl v => iterate 2 rw [Sum.elim_inl, Function.comp_apply, Sum.elim_inl, exact_inl']
             ring
  | inr z => rw [Sum.elim_inr, Sum.elim_inr]; ring
theorem lane_shift (L : Layout G) (a : Spot → Fq) {f : Form} (h : f.on (L.exact u'.1 - L.exact u.1) = 0) :
    f.on (Sum.elim ((Sum.elim (fun v => u'.1 v - a v) 0 : Var → Fq) ∘ .inl) (L.exact u'.1 ∘ .inr)) =
      f.on (Sum.elim ((Sum.elim (fun v => u.1 v - a v) 0 : Var → Fq) ∘ .inl) (L.exact u.1 ∘ .inr)) := by
  rw [← add_zero (f.on (Sum.elim ((Sum.elim (fun v => u.1 v - a v) 0 : Var → Fq) ∘ .inl) _)), ← h, ← on_add]
  refine congrArg _ (funext fun v => ?_)
  rw [Pi.add_apply, Pi.sub_apply]
  cases v with
  | inl v => iterate 2 rw [Sum.elim_inl, Function.comp_apply, Sum.elim_inl, exact_inl']
             ring
  | inr z => rw [Sum.elim_inr, Sum.elim_inr, Function.comp_apply, Function.comp_apply]; ring
theorem tw_second (ht : (ρ.lay t).Fits t) (hj : (honest t.old).head? = some j) (hs : Static ρ u u' t) {D : Scene G} (h1 : D.t = t)
    (h2 : D.L = ρ.lay t) {pad : O} (a m res R) : Tw (shift ρ u u' t) (shift ρ u u' t (some j)) (Fails ρ u u' t j)
      (fun o o' => o' = o.map (move ρ u u' t j) ∧ ∀ κ ∈ o, Agrees ρ u u' t j κ)
      (second D j a m res R pad (Sum.elim (fun v => u.1 v - cell (R (.ph v.1)) v.2) 0) u.2)
      (second D j a m res R pad (Sum.elim (fun v => u'.1 v - cell (R (.ph v.1)) v.2) 0) u'.2) := by
  subst h1
  have hε (p c) (hp : D.L.Shown D.t p c) : D.L.exact u.1 (.inr (p, c)) = D.L.exact u'.1 (.inr (p, c)) := by
    rw [h2] at hp ⊢; exact hs.1 p c hp
  unfold second
  simp only [values_veil]
  refine tw_same quiet_toss fun c3 => tw_same (quiet_hint' _ _ _ _ _) fun lf => tw_same quiet_toss fun c1 => ?_
  refine tw_fly _ _ _ ?_ fun r2 g hg => ?_
  · unfold Alike
    rw [if_pos rfl, fresh_shift (u := u) (u' := u'), seals_shift rfl h2]
  obtain rfl := hg rfl
  refine tw_same (quiet_run_guard _) fun _ => ?_
  iterate 3 refine tw_same (quiet_hintℤ' _ _ _ _) fun _ => ?_
  refine tw_same (quiet_hint' _ _ _ _ _) fun hp => tw_same (quiet_run_lift (.unif _)) fun held => ?_
  have hm (D' : Scene G) (e1 : D'.L = D.L) (e2 : D'.t = D.t) : mixed D' (D.L.exact u'.1) = mixed D' (D.L.exact u.1) :=
    funext (mixed_congr D' fun p c hp => (hε p c (e1 ▸ e2 ▸ hp)).symm)
  dsimp only [took]
  rw [hm _ ?a ?b]
  case a => rfl
  case b => rfl
  refine tw_products _ _ _ _ fun r3 g3 => ?_
  dsimp only
  rw [elim_shift (u := u) (u' := u')]
  refine tw_middle _ j (by exact h2 ▸ ht) _ _ _ _ _ r3 g3 (fun out h seen c hb => ?_) fun z hz b hb κ hκ hA => ?_
  · have h0 : ∀ y ∈ seen, y.1.on (D.L.exact u'.1 - D.L.exact u.1) = 0 := fun y hy => by_contra fun h => hb (.inl ⟨y, hy, h⟩)
    dsimp only
    refine tw_closing _ _ _ _ _ _ _ _ _ _ _ _ (funext fun l => lane_shift D.L _ (lane_on _ (fun p c hp => ?_) h0 l))
      ⟨?_, fun κ hκ => ?_⟩
    · rw [Pi.sub_apply, hε p c hp, sub_self]
    · rw [Option.map_some, move, if_pos hj, if_pos hj, h2]
    · cases hκ
      refine ⟨fun hn => by_contra fun h0 => hb (.inr ⟨hn, h0⟩), fun _ => ⟨hs, fun y hy => ?_⟩⟩
      rw [← h2]
      exact (sub_eq_zero.1 ((on_sub _ _ _).symm.trans (h0 y hy))).symm
  · cases hκ
    have : b = z.1 := by rcases hb with hb | hb <;> exact gives_closing _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hb
    subst this
    rcases hz with ⟨y, hy, h0⟩ | ⟨hn, h0⟩
    · exact h0 ((on_sub _ _ _).trans (sub_eq_zero.2 (h2 ▸ ((hA.2 hj).2 y hy).symm)))
    · exact h0 (hA.1 hn)
attribute [local irreducible] Quiet lists in
theorem mates_veil (ht : (ρ.lay t).Fits t) (hj : (honest t.old).head? = some j) (hs : Static ρ u u' t) (x : FirstDraws G) :
    Mates ρ u u' t j (veil u (scene ρ s t) j x) (veil u' (scene ρ s t) j x) := by
  refine mates_of ?_
  rw [if_pos hj]
  unfold veil rear
  refine tw_same (quiet_run_lift .flat) fun y => ?_
  refine tw_same (quiet_lists' (G := G)) fun a => ?_
  refine tw_fly _ _ _ (alike_self fun h => by cases h) fun r1 _ _ => ?_
  dsimp only
  cases r1.rest with
  | none => exact tw_failure
  | some keys =>
    refine tw_same (quiet_run_guard _) fun _ => ?_
    exact tw_second ht hj hs (by rfl) (by rfl) _ _ _ _
end Moulin.Engine.Redraw
