import Ml87.Glaze.Centred.Proof.Plants.MasksEarly
-- A copy of `Glaze.Centred.Proof.Plants.Masks` at the constants of ML-DSA-87.
/-! # The honest openings may be drawn at the first opening -/
noncomputable section
namespace Glaze.Game.Generated.Plants
namespace Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {X : Fin R → Full Γ}
variable {test : ℕ → Pair → Prop} {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}

variable (C) in
/-- The states differ in parts at corrupt places and in cells of masks, and a name has no such cell before its first opening. -/
def Loose (s t : State π D R R₀) : Prop := ∃ S P W, s = (put S P t.1, (t.2.1.1, patch W t.2.1.2), t.2.2) ∧ Match C P t.1.parts ∧
  ∀ sid, t.1.echo sid = none → ∀ y, W (.cell sid y) = none
theorem inside_fresh {σ} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {m : Mach π D R} {r : Run π Γ.ρ} {b T W s}
    (sid : ∀ l ∉ C, (b.sec (l, (m.owner (r.sid, l)).getD 0)).sid = some r.sid) (new : ∀ y, W (.cell r.sid y) = none) (F) (g : _ → ℝ≥0∞)
    (e : ∀ w W', (∀ sid' ≠ r.sid, ∀ y, W' (.cell sid' y) = W (.cell sid' y)) → F (fun p => if Inside C p then w p else 0, (b, patch W' T), s) ≤ g w) :
    val (world C 5 z u H) early₁ (masksOf C (Inside C) r m) F ((b, patch W T), s) ≤ mean (Common.unif (Party Γ.ρ × Party Γ.ρ → Residue)) g := by
  let f := Fintype.equivFin (Party Γ.ρ × Party Γ.ρ)
  rw [masksOf, across, val_map, ← mean_unif_congr (Equiv.arrowCongr f.symm (Equiv.refl Residue)), unif_pi]
  refine each_fresh (P := fun x => Inside C (f.symm x)) (fun x h => ⟨by simpa using ⟨h.2.1, h.2.2.1⟩, sid _ h.2.1⟩) (fun x y p q c => f.symm.injective ?_) W (fun _ _ => new _) _ _
    fun w W' c => le_trans (le_of_eq (congrArg (fun v => F (v, _)) (funext fun p => by simp [f]))) (e _ W' c)
  obtain ⟨a, b⟩ | ⟨a, b⟩ := Set.pair_eq_pair_iff.1 (by simpa using congrArg (fun s : Finset (Party Γ.ρ) => (s : Set (Party Γ.ρ))) c)
  · exact Prod.ext a b
  · exact absurd p.1 (by rw [a, b]; exact q.1.not_gt)
theorem late_step (sz : Keys.Sizes Γ.ρ) (sub : C ⊆ U.1)
    (sum : ∀ k, Γ.ρ.α₀ ≠ none → (X k).1.2.1.estimate ∅ = ∑ V, (X k).1.2.1.piece V + ∑ l ∈ Cᶜ, (X k).2 l)
    (y) (s t : State π D R R₀) (G G' : y.Ans × State π D R R₀ → ℝ≥0∞) (j : Neat C 5 t) (i : Loose C s t) (le : ∀ a s' t', Loose C s' t' → G (a, s') ≤ G' (a, t')) :
    mean (atop (under test C n Qr 5 z u X) (mid test C U n Qr z X) y s) (Sum.elim early₁ G) ≤ mean (joint test C U n Qr 4 5 z u X y t) (Sum.elim early₁ G') := by
  obtain ⟨m, ⟨b, T⟩, o⟩ := t
  obtain ⟨S, P, W, rfl, ma, new⟩ := i
  rw [joint, mean_atop, mean_atop]
  by_cases q : Quiet 4 y
  · rw [mid_quiet q, machine_put q ma, val_map, val_patch W (machine_free q)]
    refine val_mono_on _ fun r hr => le _ _ _ ⟨S, P, W, rfl, ?_⟩
    obtain ⟨e, -⟩ := eff (s := (m, (b, T), o)) (r := (r.1.1, r.1.2, r.2)) q ((PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩)
    exact ⟨e.parts ▸ ma, e.echo ▸ new⟩
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _ <;> (try cases x) <;> try first | exact (q (.inr rfl)).elim | exact (q rfl).elim
  rename_i r
  rw [machine_open (by norm_num), mid]
  by_cases al : m.Allows C n Qr (.act i run (.open r))
  swap
  · rw [if_pos (mt (allows_put ma _).1 al), val_stop]; exact zero_le
  obtain ⟨tw, hi, ⟨own, seed⟩, -, -, -, all⟩ := id al
  have last {P m₁ W T o} (ma : Match C P m₁.parts) (new : ∀ sid, m₁.echo sid = none → ∀ y, W (.cell sid y) = none) :
      val (under test C n Qr 5 z u X) early₁ (showing i r (put S P m₁)) (fun x => G (x.1.1, x.1.2.after C (.act i run (.open r)) x.1.1, x.2)) ((b, patch W T), o) ≤
      val (under test C n Qr 5 z u X) early₁ (showing i r m₁) (fun x => G' (x.1.1, x.1.2.after C (.act i run (.open r)) x.1.1, x.2)) ((b, T), o) := by
    rw [showing_put hi ma, val_map, val_patch W (showing_free i r)]
    refine val_mono_on _ fun x hx => ?_
    obtain rfl : x.1.2 = m₁ := ends_leaves (L := fun y => y.2 = m₁) (lv_seq _ fun _ => lv_map (lv_all _ fun _ => rfl)) hx
    exact le _ _ _ ⟨S, P, W, rfl, ma, new⟩
  rw [if_neg (not_not.2 ((allows_put ma _).2 al)), if_neg (not_not.2 al), val_map, val_map, val_seq, val_seq, show (put S P m).echo = m.echo from rfl]
  split
  swap
  · rw [val_pure, val_pure]; exact last ma new
  next first =>
  obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 (j.1.seed r.sid (by simp [seed]))
  rw [fixing_four r num, show (put S P m).number r.sid = some k from num, Option.elim_some, settling, val_seq, val_peek, val_seq, val_seq, val_peek, val_seq,
    show shown (patch W T) = shown T from funext fun y => by simp [shown, patch, Masked],
    val_patch W (p := masksOf C (Mixed C) r (put S P m)) (.across fun p => .ite (fun h => fetch_free (y := .mask ..) (.inr fun d => disjoint_left.1 d (by simp [Use.group]) h.2.1)) fun _ => trivial)]
  refine val_mono_on _ fun ⟨mask, ⟨b', T'⟩, o'⟩ hx => ?_
  have still : Keeps (fun _ => True) (masksOf C (Mixed C) r m) := .across fun p => .ite (fun _ => .fetch _ _ (.mask ..)) fun _ => trivial
  obtain rfl : b' = b := (still.ends hx).2
  let K (p : Party Γ.ρ → Residue) := val (under test C n Qr 5 z u X) early₁ (showing i r (fixed C (shown T) r m fun l => (p l, images C U X k l)))
    (fun x => G' (x.1.1, x.1.2.after C (.act i run (.open r)) x.1.1, x.2)) ((b', T'), o')
  let Φ (f : Party Γ.ρ → Residue) := ⨅ p, ⨅ _ : ∀ l ∉ C, f l = p l, K p
  let v (w) (l) := if Γ.ρ.α₀ = none then 0 else base X k l + signed C l (fun l' => mask (l, l')) + pads Cᶜ w l
  rw [val_seq, val_map, val_sample]
  refine (inside_fresh (g := fun w => Φ fun l => if l ∈ C then 0 else v w l) (fun l hl => ?_) (new _ first) _ fun w W' c => le_iInf₂ fun p e => ?_).trans ?_
  · obtain ⟨-, cm, e, -⟩ := j.1.drawn r.sid l (j.1.passed (j.1.made _ (all l hl)))
    rw [show (put S P m).owner (r.sid, l) = some cm from e]
    exact (j.2.owner ..).1 (j.1.owner ▸ e)
  · rw [val_pure]
    refine last (m₁ := fixed C _ r m _) (ma.update r.sid fun l hl => Prod.ext ?_ rfl) fun sid d y => ?_
    · refine .trans (if_ctx_congr .rfl (fun _ => rfl) fun hα => congrArg _ (sum_congr rfl fun l' h => ?_)) ((if_neg hl).symm.trans (e l hl))
      obtain ⟨ne, hl'⟩ := mem_erase.1 h
      rw [mem_compl] at hl'
      rcases lt_or_gt_of_ne ne with c | c
      · simp only [min_eq_right c.le, max_eq_left c.le, if_pos (show Inside C (l', l) from ⟨c, hl', hl, hα⟩)]
      · simp only [min_eq_left c.le, max_eq_right c.le, if_pos (show Inside C (l, l') from ⟨c, hl, hl', hα⟩)]
    · have ne : sid ≠ r.sid := by rintro rfl; cases (update_self ..).symm.trans d
      exact (c sid ne y).trans (new sid ((update_of_ne ne ..).symm.trans d) y)
  by_cases hα : Γ.ρ.α₀ = none
  · refine mean_le _ fun w _ => le_mean _ fun p hp => iInf₂_le_of_le p (fun l hl => ?_) le_rfl
    have := given_passes (event_ne_zero_iff.2 ⟨0, by simp [total, hα], by simp [unif_apply]⟩) hp
    simp [v, hα, this.1 hα]
  · simp only [v, if_neg hα]
    rw [mean_pads C hi _ (test := fun p => (Γ.ρ.α₀ = none → p = 0) ∧ ∑ l ∈ Cᶜ, p l = total C U X k mask) (fun p => by simp [hα, total_eq sz sub k hα (sum k hα)]) Φ]
    exact mean_mono _ fun p _ => iInf₂_le_of_le p (fun l hl => if_neg hl) le_rfl
end Masking
open Common Masking Function Finset

theorem masks : Masks := by
  intro Γ π D test C U n Qr R R₀ z u p Q row lt _ sub _
  rw [add_zero]
  refine mean_mono _ fun X hX => le_trans (b := val (atop (under test C n Qr 5 z u X) (mid test C U n Qr z X)) early₁ p (fun r => ind r.1) (start D R z)) ?_ ?_
  · refine follows_left (F := ind) (J := Neat C 5) (I := Tie C U X) (K := fun g => ∀ m, Masking.Early fun b => g (m, b)) (fun x s r j => j.step (by norm_num) x r) (fun q m y b T s f => ?_)
      (early_step lt) p neat_start ⟨_, _, rfl, fun _ => rfl, by simp [start], by simp [start]⟩
    have e (T) := val_serve (E := early₁) (under test C n Qr 5 z u X) (mid test C U n Qr z X) q (fun r => ind r.1.1) m ((b, T), s)
    simp only [← e]
    exact (read_early _ y (by rcases y with y | _ | _ | _ <;> [cases y; skip; skip; skip] <;> first | exact f.elim | simp) _ _ (fun a : Prop × _ => ind a.1) b T s).ge
  · refine follows_right (F := ind) (J := Neat C 5) (I := Loose C) (fun x s r j => j.step (by norm_num) x r) (late_step (Keys.sizes row) sub fun k hα => ?_) p neat_start
      ⟨_, _, fun _ => none, Prod.ext rfl (Prod.ext (Prod.ext rfl (funext fun y => (ite_self _).symm)) rfl), fun _ => rfl, fun _ _ _ => rfl⟩
    have : X k ∈ (fullDraw C).support := fun c => hX (by rw [each_apply]; exact prod_eq_zero (mem_univ k) c)
    obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 this
    obtain ⟨ψ, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    rw [(PMF.mem_support_pure_iff ..).1 h]
    simp [hα]

end Glaze.Game.Generated.Plants
