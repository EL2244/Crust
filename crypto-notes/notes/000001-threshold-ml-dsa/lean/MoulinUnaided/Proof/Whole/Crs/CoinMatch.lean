import Moulin.Proof.Majority.Roster.LoneChainBox
import MoulinUnaided.Proof.Whole.Crs.CoinKeep
open Common Shared.Gauss Moulin.Base MoulinUnaided.Engine.Shared MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_comm avg_mono avg_map avg_bind' val_pure val_bind val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (Bits Bound piece)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer.Chain (Leader opened)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ : Type} {D : Finset (Fin 256)} (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (K : Taking F α) (ρ : Moulin.Engine.Rules G)
  (k : Supply D G)

abbrev RealAt := (Ground K k × Blocks) × (ℕ × Coins G) × Coins G
abbrev IdealAt := (Ground K k × Blocks) × Coins G × Coins G
abbrev hR := realH K ρ k (boxer name ρ k true)
abbrev hI := idealH name K ρ k true
def left (ρ : Moulin.Engine.Rules G) (n : ℕ) : ℝ≥0∞ := ((3 * ρ.nb - n) * (3 * ρ.nb) : ℕ) / 2 ^ 512
def Below (Φ : γ → Book G (Slot G) → RealAt K k → ℝ≥0∞) (Ψ : γ → Book G (Slot G) → IdealAt K k → ℝ≥0∞) : Prop :=
  ∀ y u w w' t B n S T, w.bare = w'.bare → Fit name ρ k u w' n S T →
    Φ y u (((w, t), B), (n, S), T) ≤ Ψ y u (((w', t), B), S, T) + left ρ n
variable {name K ρ k} {u : Book G (Slot G)} {w w' : Moulin.Engine.World G} {t : (up K k).σ} {B : Blocks} {n : ℕ} {S T : Coins G} {c : ℝ≥0∞}
theorem look_run (z : Ground K k) : run K ρ k .look z = .pure (seenOf z.1, z) := by
  rw [run, answer_look, Moulin.Engine.answer, Moulin.Engine.lawU_pure, PMF.pure_map]; rfl
theorem look_real (g z) : val (hR name K ρ k) g look z = g (seenOf z.1.1.1) z :=
  (val_call (hR name K ρ k) (.move .look) g z).trans (by simp only [realH, step, look_run, PMF.pure_map, avg_pure])
theorem look_ideal (g z) : val (hI name K ρ k) g look z = g (seenOf z.1.1.1) z :=
  (val_call (hI name K ρ k) (.move .look) g z).trans (by simp only [idealH, step, look_run, PMF.pure_map, avg_pure])
theorem seen_eq (hb : w.bare = w'.bare) : seenOf w = seenOf w' := by rw [seenOf, Moulin.Engine.World.runs_eq hb]; rfl
theorem add_avg (p : PMF β) {f g : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b ≤ g b + c) : avg p f ≤ avg p g + c := by
  rw [← avg_const p c, ← avg_add]; exact avg_le_avg h
theorem run_le {x : Moulin.Engine.Move (Relaxed.coordinator (Named F D))} (T : w'.Tidy ρ) (hb : w.bare = w'.bare) (hx : ∀ e d, x ≠ .coin e d) (A : Moulin.Engine.Alike w w' x)
    {g g' : x.Reply × Ground K k → ℝ≥0∞} (h : ∀ r (W : Moulin.Engine.Coins G → Moulin.Engine.World G) t w₁, Result ρ ((naming D G).str k.2) x w' W →
      w₁.bare = (W (0, 0, 1)).bare → ((∀ c q held off, x ≠ .reply c q held off) → ∀ v, Chain.Did ρ x w' (r, W v)) →
      g (r, w₁, t) ≤ avg (unif (Moulin.Engine.Coins G)) (fun v => g' (r, W v, t)) + c) :
    avg (run K ρ k x (w, t)) g ≤ avg (run K ρ k x (w', t)) g' + c := by
  rw [run, run, avg_map, avg_map]
  exact pair T hb hx A t (g := fun r w t => g (r, w, t)) (g' := fun r w t => g' (r, w, t)) h
theorem le_flat {a : ℝ≥0∞} {f : Moulin.Engine.Coins G → ℝ≥0∞} (h : ∀ v, a ≤ f v + c) : a ≤ avg (unif (Moulin.Engine.Coins G)) f + c :=
  (avg_const (unif (Moulin.Engine.Coins G)) a).symm.trans_le (add_avg _ fun v _ => h v)
theorem meets (m : Lead G) (P : List (Moulin.Engine.Point G)) :
    avg (Moulin.Engine.Maj.Com.late m.K m.made) (fun y => if point name k m y ∈ P then 1 else 0) ≤ P.length / 2 ^ 512 := by
  obtain ⟨s, hs⟩ : ∃ s, ∀ y, point name k m y = (name m.d.near, m.e, y.1 + s) :=
    ⟨k.total { m with y := (0, m.y.2) }, fun y => by simp only [point, Supply.total, zero_add, add_assoc]⟩
  simp only [hs]
  rw [← avg_map (Moulin.Engine.Maj.Com.late m.K m.made) (·.1) fun y => if (name m.d.near, m.e, y + s) ∈ P then 1 else 0,
    KeyStore.Chain.late_fst]
  unfold avg
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Moulin.Engine.card_piece, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine mul_le_mul' (Nat.cast_le.2 ((card_le_card_of_injOn (fun y => (name m.d.near, m.e, y + s)) (t := P.toFinset) (fun y hy => ?_)
    fun y _ y' _ e => ?_).trans (List.toFinset_card_le _))) le_rfl
  exacts [mem_coe.2 (List.mem_toFinset.2 (mem_filter.1 (mem_coe.1 hy)).2), add_right_cancel (Prod.mk.inj (Prod.mk.inj e).2).2]
theorem left_step (h : n < 3 * ρ.nb) : left ρ (n + 1) + (n : ℝ≥0∞) / 2 ^ 512 ≤ left ρ n := by
  unfold left
  rw [ENNReal.div_add_div_same]
  gcongr
  have : (3 * ρ.nb - (n + 1)) * (3 * ρ.nb) + n ≤ (3 * ρ.nb - n) * (3 * ρ.nb) := by
    rw [show 3 * ρ.nb - n = 3 * ρ.nb - (n + 1) + 1 by omega, add_mul]; omega
  exact_mod_cast this

section
variable {σ : Type} {h : (x : Call F D) → σ → PMF (x.Reply × σ)} {s : σ} {L : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)}
  (hl : ∀ g, val h g look s = g L s) (last : ∀ d l s, h (.last d l) s = .pure ((), s)) (Θ : List ℕ × Book G (Slot G) → σ → ℝ≥0∞) {i : ℕ}
include hl
theorem opens_idle (hs : ∀ j d e, L[i]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
    (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (i, number e) = none) :
    val h Θ (opens i u) s = Θ ([], u) s := by
  rw [opens, val_bind, hl]
  split
  swap
  · exact val_pure ..
  next j d e q =>
  dsimp only
  split
  · exact val_pure ..
  next q' => rw [(hs j d e q).resolve_left q']; exact val_pure ..
include last
variable {j d e y} (hs : L[i]? = some (j, d, some e))
  (hj : ¬ (j ∉ e.pieces (d.under e).1 ∨ (u.notes.opened.lookup (j, e, d.under e)).isSome)) (hy : u.notes.kept.lookup (i, number e) = some y)
include hs hj hy
theorem opens_other (now : ¬ (e ≠ .four ∧ (Moulin.Engine.honest (d.under e).1.old).head? = some j)) :
    val h Θ (opens i u) s = Θ (opening y, opened u i j e (d.under e) y u.moments) s := by
  rw [opens, val_bind, hl]
  simp only [hs, if_neg hj, hy, if_neg now, now, false_and, if_false]
  split <;> refine (val_bind ..).trans ((val_pure ..).trans ((val_map ..).trans ?_)) <;> split <;>
    first | exact (val_call h (.last ..) _ s).trans (by rw [last]; exact avg_pure ..) | exact val_pure ..
theorem opens_lead (he : e ≠ .four) (now : (Moulin.Engine.honest d.1.old).head? = some j) {r x} (hr : u.rings.lookup i = some r)
    (hx : u.drawn.lookup i = some x) : val h Θ (opens i u) s =
    avg (h (.lead ⟨u.moments.length, e, d, u.rest L e d j, r.source, r.two j, (x (number e)).2, y⟩) s) fun a =>
      Θ (opening a.1, opened u i j e d a.1 (if e = .two ∧ d.1.to.isSome then u.moments ++ [i] else u.moments)) a.2 := by
  rw [opens, val_bind, hl]
  simp only [hs, if_neg hj, hy, hr, hx]
  rw [Moulin.Engine.Digest.under_of_ne he]
  simp only [now, he, ne_eq, not_false_eq_true, and_self, if_true, true_and, false_and, if_false, val_bind, val_map, val_pure]
  exact val_call h (.lead _) _ s
end
variable {Φ : γ → Book G (Slot G) → RealAt K k → ℝ≥0∞} {Ψ : γ → Book G (Slot G) → IdealAt K k → ℝ≥0∞}
  (E : Below name K ρ k Φ Ψ) (one : ∀ y u z, Φ y u z ≤ 1)
include E
theorem quiet_le {i : ℕ} (f : List ℕ → γ) (hb : w.bare = w'.bare) (h : Fit name ρ k u w' n S T)
    (q : ∀ j d e, (seenOf w')[i]? = some (j, d, some e) → ¬ (e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j)) :
    val (hR name K ρ k) (fun r => Φ (f r.1) r.2) (opens i u) (((w, t), B), (n, S), T) ≤
      val (hI name K ρ k) (fun r => Ψ (f r.1) r.2) (opens i u) (((w', t), B), S, T) + left ρ n := by
  have l1 (g) : val (hR name K ρ k) g look (((w, t), B), (n, S), T) = g (seenOf w') (((w, t), B), (n, S), T) := by
    rw [look_real, seen_eq hb]
  by_cases hs : ∀ j d e, (seenOf w')[i]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
      (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (i, number e) = none
  · rw [opens_idle l1 _ hs, opens_idle (fun g => look_ideal g _) _ hs]; exact E _ _ _ _ _ _ _ _ _ hb h
  simp only [not_forall] at hs
  obtain ⟨j, d, e, hs, hj⟩ := hs
  obtain ⟨hj, hy⟩ := not_or.1 hj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
  have now := q j d e hs
  rw [opens_other l1 (fun _ _ _ => rfl) _ hs hj hy (by simpa using now),
    opens_other (fun g => look_ideal g _) (fun _ _ _ => rfl) _ hs hj hy (by simpa using now)]
  obtain ⟨hj, hu⟩ := not_or.1 hj
  refine E _ _ _ _ _ _ _ _ _ hb (h.opens hs (not_not.1 hj) (Option.not_isSome_iff_eq_none.1 hu) hy (fun _ _ => id) h.sets (.inl rfl)
    (.inl ⟨rfl, fun ⟨e2, j', t', a, b, _⟩ => ?_⟩) fun he => by rw [if_neg fun z => now ⟨he, z⟩])
  obtain ⟨rfl, rfl⟩ := a.unique (Chain.head_seen hs)
  exact now ⟨by rw [e2]; nofun, b⟩
include one
theorem toss_le {i : ℕ} (f : List ℕ → γ) {W : Moulin.Engine.Coins G → Moulin.Engine.World G} {j d e s} (h₀ : Fit name ρ k u w' n S T)
    (a : Chain.Head w' i j d.1) (hb : ∀ v, w.bare = (W v).bare) (h : ∀ v, Fit name ρ k u (W v) n S T)
    (tags : ∀ v, (W v).tags = ⟨j, e, d, s, some v⟩ :: w'.tags ∧ (seenOf (W v))[i]? = some (j, d, some e))
    (hj : (Moulin.Engine.honest d.1.old).head? = some j) (he : e.Tossed) (new : ∀ τ ∈ w'.tags, τ.party = j → τ.echo = e → τ.dg.rid ≠ d.rid) :
    val (hR name K ρ k) (fun r => Φ (f r.1) r.2) (opens i u) (((w, t), B), (n, S), T) ≤ avg (unif (Moulin.Engine.Coins G)) (fun v =>
      val (hI name K ρ k) (fun r => Ψ (f r.1) r.2) (opens i u) (((W v, t), B), S, T)) + left ρ n := by
  let v₀ : Moulin.Engine.Coins G := (0, 0, 1)
  have L (v) : seenOf (W v) = seenOf w := (seen_eq (hb v)).symm
  have hs : (seenOf w)[i]? = some (j, d, some e) := L v₀ ▸ (tags v₀).2
  have hd := Chain.head_seen (tags v₀).2
  have ho := Moulin.Engine.mem_of_head_honest hj
  have du : d.under e = d := Moulin.Engine.Digest.under_of_ne he.ne_four d
  have hu : u.notes.opened.lookup (j, e, d) = none := Option.eq_none_iff_forall_ne_some.2 fun x q => by
    rw [Notes.opened, Moulin.Engine.Maj.Com.lookup_map] at q
    obtain ⟨l, q, -⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨-, ⟨τ, m, a, b, z⟩, -⟩ := h₀.sent _ _ _ _ q
    exact new τ m a b (by rw [← z, Moulin.Engine.Digest.under_of_ne he.ne_four])
  have hj' : ¬ (j ∉ e.pieces (d.under e).1 ∨ (u.notes.opened.lookup (j, e, d.under e)).isSome) := by
    rw [du, hu, he.pieces]; simpa using (mem_sdiff.1 ho).1
  obtain ⟨y, hy⟩ : ∃ y, u.notes.kept.lookup (i, number e) = some y := Option.ne_none_iff_exists'.1 fun q => by
    obtain ⟨τ, m, t1, t2, t3⟩ := h₀.held i j d.1 e a he q
    obtain ⟨i', b, r, hb', b1, b2, -, r1, r2, r3, -⟩ := (h v₀).tidy.run_of_tag (τ := τ) (by rw [(tags v₀).1]; exact List.mem_cons_of_mem _ m)
      (t2 ▸ Moulin.Engine.tossed_ne_gate he)
    rw [Chain.nonce, r1, Option.bind_some, ← t1, r3] at t3
    cases t3
    obtain ⟨a', ha', -, rfl, -⟩ := seen_some (tags v₀).2
    cases ha'.symm.trans hb'
    exact new τ m t1 t2 (Moulin.Engine.Digest.rid_eq_iff.2 ⟨b2.symm, r1.trans r2.symm⟩)
  obtain ⟨r, x, hr, hx, good, slot, -⟩ := (h v₀).rings i j d.1 hd
  have room : n < 3 * ρ.nb := by
    have := count_filter hy (by rcases he with rfl | rfl | rfl <;> simp [number])
    have := h₀.count
    omega
  let m : Lead G := ⟨u.moments.length, e, d, u.rest (seenOf w) e d j, r.source, r.two j, (x (number e)).2, y⟩
  let l := if e = .two ∧ d.1.to.isSome then u.moments ++ [i] else u.moments
  have coin (v) : (W v).coin e d = v ∧ Early (W v) e d := by
    have : (W v).tag e d j = some ⟨j, e, d, s, some v⟩ := by simp [Moulin.Engine.World.tag, (tags v).1]
    exact ⟨by simp [Moulin.Engine.World.coin, hj, this], he.ne_four, by simp [hj, this]⟩
  rw [opens_lead (fun g => look_real g _) (fun _ _ _ => rfl) _ hs hj' hy he.ne_four hj hr hx]
  simp only [fun v => opens_lead (h := hI name K ρ k) (s := (((W v, t), B), S, T)) (fun g => (look_ideal g _).trans (by rw [L]))
    (fun _ _ _ => rfl) (fun r => Ψ (f r.1) r.2) hs hj' hy he.ne_four hj hr hx]
  change avg (hR name K ρ k (.lead m) _) _ ≤ avg _ (fun v => avg (hI name K ρ k (.lead m) _) _) + _
  simp only [realH, idealH, boxer, if_pos good, if_pos room, true_and, avg_bind', avg_map, step, run, m, answer_early _ _ _ (coin _).2,
    Moulin.Engine.lawU_pure, PMF.pure_map, avg_pure, Option.elim_some, (coin _).1, if_true]
  obtain ⟨P, hP, sets⟩ := h₀.sets
  refine le_trans ?_ (add_le_add le_rfl ((add_le_add le_rfl ((meets (name := name) (k := k) m P).trans
    (ENNReal.div_le_div_right (Nat.cast_le.2 hP) _))).trans (left_step room)))
  rw [avg_comm (unif (Moulin.Engine.Coins G)), ← add_assoc, ← avg_const (Moulin.Engine.Maj.Com.late m.K m.made) (left ρ (n + 1)), ← avg_add, ← avg_add]
  refine avg_mono _ fun b => ?_
  by_cases hp : point name k m b ∈ P
  · rw [if_pos hp]
    exact (Tool.Hyb.avg_le_one _ fun _ => Tool.Hyb.avg_le_one _ fun _ => one ..).trans le_add_self
  rw [if_neg hp, add_zero]
  have mix (v : Moulin.Engine.Coins G) (z : Moulin.Engine.Val G) : e.mix (v, 0) z = (v, z.2) := if_neg he.ne_four
  simp only [mix]
  rw [show avg (unif (Moulin.Engine.Val G)) = mean (unif (Moulin.Engine.Coins G × Moulin.Engine.Coin)) from rfl, mean_flat_prod]
  simp only [mean_flat_prod, Moulin.Base.mean_const]
  refine add_avg _ fun v _ => add_avg _ fun z _ => add_avg _ fun B' _ => E _ _ _ _ _ _ _ _ _ (hb v) ?_
  have no : S (point name k m b) = none := Option.eq_none_iff_forall_ne_some.2 fun a q => hp (sets _ a q).1
  have := (h v).opens (y' := b) (S' := Function.update S (point name k m b) (some (v, z))) (n' := n + 1) (l := l) (tags v).2
    (by rw [du, he.pieces]; exact (mem_sdiff.1 ho).1) (du.symm ▸ hu) hy
    (fun p a q => (Function.update_of_ne (fun z => by rw [z, no] at q; cases q) _ _).trans q)
    ⟨point name k m b :: P, Nat.succ_le_succ hP, fun p a q => ?_⟩ (.inr ⟨rfl, he⟩) ?_ fun _ => ?_
  · rwa [du] at this
  · by_cases z : p = point name k m b
    exacts [⟨z ▸ List.mem_cons_self, z ▸ he.ne_four⟩,
      ((sets p a ((Function.update_of_ne z _ _).symm.trans q)).imp_left (List.mem_cons_of_mem _))]
  · by_cases q : e = .two ∧ d.1.to.isSome
    · exact .inr ⟨if_pos q, q.1, Chain.leader (tags v).2 hj q.2⟩
    · refine .inl ⟨if_neg q, fun ⟨a, j', t', b, _, z⟩ => q ⟨a, ?_⟩⟩
      rwa [← (b.unique (Chain.head_seen (tags v).2)).2]
  · rw [if_pos hj]
    refine ⟨fun i => (((Chain.nonce d i).filter fun c => ∃ z ∈ (seenOf w)[c]?, z.1 = i ∧ z.2.1.1 = d.1).bind (u.drawn.lookup ·)).elim 0
      fun x => (x (number e)).1, (v, z), Eq.trans (congrArg _ ?_) (Function.update_self ..), (coin v).1, fun i' _ c' c1 c2 => ?_⟩
    · rw [Chain.piece_opening, forced, he.pieces, ← slot]; rfl
    · obtain ⟨_, x', -, hx', -⟩ := (h v).rings c' i' d.1 c2
      obtain ⟨a, ha, a1, a2⟩ := c2
      refine ⟨x', hx', ?_⟩
      dsimp only
      rw [c1, Option.filter_some, if_pos (decide_eq_true ⟨_, L v ▸ seen_of ha, a1, a2⟩), Option.bind_some, hx']; rfl
end MoulinUnaided.Whole.CrsLayer.Land
