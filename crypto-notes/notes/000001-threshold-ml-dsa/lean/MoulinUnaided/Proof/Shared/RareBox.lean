import Moulin.Proof.Majority.Roster.LoneChainBase
import Moulin.Proof.Majority.String.FourLaw
import MoulinUnaided.Proof.Shared.RareBoxFair
import MoulinUnaided.Proof.Whole.Crs.CoinBox
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical Function
open Finset hiding val
open scoped ENNReal
open Common (avg ofCoins Two Tab lazyT lazyT_map)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_ret val_draw val_pure val_bind val_bind' val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (Reply Bits)
open Moulin.Engine.Maj.Com (val_right val_below val_table avg_under val_under)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore.Chain (join join_none pure_both tab_left lazyT_right late_fst val_embed look_cons)
open MoulinUnaided.Whole.CrsLayer.Land (Ask Side Over far readB isAsk redraw inBox boxGame box_chance lazyT_call block write)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β τ : Type} {D : Finset (Fin 256)} (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (k : Supply D G)

theorem spot_add {o : Opening G} (h : o.Fair) : ∃ c, ∀ y, o.spot name k y = (name o.d.near, .four, y + c) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 h
  refine ⟨∑ i ∈ o.d.1.new.erase o.j, if i ∈ G.C then Moulin.Engine.pledged (LatticeCommit.reader name (k.1.ring (.inl (half o.d.1))).2) .four o.d i
    else (o.seen.lookup (i, .four, o.d)).getD 0, fun y => ?_⟩
  simp only [Opening.spot, spotOf, Moulin.Engine.spot, Moulin.Engine.point, Moulin.Engine.Echo.pieces]
  rw [← add_sum_erase _ _ h1, if_neg h2, List.lookup_cons_self]
  refine congrArg (fun s => (name o.d.near, Moulin.Engine.Echo.four, y + s)) (sum_congr rfl fun i hi => ?_)
  rw [look_cons, if_neg fun e => (mem_erase.1 hi).1 (Prod.mk.inj e).1]
theorem thin {o : Opening G} (h : o.Fair) (p : Moulin.Engine.Point G) : ((picks name k o).map fun z => p ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) := by
  obtain ⟨c, hc⟩ := spot_add name k h
  have e : ((picks name k o).map fun z => p ∈ z.1) = (unif Moulin.Engine.Piece).map fun a => p ∈ [(name o.d.near, Moulin.Engine.Echo.four, a + c)] := by
    rw [← late_fst o.K o.made, picks, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by simp only [comp_apply, hc])
  rw [e, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Moulin.Engine.card_piece, List.mem_singleton, true_iff, eq_iff_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine mul_le_of_le_one_left' ?_
  have : #{a | p = (name o.d.near, Moulin.Engine.Echo.four, a + c)} ≤ 1 := card_le_one.2 fun a ha b hb =>
    add_right_cancel (congrArg (·.2.2) ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2))
  exact_mod_cast this
variable (gate : ℕ → ℕ) (K : Taking F α) (ρ : Moulin.Engine.Rules G) (π : Moulin.Engine.Trapdoor (naming D G).N) (x : Fin 256) (new : Bool)
def fairly : Coiner G ((ℕ × Coins G) × Coins G) where
  ask := (boxer name k x new).ask
  opening o z := if o.Fair then (boxer name k x new).opening o z else
    (if o.K = keyAt k x then Moulin.Engine.Maj.Com.late o.K o.made else .pure o.y).map (·, z)
abbrev under0 := Moulin.Engine.Maj.Com.beside (V := Land.Side K) (inBox (G := G) G.R new) (laws (fun _ => unif _) K.ν)
def laid (z : Base K × (ℕ × Coins G) × Coins G) : (Floor K × Written × Coins G) × ((ℕ × Coins G) × Coins G) × Tab (Land.Side K) :=
  (((z.1.1.1, z.1.1.2.1), z.1.2.1.1, z.1.2.2), z.2, KeyStore.Chain.join (V := fun _ => Block) z.1.2.1.2 z.1.1.2.2)
theorem val_far (p : Prog K.Z K.V β) (t T T') (g : β → ((ℕ × Coins G) × Coins G) × Tab (Land.Side K) → ℝ≥0∞) :
    val (under0 K new) g (far K p) (t, KeyStore.Chain.join (V := fun _ => Block) T T') =
      avg (lazyT K.ν p T') fun r => g r.1 (t, KeyStore.Chain.join (V := fun _ => Block) T r.2) :=
  (val_right ..).trans (lazyT_right _ _ p T T' fun r => g r.1 (t, r.2))
theorem picked_eq {o : Opening G} (ho : o.Fair) (t : (ℕ × Coins G) × Coins G) (T) (g : Moulin.Engine.Piece × Bits → _ → ℝ≥0∞) :
    val (under0 K new) g (picked name K k o) (t, T) = avg (Moulin.Engine.Maj.Com.late o.K o.made) fun y => if t.1.1 < G.R then
      avg (unif (Moulin.Engine.Val G)) fun b => g y (((t.1.1 + 1, if new then update t.1.2 (o.spot name k y.1) (some b) else t.1.2), t.2), T)
      else g y (t, T) := by
  rw [picked, val_bind]
  refine (val_below (R := Land.Ask.Reply) (inBox G.R new) _ _ _ (.set (picks name k o)) _).trans ?_
  rw [Shared.Gauss.Tool.Hyb.avg_map, redraw]
  by_cases h : t.1.1 < G.R
  · rw [if_pos ⟨h, thin name k ho⟩, lazyT_draw, avg_bind', picks, Shared.Gauss.Tool.Hyb.avg_map]
    refine congrArg _ (funext fun x => ?_)
    rw [if_pos h, lazyT_draw, avg_bind']
    refine Eq.trans ?_ ((congrArg (avg · _) (Shared.Circuit.Base.uniform_map_equiv (Equiv.funUnique (Fin 1) (Moulin.Engine.Val G)))).symm.trans (Shared.Gauss.Tool.Hyb.avg_map ..)).symm
    refine congrArg _ (funext fun y => (avg_pure _ _).trans ((val_pure ..).trans ?_))
    cases new
    · rfl
    · exact congrArg (fun S => g x (((_, S), _), _)) (by simp only [if_true, Redraw.write]; congr; exact Subsingleton.elim _ _)
  · rw [if_neg fun e => h e.1, lazyT_ret, avg_pure]
    simp only [if_neg h]
    exact val_sample ..
attribute [local irreducible] Engine.Shared.answer layer
theorem run_eq (y) (z : Ground K) (t T) (g : y.Reply × Floor K → _ → ℝ≥0∞) :
    val (under0 K new) g (runB K ρ k π y (z.1, z.2.1)) (t, KeyStore.Chain.join (V := fun _ => Block) T z.2.2) =
      avg (run K ρ k π y z) fun r => g (r.1, r.2.1, r.2.2.1) (t, KeyStore.Chain.join (V := fun _ => Block) T r.2.2.2) := by
  rw [runB, val_map, run, Shared.Gauss.Tool.Hyb.avg_map, Moulin.Engine.Toss.lawU_upper, Shared.Gauss.Tool.Hyb.avg_map]
  exact val_far ..
theorem step_eq (y) (z : Ground K) (t T) (g : y.Reply × Floor K → _ → ℝ≥0∞) :
    val (under0 K new) g (stepB K ρ k π y (z.1, z.2.1)) (t, KeyStore.Chain.join (V := fun _ => Block) T z.2.2) =
      avg (step K ρ k π y z) fun r => g (r.1, r.2.1, r.2.2.1) (t, KeyStore.Chain.join (V := fun _ => Block) T r.2.2.2) := by
  cases y with
  | pass c v =>
    rw [stepB, step]
    split
    exacts [run_eq k K ρ π new (.pass c v) .., pure_both rfl]
  | base y => exact run_eq k K ρ π new (.base (.inl y)) ..
  | start j t => exact run_eq k K ρ π new (.start j t) ..
  | audit c => exact run_eq k K ρ π new (.audit c) ..
  | coin e d => exact run_eq k K ρ π new (.coin e d) ..
  | reply c r held off => exact run_eq k K ρ π new (.reply c r held off) ..
  | look => exact run_eq k K ρ π new .look ..
theorem box_step (y : Call F D) (z : Base K × (ℕ × Coins G) × Coins G) (g) :
    avg (Moulin.Engine.Maj.Com.under (under0 K new) (boxT name K ρ k π x) y (laid K z)) g =
      avg (host name K ρ k π (fairly name k x new) y z) fun r => g (r.1, laid K r.2) := by
  refine (avg_under ..).trans ?_
  rcases y with (y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | _ | s | s | m) | o
  · rw [boxT, val_map, host, Shared.Gauss.Tool.Hyb.avg_map]
    exact step_eq k K ρ π new y z.1.1 ..
  · rw [boxT, val_map, host, Shared.Gauss.Tool.Hyb.avg_map]
    exact step_eq k K ρ π new (.start j t) z.1.1 ..
  · rw [boxT, val_map, host]
    simp only [askB, laid]
    cases z.1.2.2 p with
    | some b => exact pure_both rfl
    | none =>
      rw [Option.elim_none, Option.elim_none, Shared.Gauss.Tool.Hyb.avg_map]
      refine (val_below (R := Land.Ask.Reply) (inBox G.R new) _ _ _ (.ask p) _).trans ?_
      rw [Shared.Gauss.Tool.Hyb.avg_map, redraw, lazyT_map, Shared.Gauss.Tool.Hyb.avg_map]
      simp only [fairly, boxer]
      cases z.2.1.2 p with
      | some b => exact pure_both rfl
      | none => simp only [Option.elim_none, lazyT_call, Shared.Gauss.Tool.Hyb.avg_map]
  · by_cases h : e = .four
    · simp only [boxT, host, if_pos h]
      exact pure_both rfl
    · simp only [boxT, host, if_neg h]
      exact pure_both rfl
  · exact pure_both rfl
  · rw [boxT, val_map, host, Shared.Gauss.Tool.Hyb.avg_map]
    simp only [readB, block, laid]
    cases z.1.2.1.1.1 s with
    | some b => exact pure_both rfl
    | none =>
      refine (val_table (V := Land.Side K) (inBox G.R new) _ _ _ (Sum.inl s) _).trans (Eq.trans ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
      exact tab_left (V := fun _ => Block) (V' := K.V) _ _ _ _ s fun r => g (r.1, ((z.1.1.1, z.1.1.2.1), z.1.2.1.1, z.1.2.2), z.2, r.2)
  · exact pure_both rfl
  · rw [boxT, val_bind, val_sample, host, avg_bind']
    refine congrArg _ (funext fun v => ?_)
    rw [val_map, Shared.Gauss.Tool.Hyb.avg_map, write]
    by_cases h : m.Keys
    · rw [if_pos h, if_pos h, val_sample, Shared.Gauss.Tool.Hyb.avg_map]; rfl
    · rw [if_neg h, if_neg h]; exact pure_both rfl
  · rw [boxT, val_map, host, Shared.Gauss.Tool.Hyb.avg_map]
    simp only [fairly, boxer, laid]
    by_cases hk : o.K = keyAt k x
    swap
    · simp only [if_neg hk, val_pure]
      split_ifs
      · rw [avg_pure]
      · rw [Shared.Gauss.Tool.Hyb.avg_map, avg_pure]
    simp only [if_pos hk]
    by_cases hf : o.Fair
    swap
    · simp only [hf, and_false, if_false, val_sample, Shared.Gauss.Tool.Hyb.avg_map]
    by_cases hc : o.Closes x
    swap
    · simp only [hc, false_and, if_false, if_pos hf, val_sample, avg_bind', avg_pure]
    rw [if_pos ⟨hc, hf⟩, if_pos hf, picked_eq name k K new hf, avg_bind']
    refine congrArg _ (funext fun y => ?_)
    simp only [hc, true_and]
    split_ifs
    · rw [Shared.Gauss.Tool.Hyb.avg_map]
    · rw [Shared.Gauss.Tool.Hyb.avg_map]
    · rw [avg_pure]
variable (A : F.I → Prog (Moulin.Engine.Act (upper F)) Reply α) (E : Event G)
theorem boxed_eq : ENNReal.ofReal ((boxGame G G.R new).chance ((boxing name gate K ρ k π x E).run A)) =
    played name gate K ρ k π A (fairly name k x new) (loosely k x) E ((0, fun _ => none), fun _ => none) := by
  rw [box_chance]
  refine (val_aside ..).trans ((val_bind ..).trans ?_)
  refine (congrArg (fun T => val _ _ _ (_, T)) (join_none (V := fun _ : Option Moulin.Engine.Piece => Block) (V' := K.V)).symm).trans ?_
  refine (val_far ..).trans ?_
  refine (congrArg (avg · _) (lazyT_map ..)).trans ((Shared.Gauss.Tool.Hyb.avg_map ..).trans ?_)
  unfold played start
  refine congrArg _ (funext fun y => (val_bind ..).trans ?_)
  have stack (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (u w t) : val (under0 K new) (fun r t => val (under0 K new) (fun b _ => indB b)
      (pure (decide (E r.2.1 (strs k) r.2.2.1.1))) t) (B.serve (boxing name gate K ρ k π x E).host (u, w)) t =
      val (Moulin.Engine.Maj.Com.under (under0 K new) (boxT name K ρ k π x)) (fun r z => if E r.2 (strs k) z.1.1.1 then 1 else 0)
        (B.serve (layer D name gate ρ.nb (loosely k x)) u) (w, t) := by
    induction B generalizing u w t with
    | ret a => exact (Shared.Gauss.Tool.Hyb.val_ret ..).trans ((val_pure ..).trans ((KeyStore.Fourth.ind_decide _).trans (Eq.symm (Shared.Gauss.Tool.Hyb.val_ret ..))))
    | draw p f ih => exact (Shared.Gauss.Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b u w t)).trans (Shared.Gauss.Tool.Hyb.val_draw ..).symm)
    | ask c f ih =>
      refine (val_bind' ..).trans (Eq.trans ?_ (val_bind' _ _ (layer D name gate ρ.nb (loosely k x) c u) _ (w, t)).symm)
      rw [← val_under]
      exact (val_map ..).trans (congrArg (val (under0 K new) · _ t) (funext fun r => funext fun t => ih _ _ _ t))
  refine (stack ..).trans ?_
  exact val_embed (laid K) (box_step name k K ρ π x new) _ _ (first K k y.1.2 y.2, (0, fun _ => none), fun _ => none)
theorem boxes : Boxes := fun G F α D name gate K ρ o A v M _ hρ _ _ hP hv hM E k π x => by
  have ne : Nonempty (boxing name gate K ρ k π x E).σ :=
    ⟨(.empty, (.empty, (lazyT K.ν K.init fun _ => none).support_nonempty.some.1.2, none), k.first, fun _ => none)⟩
  have own := (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (boxing_steps name gate K ρ k π x E o)
  have h := tools.redraws _ _ (Moulin.Engine.Val G) ((boxing name gate K ρ k π x E).run A) (v.under (max · 1) (1 * (M + 2))) G.R (1 / 2 ^ 512) false
    (by positivity) (by
      convert (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (boxing_profile name gate K ρ k π x E hP)).1 ne A v _ own hv using 2 with x
      · cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add] at h
  have e (new) : (played name gate K ρ k π A (boxer name k x new) (loosely k x) E ((0, fun _ => none), fun _ => none)).toReal =
      (boxGame G G.R new).chance ((boxing name gate K ρ k π x E).run A) := by
    rw [played_congr K ρ k π hρ (S := boxer name k x new) (S' := fairly name k x new) rfl
      (fun o ho => funext fun z => by simp only [fairly, if_pos ho]), ← boxed_eq]
    exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  intro q
  rw [show q false = _ from e false, show q true = _ from e true]
  exact h
end MoulinUnaided.Whole.CrsLayer.Fourth
