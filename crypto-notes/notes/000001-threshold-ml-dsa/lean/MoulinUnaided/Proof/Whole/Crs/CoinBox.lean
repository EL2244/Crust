import Moulin.Proof.Majority.Roster.LoneChainBox
import MoulinUnaided.Proof.Whole.Crs.CoinBoxCount
open _root_.Common Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical Function
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazyT lazyT_map)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_ret val_draw val_pure val_bind val_bind' val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (Reply Bits)
open Moulin.Engine.Maj.Com (val_right val_below val_table avg_under val_stack)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore.Chain (join join_none pure_both tab_left lazyT_right late_fst val_embed)
variable {G : Setup} {F : Face G} {α β : Type} {D : Finset (Fin 256)} (name : Digest G → Piece) (k : Supply D G)

theorem thin (m : Lead G) (p : Point G) : ((picks name k m).map fun z => p ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ y, k.total { m with y := y } = y.1 + c :=
    ⟨k.total { m with y := 0 }, fun y => by simp only [Supply.total, Prod.fst_zero, zero_add, add_assoc]⟩
  have e : ((picks name k m).map fun z => p ∈ z.1) = (unif Piece).map fun a => p ∈ [(name m.d.near, m.e, a + c)] := by
    rw [← late_fst m.K m.made, picks, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by simp only [comp_apply, point, hc])
  rw [e, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, card_piece, List.mem_singleton, true_iff, eq_iff_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine mul_le_of_le_one_left' ?_
  have : #{a | p = (name m.d.near, m.e, a + c)} ≤ 1 := card_le_one.2 fun a ha b hb =>
    add_right_cancel (congrArg (·.2.2) ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2))
  exact_mod_cast this
def redraw (R : ℕ) (new : Bool) : (x : Ask G) → ℕ × Coins G → Prog (Point G) (fun _ => Val G) (x.Reply × ℕ × Coins G)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < R ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) then
      .draw p fun z => .draw (unif (Fin z.1.length → Val G)) fun y =>
        .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
abbrev inBox (R : ℕ) (new : Bool) (x : Ask G) (z : (ℕ × Coins G) × Coins G) : PMF (x.Reply × (ℕ × Coins G) × Coins G) :=
  (lazyT (V := fun _ => Val G) (fun _ => unif _) (redraw R new x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
abbrev boxGame (G : Setup) (R : ℕ) (new : Bool) := Redraw.game (X := Point G) (S := Piece × Bits) (Val G) new R (1 / 2 ^ 512)
theorem box_chance (R : ℕ) (new : Bool) (B : Caller (Ask.Reply (G := G))) : ENNReal.ofReal ((boxGame G R new).chance B) =
    val (inBox R new) (fun b _ => indB b) (B ()) ((0, fun _ => none), fun _ => none) := by
  have e : boxGame G R new = Hop.box (fun _ => unif _) (0, fun _ => none) (redraw R new) fun _ => True := by
    unfold boxGame Redraw.game
    congr 1
    funext x s
    cases x
    · rfl
    · simp only [redraw]; congr
  rw [e, Toss.box_eq]
variable (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G) (new : Bool)
abbrev under0 := Maj.Com.beside (V := Side K) (inBox (G := G) (3 * ρ.nb) new) (laws (fun _ => unif _) K.ν)
def laid (z : (Ground K k × Blocks) × (ℕ × Coins G) × Coins G) : (Floor K k × Written) × ((ℕ × Coins G) × Coins G) × Tab (Side K) :=
  (((z.1.1.1, z.1.1.2.1), z.1.2.1), z.2, KeyStore.Chain.join (V := fun _ => Block) z.1.2.2 z.1.1.2.2)
theorem val_far (p : Prog K.Z K.V β) (t T T') (g : β → ((ℕ × Coins G) × Coins G) × Tab (Side K) → ℝ≥0∞) :
    val (under0 K ρ new) g (far K p) (t, KeyStore.Chain.join (V := fun _ => Block) T T') =
      avg (lazyT K.ν p T') fun r => g r.1 (t, KeyStore.Chain.join (V := fun _ => Block) T r.2) :=
  (val_right ..).trans (lazyT_right _ _ p T T' fun r => g r.1 (t, r.2))
theorem lazyT_call (s : Point G) (T : Coins G) :
    lazyT (V := fun _ => Val G) (fun _ => unif (Val G)) (call s) T = drawn s T := by
  unfold drawn tab
  cases h : T s with
  | some v => exact lazyT_ask_some _ h
  | none => exact lazyT_ask_none _ h
theorem picked_eq (m : Lead G) (t : (ℕ × Coins G) × Coins G) (T) (g : Piece × Bits → _ → ℝ≥0∞) :
    val (under0 K ρ new) g (picked name K k m) (t, T) = avg (Maj.Com.late m.K m.made) fun y => if t.1.1 < 3 * ρ.nb then
      avg (unif (Val G)) fun b => g y (((t.1.1 + 1, if new then update t.1.2 (point name k m y) (some b) else t.1.2), t.2), T)
      else g y (t, T) := by
  rw [picked, val_bind]
  refine (val_below (R := Ask.Reply) (inBox (3 * ρ.nb) new) _ _ _ (.set (picks name k m)) _).trans ?_
  rw [Shared.Gauss.Tool.Hyb.avg_map, redraw]
  by_cases h : t.1.1 < 3 * ρ.nb
  · rw [if_pos ⟨h, thin name k m⟩, lazyT_draw, avg_bind', picks, Shared.Gauss.Tool.Hyb.avg_map]
    refine congrArg _ (funext fun x => ?_)
    rw [if_pos h, lazyT_draw, avg_bind']
    refine Eq.trans ?_ ((congrArg (avg · _) (Shared.Circuit.Base.uniform_map_equiv (Equiv.funUnique (Fin 1) (Val G)))).symm.trans (Shared.Gauss.Tool.Hyb.avg_map ..)).symm
    refine congrArg _ (funext fun y => (avg_pure _ _).trans ((val_pure ..).trans ?_))
    cases new
    · rfl
    · exact congrArg (fun S => g x (((_, S), _), _)) (by simp only [if_true, Redraw.write]; congr; exact Subsingleton.elim _ _)
  · rw [if_neg fun e => h e.1, lazyT_ret, avg_pure]
    simp only [if_neg h]
    exact val_sample ..
attribute [local irreducible] Engine.Shared.answer layer
theorem run_eq (y) (z : Ground K k) (t T) (g : y.Reply × Floor K k → _ → ℝ≥0∞) :
    val (under0 K ρ new) g (runB K ρ k y (z.1, z.2.1)) (t, KeyStore.Chain.join (V := fun _ => Block) T z.2.2) =
      avg (run K ρ k y z) fun r => g (r.1, r.2.1, r.2.2.1) (t, KeyStore.Chain.join (V := fun _ => Block) T r.2.2.2) := by
  rw [runB, val_map, run, Shared.Gauss.Tool.Hyb.avg_map, Toss.lawU_upper, Shared.Gauss.Tool.Hyb.avg_map]
  exact val_far ..
theorem step_eq (y) (z : Ground K k) (t T) (g : y.Reply × Floor K k → _ → ℝ≥0∞) :
    val (under0 K ρ new) g (stepB K ρ k y (z.1, z.2.1)) (t, KeyStore.Chain.join (V := fun _ => Block) T z.2.2) =
      avg (step K ρ k y z) fun r => g (r.1, r.2.1, r.2.2.1) (t, KeyStore.Chain.join (V := fun _ => Block) T r.2.2.2) := by
  cases y with
  | pass c v =>
    rw [stepB, step]
    split
    exacts [run_eq k K ρ new (.pass c v) .., pure_both rfl]
  | base y => exact run_eq k K ρ new (.base (.inl y)) ..
  | start j t => exact run_eq k K ρ new (.start j t) ..
  | audit c => exact run_eq k K ρ new (.audit c) ..
  | coin e d => exact run_eq k K ρ new (.coin e d) ..
  | reply c r held off => exact run_eq k K ρ new (.reply c r held off) ..
  | look => exact run_eq k K ρ new .look ..
theorem box_step (y : Call F D) (z : (Ground K k × Blocks) × (ℕ × Coins G) × Coins G) (g) :
    avg (Maj.Com.under (under0 K ρ new) (boxT name K ρ k) y (laid k K z)) g =
      avg (realH K ρ k (boxer name ρ k new) y z) fun r => g (r.1, laid k K r.2) := by
  refine (avg_under ..).trans ?_
  rcases y with y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | _ | s | s | m
  · rw [boxT, val_map, realH, Shared.Gauss.Tool.Hyb.avg_map]
    exact step_eq k K ρ new y z.1.1 ..
  · rw [boxT, val_map, realH, Shared.Gauss.Tool.Hyb.avg_map]
    exact step_eq k K ρ new (.start j t) z.1.1 ..
  · rw [boxT, val_map, realH, Shared.Gauss.Tool.Hyb.avg_map]
    refine (val_below (R := Ask.Reply) (inBox (3 * ρ.nb) new) _ _ _ (.ask p) _).trans ?_
    rw [Shared.Gauss.Tool.Hyb.avg_map, redraw, lazyT_map, Shared.Gauss.Tool.Hyb.avg_map]
    simp only [boxer, asked, laid, Shared.Gauss.Tool.Hyb.avg_map]
    cases z.2.1.2 p with
    | some b => exact pure_both rfl
    | none => simp only [Option.elim_none, lazyT_call, Shared.Gauss.Tool.Hyb.avg_map]
  · by_cases h : e = .four
    · rw [boxT, realH, if_pos h]
      exact pure_both (congrArg (fun s => g ((), ((_, s), _), _)) (if_pos h))
    · rw [boxT, realH, if_neg h]
      exact pure_both (congrArg (fun s => g ((), ((_, s), _), _)) (if_neg h))
  · exact pure_both rfl
  · rw [boxT, val_map, realH, Shared.Gauss.Tool.Hyb.avg_map]
    simp only [readB, block, laid]
    cases z.1.2.1.1 s with
    | some b => exact pure_both rfl
    | none =>
      refine (val_table (V := Side K) (inBox (3 * ρ.nb) new) _ _ _ (Sum.inl s) _).trans (Eq.trans ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
      exact tab_left (V := fun _ => Block) (V' := K.V) _ _ _ _ s fun r => g (r.1, ((z.1.1.1, z.1.1.2.1), z.1.2.1), z.2, r.2)
  · exact pure_both rfl
  have wr (y t) : val (under0 K ρ new) (fun r t => g (r.1, r.2, t)) ((fun W => (y, (laid k K z).1.1, W)) <$>
      if m.Keys then sample (k.write { m with y := y } (laid k K z).1.2) else pure (laid k K z).1.2) (t, (laid k K z).2.2) =
      avg (write k { m with y := y } z.1.2) fun W => g (y, laid k K ((z.1.1, W), t)) := by
    rw [val_map, write]
    by_cases h : m.Keys
    · rw [if_pos h, if_pos (by exact h), val_sample, Shared.Gauss.Tool.Hyb.avg_map]; rfl
    · rw [if_neg h, if_neg (by exact h)]; exact pure_both rfl
  rw [boxT, val_bind, realH, avg_bind']
  simp only [Shared.Gauss.Tool.Hyb.avg_map, boxer]
  by_cases h : Good G m.source
  swap
  · rw [if_neg h, if_neg h, val_pure, avg_pure]; exact wr ..
  rw [if_pos h, if_pos h]
  refine (picked_eq name k K ρ new m z.2 _ _).trans ?_
  rw [avg_bind']
  refine congrArg _ (funext fun y => ?_)
  by_cases q : z.2.1.1 < 3 * ρ.nb
  · rw [if_pos q, if_pos q, Shared.Gauss.Tool.Hyb.avg_map]; exact congrArg _ (funext fun b => wr ..)
  · rw [if_neg q, if_neg q, avg_pure]; exact wr ..
variable (A : F.I → Prog (Act (upper F)) Reply α)
theorem boxed_eq : ENNReal.ofReal ((boxGame G (3 * ρ.nb) new).chance ((boxing name gate K ρ k).run A)) = atBox name K ρ k gate A new := by
  rw [box_chance]
  refine (val_aside ..).trans ((val_bind ..).trans ?_)
  refine (congrArg (fun T => val _ _ _ (_, T)) (join_none (V := fun _ : Option Piece => Block) (V' := K.V)).symm).trans ?_
  refine (val_far ..).trans ?_
  refine (congrArg (avg · _) (lazyT_map ..)).trans ((Shared.Gauss.Tool.Hyb.avg_map ..).trans ?_)
  unfold atBox played start
  refine congrArg _ (funext fun y => (val_bind ..).trans ?_)
  refine (val_stack (under0 K ρ new) _ (boxT name K ρ k) (boxing name gate K ρ k).host Prod.mk (fun _ _ _ => rfl)
    (fun a s t => val (under0 K ρ new) (fun b _ => indB b) (far K ((after K k).last a s.2.1.2)) t)
    (fun a z => val (under0 K ρ new) (fun b _ => indB b) (far K ((after K k).last a z.1.1.2)) z.2)
    (fun _ _ _ _ => rfl) _ _ _ _).trans ?_
  refine (val_embed (laid k K) (box_step name k K ρ new) _ _
    (((.empty, ((k.1, y.1.2), none), y.2), k.first, fun _ => none), (0, fun _ => none), fun _ => none)).trans ?_
  refine congrArg (val _ · _ _) (funext fun a => funext fun z => (val_far ..).trans ?_)
  rw [Toss.pay, lazy_eq_map, ← Shared.Gauss.Tool.Hyb.avg_ind, Shared.Gauss.Tool.Hyb.avg_map]; rfl
theorem boxes : Boxes := fun G F α D name gate K ρ o A v M _ _ _ _ hP hv hM k => by
  have ne : Nonempty (boxing name gate K ρ k).σ :=
    ⟨(.empty, (.empty, (k.1, (lazyT K.ν K.init fun _ => none).support_nonempty.some.1.2), none), k.first)⟩
  have own := (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (boxing_steps name gate K ρ k o)
  have h := tools.redraws _ _ (Val G) ((boxing name gate K ρ k).run A) (v.under (max · 1) (1 * (M + 2))) (3 * ρ.nb) (1 / 2 ^ 512) false
    (by positivity) (by
      convert (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (boxing_profile name gate K ρ k hP)).1 ne A v _ own hv using 2 with x
      · cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have e (new) : (atBox name K ρ k gate A new).toReal = (boxGame G (3 * ρ.nb) new).chance ((boxing name gate K ρ k).run A) := by
    rw [← boxed_eq]; exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  rw [e, e]
  exact h
end MoulinUnaided.Whole.CrsLayer.Land
