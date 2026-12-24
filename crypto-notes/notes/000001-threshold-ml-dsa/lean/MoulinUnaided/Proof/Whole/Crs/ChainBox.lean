import Moulin.Proof.Majority.Roster.LoneChainBox
import MoulinUnaided.Proof.Whole.Crs.ChainBoxCount
import MoulinUnaided.Proof.Whole.Crs.ChainSteps
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Function
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazyT lazyT_map)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_pure val_bind val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (avg_under val_right val_below val_table val_stack)
open MoulinUnaided.Whole.KeyStore.Chain (val_embed pure_both join join_none tab_left lazyT_right late_fst pay_eq)
variable {G : Setup} {F : Face G} {α β Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {D : Finset (Fin 256)}

variable (k : Supply D G)
theorem thin (m : Lead G) (x : Option Piece) : ((picks k m).map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ y, k.total { m with y := y } = y.1 + c := ⟨m.rest + forced k m.source m.e m.d, fun y => add_assoc ..⟩
  have e : ((picks k m).map fun z => x ∈ z.1) = (unif Piece).map fun a => x ∈ [some (a + c)] := by
    rw [← late_fst m.K m.made, picks, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by simp only [comp_apply, hc])
  rw [e, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, card_piece, List.mem_singleton, true_iff, eq_iff_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine mul_le_of_le_one_left' ?_
  have : #{a | x = some (a + c)} ≤ 1 := card_le_one.2 fun a ha b hb =>
    add_right_cancel (Option.some.inj ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2))
  exact_mod_cast this

def redraw (new : Bool) : (x : Ask) → ℕ × Blocks → Prog (Option Piece) (fun _ => Block) (x.Reply × ℕ × Blocks)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < 1 ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) then
      .draw p fun z => .draw (unif (Fin z.1.length → Block)) fun y =>
        .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
abbrev inBox (new : Bool) (x : Ask) (z : (ℕ × Blocks) × Blocks) : PMF (x.Reply × (ℕ × Blocks) × Blocks) :=
  (lazyT (V := fun _ => Block) (fun _ => unif _) (redraw new x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
abbrev boxGame (new : Bool) := Redraw.game (X := Option Piece) (S := Piece × Bits) Block new 1 (1 / 2 ^ 512)
theorem box_chance (new : Bool) (B : Caller Ask.Reply) : ENNReal.ofReal ((boxGame new).chance B) =
    val (inBox new) (fun b _ => indB b) (B ()) ((0, fun _ => none), fun _ => none) := by
  have e : boxGame new = Hop.box (fun _ => unif _) (0, fun _ => none) (redraw new) fun _ => True := by
    unfold boxGame Redraw.game
    congr 1
    funext x s
    cases x
    · rfl
    · simp only [redraw]; congr
  rw [e, Toss.box_eq]
variable (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G) (n : ℕ) (new : Bool)
abbrev under0 := Maj.Com.beside (V := Side K) (inBox new) (laws (fun _ => unif _) K.ν)
def laid (z : Base K × Written × (ℕ × Blocks) × Blocks) : (Moulin.Engine.World G × K.σ × Written) × ((ℕ × Blocks) × Blocks) × Tab (Side K) :=
  ((z.1.1, z.1.2.1.1, z.2.1), z.2.2, Chain.join (V := fun _ => Val G) z.1.2.2 z.1.2.1.2)
theorem val_far (p : Prog K.Z K.V β) (t T T') (g : β → ((ℕ × Blocks) × Blocks) × Tab (Side K) → ℝ≥0∞) :
    val (under0 K new) g (far K p) (t, Chain.join (V := fun _ => Val G) T T') =
      avg (lazyT K.ν p T') fun r => g r.1 (t, Chain.join (V := fun _ => Val G) T r.2) :=
  (val_right ..).trans (lazyT_right _ _ p T T' fun r => g r.1 (t, r.2))
theorem lazyT_call (s : Option Piece) (T : Blocks) :
    lazyT (V := fun _ => Block) (fun _ => unif Block) (call s) T = asked s T := by
  unfold asked tab
  cases h : T s with
  | some v => exact lazyT_ask_some _ h
  | none => exact lazyT_ask_none _ h
theorem readB_eq (s : Option Piece) (z : Written × (ℕ × Blocks) × Blocks) (T) (g : Block × Written → _ → ℝ≥0∞) :
    val (under0 K new) (fun b => g (b, z.1)) (readB K s z.1) (z.2, T) =
      avg ((boxer new n k).read s z) fun r => g (r.1, r.2.1) (r.2.2, T) := by
  simp only [readB, boxer]
  cases z.1.1 s with
  | some b => exact pure_both rfl
  | none =>
    refine (val_below (R := Ask.Reply) (inBox new) _ _ _ (.ask s) _).trans ?_
    rw [Tool.Hyb.avg_map, redraw, lazyT_map, Tool.Hyb.avg_map]
    cases z.2.1.2 s with
    | some b => exact pure_both rfl
    | none => simp only [Option.elim_none, lazyT_call, Tool.Hyb.avg_map]
theorem picked_eq (m : Lead G) (t : (ℕ × Blocks) × Blocks) (T) (g : Piece × Bits → _ → ℝ≥0∞) :
    val (under0 K new) g (picked K k m) (t, T) = avg (Maj.Com.late m.K m.made) fun y => if t.1.1 < 1 then avg (unif Block) fun b =>
      g y (((t.1.1 + 1, if new then update t.1.2 (some (k.total { m with y := y })) (some b) else t.1.2), t.2), T)
      else g y (t, T) := by
  rw [picked, val_bind]
  refine (val_below (R := Ask.Reply) (inBox new) _ _ _ (.set (picks k m)) _).trans ?_
  rw [Tool.Hyb.avg_map, redraw]
  by_cases h : t.1.1 < 1
  · rw [if_pos ⟨h, thin k m⟩, lazyT_draw, avg_bind', picks, Tool.Hyb.avg_map]
    refine congrArg _ (funext fun x => ?_)
    rw [if_pos h, lazyT_draw, avg_bind']
    refine Eq.trans ?_ ((congrArg (avg · _) (Shared.Circuit.Base.uniform_map_equiv (Equiv.funUnique (Fin 1) Block))).symm.trans (Tool.Hyb.avg_map ..)).symm
    refine congrArg _ (funext fun y => (avg_pure _ _).trans ((val_pure ..).trans ?_))
    cases new
    · rfl
    · exact congrArg (fun S => g x (((_, S), _), _)) (by simp only [if_true, Redraw.write]; congr; exact Subsingleton.elim _ _)
  · rw [if_neg fun e => h e.1, lazyT_ret, avg_pure]
    simp only [if_neg h]
    exact val_sample ..
attribute [local irreducible] Engine.Shared.answer layer
theorem stepB_eq (s y) (z : Base K × Written × (ℕ × Blocks) × Blocks) (g : y.Reply × _ → ℝ≥0∞) :
    val (under0 K new) (fun r t => g (r.1, r.2, t)) (stepB K ρ s y (laid K z).1) (laid K z).2 =
      avg (moved K ρ s y z.1) fun r => g (r.1, laid K (r.2, z.2)) := by
  rw [stepB, val_map, moved, Tool.Hyb.avg_map, Toss.lawU_upper, Tool.Hyb.avg_map]
  exact val_far ..
theorem box_step (x : Tell F (ComKeys G) Unit) (z : {z : Base K × Written × (ℕ × Blocks) × Blocks // z.2.1.1 none = some (consts k)}) (g) :
    avg (Maj.Com.under (under0 K new) (boxT K ρ n k) x (laid K z.1)) g =
      avg (host K ρ (boxer new n k) x z.1) fun r => g (r.1, laid K r.2) := by
  obtain ⟨z, hz⟩ := z
  refine (avg_under ..).trans ?_
  have read (s : Option Piece) {γ : Type} (f : Block → γ) (g : γ × _ → ℝ≥0∞) :
      val (under0 K new) (fun r t => g (r.1, r.2, t)) ((fun y => (f y, (laid K z).1)) <$> readB K s z.2.1) (laid K z).2 =
        avg (((boxer new n k).read s z.2).map fun r => (f r.1, z.1, r.2)) fun r => g (r.1, laid K r.2) := by
    rw [val_map, Tool.Hyb.avg_map]
    exact readB_eq k K n new s z.2 _ fun r t => g (f r.1, (z.1.1, z.1.2.1.1, r.2), t)
  have first : (boxer new n k).read none z.2 = .pure (consts k, z.2) := by simp only [boxer, hz, Option.elim_some]
  rcases x with y | ⟨j, a, b | ⟨s, i⟩⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, i⟩) | m
  · rw [boxT, host, Tool.Hyb.avg_map]
    exact stepB_eq ..
  · rw [boxT, host, first, PMF.pure_bind, Tool.Hyb.avg_map]
    exact stepB_eq K ρ new _ (.start j a) z g
  · rw [boxT, host, first, PMF.pure_bind, avg_bind', val_bind]
    refine (readB_eq k K n new (some s) z.2 _ fun r t => val (under0 K new) (fun r t => g (r.1, r.2, t))
      (stepB K ρ ((consts k).str r.1) (.start j a) (z.1.1, z.1.2.1.1, r.2)) t).trans (congrArg _ (funext fun b => ?_))
    rw [Tool.Hyb.avg_map]
    exact stepB_eq K ρ new _ (.start j a) (z.1, b.2) g
  · rw [boxT, val_map, host, Tool.Hyb.avg_map]
    refine (val_table (V := Side K) (inBox new) _ _ _ (Sum.inl p) _).trans ?_
    exact tab_left (V := fun _ => Val G) (V' := K.V) _ _ _ _ p fun r => g (r.1, (laid K z).1, z.2.2, r.2)
  · exact pure_both rfl
  · exact pure_both rfl
  · exact read s id g
  · rw [boxT, host, first, PMF.pure_map]
    exact pure_both rfl
  · exact read (some s) (fun y => (y.keys false, y.keys false)) g
  · by_cases q : m.Keys
    swap
    · simp only [boxT, host, if_neg q]
      exact pure_both rfl
    simp only [boxT, laid, host, boxer, Tool.Hyb.avg_map, if_pos q]
    by_cases h : m.n = n
    · rw [if_pos h, if_pos h, val_map, picked_eq, avg_bind']
      refine congrArg _ (funext fun y => ?_)
      split_ifs
      · rw [Tool.Hyb.avg_map]
      · rw [Tool.Hyb.avg_map]
      · rw [avg_pure]
    · rw [if_neg h, if_neg h, val_map, val_sample, Tool.Hyb.avg_map]
theorem box_keeps (x : Tell F (ComKeys G) Unit) (z : Base K × Written × (ℕ × Blocks) × Blocks) :
    ∀ r ∈ (host K ρ (boxer new n k) x z).support, r.2.2.1.1 none = z.2.1.1 none := fun r hr => by
  have rd {s z r} (h : r ∈ ((boxer new n k).read s z).support) : r.2.1 = z.1 := by
    simp only [boxer] at h
    cases e : z.1.1 s with
    | some b => rw [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; rfl
    | none =>
      rw [e] at h
      cases e' : z.2.1.2 s with
      | some b => rw [e'] at h; cases (PMF.mem_support_pure_iff _ _).1 h; rfl
      | none => rw [e'] at h; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  rcases x with y | ⟨j, a, b | ⟨s, i⟩⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, i⟩) | m
  rotate_right
  · simp only [host, boxer] at hr
    split_ifs at hr
    rotate_right
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
    all_goals obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    iterate 2
      obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      first | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl) | (cases (PMF.mem_support_pure_iff _ _).1 h; rfl)
    · obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      cases (PMF.mem_support_pure_iff _ _).1 h; rfl
    · obtain ⟨_, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h'
      dsimp only
      exact Chain.upd_ne (β := fun _ => Option Block) (Option.some_ne_none _).symm _ _
    · obtain ⟨_, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      cases (PMF.mem_support_pure_iff _ _).1 h'; rfl
  rotate_left
  · obtain ⟨_, h, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact congrArg (·.1 none) (rd h)
  · obtain ⟨_, h, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨_, h', hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact congrArg (·.1 none) ((rd h').trans (rd h))
  all_goals first
    | (obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; first | rfl | exact congrArg (·.1 none) (rd h))
    | (cases (PMF.mem_support_pure_iff _ _).1 hr; rfl)
theorem val_on {Q σ τ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (f : τ → σ)
    (I : τ → Prop) (step : ∀ x t g, I t → avg (h x (f t)) g = avg (h' x t) fun r => g (r.1, f r.2))
    (keep : ∀ x t, I t → ∀ r ∈ (h' x t).support, I r.2) (fin : β → σ → ℝ≥0∞) (p : Prog Q R β) (t : τ) (i : I t) :
    val h fin p (f t) = val h' (fun a t => fin a (f t)) p t := by
  induction p generalizing t with
  | ret a => simp only [Tool.Hyb.val_ret]
  | draw p k ih => simp only [Tool.Hyb.val_draw, ih _ t i]
  | ask x k ih =>
    rw [Tool.Hyb.val_ask, Tool.Hyb.val_ask, step x t _ i]
    exact Chain.avg_congr fun r hr => ih r.1 r.2 (keep x t i r hr)
variable (A : F.I → Prog (Act (upper F)) LatticeCommit.Reply α)
theorem boxed_eq : ENNReal.ofReal ((boxGame new).chance ((boxing name gate K ρ n k).run A)) = boxed name gate K ρ A n new k := by
  rw [box_chance]
  refine (val_aside ..).trans ((val_bind ..).trans ?_)
  refine (congrArg (fun T => val _ _ _ (_, T)) (join_none (V := fun _ : Point G => Val G) (V' := K.V)).symm).trans ?_
  refine (val_far ..).trans ?_
  refine (congrArg (avg · _) (lazyT_map ..)).trans ((Tool.Hyb.avg_map ..).trans ?_)
  unfold boxed played start worth
  refine congrArg _ (funext fun y => (val_bind ..).trans ?_)
  refine (val_stack (under0 K new) _ (boxT K ρ n k) (boxing name gate K ρ n k).host Prod.mk (fun _ _ _ => rfl)
    (fun a s t => val (under0 K new) (fun b _ => indB b) ((· && !s.2.2.2.2) <$> far K (K.last a s.2.2.1)) t)
    (fun a z => val (under0 K new) (fun b _ => indB b) ((· && !z.1.2.2.2) <$> far K (K.last a z.1.2.1)) z.2)
    (fun _ _ _ _ => rfl) _ _ _ _).trans ?_
  refine (val_on (laid K) (·.2.1.1 none = some (consts k)) (fun x t g i => box_step k K ρ n new x ⟨t, i⟩ g)
    (fun x t i r hr => (box_keeps k K ρ n new x t r hr).trans i) _ _
    ((⟨[], [], [], []⟩, (y.1.2, y.2), fun _ => none), k.first, (0, fun _ => none), fun _ => none) rfl).trans ?_
  refine congrArg (val _ · _ _) (funext fun a => funext fun z => ?_)
  exact (val_map ..).trans ((val_far ..).trans (pay_eq K a.1 z.1.2.1 z.2.1.2))
theorem boxes : Boxes := fun G F α D name gate K ρ o A v M _ _ _ _ hP hv hM n k => by
  have ne : Nonempty (boxing name gate K ρ n k).σ :=
    ⟨(.empty, ⟨[], [], [], []⟩, (lazyT K.ν K.init fun _ => none).support_nonempty.some.1.2, k.first)⟩
  have own := (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (boxing_steps name gate K ρ n k o)
  have h := tools.redraws _ _ Block ((boxing name gate K ρ n k).run A) (v.under (max · 1) (2 * (M + 2))) 1 (1 / 2 ^ 512) false
    (by positivity) (by
      convert (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (boxing_profile name gate K ρ n k hP)).1 ne A v _ own hv using 2 with x
      · cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add, show 2 * (M + 2) = 2 * M + 4 by ring] at h
  have e (new) : (boxed name gate K ρ A n new k).toReal = (boxGame new).chance ((boxing name gate K ρ n k).run A) := by
    rw [← boxed_eq]; exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  rw [e, e]
  exact h
end MoulinUnaided.Whole.CrsLayer.Chain
