import Graupel.Proof.LastMessage.EndBox
import Graupel.Proof.LastMessage.EndSplit
import Graupel.Proof.OneMore.EndDefs
open Common.Hop Graupel.Proof.Hops Graupel.Proof.Sign.SetAt Graupel.Rejection
/-! # Graupel: the two games with one write are the two worlds of the box that draws points and sets them anew -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common (Layer Gains)
open Graupel.Proof.Figures (coin)
open Graupel (RealPair)
open Graupel.Proof.Hops.Core (avg_bind')
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_bind with_map with_pure with_sample)
open Graupel.Proof.Sign.Table (routed)
open Graupel.Proof.Sign.SetAt hiding boxed kept after left listed room serve_eq proj calls_opens serve_spends worth
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Q' α δ : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (E : Engine)

/-! ## The step that mends the writes -/
section
variable (up : (z : Inner) → Prog Q R z.Ans) (r : (x : Q) → Prog Q' R' (R x)) (k : Plain)
def mending (x : Open) (mu : Bytes) (set : Cover) (a : Vec 6 Fq × Option Held × Cover) : Prog Q R (Vec 6 Fq × Option Held × Cover) := do
  let u ← each 16 fun j => up (.inl (.h (x.cells k.pk.A mu a.1 j)))
  (fun c => mend set (x.cells k.pk.A mu a.1) a (firstGood c)) <$> balls (read up set) u
theorem single_opens (x mu b set) :
    (single C E up k).opens x mu b set = (sparing C E up k).opens x mu b set >>= mending up k x mu set := rfl
theorem via_mending (x mu set a) : (mending up k x mu set a).via r = mending (fun z => (up z).via r) k x mu set a := by
  simp only [mending, Hop.via_bind, balls, Table.via_each, Hop.via_map, via_read]
theorem via_single (x mu b set) :
    ((single C E up k).opens x mu b set).via r = (single C E (fun z => (up z).via r) k).opens x mu b set := by
  rw [single_opens, single_opens, Hop.via_bind, ← routed_sparing C E up r k]
  exact congrArg _ (funext fun a => via_mending up r k x mu set a)
theorem routed_single : routed r (single C E up k) = single C E (fun z => (up z).via r) k := by
  have e := routed_sparing C E up r k
  have o : (routed r (single C E up k)).opens = (single C E (fun z => (up z).via r) k).opens := by
    funext x mu b set; exact via_single C E up r k x mu b set
  show ({ routed r (sparing C E up k) with opens := (routed r (single C E up k)).opens } : Code _ _ _ _ _ _) = _
  rw [e, o]; rfl
theorem fixed_mending (G : (z : Inner) → z.Ans) (x mu set a) : fixed G (mending call k x mu set a) = .pure (mend set
    (x.cells k.pk.A mu a.1) a (firstGood (ballsOf (seen G set) fun j => G (.inl (.h (x.cells k.pk.A mu a.1 j)))))) :=
  (Yields.each (α := Out) (fun j => Yields.call G (.inl (.h (x.cells k.pk.A mu a.1 j)))) _).trans
    ((yields_balls (yields_vis G set) _).map _).fixed
end
theorem mend_erased (set y w h j) : mend set y (w, h, erase set y) j = (w, h, erase set y) := by
  unfold mend; split
  · exact congrArg (Option.elim · _ _) (erase_at _)
  · rfl

/-! ## The layer -/
def accepted (x : Open) (A : Mat) (mu : Bytes) (μ : RealPair) (u : Vec 6 Fq) : PMF (List Bytes × Pair) :=
  (noisyResponse x.dev μ).map fun Z => (listOf x A mu (image A Z - u), Z)
def drawing (k : Plain) (x : Open) (mu : Bytes) (b : E.Block) (o : Fin 16 → Out) (c : Fin 16 → Challenge) :
    Prog SetAt.Below SetAt.Below.Ans (Vec 6 Fq × Option Held) :=
  (firstGood c).elim ((fun y => (modq y.2, none)) <$> SetAt.drawn (End.listed x k.pk.A mu)) fun j => sample E.P0 >>= fun l =>
    sample (Figures.coin (E.g l * Real.exp (-Rejection.slope * ∑ i, autocorrelation (c j) i * k.r i) / most)) >>= fun acc =>
      if acc then (fun Z => (image k.pk.A Z - scale (c j) k.T, some (Sign.kept o j (l, some Z)))) <$>
        SetAt.drawn (accepted x k.pk.A mu (scaledNonce (E.nonce b x.k) - x.u) (scale (c j) k.T))
      else (fun y => (modq y.2, some (Sign.kept o j (l, none)))) <$> SetAt.drawn (End.listed x k.pk.A mu)
def shot (k : Plain) (x : Open) (mu : Bytes) (b : E.Block) (set : Cover) : Prog SetAt.Below SetAt.Below.Ans (Vec 6 Fq × Option Held × Cover) :=
  sample values >>= fun o => balls (read asking set) o >>= fun c =>
    (fun r => (r.1, r.2, set.put (x.cells k.pk.A mu r.1) o)) <$> drawing E k x mu b o c
def branch (k : Plain) (x : Open) (mu : Bytes) (b : E.Block) (set : Cover) (d : Bool) :=
  if d then shot E k x mu b set
  else SetAt.drawn (End.listed x k.pk.A mu) >>= fun y => unwritten E asking k x mu set (modq y.2)
def boxing (k : Plain) : Code SetAt.Below.Ans Inner.Ans E.Block (Fin 8) Unit Cover :=
  { End.boxing C E k with
    opens := fun x mu b set => sample (Figures.coin most) >>= fun d => branch E k x mu b set d >>= mending asking k x mu set }
def toBox : Layer Given InReply Output Unit (Redraw.Call.Reply (X := Bytes) (S := Pair) Out) Bool :=
  { End.toBox C E with host := hosting C (boxing C E) (·.pk) }

/-! ## Steps -/
variable (g : Table) (new : Bool) {k : Plain}
theorem room' {A : Mat} (good : Smooth A) (x : Open) (mu μ u y) : ((accepted x A mu μ u).map fun z => y ∈ z.1) True ≤ .ofReal eCell := by
  have near := avg_accepted good x.wide μ u fun w => if ∃ j, x.cells A mu w j = y then 1 else 0
  have cells := cells_unif x A mu y
  rw [chance_avg] at cells
  have half (n : ℕ) : (2 : ℝ) * (1 / 2 ^ (n + 1)) = 1 / 2 ^ n := by rw [pow_succ]; field_simp
  have sq : phi * phi ≤ 2 := by
    have b : phi ≤ 1.1 := by unfold phi; rw [div_le_iff₀ (by norm_num)]; norm_num
    nlinarith [phi_nonneg]
  refine le_trans (le_of_eq ?_) (near.trans ((mul_le_mul_right (le_of_eq_of_le ?_ cells) _).trans ?_))
  · rw [accepted, PMF.map_comp, PMF.map_apply]
    refine tsum_congr fun Z => ?_
    simp only [listOf, comp, eq_iff_iff, true_iff, List.mem_map, List.mem_finRange, true_and, mul_ite, mul_one, mul_zero]
  · exact congrArg _ (funext fun w => by congr)
  · rw [← ENNReal.ofReal_mul phi_nonneg, ← ENNReal.ofReal_mul (mul_nonneg phi_nonneg phi_nonneg)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right sq (by positivity)).trans_eq (half 5359))
theorem down_drawing (good : Smooth k.pk.A) (x mu b o c) {n : ℕ} (h : n < C.tries) (T : Cover) :
    SetAt.down C g new (n, T) (drawing E k x mu b o c) = (after k.pk.A k.T o c (End.outcome E k x b true)).bind fun r =>
      values.map fun u => (r, n + 1, if new then T.put (x.cells k.pk.A mu r.1) u else T) := by
  have plain (a : Option Held) : SetAt.down C g new (n, T) ((fun y => (modq y.2, a)) <$> SetAt.drawn (End.listed x k.pk.A mu)) =
      ((unif (Vec 6 Fq)).map (·, a)).bind fun r => values.map fun u => (r, n + 1, if new then T.put (x.cells k.pk.A mu r.1) u else T) := by
    refine (with_map ..).trans ((congrArg _ (down_listed' C g new x _ mu h T)).trans ?_)
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, modq_raised]
  unfold drawing after
  cases firstGood c with
  | none => exact plain none
  | some j =>
    simp only [Option.elim, End.outcome, if_true, LastMessage.kept, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun l => congrArg (PMF.bind _) (funext fun acc => ?_))
    cases acc
    · simp only [Rejection.outcome, Bool.false_eq_true, if_false, law_pure, PMF.pure_bind, shownW, Option.elim]
      exact plain _
    · simp only [Rejection.outcome, if_true, PMF.bind_map, comp_def, shownW, Option.elim, law_pure, PMF.pure_map, PMF.pure_bind]
      refine (with_map ..).trans ((congrArg _ (down_drawn C g new (room' good x mu _ _) h T)).trans ?_)
      rw [accepted, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun Z => (PMF.map_comp ..).trans ?_)
      exact unif_put T _ fun T' => ((image k.pk.A Z - scale (c j) k.T, some (Sign.kept o j (l, some Z))), n + 1,
        if new then T' else T)
theorem down_mending (x mu set a t) : SetAt.down C g new t (mending asking k x mu set a) = .pure (mend set (x.cells k.pk.A mu a.1) a
    (firstGood (ballsOf (seen (look (merged g) t.2) set) fun j => seen (merged g) t.2 (x.cells k.pk.A mu a.1 j))), t) := by
  have w := via_mending call asking k x mu set a
  rw [call_via] at w
  rw [← w, down_via, fixed_mending, PMF.pure_map]; rfl
theorem down_shot (good : Smooth k.pk.A) (x mu b) (s : Covers) {n : ℕ} (h : n < C.tries) :
    SetAt.down C g new (n, s.2) (shot E k x mu b s.1) = values.bind fun o =>
      (after k.pk.A k.T o (ballsOf (seen (merged g) (vis s)) o) (End.outcome E k x b true)).bind fun r => values.map fun u =>
        ((r.1, r.2, s.1.put (x.cells k.pk.A mu r.1) o), n + 1, if new then s.2.put (x.cells k.pk.A mu r.1) u else s.2) := by
  refine congrArg (PMF.bind _) (funext fun o => (yields_balls (yields_read' C g new n s) o _).trans ((with_map ..).trans ?_))
  rw [show lawWith (SetAt.low C g new) _ (n, s.2) = _ from down_drawing C E g new good x mu b o _ h s.2]
  simp only [PMF.map_bind, PMF.map_comp, comp_def]
theorem balls_look (s : Covers) (x : Open) (mu w u o) :
    ballsOf (seen (look (merged g) (s.2.put (x.cells k.pk.A mu w) u)) s.1) o = ballsOf (seen (merged g) (vis s)) o := funext fun j => by
  have := congrFun (balls_put (A := k.pk.A) (merged g) s.2 x mu w u o) j
  unfold ballsOf at this ⊢
  rw [seen_vis, seen]
  cases s.1 (take 48 (o j)); exacts [this, rfl]
theorem fixed_single (G : (z : Inner) → z.Ans) (x mu b) (s : Covers) : fixed G ((twin C E false k).opens x mu b s) =
    ((Figures.coin most).bind fun d => (if d then fixed (look G s.2) ((writing C E call k).opens x mu b s.1) else
      (unif (Vec 6 Fq)).bind fun w => fixed (look G s.2) (unwritten E call k x mu s.1 w)).bind fun a =>
        fixed (look G s.2) (mending call k x mu s.1 a)).map fun r => (r.1, r.2.1, r.2.2, s.2) := by
  have e := via_single C E call (reading call s.2) k x mu b s.1
  rw [call_via] at e
  have e' : (twin C E false k).opens x mu b s =
    (fun r => (r.1, r.2.1, r.2.2, s.2)) <$> (single C E (reading call s.2) k).opens x mu b s.1 := rfl
  rw [e', fixed_map, ← e, fixed_through _ (fixed_reading G s.2), single_opens, fixed_bind, sparing_opens, ← PMF.bind_bind]
  refine congrArg (fun p => (PMF.bind p _).map _) ((Core.fixed_sample ..).trans (congrArg (PMF.bind _) (funext fun d => ?_)))
  cases d
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact Core.fixed_sample ..
  · rw [if_pos rfl, if_pos rfl]
theorem opens_eq (good : Good k.pk.A) (x mu b) (s : Covers) {n : ℕ} (h : n < C.tries) :
    SetAt.down C g new (n, s.2) ((boxing C E k).opens x mu b s.1) = (fixed (merged g) ((twin C E new k).opens x mu b s)).map
      fun r => ((r.1, r.2.1, r.2.2.1), n + 1, r.2.2.2) := by
  have start : SetAt.down C g new (n, s.2) ((boxing C E k).opens x mu b s.1) = (Figures.coin most).bind fun d =>
      (SetAt.down C g new (n, s.2) (branch E k x mu b s.1 d)).bind fun y => SetAt.down C g new y.2 (mending asking k x mu s.1 y.1) :=
    congrArg (PMF.bind _) (funext fun d => with_bind (SetAt.low C g new) (branch E k x mu b s.1 d) _ _)
  rw [start]
  cases new
  · rw [fixed_single, PMF.map_comp, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    cases d
    · rw [branch, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, down_no C E g _ x mu s h]
      simp only [Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def, down_mending,
        fixed_mending, PMF.pure_map]
      rfl
    · rw [branch, if_pos rfl, if_pos rfl, down_shot C E g _ good.1 x mu b s h, fixed_writing, seen_look]
      simp only [Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def, down_mending,
        fixed_mending, PMF.pure_map]
      rfl
  · rw [fixed_twin, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    cases d
    · rw [branch, if_neg Bool.false_ne_true, down_no C E g _ x mu s h, PMF.bind_comm, opening, PMF.map_bind, PMF.bind_bind]
      refine congrArg _ (funext fun o => ?_)
      rw [after_rejecting, PMF.bind_bind, PMF.bind_bind, PMF.map_bind]
      refine congrArg _ (funext fun w => ?_)
      have e : (fun j => look (merged g) (s.2.put (x.cells k.pk.A mu w) o) (.inl (.h (x.cells k.pk.A mu w j)))) = o :=
        seen_put _ s.2 x mu w o good.2
      simp only [if_true, fixed_unwritten, e, balls_look, PMF.bind_map, PMF.map_bind, comp_def, down_mending, mend_erased, placed,
        Bool.false_eq_true, if_false, PMF.map_comp]
      exact congrArg _ (funext fun q => (PMF.map_const ..).symm)
    · rw [branch, if_pos rfl, down_shot C E g _ good.1 x mu b s h, opening]
      simp only [if_true, PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def, down_mending, balls_look,
        seen_put _ _ _ _ _ _ good.2, PMF.map_comp]
      rfl
theorem serve_eq (good : Good k.pk.A) (x) (t : Tries E.Block) (s : Covers) :
    SetAt.down C g new (t.used.length, s.2) ((boxing C E k).serve C k.pk x (t, s.1)) =
      (fixed (merged g) ((twin C E new k).serve C k.pk x (t, s))).map
        fun r => ((r.1, r.2.1, r.2.2.1), r.2.1.used.length, r.2.2.2) := by
  by_cases h : ∃ y b m, x = .use (.moment y) ∧ Ready C y t b ∧ y.m = some m
  · obtain ⟨x, b, m, rfl, h, e⟩ := h
    rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E new k).hash s) (yields_vis _ _),
      fixed_bind]
    refine (yields_digest (yields_read' C g new _ s) _ _ _).trans ((with_bind ..).trans ?_)
    rw [show lawWith (SetAt.low C g new) _ (t.used.length, s.2) = _ from opens_eq C E g new good x _ b s h.2.2.2, PMF.bind_map,
      PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [fixed_pure, PMF.pure_map]; rfl)
  have same {Q β σ : Type} {R : Q → Type} (c : Code R Inner.Ans E.Block (Fin 8) Unit σ) (o) (s : σ) :
      ({ c with opens := o } : Code R Inner.Ans E.Block (Fin 8) Unit σ).serve C k.pk x (t, s) = c.serve C k.pk x (t, s) := by
    rcases x with z | nb | x | x <;> try rfl
    by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 r), serve_refused _ C _ _ (not_exists.1 r)]
    obtain ⟨b, r⟩ := r
    cases e : x.m with
    | none => rw [serve_split _ C _ _ r e, serve_split _ C _ _ r e]
    | some m => exact (h ⟨x, b, m, rfl, r, e⟩).elim
  exact (congrArg _ (same (β := Unit) (End.boxing C E k) _ s.1)).trans ((End.serve_eq C E g new good.2 x t s).trans
    (congrArg (fun p => (fixed (merged g) p).map _) (same (β := Unit) (End.twin C E new k) _ s).symm))
theorem chance_eq (T : Tools) (B) : (Redraw.game Out new C.tries eCell).chance ((toBox C E).run B) =
    (paired C E new).chance B := by
  rw [Core.Anew.game_eq, comp_on, paired, ← on_via (ν := Inner.dist) (ν' := laws Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => T.tables.1 _ _ _ _ SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : Table) (x s) : fixed g (Law.nest (toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((boxing C E s.1.1).serve C s.1.1.pk x s.1.2)).map fun r => (r.1.1, (s.1.1, r.1.2), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans (PMF.map_comp ..))
  have host' (g : Table) (x s) : fixed g ((hosting C (twin C E new) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((twin C E new s.1).serve C s.1.pk x s.2)).map fun r => (r.1, s.1, r.2) :=
    (fixed_route ..).trans (fixed_map ..)
  have last (g : Table) (o) (s : (toBox C E).σ × ℕ × Cover) :
      fixed g (((toBox C E).last o s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (tested (read asking s.1.2.2) s.1.1.pk s.1.2.1.mus (s.1.2.2 · = none) o)).map
          fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := SetAt.Both) (V := SetAt.Both.Ans) _ (End.proj E) (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E g new good x t.2.1 t.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_tested (yields_read' C g new _ t.2.2) _ _ _ _))).trans ?_)
    rw [fixed_route, spared, ((yields_tested (yields_vis _ _) _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
end Graupel.Proof.Sign.Once
