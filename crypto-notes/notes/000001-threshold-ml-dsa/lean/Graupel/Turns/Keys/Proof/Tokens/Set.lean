import Graupel.Proof.IdealKeygen.LowSet
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.SignSet
open Common.Hop
/-! # After key generation, Graupel with tokens: a good matrix and the written cells of the hash -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
/-- The law of Γ after the two calls, from the secret and the earlier Γ. -/
def gamma : (o : Origin) → Moved o → Common.Pair → Gamma → PMF Gamma
  | .dealer, d, _, γ => pure (γ + d)
  | .ideal, d, s, _ => (IdealKeygen.cutGamma s d.1).map (· + d.2)
theorem move_eq (o : Origin) : move o = fun d k => (gamma o d k.s k.γ).map fun γ => { k with γ } := by
  funext d k; cases o
  exacts [(PMF.pure_map (fun γ => { k with γ }) _).symm, (PMF.map_comp _ _ fun γ => { k with γ }).symm]
section
open Common
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (o : Origin)
/-- The move of the holder, written as a draw of Γ. -/
theorem alike_gamma (L : Layer I R α I' R' α') (mark no lost) (get : L.σ → Proof.Sign.Holder) (put : Proof.Sign.Holder → L.σ → L.σ) (A i) :
    Alike ((Tamper.late L mark no lost fun d s => (fun k => (true, put k s)) <$> sample (move o d (get s))).run A i)
      ((IdealKeygen.sampled L mark no lost (fun d s => gamma o d (get s).s (get s).γ) fun _ γ s => put { get s with γ } s).run A i) := by
  have := IdealKeygen.alike_late L mark no lost (fun d s => gamma o d (get s).s (get s).γ) (fun _ s γ => { get s with γ }) put A i
  rw [move_eq]
  beta_reduce
  exact this
theorem chance_gamma (Γ : Game I R α) (mark no) (get : Γ.σ → Proof.Sign.Holder) (put : Proof.Sign.Holder → Γ.σ → Γ.σ) (A) :
    Game.chance (Tamper.late Γ mark no false fun d s => (fun k => (true, put k s)) <$> sample (move o d (get s))) A = Game.chance
      (IdealKeygen.sampled Γ mark no false (fun d s => gamma o d (get s).s (get s).γ) fun _ γ s => put { get s with γ } s) A :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((alike_gamma o Γ mark no false get put A ()).fixed_eq _)
end
namespace Cells
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.SetAt
open Common (Game Gains)
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.SetAt (avg_holders)
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
open Graupel.Release (Freed noting_eq recorded_profile)
open Graupel.Tamper (Named any ora lastL mm mb own_late profile_late)
open Graupel.IdealKeygen (sampled drawOn hostD late_on box_late drawOn_via late_live)
open Graupel.Proof.Sign.Tokens.Listed (wins calls_wins)
open Graupel.Proof.Two.Sign.Blind.SetAt.Listed (wins_eq)
open Graupel.Turns.Whole.Pass.Ranked (toRedraw)
open scoped ENNReal
variable (C : Caps) (E : Two.Sign.Engine) (o : Origin)
attribute [local irreducible] Signer.least offsetPoint firstGood

/-- The law of Γ at the change, and the state with the new Γ. -/
abbrev law {σ : Type} (d : Moved o) (s : (Holder × σ) × Freed) : PMF Gamma := gamma o d s.1.1.s s.1.1.γ
abbrev turning {σ : Type} (_ : Moved o) (γ : Gamma) (s : (Holder × σ) × Freed) : (Holder × σ) × Freed := (({ s.1.1 with γ }, s.1.2), s.2)
def triedAt (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given (Named InReply (Moved o)) Sign.Output :=
  drawOn Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E))
    (Release.noting C (code C E m) (·.pk)) (fun a s => (· && decide (ok s.1.1.pk.A)) <$>
      wins (code C E m s.1.1) s.1.1.pk a (Graupel.Release.read s)) Sign.Call.isOra any (law o) (turning o)
theorem tried_drawn (m ok B) : Game.chance (tried o m ok) B =
    Game.chance (sampled (Whole.Pass.tried caps engine m ok) Sign.Call.isOra any false (law o) (turning o)) B :=
  chance_gamma o (Whole.Pass.tried caps engine m ok) _ _ (·.1.1) (fun k s => ((k, s.1.2), s.2)) B
theorem tried_at (m ok B) : Game.chance (tried o m ok) B = (triedAt caps engine o m ok).chance B := (tried_drawn ..).trans late_on
/-- The chance of a win for one holder. -/
def worthAt (m : Mode) (B : Sign.Given → Prog _ (Named InReply (Moved o)) Sign.Output) (k : Holder) : ℝ≥0∞ := lazy Inner.dist
  ((B k.given).serve (hostD (Release.noting C (code C E m) (·.pk)) Sign.Call.isOra any (law o) (turning o))
      (none, (k, .start, fun _ => none), .start) >>=
    fun r => lastL (fun a s => wins (code C E m s.1.1) s.1.1.pk a (Graupel.Release.read s)) r.1 r.2) (fun _ => none) true
theorem tried_mean (m ok B) :
    (triedAt C E o m ok).chance B = (avg (Two.Sign.holders E) fun k => if ok k.pk.A then worthAt C E o m B k else 0).toReal := by
  rw [triedAt, drawOn, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))
  refine (congrArg (lazy Inner.dist · (fun _ => none) true) ((Boxed.serve_proj id (J := fun s => s.2.1.1.pk = k.pk)
    (f' := fun r => (· && decide (ok k.pk.A)) <$>
      lastL (fun a s => wins (code C E m s.1.1) s.1.1.pk a (Graupel.Release.read s)) r.1 r.2)
    (fun x t j => ⟨id_map _, ?_⟩) (fun a t j => ?_) (B k.given) (none, (k, .start, fun _ => none), .start) rfl).trans
      (mb ..).symm)).trans ((lazy_stop ..).trans ?_)
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    exacts [Hops.Keygen.leaves_fmap (noting_eq C (code C E m) (·.pk) x t.2 ▸ leaves_map _ fun _ => j), j, j, fun _ => j]
  · obtain ⟨_ | b, t⟩ := t
    · rfl
    refine (mm ..).trans (Eq.symm ((mm ..).trans (congrArg (· <$> _) (funext fun y => ?_))))
    rw [← j]; cases b <;> rfl
  · simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m B) (ok : Mat → Prop) :
    (avg (Two.Sign.holders E) fun k => if ok k.pk.A then worthAt C E o m B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [PMF.coe_le_one .., zero_le]
theorem tried_drop (m ok B) : (triedAt C E o m ok).chance B ≤ (triedAt C E o m).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top C E o m B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem tried_add (m B) {ok : Mat → Prop} {e : ℝ} (pos : 0 ≤ e) (few : Graupel.chance (unif Mat) (¬ ok ·) ≤ .ofReal e) :
    (triedAt C E o m).chance B ≤ (triedAt C E o m ok).chance B + e := by
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (mean_ne_top C E o m B ok) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ne_top C E o m B ok, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans ?_ (add_le_add le_rfl few)
  rw [chance_avg, ← avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : ok k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact PMF.coe_le_one ..

/-- The layer over the box of redraws, with the record and the draw of Γ. -/
def redrawing := sampled (toRedraw C E) Sign.Call.isOra any false (law o) (turning o)
theorem redraw_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((redrawing C E o).run B) =
    (triedAt C E o (mode new) Good).chance B := by
  rw [Hops.Core.Anew.game_eq, redrawing, box_late (toRedraw C E) (law o) (turning o), triedAt, ← drawOn_via (ν := Inner.dist)
    (ν' := laws Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (place z))
    fun p => tools.tables.1 _ _ _ _ SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toRedraw C E).host (Hop.under Inner.Ans (box C new)) x s) =
      (SetAt.down C g new s.2 ((setting C E s.1.1.1).serve C s.1.1.1.pk x s.1.1.2)).map fun r =>
        (r.1.1, ((s.1.1.1, r.1.2), s.1.2.next s.1.1.2.1 r.1.2.1 x), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans ((congrArg (SetAt.down C g new s.2)
      (noting_eq C (setting C E) (·.pk) x s.1)).trans (with_map ..)))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((Release.noting C (code C E (mode new)) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((code C E (mode new) s.1.1).serve C s.1.1.pk x s.1.2)).map fun r =>
        (r.1, (s.1.1, r.2), s.2.next s.1.2.1 r.2.1 x) := by rw [fixed_route, noting_eq, fixed_map]
  have last (g : SetAt.Table) (a) (s : (toRedraw C E).σ × ℕ × Cover) :
      fixed g (((toRedraw C E).last a s.1).serve (Hop.under Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (wins (setting C E s.1.1.1) s.1.1.1.pk a (Graupel.Release.read s.1))).map
          fun r => r.1 && decide (Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine late_live (Z := SetAt.Both) (V := SetAt.Both.Ans) (fun s => (((proj E new s.1).1, s.2), (proj E new s.1).2))
    (fun s => Good s.1.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g a t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g a s bad => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E new g good x t.1.2.1 t.1.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g a _).trans ((congrArg _ (wins_eq C E new g t.1.1 a (Graupel.Release.read t).1 t.1.2.2 _)).trans ?_)
    rw [fixed_route, fixed_map, PMF.map_comp]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g a s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem redraw_near (B) (v : Gains) (bounds : v.Bounds ora B) : Common.Near ((triedAt C E o .real Good).chance B)
    ((triedAt C E o .set Good).chance B) (v.freshX 1 (Sign.own C) C.tries eCell) (v.freshE 1 (Sign.own C) C.tries eCell) := by
  have own : (redrawing C E o).Own ora SetAt.asks B (Sign.own C) := by
    refine own_late (L := toRedraw C E) (move := fun d s => (fun γ => (true, turning o d γ s)) <$> sample (law o d s))
      (fun s => SetAt.left C E s.1.2.1) (fun _ k _ => ?_)
      (fun x s n hx h => Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1.1 x s.1.2.1 n hx h))) (fun _ _ _ l _ _ => l)
      (fun a s => Law.calls_map.2 (calls_wins (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..)))) B
    show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
    unfold Sign.own; omega
  have pass := Pass.bounds_layer (L := redrawing C E o) (none, ((Two.Sign.holders E).support_nonempty.some, .start, ()), .start)
    (profile_late (recorded_profile (Two.Sign.Blind.SetAt.Listed.profile C E) fun _ _ _ _ => Freed.next_ora _ _ _)) own bounds
  have := tools.redraws Bytes Common.Pair Out ((redrawing C E o).run B) (v.under (max · 1) (Sign.own C)) C.tries eCell false
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [redraw_eq C E o false, redraw_eq C E o (!false)] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
end Cells
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Common
theorem hop7 : Hop7 := fun o B => by
  rw [Cells.tried_at, Cells.tried_at]
  exact Cells.tried_add caps engine o .real B (by unfold eSmooth eApart; positivity) SetAt.good_few
theorem hop8 : Hop8 := fun o B v bounds => by
  rw [Cells.tried_at, Cells.tried_at]
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (Cells.tried_drop caps engine o .set _ B) _) le_rfl
    (Cells.redraw_near caps engine o B v bounds)
end Graupel.Turns.Keys.WithTokens
