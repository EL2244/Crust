import Graupel.Proof.Strong.Release.SignSet
import Graupel.Turns.Keys.Proof.Tokens.Set
import Graupel.Turns.Keys.Strong.Proof.LowPlan
open Common.Hop
/-! # After key generation, the strong forms: a good matrix and the written cells of the hash -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
namespace Cells
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.SetAt
open Common (Game Gains)
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.SetAt (avg_holders)
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
open Graupel.Release (relast)
open Graupel.Release.Marks (Points noting noting_eq pointed pointed_profile calls_beaten yields_beaten)
open Graupel.Tamper (Named any ora lastL mm mb own_late profile_late)
open Graupel.IdealKeygen (sampled drawOn hostD late_on box_late drawOn_via late_live)
open WithTokens (Moved gamma chance_gamma)
open scoped ENNReal

/-! ## The last step -/
section
variable {Q Q' Z X κ β γ ρ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {up : Sign.Output → Prop} {n n' : Points}
  {hash : Bytes → Prog Q R Out} {hash' : Bytes → Prog Q' R' Out} {pk pk' : PK} {y : Sign.Output}
theorem won_eq (f : Prog Q R Bool → X) (f' : Prog Q' R' Bool → X) (a : f (pure true) = f' (pure true))
    (b : f (n.beaten hash pk y) = f' (n'.beaten hash' pk' y)) : f (won up n hash pk y) = f' (won up n' hash' pk' y) := by
  unfold won; split_ifs; exacts [a, b]
theorem calls_won {mark : Q → Bool} {d} (h : ∀ y, Law.Calls mark (hash y) d) : Law.Calls mark (won up n hash pk y) (6 * d) := by
  unfold won; split_ifs; exacts [trivial, calls_beaten _ _ h _]
theorem yields_won {δ : Type} {ev : Prog Q R δ → X} {v : Bytes → Out} (h : ∀ y, Yields ev (hash y) (v y)) :
    Yields ev (won up n hash pk y) (if up y then true else decide (n.Beaten v pk y)) := by
  unfold won; split_ifs; exacts [.pure _, yields_beaten _ _ h _]
variable (up) in
/-- The last step, on the hash as the code reads it. -/
abbrev winning (code : κ → Sign.Code R V β γ ρ σ) (key : κ → PK) (y : Sign.Output) (s : (κ × Tries β × σ) × Points) : Prog Q R Bool :=
  won up s.2 ((code s.1.1).hash s.1.2.2) (key s.1.1) y
end
variable (C : Caps) (E : Two.Sign.Engine) (o : Origin) (up : Sign.Output → Prop)
attribute [local irreducible] Signer.least offsetPoint firstGood

/-- The law of Γ at the change, and the state with the new Γ. -/
abbrev law {σ : Type} (d : Moved o) (s : (Holder × σ) × Points) : PMF Gamma := gamma o d s.1.1.s s.1.1.γ
abbrev turning {σ : Type} (_ : Moved o) (γ : Gamma) (s : (Holder × σ) × Points) : (Holder × σ) × Points := (({ s.1.1 with γ }, s.1.2), s.2)
/-- The game on fresh blocks before the stages are added. -/
def unstaged (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given InReply Sign.Output :=
  .on Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Points.start)) <$> sample (Two.Sign.holders E))
    (noting C (code C E m) (·.pk)) fun a s => (· && decide (ok s.1.1.pk.A)) <$> winning up (code C E m) (·.pk) a s
def triedAt (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given (Named InReply (Moved o)) Sign.Output :=
  drawOn Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Points.start)) <$> sample (Two.Sign.holders E))
    (noting C (code C E m) (·.pk)) (fun a s => (· && decide (ok s.1.1.pk.A)) <$> winning up (code C E m) (·.pk) a s)
    Sign.Call.isOra any (law o) (turning o)
theorem tried_drawn (m ok B) : Game.chance (tried o up m ok) B =
    Game.chance (sampled (unstaged caps engine up m ok) Sign.Call.isOra any false (law o) (turning o)) B := by
  refine Eq.trans (congrArg (fun l => Game.chance (Tamper.late (relast (unstaged caps engine up m ok) l) _ _ _ _) B)
    (funext₂ fun a s => ?_)) (chance_gamma o (unstaged caps engine up m ok) _ _ (·.1.1) (fun k s => ((k, s.1.2), s.2)) B)
  refine Eq.trans (congrArg _ ?_) (Hop.via_map ..).symm
  refine Eq.trans (if_congr Iff.rfl rfl (congrArg lower ?_)) (apply_ite lower (up a) (pure true) _).symm
  simp only [decide_true, Bool.and_true, id_map']
theorem tried_at (m ok B) : Game.chance (tried o up m ok) B = (triedAt caps engine o up m ok).chance B := (tried_drawn ..).trans late_on
/-- The chance of a win for one holder. -/
def worthAt (m : Mode) (B : Sign.Given → Prog _ (Named InReply (Moved o)) Sign.Output) (k : Holder) : ℝ≥0∞ := lazy Inner.dist
  ((B k.given).serve (hostD (noting C (code C E m) (·.pk)) Sign.Call.isOra any (law o) (turning o))
      (none, (k, .start, fun _ => none), .start) >>=
    fun r => lastL (winning up (code C E m) (·.pk)) r.1 r.2) (fun _ => none) true
theorem tried_mean (m ok B) :
    (triedAt C E o up m ok).chance B = (avg (Two.Sign.holders E) fun k => if ok k.pk.A then worthAt C E o up m B k else 0).toReal := by
  rw [triedAt, drawOn, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))
  refine (congrArg (lazy Inner.dist · (fun _ => none) true) ((Boxed.serve_proj id (J := fun s => s.2.1.1.pk = k.pk)
    (f' := fun r => (· && decide (ok k.pk.A)) <$>
      lastL (winning up (code C E m) (·.pk)) r.1 r.2)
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
    (avg (Two.Sign.holders E) fun k => if ok k.pk.A then worthAt C E o up m B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [PMF.coe_le_one .., zero_le]
theorem tried_drop (m ok B) : (triedAt C E o up m ok).chance B ≤ (triedAt C E o up m).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top C E o up m B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem tried_add (m B) {ok : Mat → Prop} {e : ℝ} (pos : 0 ≤ e) (few : Graupel.chance (unif Mat) (¬ ok ·) ≤ .ofReal e) :
    (triedAt C E o up m).chance B ≤ (triedAt C E o up m ok).chance B + e := by
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (mean_ne_top C E o up m B ok) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ne_top C E o up m B ok, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans ?_ (add_le_add le_rfl few)
  rw [chance_avg, ← avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : ok k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact PMF.coe_le_one ..

/-- The layer over the box of redraws, with the record, and the same with the draw of Γ. -/
def toRedraw := pointed (Two.Sign.SetAt.toRedraw C E) id (·.pk) fun a s n =>
  (· && decide (Good s.1.pk.A)) <$> won up n ((setting C E s.1).hash ()) s.1.pk a
def redrawing := sampled (toRedraw C E up) Sign.Call.isOra any false (law o) (turning o)
theorem redraw_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((redrawing C E o up).run B) =
    (triedAt C E o up (mode new) Good).chance B := by
  rw [Hops.Core.Anew.game_eq, redrawing, box_late (toRedraw C E up) (law o) (turning o), triedAt, ← drawOn_via (ν := Inner.dist)
    (ν' := laws Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (place z))
    fun p => tools.tables.1 _ _ _ _ SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toRedraw C E up).host (Hop.under Inner.Ans (box C new)) x s) =
      (SetAt.down C g new s.2 ((setting C E s.1.1.1).serve C s.1.1.1.pk x s.1.1.2)).map fun r =>
        (r.1.1, ((s.1.1.1, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans ((congrArg (SetAt.down C g new s.2)
      (noting_eq C (setting C E) (·.pk) x s.1)).trans (with_map ..)))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((noting C (code C E (mode new)) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((code C E (mode new) s.1.1).serve C s.1.1.pk x s.1.2)).map fun r =>
        (r.1, (s.1.1, r.2), s.2.next s.1.1.pk.A s.1.2.1 r.2.1 x r.1) := by rw [fixed_route, noting_eq, fixed_map]
  have last (g : SetAt.Table) (a) (s : (toRedraw C E up).σ × ℕ × Cover) :
      fixed g (((toRedraw C E up).last a s.1).serve (Hop.under Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (winning up (setting C E) (·.pk) a s.1)).map
          fun r => r.1 && decide (Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine late_live (Z := SetAt.Both) (V := SetAt.Both.Ans) (fun s => (((proj E new s.1).1, s.2), (proj E new s.1).2))
    (fun s => Good s.1.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g a t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g a s bad => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E new g good x t.1.2.1 t.1.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g a _).trans ((congrArg _ (down_of C g new (yields_won (yields_hash C g new _)))).trans ?_)
    rw [fixed_route, fixed_map, (yields_won (code_hash C E new _ t.1.1 t.1.2.2)).fixed, PMF.pure_map, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g a s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem redraw_near (B) (v : Gains) (bounds : v.Bounds ora B) : Common.Near ((triedAt C E o up .real Good).chance B)
    ((triedAt C E o up .set Good).chance B) (v.freshX 1 (Sign.own C) C.tries eCell) (v.freshE 1 (Sign.own C) C.tries eCell) := by
  have own : (redrawing C E o up).Own ora SetAt.asks B (Sign.own C) := by
    refine own_late (L := toRedraw C E up) (move := fun d s => (fun γ => (true, turning o d γ s)) <$> sample (law o d s))
      (fun s => SetAt.left C E s.1.2.1) (fun _ k _ => ?_)
      (fun x s n hx h => Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1.1 x s.1.2.1 n hx h))) (fun _ _ _ l _ _ => l)
      (fun a s => Law.calls_map.2 (Law.calls_mono (calls_won (d := 1) calls_hash) (Nat.le_add_left ..))) B
    show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
    unfold Sign.own; omega
  have pass := Pass.bounds_layer (L := redrawing C E o up) (none, ((Two.Sign.holders E).support_nonempty.some, .start, ()), .start)
    (profile_late (pointed_profile (Two.Sign.SetAt.profile C E))) own bounds
  have := tools.redraws Bytes Common.Pair Out ((redrawing C E o up).run B) (v.under (max · 1) (Sign.own C)) C.tries eCell false
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [redraw_eq C E o up false, redraw_eq C E o up (!false)] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
end Cells
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Common
theorem hop7 : Hop7 := fun o up B => by
  rw [Cells.tried_at, Cells.tried_at]
  exact Cells.tried_add caps engine o up .real B (by unfold eSmooth eApart; positivity) SetAt.good_few
theorem hop8 : Hop8 := fun o up B v bounds => by
  rw [Cells.tried_at, Cells.tried_at]
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (Cells.tried_drop caps engine o up .set _ B) _) le_rfl
    (Cells.redraw_near caps engine o up B v bounds)
end Graupel.Turns.Keys.Strong
