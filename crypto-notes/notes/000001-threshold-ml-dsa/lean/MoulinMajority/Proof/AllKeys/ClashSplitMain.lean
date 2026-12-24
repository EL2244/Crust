import MoulinMajority.Proof.AllKeys.ClashSplitFix
import MoulinMajority.Proof.AllKeys.ClashSplitOwn
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common.Hop (Tools)
open Common (Gains Game)
open scoped ENNReal

theorem val_le_add {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin fin1 fin2 : α → σ → ℝ≥0∞)
    (hf : ∀ a s, fin a s ≤ fin1 a s + fin2 a s) : ∀ p s, Hop.val h fin p s ≤ Hop.val h fin1 p s + Hop.val h fin2 p s := by
  intro p
  induction p with
  | ret a => intro s; simp only [val_ret]; exact hf a s
  | draw q k ih =>
    intro s; simp only [val_draw]; rw [← avg_add']; exact avg_mono' q fun b => ih b s
  | ask x k ih =>
    intro s; simp only [val_ask]; rw [← avg_add']; exact avg_mono' _ fun r => ih r.1 r.2

theorem ora_countable : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance

theorem chance_le_split (T : Tools) {I α σ : Type} (f : X (I × σ)) (h : (x : IdealSigner.Call) → σ → X (x.Reply × σ))
    (l l1 l2 : α → σ → X Bool) (A : I → Prog IdealSigner.Call IdealSigner.Call.Reply α)
    (hl : ∀ g a s, fixed g (l a s) true ≤ fixed g (l1 a s) true + fixed g (l2 a s) true) :
    (Game.on Ora.law f h l).chance A ≤ (Game.on Ora.law f h l1).chance A + (Game.on Ora.law f h l2).chance A := by
  have := ora_countable
  have F := T.fixes I IdealSigner.Call α Ora σ IdealSigner.Call.Reply Ora.Ans Ora.law f h l A
  have F1 := T.fixes I IdealSigner.Call α Ora σ IdealSigner.Call.Reply Ora.Ans Ora.law f h l1 A
  have F2 := T.fixes I IdealSigner.Call α Ora σ IdealSigner.Call.Reply Ora.Ans Ora.law f h l2 A
  rw [F.2.1, F1.2.1, F2.2.1]
  have := F.2.2 (play f h l A) (play f h l1 A) (play f h l2 A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun g => by
      rw [F.1 g, F1.1 g, F2.1 g, one_mul, add_zero, ← avg_add']
      exact avg_mono' _ fun y => val_le_add _ _ _ _ (fun a s => hl g a s) _ _
  simpa using this

theorem pooled_split (T : Tools) (C : Caps) (B : IdealSigner.Caller) :
    (pooled C).chance B ≤ (pooledBy C clashLast).chance B + (pooledBy C (strict false)).chance B :=
  chance_le_split T _ _ _ _ _ B fun g a s => split_fixed g a s

theorem map_true {β : Type} (p : PMF β) (f : β → Bool) : (p.map f) true = avg p fun r => if f r = true then 1 else 0 := by
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  rcases h : f a with _ | _ <;> simp [h]

abbrev loggedC (C : Caps) (fin : Bool → List KeyState → Hop.Seen Ora.Ans → Prop) : Game Unit IdealSigner.Call.Reply Box.Output :=
  (pooledBy C clashLast).logged IdealSigner.Call.isOra Up.watched fin
theorem logged_split (T : Tools) (C : Caps) (B : IdealSigner.Caller) :
    (loggedC C fun b _ _ => b = true).chance B ≤ (loggedC C fun _ _ l => ¬ Apart Up.mark l).chance B +
      (loggedC C fun b _ l => b = true ∧ Apart Up.mark l).chance B := by
  unfold loggedC Game.logged
  refine chance_le_split T _ _ _ _ _ B fun g a s => ?_
  erw [fixed_map, fixed_map, fixed_map, map_true, map_true, map_true, ← avg_add']
  refine avg_mono' _ fun r => ?_
  by_cases e : r.1 = true <;> by_cases ap : Apart Up.mark r.2 <;> simp [e, ap]

theorem profile_pooled (C : Caps) (last : Box.Output → List KeyState → X Bool) :
    (pooledBy C last).Profile IdealSigner.Call.isOra (fun _ => false) (fun _ => 1) := fun x s hx => by
  cases x with
  | ora z => exact ⟨.ask (.inr z) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases hx
theorem spread_pooled (C : Caps) (last : Box.Output → List KeyState → X Bool) :
    Spread (pooledBy C last) Up.watched Up.mark (1 / 2 ^ 512) := fun z z' y a _ _ => by
  cases z <;> first | exact Up.take_mass _ | cases a
theorem logged_collide (T : Tools) (C : Caps) (B : IdealSigner.Caller) (v : Gains) (hv : v.Bounds IdealSigner.Call.isOra B) :
    (loggedC C fun _ _ l => ¬ Apart Up.mark l).chance B ≤ v.collide 1 (34 * C.opens + 7) (1 / 2 ^ 512) :=
  (((T.collides _ _ _ _ (pooledBy C clashLast) IdealSigner.Call.isOra Up.watched B).2 v 1 _ (profile_pooled C _) hv).1 _
    Up.mark _ (by positivity) (spread_pooled C _)).1 (own_clash C B)

theorem poolH_eq (C : Caps) : poolH C = hostP C Plants.none := by
  rw [hostP_none]
  funext x l
  rcases x with z | cls | ⟨κ, _ | _ | _ | _ | u⟩ <;> rfl

theorem lazy_le_of_fixed (T : Tools) {I α σ : Type} (f : X (I × σ)) (h : (x : IdealSigner.Call) → σ → X (x.Reply × σ))
    (l : α → σ → X Bool) (A : I → Prog IdealSigner.Call IdealSigner.Call.Reply α) (p' : X Bool) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hpt : ∀ g, avg (fixed g f) (fun y => Hop.val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2) ≤
      c * fixed g p' true) :
    (lazy Ora.law (play f h l A) (fun _ => Option.none) true).toReal ≤ c.toReal * (lazy Ora.law p' (fun _ => Option.none) true).toReal := by
  have := ora_countable
  have F := T.fixes I IdealSigner.Call α Ora σ IdealSigner.Call.Reply Ora.Ans Ora.law f h l A
  have := F.2.2 (play f h l A) p' (pure false) c 0 hc ENNReal.zero_ne_top fun g => by
    rw [F.1 g]; simpa [fixed] using hpt g
  simpa [lazy_pure] using this

theorem chance_logged_le (T : Tools) (C : Caps) (last : Box.Output → List KeyState → X Bool) (fin : Bool → Hop.Seen Ora.Ans → Prop)
    (B : IdealSigner.Caller) (p' : X Bool) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ g, Hop.val (hostG C g Plants.none) (finL g last fin) (B ()) ([], []) ≤ c * fixed g p' true) :
    ((pooledBy C last).logged IdealSigner.Call.isOra Up.watched fun b _ l => fin b l).chance B ≤
      c.toReal * (lazy Ora.law p' (fun _ => Option.none) true).toReal := by
  unfold Game.logged
  rw [chance_on]
  refine lazy_le_of_fixed T _ _ _ B p' c hc fun g => ?_
  change avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (logger Up.watched) (raise (lower (pure ((), []) : X (Unit × List KeyState)))) []))
    (fun y => Hop.val (fun x s => fixed g (if IdealSigner.Call.isOra x = true then (fun r => (r.1, r.2, s.2)) <$>
        raise (lower (poolH C x s.1)) else (fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.serve (logger Up.watched) (raise (lower (poolH C x s.1))) s.2))
      (fun a s => fixed g ((fun r => decide (fin r.1 r.2)) <$>
        Prog.serve (logger Up.watched) (raise (lower (last a s.1))) s.2) true) (B y.1) y.2) ≤ _
  simp only [raise_lower, poolH_eq]
  refine le_trans (le_of_eq ?_) (h g)
  rw [show fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (logger Up.watched)
    (pure ((), []) : X (Unit × List KeyState)) []) = PMF.pure ((), [], []) from rfl, avg_pure]
  rfl

theorem lazy_bind_true {β : Type} (p : PMF β) (k : β → X Bool) :
    lazy Ora.law (.draw p k) (fun _ => Option.none) true = avg p fun b => lazy Ora.law (k b) (fun _ => Option.none) true := by
  rw [lazy_draw, PMF.bind_apply]; rfl
theorem lazy_pickPair (K : ℕ) (pr : PairRare) : lazy Ora.law (pickPair K) (fun _ => Option.none) true ≤ .ofReal (1 / 2 ^ 250) := by
  unfold pickPair
  split_ifs with hK
  · rw [lazy_bind_true]
    exact (avg_mono' _ fun ij => pr _).trans (avg_const' _ _).le
  · simp [lazy_pure]
theorem lazy_pickKey (K : ℕ) (gr : GuardRare) : lazy Ora.law (pickKey K) (fun _ => Option.none) true ≤ .ofReal Chain.eMatrix := by
  unfold pickKey
  split_ifs with hK
  · rw [lazy_bind_true]
    exact (avg_mono' _ fun _ => gr).trans (avg_const' _ _).le
  · simp [lazy_pure]

theorem clash_of (T : Tools) (hE : ClashEnd) (pr : PairRare) : Clash := by
  intro C B v hv
  have a := pooled_split T C B
  have b := (T.collides _ _ _ _ (pooledBy C clashLast) IdealSigner.Call.isOra Up.watched B).1
  have c := logged_split T C B
  have d := logged_collide T C B v hv
  have e := chance_logged_le T C clashLast (fun b l => b = true ∧ Apart Up.mark l) B (pickPair C.keys)
    ((C.keys : ℝ≥0∞) ^ 2) (by simp) fun g => hE C g B
  have f : (lazy Ora.law (pickPair C.keys) (fun _ => Option.none) true).toReal ≤ 1 / 2 ^ 250 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (lazy_pickPair C.keys pr)
  have e' : (loggedC C fun b _ l => b = true ∧ Apart Up.mark l).chance B ≤ C.keys ^ 2 / 2 ^ 250 := by
    refine e.trans ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  have b' : (pooledBy C clashLast).chance B = (loggedC C fun b _ _ => b = true).chance B := b.symm
  linarith

theorem logged_val (C : Caps) (last : Box.Output → List KeyState → X Bool) (fin : Bool → Hop.Seen Ora.Ans → Prop) (B : IdealSigner.Caller)
    (g : (z : Ora) → z.Ans) :
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (logger Up.watched) (raise ((pooledBy C last).first ())) []))
    (fun y => Hop.val (fun x s => fixed g (if IdealSigner.Call.isOra x = true then (fun r => (r.1, r.2, s.2)) <$>
        raise ((pooledBy C last).host x s.1) else (fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.serve (logger Up.watched) (raise ((pooledBy C last).host x s.1)) s.2))
      (fun a s => fixed g ((fun r => decide (fin r.1 r.2)) <$>
        Prog.serve (logger Up.watched) (raise ((pooledBy C last).last a s.1)) s.2) true) (B y.1) y.2) =
    Hop.val (hostG C g Plants.none) (finL g last fin) (B ()) ([], []) := by
  change avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (logger Up.watched) (raise (lower (pure ((), []) : X (Unit × List KeyState)))) []))
    (fun y => Hop.val (fun x s => fixed g (if IdealSigner.Call.isOra x = true then (fun r => (r.1, r.2, s.2)) <$>
        raise (lower (poolH C x s.1)) else (fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.serve (logger Up.watched) (raise (lower (poolH C x s.1))) s.2))
      (fun a s => fixed g ((fun r => decide (fin r.1 r.2)) <$>
        Prog.serve (logger Up.watched) (raise (lower (last a s.1))) s.2) true) (B y.1) y.2) = _
  simp only [raise_lower, poolH_eq]
  rw [show fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (logger Up.watched)
    (pure ((), []) : X (Unit × List KeyState)) []) = PMF.pure ((), [], []) from rfl, avg_pure]
  rfl

theorem lazy_le_of_fixed2 (T : Tools) {I α σ : Type} (f : X (I × σ)) (h : (x : IdealSigner.Call) → σ → X (x.Reply × σ))
    (l l2 : α → σ → X Bool) (A : I → Prog IdealSigner.Call IdealSigner.Call.Reply α) (p' : X Bool) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hpt : ∀ g, avg (fixed g f) (fun y => Hop.val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2) ≤
      c * fixed g p' true + avg (fixed g f) (fun y => Hop.val (fun x s => fixed g (h x s)) (fun a s => fixed g (l2 a s) true) (A y.1) y.2)) :
    (lazy Ora.law (play f h l A) (fun _ => Option.none) true).toReal ≤
      c.toReal * (lazy Ora.law p' (fun _ => Option.none) true).toReal + (lazy Ora.law (play f h l2 A) (fun _ => Option.none) true).toReal := by
  have := ora_countable
  have F := T.fixes I IdealSigner.Call α Ora σ IdealSigner.Call.Reply Ora.Ans Ora.law f h l A
  have F2 := T.fixes I IdealSigner.Call α Ora σ IdealSigner.Call.Reply Ora.Ans Ora.law f h l2 A
  have := F.2.2 (play f h l A) p' (play f h l2 A) c 0 hc ENNReal.zero_ne_top fun g => by
    rw [F.1 g, F2.1 g, add_zero]; exact hpt g
  simpa using this

theorem guards_of (T : Tools) (hG : GuardEnd) (gr : GuardRare) : Guards := by
  intro C B
  have hF := (T.collides _ _ _ _ (pooledBy C (strict false)) IdealSigner.Call.isOra Up.watched B).1
  have hT := (T.collides _ _ _ _ (pooledBy C (strict true)) IdealSigner.Call.isOra Up.watched B).1
  rw [← hF, ← hT]
  have key : ((pooledBy C (strict false)).logged IdealSigner.Call.isOra Up.watched fun b _ _ => b).chance B ≤
      (C.keys : ℝ≥0∞).toReal * (lazy Ora.law (pickKey C.keys) (fun _ => Option.none) true).toReal +
      ((pooledBy C (strict true)).logged IdealSigner.Call.isOra Up.watched fun b _ _ => b).chance B := by
    unfold Game.logged
    rw [chance_on, chance_on]
    refine lazy_le_of_fixed2 T _ _ _ _ B (pickKey C.keys) C.keys (by simp) fun g => ?_
    refine (le_of_eq (logged_val C (strict false) (fun b _ => b = true) B g)).trans ((hG C g B).trans ?_)
    rw [add_comm]
    exact add_le_add le_rfl (le_of_eq (logged_val C (strict true) (fun b _ => b = true) B g).symm)
  have f : (lazy Ora.law (pickKey C.keys) (fun _ => Option.none) true).toReal ≤ Chain.eMatrix :=
    ENNReal.toReal_le_of_le_ofReal (by unfold Chain.eMatrix; positivity) (lazy_pickKey C.keys gr)
  have : (C.keys : ℝ≥0∞).toReal * (lazy Ora.law (pickKey C.keys) (fun _ => Option.none) true).toReal ≤ C.keys * Chain.eMatrix := by
    rw [ENNReal.toReal_natCast]; exact mul_le_mul_of_nonneg_left f (by positivity)
  linarith
end MoulinMajority.AllKeys
