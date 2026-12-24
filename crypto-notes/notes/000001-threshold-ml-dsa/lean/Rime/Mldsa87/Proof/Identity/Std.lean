import Rime.Mldsa87.Proof.Identity.Plan
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool.Hyb
open Rime.Identity (unformat scheme hedged GivesUp strip)
open scoped ENNReal
variable {L : Scheme}

theorem unformat_format {ctx : Bytes} (M : Bytes) (h : ctx.length < 256) : unformat (format ctx M) = some (ctx, M) := by
  have e : (Fin.ofNat 256 ctx.length).val = ctx.length := Nat.mod_eq_of_lt h
  show (if (0 : Fin 256) = 0 ∧ (Fin.ofNat 256 ctx.length).val ≤ (ctx ++ M).length then
    some ((ctx ++ M).take (Fin.ofNat 256 ctx.length).val, (ctx ++ M).drop (Fin.ofNat 256 ctx.length).val) else none) = _
  rw [e, if_pos ⟨rfl, by simp⟩, List.take_left, List.drop_left]
theorem val_through {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q') → σ → PMF (R' x × σ)) (fin : α → σ → ℝ≥0∞)
    (r : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    val h fin (p.via r) s = val (fun x s => lawWith h (r x) s) fin p s := by
  induction p generalizing s with
  | ret a => simp [Prog.via]
  | draw q k ih => simp [Prog.via, ih]
  | ask x k ih => simp only [Prog.via, val_bind', Tool.Hyb.val_ask, ih]; rfl
theorem prop_true (q : PMF Prop) : q True = avg q fun P => if P then 1 else 0 := by
  unfold avg
  rw [tsum_eq_single True fun P h => by simp only [if_neg fun p => h (eq_true p), mul_zero]]
  simp

def out (d : L.Sig) (a : Option (Signed × L.Sig)) : Bytes × L.Sig := a.elim ([], d) fun y => (format y.1.1 y.1.2, y.2)
def send (x : Signed × Key) : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option L.Sig) (Option L.Sig) :=
  call (Sum.inr (format x.1.1 x.1.2))
theorem strip_run (d : L.Sig) (B : Forger L) (vk : L.VK) : (strip L d).run B vk = out d <$> (B vk).via send := by
  have (p : Prog (Signed × Key) (fun _ => Option L.Sig) (Option (Signed × L.Sig))) (U) :
      Prod.fst <$> (p.serve (strip L d).host () >>= fun r => (strip L d).last r.1 r.2).serve (keeps (strip L d).ν) U =
        out d <$> p.via send := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask (Sum.inr (format x.1.1 x.1.2))) (funext ih)
  exact this _ _
def given (sk : L.SK) (x : Signed × Key) (l : List Signed) : Option L.Sig × List Signed :=
  let s := L.sign sk x.1.1 x.1.2 x.2; (s, if s.isSome then x.1 :: l else l)
def won (vk : L.VK) (a : Option (Signed × L.Sig)) (l : List Signed) : ℝ≥0∞ :=
  indB (decide (∃ y ∈ a, L.verify vk y.1.1 y.1.2 y.2 ∧ y.1 ∉ l))
theorem euf_val (B : Forger L) : euf L B = (avg (unif Key) fun x =>
    val (fun c l => .pure (given (L.gen x).2 c l)) (won (L.gen x).1) (B (L.gen x).1) []).toReal := by
  rw [euf, odds_val, val_bind, val_sample]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  simp only [val_bind, val_pure]
  exact val_serve (given (L.gen k).2) _ _ _
def asked (sk : L.SK) (x : Signed × Key) (l : List (Bytes × Option L.Sig)) : PMF (Option L.Sig × List (Bytes × Option L.Sig)) :=
  (lawWith Common.Env.closed.answer ((scheme L).oracle sk (.inr (format x.1.1 x.1.2)) l) ()).map Prod.fst
theorem asked_avg (sk : L.SK) (x : Signed × Key) (l : List (Bytes × Option L.Sig)) (h : x.1.1.length < 256)
    (F : Option L.Sig × List (Bytes × Option L.Sig) → ℝ≥0∞) :
    avg (asked sk x l) F = avg (unif Key) fun r => F (L.sign sk x.1.1 x.1.2 r, (format x.1.1 x.1.2, L.sign sk x.1.1 x.1.2 r) :: l) := by
  unfold asked
  simp only [Common.SigScheme.oracle, scheme, unformat_format _ h, Option.elim]
  show avg (PMF.map Prod.fst ((unif Key).bind fun b => PMF.pure _)) F = _
  rw [Tool.Hyb.avg_map, avg_bind']
  exact congrArg _ (funext fun r => avg_pure _ _)
def beats (vk : L.VK) (a : Bytes × L.Sig) (l : List (Bytes × Option L.Sig)) : ℝ≥0∞ :=
  if (∃ y ∈ unformat a.1, L.verify vk y.1 y.2 a.2) ∧ a.1 ∉ l.map Prod.fst then 1 else 0
theorem hedged_val (d : L.Sig) (B : Forger L) : hedged L ((strip L d).run B) = (avg (unif Key) fun x =>
    val (asked (L.gen x).2) (fun a => beats (L.gen x).1 (out d a)) (B (L.gen x).1) []).toReal := by
  unfold hedged Common.SigScheme.euf Common.Env.Pr Common.Env.law
  refine congrArg _ ?_
  refine (congrArg (· True) (PMF.pure_bind _ _)).trans ?_
  rw [prop_true, Tool.Hyb.avg_map]
  change val _ (fun P _ => if P then 1 else 0) _ () = _
  refine (val_bind ..).trans ((val_map ..).trans ((val_sample ..).trans (congrArg _ (funext fun x => ?_))))
  refine (val_bind ..).trans ?_
  rw [strip_run]
  have e := val_project (g := Common.Env.closed.answer) (h := (scheme L).oracle (L.gen x).2)
    (h' := fun c l => lawWith Common.Env.closed.answer ((scheme L).oracle (L.gen x).2 c l) () |>.map Prod.fst) (fun l _ => l)
    (fun c l t G => by rw [Tool.Hyb.avg_map]; rfl) (beats (L.gen x).1) (out d <$> (B (L.gen x).1).via send) [] ()
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => ?_)) (e.trans ?_)
  · obtain ⟨⟨m, s⟩, l⟩ := r
    show val _ _ (pure (_ ∧ _)) t = _
    refine (val_pure _ _ _ _).trans ?_
    unfold beats
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
  · refine (val_map ..).trans ((val_through ..).trans ?_)
    refine congrArg (val · _ _ _) (funext₂ fun c l => ?_)
    exact PMF.bind_pure _

theorem gives_avg {δ : ℝ} (up : GivesUp L δ) (x : Key) {y : Signed} (h : y.1.length < 256) :
    avg (unif Key) (fun r => if L.sign (L.gen x).2 y.1 y.2 r = none then 1 else 0) ≤ .ofReal δ := by
  refine le_trans (le_of_eq ?_) (up x y.1 y.2 h)
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun r => by by_cases e : L.sign (L.gen x).2 y.1 y.2 r = none <;> simp [e]
theorem val_le {δ : ℝ} (up : GivesUp L δ) (x : Key) (d : L.Sig)
    (p : Prog (Signed × Key) (fun _ => Option L.Sig) (Option (Signed × L.Sig))) : ∀ q l l',
    Keygen.Asks (·.1.1.length < 256) p → Leaves (∀ y ∈ ·, y.1.1.length < 256) p → Law.Calls (fun _ => true) p q →
    (∀ e ∈ l', ∃ y ∈ l, unformat e.1 = some y) →
    val (fun c l => (unif Key).map fun r => given (L.gen x).2 (c.1, r) l) (won (L.gen x).1) p l ≤
      val (asked (L.gen x).2) (fun a => beats (L.gen x).1 (out d a)) p l' + q * .ofReal δ := by
  induction p with
  | ret a =>
    intro q l l' _ s _ rel
    rw [Tool.Hyb.val_ret, Tool.Hyb.val_ret]
    refine le_trans ?_ le_self_add
    by_cases w : ∃ y ∈ a, L.verify (L.gen x).1 y.1.1 y.1.2 y.2 ∧ y.1 ∉ l
    · obtain ⟨y, rfl, v, n⟩ := w
      have u := unformat_format y.1.2 (s y rfl)
      refine (ind_le _).trans (le_of_eq (if_pos ⟨⟨y.1, u, v⟩, fun m => ?_⟩).symm)
      obtain ⟨e, he, ee⟩ := List.mem_map.1 m
      obtain ⟨z, hz, ez⟩ := rel e he
      rw [ee] at ez
      have hz' : z = y.1 := Option.some.inj (ez.symm.trans u)
      exact n (hz' ▸ hz)
    · simp only [won, decide_eq_false w, indB]; exact zero_le
  | draw μ k ih =>
    intro q l l' a s c rel
    rw [Tool.Hyb.val_draw, Tool.Hyb.val_draw, ← Tool.Hyb.avg_const μ (q * _), ← avg_add]
    exact avg_le_avg fun b hb => ih b q l l' (a b) (s b) (c b hb) rel
  | ask c k ih =>
    intro q l l' a s n rel
    obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := n.1; simp at this; omega⟩
    have u := unformat_format c.1.2 a.1
    rw [Tool.Hyb.val_ask, Tool.Hyb.val_ask, asked_avg _ _ _ a.1, Tool.Hyb.avg_map, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine le_trans ?_ (add_le_add le_rfl (gives_avg up x a.1))
    rw [← Tool.Hyb.avg_const (unif Key) (q * _), ← avg_add, ← avg_add]
    refine avg_mono _ fun r => ?_
    by_cases e : L.sign (L.gen x).2 c.1.1 c.1.2 r = none
    · rw [if_pos e]; exact (val_le_one _ _ (fun _ _ => ind_le _) _ _).trans le_add_self
    · rw [if_neg e, add_zero]
      obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 e
      simp only [given, e, Option.isSome_some, if_true]
      refine ih _ q _ _ (a.2 _) (s _) (n.2 _) fun z hz => ?_
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨c.1, List.mem_cons_self, u⟩
      · exact (rel z hz).imp fun y hy => ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩
theorem standard : Standard := fun L B q δ d h δ0 up => by
  have top : ∀ x, val (asked (L.gen x).2) (fun a => beats (L.gen x).1 (out d a)) (B (L.gen x).1) [] ≤ 1 := fun x =>
    val_le_one _ _ (fun _ _ => by unfold beats; split_ifs <;> simp) _ _
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one (unif Key) top)
  have e : (q : ℝ) * δ = ((q : ℝ≥0∞) * .ofReal δ).toReal := by simp [ENNReal.toReal_ofReal δ0]
  have fin' : (q : ℝ≥0∞) * .ofReal δ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) ENNReal.ofReal_ne_top
  rw [euf_val, hedged_val, e]
  refine le_trans ?_ (le_of_eq (ENNReal.toReal_add fin fin'))
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, fin'⟩) ?_
  rw [← Tool.Hyb.avg_const (unif Key) ((q : ℝ≥0∞) * ENNReal.ofReal δ), ← avg_add]
  refine avg_mono _ fun x => le_trans (le_of_eq ?_)
    (val_le up x d _ q [] [] (h.asks _) (h.leaves _) (h.count _) fun _ m => nomatch m)
  refine (congrArg (avg · _) ((h.fresh _).lawWith_eq _ _)).trans ((val_through ..).trans ?_)
  have e (c : Signed × Key) (l : List Signed) : lawWith (fun c l => PMF.pure (given (L.gen x).2 c l)) (redraw (L := L) c) l =
      (unif Key).map fun r => given (L.gen x).2 (c.1, r) l := by
    show (unif Key).bind _ = (unif Key).bind _
    exact congrArg _ (funext fun r => PMF.pure_bind _ _)
  exact congrArg (val · _ _ _) (funext₂ e)
end Rime.Mldsa87.Identity
