import Coordinator.CRows
import Coordinator.JTop
import Coordinator.JRun
set_option exponentiation.threshold 400
/-! The run of a dispute up to its test, and its costs. -/
namespace Threshold.Moulin.Out
open Skel E2E E2E.RO Spec Classical
noncomputable section
variable (code : Entry → Lang.Proc) (R : Coordinator) (W : Num → Com) (c : Plaint) (w : World Lang.Store)

def Plaint.i : Nat := c.inp.nat.getD (if c.inp.length = 1 then 0 else 65) 0
def Plaint.j : Nat := c.inp.nat.getD 66 128
def Plaint.name : Bytes := c.file.nat.take 64
def Plaint.st : Bytes := c.inp.nat.take (c.inp.length - if c.inp.nat[131]? = some 3 then 32 else 0)
def Plaint.first : Bytes := c.name ++ c.i :: if c.inp.length = 1 then [0] else 1 :: c.inp.nat
def Plaint.rowd : Bytes := [71, 0, 0, 2] ++ c.name ++ c.i :: c.ans.nat.take (64 * ((W c.d).N - 1))
def Plaint.ask (dg : Bytes) (l : Nat) : Bytes :=
  c.name ++ [l, 2, c.i, l] ++ dg ++ cut c.ans.nat (64 * ((W c.d).N - 1) + 32 * (l - if c.i < l then 1 else 0)) 32
def serveJ (_ : Unit) (k : Nat) (a : Bytes) : Orc (Bytes × Unit × Bool) :=
  (hearAt code W w (c.d, k) a.tail).map fun x => (x.1, (), x.2.2 || a.head? ≠ some 13)
def startJ : Stage Unit := ⟨(.replicate (2 ^ 20) 0, []), (), fun _ => [], (List.range (W c.d).N).filter (fun k => Honest W (c.d, k)), w.flag, [], 0, 0⟩
def Plaint.lead : List Move := if c.ans = [] then [] else .next c.hint :: .replicate c.wait (.next []) ++ [.hand c.i c.ans]
def leadJ (B : Player Unit) : Player Unit := c.lead.foldr (fun x k => .ask x fun _ => k) B
def playJ (B : Player Unit) : Orc (Stage Unit) := ((startJ W c w).run R.open c.inp.nat c.file.nat).bind fun r =>
  ((leadJ c B).via (sit (fun _ => codeMachine code) R W w c.d Lang.Proc.events) r.2).map (·.2)
/-- The event of misjudged. -/
def LostJ (s : Stage Unit) (v : Bool) (a : Bytes) (no : Nat) : Prop :=
  let made := s.told.headD 0 ≠ 0; let over := s.told.getD 2 0 ≠ 0; let N := (W c.d).N; let hon := fun k => Honest W (c.d, k)
  s.flag = true ∨ ((if ¬ made then 2 else if c.inp.length = 1 then 3 else 4) ≤ s.lates ∧ ¬ over) ∨
    ¬ w.NoGood W ∧ c.file.length = 6637 ∧ cut c.file.nat 6624 12 = head W c.d ∧
    ((∃ k, hon k ∧ s.Names k) ∨ (2 * (W c.d).f < s.good.length ∧ ∀ k ∈ s.good, (w.input W (c.d, k) .batch 0 c.name).isSome) ∧
      ((∃ k ∈ s.good, s.Late k ∧ (k = c.j → v = true)) ∨ over ∧
        (c.i ∈ s.good ∧ a ≠ [] ∧ ¬ made ∨ made ∧ ¬ c.inp.length = 1 ∧ ¬ (s.Names c.i ∨ s.Names c.j ∨ s.Late c.j) ∨
        ¬ hon c.i ∧ ¬ s.Names c.i ∧ if c.inp.length = 1 then c.ans.length = 96 * (N - 1) ∧ (W c.d).f < no
          else c.ans.length = 32 * (N - 1) ∧ c.j ∈ s.good ∧ v = true ∧ cut c.inp.nat 1 64 = c.name)))
def restJ (s : Stage Unit) : Orc (Bool × Bytes) :=
  (shows code W w c.d c.st).bind fun v => (hearAt code W w (c.d, c.i) c.first).bind fun a => (hash .cshake (c.rowd W) 64).bind fun dg =>
    (s.good.mapM fun l => hearAt code W w (c.d, l) (c.ask W dg l)).map fun no => (decide (LostJ W c w s v a.1 (no.countP (·.1 = [0]))), s.phaseCoord.1)
/-- misjudged, with the last store of the coordinator in a dispute beside the result. -/
def coreJ (B : Player Unit) : Orc (Bool × Bytes) := (playJ code R W c w B).bind (restJ code W c w)
/-- The points of the fingerprints of the key that was shown and of the key of the accuser. -/
def ghostJ (x : Bool × Bytes) : PP Unit :=
  let name := yAt c.file.nat 0; let i := c.inp.nat.getD 65 0; let j := c.inp.nat.getD 66 0
  let a := lo (.ofNat 256 i) (.ofNat 256 j); let b := hi (.ofNat 256 i) (.ofNat 256 j)
  let ks := [cut x.2 192 64, keyTo ((w.input W (c.d, i) .batch 0 c.file.nat).getD ([], [])).2 j]
  thenG (ks.map fun k => .ro (.key k (.run name a b))) fun Ω =>
    thenG (ks.map fun k => .ro (.key ((Ω (.ro (.key k (.run name a b)))).take 64) (.rkHash name a b))) fun _ => .ret ()
def tailJ (_ : Num → Com) (U : Setup) (a : Plaint × Shadow) : RC Bool := pleadAll U (a.1.d.val, yAt a.1.file.nat 0)
def evJ (_ : Setup) (y : Bool) (_ : RWorld K) : Prop := y = true
end
variable {code : Entry → Lang.Proc} {R : Coordinator}
theorem coreJ_eq (W c w B) : misjudged code (fun _ => codeMachine code) R W c w B = (coreJ code R W c w B).map (·.1) := by
  unfold misjudged coreJ playJ restJ
  simp only [Orc.bind_eq, Orc.pure_eq, Prog.map, Orc.bind_bind, Orc.ret_bind]
  refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg _ (funext fun v => congrArg _ (funext fun a =>
    congrArg _ (funext fun dg => congrArg _ (funext fun no => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)))))))
theorem sit_of {O W w} {c : Plaint} {s x} {p : Stage Unit → Prop} (h : Always O (fun r => p r.2 ∧ (s.told.headD 0 ≠ 0 → r.2.told.headD 0 ≠ 0))
    (move R (serveJ code W c w) (W c.d).N (fun k => Honest W (c.d, k)) s x)) : Always O (fun r => p r.2) (sit (fun _ => codeMachine code) R W w c.d Lang.Proc.events s x) :=
  Always.map (h.mono fun r k => by
    dsimp only
    rw [decide_eq_false fun v : s.told.headD 0 ≠ 0 ∧ r.2.told.headD 0 = 0 => k.2 v.1 v.2, Bool.or_false]
    exact k.1)
theorem cc_bind {Q A α β : Type} {f : Q → Nat} {T : Prog Q A α} {k : α → Prog Q A β} {p : α → Prop} {n m : Nat} (a : SK.All p T) (h : T.Budget f n)
    (g : ∀ x, p x → (k x).Budget f m) : (T.bind k).Budget f (n + m) := by
  induction T generalizing n with
  | ret x => exact (g x a).mono (Nat.le_add_left ..)
  | ask q k ih => exact ⟨Nat.le_trans h.1 (Nat.le_add_right ..), fun y => (ih y (a y) (h.2 y)).mono (by have := h.1; omega)⟩
  | coin d k ih => exact fun b hb => ih b (a b) (h b hb)
theorem cc_run {τ : Type} (s : Stage τ) (q : Lang.Proc) (a b c d : Bytes) : SK.All (fun r => r.2.good = s.good) (s.run q a b c d) :=
  SK.All.bind' _ fun _ => rfl
theorem cc_fold {σ ι : Type} {f : σ → ι → Orc σ} {p : σ → Prop} (h : ∀ s i, p s → SK.All p (f s i)) : ∀ (l : List ι) s, p s → SK.All p (l.foldlM f s)
  | [], _, z => z
  | i :: l, s, z => (h s i z).bind (cc_fold h l)
/-- The list of good parties does not grow. -/
theorem cc_move {τ : Type} (serve : τ → Nat → Bytes → Orc (Bytes × τ × Bool)) (w : Nat) (hon : Nat → Prop) {n : Nat} (s : Stage τ) (m : Move)
    (h : s.good.length ≤ n) : SK.All (fun r => r.2.good.length ≤ n) (move R serve w hon s m) := by
  have t : ∀ (s : Stage τ) a b, s.good.length ≤ n → SK.All (fun r : Stage τ => r.good.length ≤ n) ((s.run R.take a b).map (·.2)) := fun s a b z =>
    (cc_run ..).bind fun _ e => Nat.le_trans (Nat.le_of_eq (congrArg List.length e)) z
  have f : ∀ p, (s.good.filter p).length ≤ n := fun p => Nat.le_trans (List.length_filter_le ..) h
  have k : ∀ T : Orc (Stage τ), SK.All (fun r => r.good.length ≤ n) T →
      SK.All (fun r : (Option Y × Stage τ) × Stage τ => r.2.good.length ≤ n) (T.map fun s => ((none, s), s)) := fun T a => a.bind fun _ z => z
  cases m with
  | xof x => exact fun _ => h
  | hand k' a =>
    refine k _ ?_
    dsimp only
    split
    · exact t _ _ _ h
    · exact h
  | take k' =>
    refine k _ ?_
    dsimp only
    split
    · split
      · exact SK.All.bind' _ fun _ => t _ _ _ (f _)
      · exact h
    · exact h
  | skip k' =>
    refine k _ ?_
    dsimp only
    split
    · exact t _ _ _ (f _)
    · exact h
  | drop k' => exact f _
  | next x =>
    refine k _ (SK.All.bind' _ fun _ => cc_fold (p := fun r : Stage τ => r.good.length ≤ n) (fun u i z => ?_) _ _ (f _))
    exact (cc_run u ..).bind fun _ e => Nat.le_trans (Nat.le_of_eq (congrArg List.length e)) z
theorem shows_budget {C : Nat} (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (W w d z) : (shows code W w d z).Budget (fun _ => 1) (1 + (1 + (1 + C))) :=
  (Orc.budget_hash _ _ 64).bind fun _ => (Orc.budget_hash _ _ 64).bind fun _ => (Orc.budget_hash _ _ 32).bind fun _ =>
    Orc.budget_map (hearAt_budget hC _ _) _
theorem lead_budget {f : Move → Nat} {e n : Nat} (c : Plaint) {B : Player Unit} (h : B.Budget f n) (a : ∀ x, f (.next x) ≤ e) (b : f (.hand c.i c.ans) ≤ e) :
    (leadJ c B).Budget f (n + e * 129) := by
  have k : ∀ l : List Move, (∀ x ∈ l, f x ≤ e) → Prog.Budget f (l.foldr (fun x k => .ask x fun _ => k) B : Player Unit) (n + e * l.length) := fun l => by
    induction l with
    | nil => exact fun _ => h
    | cons x l ih =>
      intro z
      have := z x List.mem_cons_self
      rw [List.length_cons, Nat.mul_succ]
      exact ⟨by omega, fun _ => (ih fun y m => z y (List.mem_cons_of_mem _ m)).mono (by omega)⟩
  unfold leadJ Plaint.lead
  split
  · exact h.mono (Nat.le_add_right ..)
  refine (k _ fun x m => ?_).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := c.wait.isLt; simp; omega)) _)
  simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at m
  rcases m with (rfl | ⟨-, rfl⟩) | rfl
  · exact a _
  · exact a _
  · exact b
theorem coreJ_cost (hC : ∀ e, ∃ n, n ≤ 2 ^ 31 ∧ (code e).cost = some n) (hR : ∀ p ∈ [R.open, R.take, R.next, R.call], ∃ n, n < 2 ^ 24 ∧ p.cost = some n)
    (W c w) (B : Player Unit) (q n : Nat) (hW : ∀ d, (W d).Fit) (h1 : B.Budget Move.isXof q) (h2 : B.Budget Move.isCall n) :
    (coreJ code R W c w B).Budget (fun _ => 1) (q + 2 ^ 33 * (n + 128)) := by
  have N : (W c.d).N ≤ 128 := (hW c.d).2.2.2.1
  have l : (leadJ c B).Budget Move.isXof q ∧ (leadJ c B).Budget Move.isCall (n + 129) :=
    ⟨lead_budget (e := 0) c h1 (fun _ => Nat.le_refl _) (Nat.le_refl _), lead_budget (e := 1) c h2 (fun _ => Nat.le_refl _) (Nat.le_refl _)⟩
  have a : SK.All (fun s => s.good.length ≤ 128) (playJ code R W c w B) := (cc_run ..).bind fun r e =>
    (SK.All.via (I := fun s : Stage Unit => s.good.length ≤ 128) (fun s x h => by unfold sit; exact (cc_move _ _ _ s x h).bind fun _ z => z) _ _ (by
      rw [e]; exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_range]; exact N))).bind fun _ z => z
  have b : (playJ code R W c w B).Budget (fun _ => 1) (2 ^ 24 + (q + 2 ^ 32 * (n + 129))) := (run_budget (hR _ (by simp)) ..).bind fun _ =>
    Orc.budget_map (Prog.Budget.via (fun s x => Orc.budget_map (move_budget (fun p m => hR p (List.mem_cons_of_mem _ m))
      (fun _ _ _ => Orc.budget_map (hearAt_budget hC _ _) _) N _ s x) _) (l.1.add (l.2.scale _)) _) _
  refine (cc_bind (m := 1 + (1 + (1 + 2 ^ 31)) + (2 ^ 31 + (1 + 2 ^ 31 * 128))) a b fun s z => ?_).mono (by omega)
  exact (shows_budget hC ..).bind fun _ => (hearAt_budget hC _ _).bind fun _ => (Orc.budget_hash _ _ 64).bind fun _ =>
    Orc.budget_map ((Orc.budget_mapM (fun _ => hearAt_budget hC _ _) _).mono (Nat.mul_le_mul_left _ z)) _
theorem ghostJ_few (W c w x) : (ghostJ W c w x).Budget (fun _ => 1) (2 ^ 30) :=
  (budget_then (n := 2 + 0) _ (fun _ => budget_then (n := 0) (k := fun _ => .ret ()) _ (fun _ => trivial) _) _).mono (show 2 + (2 + 0) ≤ _ by decide)
theorem tailJ_short (W U a) : (tailJ W U a).Budget RCmd.isHash 0 ∧ (tailJ W U a).Budget RCmd.isRo 0 ∧ (tailJ W U a).Budget RCmd.isMsg 256 ∧
    (tailJ W U a).Budget RCmd.isKeyed 0 :=
  ⟨SR.rows_budget U (m := 0) (fun _ _ _ => rfl) _, SR.rows_budget U (m := 0) (fun _ _ _ => rfl) _,
    (SR.rows_budget U (m := 1) (fun _ _ _ => rfl) _).mono (by decide), SR.rows_budget U (m := 0) (fun _ _ _ => rfl) _⟩
theorem finT_evJ (U : Setup) : finT evJ U = asSaid := by
  funext E y s
  cases y
  · exact congrArg Prog.ret (decide_eq_false nofun)
  · exact congrArg Prog.ret (decide_eq_true rfl)
theorem tailJ_rare (W U cap np nk cm) (h : np ≤ 2 ^ 120) (A : RAdv K (Plaint × Shadow)) :
    rplay U cap np false (Borne U) (fun E => (A E).bind (tailJ W U)) (finT evJ U) (boxESys K codec nk cm) ≤ cap.run * (1 / 2 ^ 384) := by
  have r := SR.rows_ref codec U cap np nk cm h fun E => (A E).map fun a => (a.1.d.val, yAt a.1.file.nat 0)
  simp only [Orc.map_bind'] at r
  rw [finT_evJ]
  exact Rat.le_trans r (Rat.mul_nonneg Rat.natCast_nonneg (PG.inv_pow_nonneg 384))
end Threshold.Moulin.Out
