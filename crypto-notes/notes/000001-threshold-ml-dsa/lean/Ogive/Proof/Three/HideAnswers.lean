import Ogive.Proof.Three.HideVal
import Ogive.Proof.Shared.EvalThree
/-! # Three signers on the box of terms: the early world answers as the plain mode -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type} (G : Tb Γ) (A : Mat)

/-- The answers of the early world. They read no state. -/
def ans (x : (box Γ).Call) : x.Reply := Terms.answer G.pub (vl G) (fun _ => none) x
theorem runs_fst (p : X Γ α) (s : St Γ) : (Terms.runs false G p s).1 = Hop.eval (ans G) p := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih =>
    have e : Terms.runs false G (.ask x k) s = Terms.runs false G (k (Terms.step false G x s).1) (Terms.step false G x s).2 := by
      refine (Terms.runs_bind G (call x) k).trans ?_
      rw [Terms.runs_call]
    rw [e]; exact ih _ _
@[simp] theorem eval_ask' (z : Cell Γ) : Hop.eval (ans G) (ask z) = G.pub z := rfl
@[simp] theorem eval_fetch (h : Hd Γ) : Hop.eval (ans G) (fetch h) = vl G h := rfl
theorem noDraw_put (x : (box Γ).Call) : NoDraw (put' x) := noDraw_call _
theorem noDraw_ask (z : Cell Γ) : NoDraw (ask z) := noDraw_put _
theorem noDraw_fetch (h : Hd Γ) : NoDraw (fetch h) := noDraw_put _
theorem noDraw_enter (l : List (Hd Γ)) : NoDraw (enter l) := by
  induction l with
  | nil => trivial
  | cons h l ih => unfold enter; split_ifs <;> exact noDraw_bind (noDraw_put _) fun _ => ih
theorem noDraw_opens (l : List (Hd Γ)) : NoDraw (opens l) := noDraw_bind (noDraw_enter l) fun _ => noDraw_put _
theorem noDraw_stop : NoDraw (stop : X Γ Unit) := noDraw_bind (p := fetch .junk) (noDraw_fetch _) fun _ => trivial
theorem noDraw_lookX (z : Ora .three Γ) : NoDraw (lookX z) := by
  unfold lookX; split
  · split_ifs; exacts [noDraw_ask _, noDraw_bind (noDraw_enter _) fun _ => noDraw_fetch _]
  · split_ifs; exacts [noDraw_ask _, trivial]
  · exact noDraw_bind (noDraw_enter _) fun _ => noDraw_fetch _
  · exact noDraw_ask _
theorem noDraw_tr (c : Sec Γ) : NoDraw (tr c) := by
  cases c with
  | look z => exact noDraw_lookX z
  | pub z => exact noDraw_ask _
  | toss pid S J => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_bind (noDraw_opens _) fun _ => noDraw_fetch _
  | cmt pid a K i => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_fetch _
  | gated i P pid a K ct =>
    refine noDraw_bind (noDraw_enter _) fun _ => noDraw_bind (noDraw_put _) fun _ => noDraw_bind (noDraw_each fun l => ?_) fun _ => trivial
    split_ifs; exacts [trivial, noDraw_fetch _]
  | reveal pid S a K => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_opens _
  | opening pid S d L => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_opens _
  | coin pid S p d c => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_put _
  | mask pb S p lb => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_fetch _
  | unmask S lb l =>
    exact noDraw_bind (noDraw_enter _) fun _ => noDraw_bind (noDraw_opens _) fun _ => noDraw_each fun _ =>
      noDraw_bind (noDraw_fetch _) fun _ => noDraw_bind (noDraw_fetch _) fun _ => trivial
  | blind S pid lb => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_fetch _
  | guess S p lb value => exact noDraw_bind (noDraw_enter _) fun _ => noDraw_put _
  | note d => exact noDraw_put _
  | cell z => exact noDraw_bind noDraw_stop fun _ => noDraw_ask _
  | write l => exact noDraw_stop

/-! ## The plain mode -/
theorem noDraw_pub₀ (z : Ora .three Γ) : NoDraw (pub (fun _ => none) z) := by rcases z with y | x | x <;> exact noDraw_call _
theorem noDraw_look₀ (z : Ora .three Γ) : NoDraw (look .plain A (fun _ => none) z) := by
  unfold look; split
  · split_ifs
    · exact noDraw_pub₀ _
    · rename_i x _; cases x <;> exact noDraw_bind (noDraw_call _) fun _ => noDraw_call _
  · split_ifs; exacts [noDraw_call _, trivial]
  · exact noDraw_pub₀ _
theorem noDraw_low {p : Three.Code Γ α} (h : NoDraw p) : NoDraw (low .plain A (fun _ => none) p) := noDraw_via h (noDraw_look₀ A)
theorem eval_low (p : Three.Code Γ α) : Hop.eval G.pub (low .plain A (fun _ => none) p) = Hop.eval (inner G A) p := eval_via ..
theorem eval_pub₀ (z : Ora .three Γ) : Hop.eval G.pub (pub (fun _ => none) z) = G.pub (.ora z) := by rcases z with y | x | x <;> rfl
theorem eval_lookX (z : Ora .three Γ) : Hop.eval (ans G) (lookX z) = inner G A z := by
  unfold lookX; split
  · rw [inner_stream]; split_ifs
    · rfl
    · rw [eval_bind]; exact (eval_fetch G _).trans (val_str G _ _ _)
  · rw [inner_pool]; split_ifs <;> rfl
  · rw [eval_bind]; exact (eval_fetch G _).trans (val_seal G _ _ _)
  · rename_i h h' _; exact (inner_other G A h h').symm
theorem writes_plain (w : Written Γ) (l : L Γ (Entries Γ)) : writes .plain w l = pure w := if_pos rfl
theorem noDraw_gated (i P pid a K ct) : NoDraw (gated (Γ := Γ) i P pid a K ct) := by
  have g (x : Fin 3 → Keyed Γ) (y : ∀ l, (x l).Ans = Salt) (k : Fin 3 → Three.Code Γ Salt) (n : ∀ l, NoDraw (k l)) :
      NoDraw (each 3 fun l => if l = P.p then (pure 0 : Three.Code Γ Salt) else k l) := noDraw_each fun l => by split_ifs; exacts [trivial, n l]
  exact noDraw_bind (g (fun l => .gate (P.S l) i ct) (fun _ => rfl) _ fun _ => noDraw_call _) fun _ =>
    noDraw_bind (noDraw_bind (noDraw_call _) fun _ => noDraw_call _) fun _ =>
      noDraw_bind (g (fun l => .gate i (P.S l) ct) (fun _ => rfl) _ fun _ => noDraw_call _) fun _ => trivial
theorem noDraw_sealOf' (S : Seats Γ) (p lb) : NoDraw (sealOf S p lb) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_ownHalves (pid : Hash) (S : Seats Γ) (p d) : NoDraw (own p (halves (f := .three) pid S d)) :=
  noDraw_each fun g => by split_ifs; exacts [trivial, noDraw_halves ..]
theorem noDraw_plain (c : Sec Γ) : NoDraw (serveSec .plain A c fun _ => none) := by
  cases c with
  | look z => exact noDraw_map _ (noDraw_look₀ A z)
  | pub z => exact noDraw_map _ (noDraw_pub₀ z)
  | toss pid S J => exact noDraw_bind (noDraw_call _) fun _ => by rw [writes_plain]; trivial
  | cmt pid a K i => exact noDraw_map _ (noDraw_low A (noDraw_bind (noDraw_bind (noDraw_call _) fun _ => noDraw_call _) fun _ => noDraw_call _))
  | gated i P pid a K ct => exact noDraw_map _ (noDraw_low A (noDraw_gated ..))
  | reveal pid S a K => trivial
  | opening pid S d L => trivial
  | coin pid S p d c => exact noDraw_map _ (noDraw_map _ (noDraw_low A (noDraw_ownHalves ..)))
  | mask pb S p lb => exact noDraw_map _ (noDraw_low A (noDraw_bind (noDraw_sealOf' _ _ _) fun _ => noDraw_call _))
  | unmask S lb l => exact noDraw_bind (noDraw_low A (noDraw_each fun _ => noDraw_sealOf' _ _ _)) fun _ => trivial
  | blind S pid lb => exact noDraw_map _ (noDraw_low A (noDraw_bind (noDraw_call _) fun _ => noDraw_call _))
  | guess S p lb value => exact noDraw_map _ (noDraw_map _ (noDraw_low A (noDraw_sealOf' _ _ _)))
  | note d => trivial
  | cell z => exact noDraw_map _ (noDraw_call _)
  | write l => trivial
theorem sum_others (p : Fin 3) (x : Fin 3 → Salt) : (∑ l, if l = p then 0 else x l) = x (p + 1) + x (p + 2) := by
  rw [Fin.sum_univ_three]
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  · simp
  · simp [add_comm]
  · simp
theorem eval_test (t : Test Γ) {b : Prop} {i : Decidable b} (h : b ↔ t.holds (vl G)) : @decide b i = Hop.eval (ans G) (put' (.test t)) := decide_eq_decide.2 h
theorem eval_gated (i : Γ.Party) (P : Pool Γ) (pid a K ct) : Hop.eval (inner G A) (gated i P pid a K ct) =
    (sdOn G pid a K i + G.pub (atF (.gate (P.S (P.p + 1)) i ct)) + G.pub (atF (.gate (P.S (P.p + 2)) i ct)),
      fun l => if l = P.p then 0 else G.pub (atF (.gate i (P.S l) ct))) := by
  have e (k : Fin 3 → Γ.Party × Γ.Party) (l : Fin 3) : Hop.eval (inner G A) (if l = P.p then (pure 0 : Three.Code Γ Salt) else F (.gate (k l).1 (k l).2 ct)) =
      if l = P.p then 0 else (G.pub (atF (.gate (k l).1 (k l).2 ct)) : Salt) := by split_ifs <;> rfl
  simp only [gated, eval_bind, eval_each, eval_pure, e fun l => (P.S l, i), e fun l => (i, P.S l), eval_sdOf, Prod.mk.injEq, and_true, add_assoc]
  congr 1
  exact sum_others P.p fun l => G.pub (atF (.gate (P.S l) i ct))
theorem eval_ownHalves (pid : Hash) (S : Seats Γ) (p : Fin 3) (d : Hash) :
    Hop.eval (inner G A) (own p (halves (f := .three) pid S d)) = update (coinOn G pid S d) (p + 1) 0 := by
  funext g
  simp only [own, eval_each, update_apply]
  split_ifs
  · rfl
  · exact eval_halves ..
/-- The answer of the plain mode, where nothing is written. -/
theorem eval_plain (c : Sec Γ) (h : ¬ isBad c) : Hop.eval G.pub (serveSec .plain A c fun _ => none) = (Hop.eval (ans G) (tr c), fun _ => none) := by
  cases c with
  | look z => exact (eval_map ..).trans (congrArg (·, _) (eval_lookX G A z).symm)
  | pub z => exact (eval_map ..).trans (congrArg (·, _) (eval_pub₀ G z))
  | toss pid S J =>
    simp only [serveSec, writes_plain, tr, eval_bind, eval_map, eval_pure]
    exact congrArg (·, _) (val_toss G pid).symm
  | cmt pid a K i =>
    simp only [serveSec, if_true, tr, eval_bind, eval_map]
    exact congrArg (·, _) ((eval_low G A _).trans (val_cmt G pid a K i).symm)
  | gated i P pid a K ct =>
    have e (l : Fin 3) : Hop.eval (ans G) (if l = P.p then (pure 0 : X Γ Salt) else fetch (.gate i (P.S l) ct)) =
        if l = P.p then 0 else (G.pub (atF (.gate i (P.S l) ct)) : Salt) := by split_ifs; exacts [rfl, (eval_fetch G _).trans (val_gate G _ _ _)]
    have e' : Hop.eval (ans G) (put' (.look ⟨i, P.S, P.p, pid, a, K, ct⟩)) =
        sdOn G pid a K i + G.pub (atF (.gate (P.S (P.p + 1)) i ct)) + G.pub (atF (.gate (P.S (P.p + 2)) i ct)) :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (val_sd G _ _ _ _) (val_gate G _ _ _)) (val_gate G _ _ _)
    simp only [serveSec, tr, eval_bind, eval_map, eval_each, eval_pure, e, e']
    exact congrArg (·, _) ((eval_low G A _).trans (eval_gated G A i P pid a K ct))
  | reveal pid S a K => rfl
  | opening pid S d L => rfl
  | coin pid S p d c =>
    simp only [serveSec, if_true, tr, eval_bind, eval_map]
    refine congrArg (·, _) ((congrArg (fun t => decide (update c (p + 1) 0 = t)) ((eval_low G A _).trans (eval_ownHalves G A pid S p d))).trans ?_)
    exact eval_test G (.coin pid S p d c) (by rw [Test.holds, coinAt_val])
  | mask pb S p lb =>
    simp only [serveSec, if_true, tr, eval_bind, eval_map]
    exact congrArg (·, _) ((eval_low G A _).trans (val_msk G S lb p pb).symm)
  | unmask S lb l =>
    simp only [serveSec, writes_plain, tr, eval_bind, eval_map, eval_each, eval_pure]
    refine congrArg (·, _) ((eval_low G A _).trans ?_)
    rw [eval_each]
    exact funext fun q => (sealAt_val G S lb q).symm
  | blind S pid lb =>
    simp only [serveSec, if_true, tr, eval_bind, eval_map]
    exact congrArg (·, _) ((eval_low G A _).trans (val_bld G pid S lb).symm)
  | guess S p lb value =>
    simp only [serveSec, if_true, tr, eval_bind, eval_map]
    refine congrArg (·, _) ((congrArg (fun t => decide (value = t)) (eval_low G A _)).trans ?_)
    exact eval_test G (.guess S p lb value) (by rw [Test.holds, sealAt_val, eval_sealOf])
  | note d => rfl
  | cell z => exact (h rfl).elim
  | write l => exact (h rfl).elim
theorem answers : Answers := fun _ G A c s h => ⟨noDraw_tr c, noDraw_plain A c, by rw [runs_fst]; exact eval_plain G A c h⟩
end Ogive.Three.Proof.Hide
