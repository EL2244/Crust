import Common.Hops.Statement.Boxes
import Ml87.Glaze.Common.KeyOnly.Proof.Swap
-- A copy of `Common.KeyOnly.Proof.Player` at the constants of ML-DSA-87.
/-! # The real and the written game as one player of the game on redrawn points -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {α β σ τ S : Type} (F : Signer) (C : Caps)

abbrev Below (S : Type) := Redraw.Call Bytes (List High × S) ⊕ Empty
abbrev Below.Ans (S : Type) : Below S → Type := Two (Redraw.Call.Reply Out) Nothing
def look (x : Bytes) : Prog (Below S) (Below.Ans S) Out := call (R := Below.Ans S) (.inl (.ask x))
def named (mu : Bytes) (p : PMF (List High × S)) : PMF (List Bytes × List High × S) :=
  p.map fun z => (z.1.map (mu ++ w1Encode ·), z)
def relay (pk : PK) : (y : Ask S) → List Bytes → Prog (Below S) (Below.Ans S) (y.Ans × List Bytes)
  | .ball ct, l => (·, l) <$> look (List.ofFn ct)
  | .attempt msg p, l => if C.Allow l.length p then do
      let mu ← digest look pk msg
      match ← call (R := Below.Ans S) (.inl (.set (named mu p))) with
      | none => pure (none, l)
      | some z => do pure (some (← (z.2.1.take C.m).mapM fun w => (w, ·) <$> look (mu ++ w1Encode w), z.2.2), msg :: l)
    else pure (none, l)
def relaying : (x : Bytes ⊕ F.Call) → Key × F.State × List Bytes →
    Prog (Below F.Side) (Below.Ans F.Side) (Two (fun _ => Out) F.Reply x × Key × F.State × List Bytes)
  | .inl x, s => (·, s) <$> look x
  | .inr c, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (F.step s.1 c s.2.1).serve (relay C s.1.pub.pk) s.2.2
def toRedraw : Layer Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) Unit
    (Redraw.Call.Reply (X := Bytes) (S := List High × F.Side) Out) Bool where
  σ := Key × F.State × List Bytes
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun k => ((), k, F.start, [])) <$> sample F.key
  host := relaying F C
  last a s := (fun b => decide (b ∧ F.valid s.2.1 ∧ a.1 ∉ s.2.2)) <$> accepts look 75 s.1.pub.pk a.1 a.2

/-- The host of the game on redrawn points, under the function `g`. -/
def redraw (g : Bytes → Out) (new : Bool) : (x : Below S) → ℕ × Table → PMF (Below.Ans S x × ℕ × Table)
  | .inl (.ask x), s => .pure (laid g s.2 x, s)
  | .inl (.set p), s => if s.1 < C.Q ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal C.ε then
      p.bind fun z => (unif (Fin z.1.length → Out)).bind fun y => .pure (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .pure (none, s)
variable {C} {g : Bytes → Out} {new : Bool}
theorem room {n : ℕ} {p : PMF (List High × S)} (h : C.Allow n p) (mu : Bytes) :
    n < C.Q ∧ ∀ x, ((named mu p).map fun z => x ∈ z.1) True ≤ .ofReal C.ε := by
  refine ⟨h.1, fun x => ?_⟩
  rw [named, PMF.map_comp]
  by_cases e : ∃ w, x = mu ++ w1Encode w
  · obtain ⟨w, rfl⟩ := e
    refine le_trans (le_of_eq (congrArg (fun f => p.map f True) (funext fun z => propext ?_))) (h.2.2 w)
    exact List.mem_map_of_injective fun _ _ e => w1Encode_injective (List.append_cancel_left e)
  · refine le_trans (le_of_eq ?_) zero_le
    rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨z, -, hz⟩
    obtain ⟨w, -, hw⟩ := List.mem_map.1 (of_eq_true hz)
    exact e ⟨w, hw.symm⟩
theorem law_look (x : Bytes) (s) : lawWith (redraw (S := S) C g new) (look x) s = .pure (laid g s.2 x, s) :=
  PMF.pure_bind ..
theorem law_digest (pk msg s) : lawWith (redraw (S := S) C g new) (digest look pk msg) s = .pure (muOf (laid g s.2) pk msg, s) := by
  simp only [digest, Ladder.lawWith_bind, law_look, PMF.pure_bind, Ladder.lawWith_pure, muOf]
theorem law_accepts (pk msg x s) :
    lawWith (redraw (S := S) C g new) (accepts look 75 pk msg x) s = .pure (acc (laid g s.2) pk msg x, s) := by
  simp only [accepts, verify, recompute, Ladder.lawWith_bind, law_digest, law_look, PMF.pure_bind, Ladder.lawWith_pure, acc]
theorem law_looks (mu : Bytes) (l : List High) (s) : lawWith (redraw (S := S) C g new)
    (l.mapM fun w => (w, ·) <$> look (mu ++ w1Encode w)) s = .pure (l.map fun w => (w, laid g s.2 (mu ++ w1Encode w)), s) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, Ladder.lawWith_bind, Ladder.lawWith_map, law_look, PMF.pure_map, PMF.pure_bind, ih,
      Ladder.lawWith_pure, List.map_cons]
theorem fixed_looks (mu : Bytes) (l : List High) : fixed (V := fun _ => Out) g
    (l.mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)) = .pure (l.map fun w => (w, g (mu ++ w1Encode w))) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih, fixed_pure,
      List.map_cons]
theorem laid_empty : laid g (fun _ => none) = g := rfl
theorem write_eq (mu : Bytes) (l : List High) (T : Table) (y : Fin l.length → Out) :
    Redraw.write T (l.map (mu ++ w1Encode ·)) (fun i => y (i.cast (List.length_map _))) =
      put T mu (List.ofFn fun i => (l[i], y i)) := by
  induction l generalizing T with
  | nil => rfl
  | cons w l ih =>
    refine (ih _ fun i => y i.succ).trans ?_
    rw [List.ofFn_succ, put, put, List.foldl_cons]; congr 2; exact Subsingleton.elim _ _
theorem put_off {mu x : Bytes} {o : Opened} (T : Table) (h : ∀ e ∈ o, x ≠ mu ++ w1Encode e.1) : put T mu o x = T x := by
  induction o generalizing T with
  | nil => rfl
  | cons e o ih =>
    exact (ih _ fun e' he => h e' (List.mem_cons_of_mem _ he)).trans (update_of_ne (h e List.mem_cons_self) ..)
theorem put_on {mu : Bytes} {o : Opened} (T : Table) (h : (o.map Prod.fst).Nodup) :
    ∀ e ∈ o, put T mu o (mu ++ w1Encode e.1) = some e.2 := by
  induction o generalizing T with
  | nil => exact fun _ h => nomatch h
  | cons e o ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    · refine (put_off (o := o) (update T _ (some e'.2)) fun e he same => h1 ?_).trans (update_self ..)
      rw [w1Encode_injective (List.append_cancel_left same)]; exact List.mem_map_of_mem he
    · exact ih _ h2 e' he
theorem read_back (mu : Bytes) {l : List High} (h : l.Nodup) (T : Table) (y : Fin l.length → Out) :
    l.map (fun w => (w, laid g (put T mu (List.ofFn fun i => (l[i], y i))) (mu ++ w1Encode w))) =
      List.ofFn fun i => (l[i], y i) := by
  have nd : ((List.ofFn fun i => (l[i], y i)).map Prod.fst).Nodup := by
    rw [List.map_ofFn]; exact (List.ofFn_get l).symm ▸ h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  rw [List.getElem_map, List.getElem_ofFn, laid,
    put_on T nd (l[i], y ⟨i, hi⟩) (List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩)]; rfl

/-- Two hosts of programs, one under a host with a state and one under a fixed function, whose states correspond. -/
theorem serve_eq {Q Q' σ' : Type} {R : Q → Type} {R' : Q' → Type} (G : (y : Q') → τ → PMF (R' y × τ))
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → σ' → P (R x × σ')) (e : σ' → σ) (e' : σ' → τ)
    (step : ∀ x s, lawWith G (h x (e s)) (e' s) = (fixed (V := fun _ => Out) g (h' x s)).map fun r => ((r.1, e r.2), e' r.2))
    (p : Prog Q R α) (s : σ') :
    lawWith G (p.serve h (e s)) (e' s) = (fixed (V := fun _ => Out) g (p.serve h' s)).map fun r => ((r.1, e r.2), e' r.2) := by
  induction p generalizing s with
  | ret a => simp only [Prog.serve, fixed, lawWith, PMF.pure_map]
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, Ladder.lawWith_bind, fixed_bind, step, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem relay_false (pk : PK) (y : Ask S) (l : List Bytes) :
    lawWith (redraw C g false) (relay C pk y l) (l.length, fun _ => none) =
      (fixed (V := fun _ => Out) g (answer C pk y l)).map fun r => ((r.1, r.2), r.2.length, fun _ => none) := by
  rcases y with ct | ⟨msg, p⟩
  · rw [relay, answer, Ladder.lawWith_map, law_look, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · rw [relay, answer]; split_ifs with h
    · simp only [Ladder.lawWith_bind, law_digest, PMF.pure_bind, Ladder.lawWith_call, redraw, if_pos (room h _), laid_empty,
        fixed_bind, fixed_digest (fixed_call g), fixed_sample, fixed_looks, fixed_pure, PMF.map_bind, PMF.bind_bind,
        PMF.pure_map, Bool.false_eq_true, if_false, PMF.bind_const, law_looks, Ladder.lawWith_pure]
      rw [named, PMF.bind_map]
      exact bind_congr_support _ fun z hz => by simp only [comp_apply, List.take_of_length_le (h.2.1 z hz).2]; rfl
    · rw [Ladder.lawWith_pure, fixed_pure, PMF.pure_map]
theorem relay_true (pk : PK) (y : Ask S) (s : List Bytes × Table) :
    lawWith (redraw C g true) (relay C pk y s.1) (s.1.length, s.2) =
      (fixed (V := fun _ => Out) g (writes C pk y s)).map fun r => ((r.1, r.2.1), r.2.1.length, r.2.2) := by
  rcases y with ct | ⟨msg, p⟩
  · rw [relay, writes, Ladder.lawWith_map, law_look, fixed_map, fixed_read, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · rw [relay, writes]; split_ifs with h
    · simp only [Ladder.lawWith_bind, law_digest, PMF.pure_bind, Ladder.lawWith_call, redraw, if_pos (room h _),
        fixed_bind, fixed_digest (fixed_read g _), fixed_sample, fixed_pure, PMF.map_bind, PMF.bind_bind,
        PMF.pure_map, if_true, law_looks, Ladder.lawWith_pure]
      rw [named, PMF.bind_map]
      refine bind_congr_support _ fun z hz => ?_
      simp only [comp_apply, List.take_of_length_le (h.2.1 z hz).2]
      rw [← unif_map_equiv (Equiv.arrowCongr (finCongr (List.length_map (as := z.1)
        (muOf (laid g s.2) pk msg ++ w1Encode ·)).symm) (Equiv.refl Out)), PMF.bind_map]
      refine congrArg _ (funext fun y => ?_)
      have := write_eq (muOf (laid g s.2) pk msg) z.1 s.2 y
      exact (congrArg (fun T => PMF.pure ((some (z.1.map (fun w => (w, laid g T (muOf (laid g s.2) pk msg ++ w1Encode w))), z.2),
        msg :: s.1), s.1.length + 1, T)) this).trans (by rw [read_back _ (h.2.1 z hz).1]; rfl)
    · rw [Ladder.lawWith_pure, fixed_pure, PMF.pure_map]
variable (C g) (A : Forger F)
/-- The chance that the player wins under the function `g`. -/
def played (new : Bool) : ℝ≥0∞ := mean (lawWith (redraw C g new) ((toRedraw F C).first () >>= fun y =>
  A.serve (toRedraw F C).host y.2 >>= fun r => (toRedraw F C).last r.1 r.2) (0, fun _ => none)) fun r => ind (r.1 = true)
theorem played_false : played F C g A false = fixed (V := fun _ => Out) g (game F C A) True := by
  simp only [played, game, toRedraw, Ladder.lawWith_bind, Ladder.lawWith_map, Ladder.lawWith_sample, PMF.map_comp, PMF.bind_map,
    fixed_bind, fixed_sample, bind_true, mean_bind, fixed_accepts (fixed_call g), law_accepts, PMF.pure_map, PMF.pure_bind,
    fixed_pure, pure_true, comp_def, mean_pure]
  refine mean_congr _ fun k _ => ?_
  refine (congrArg (mean · _) (serve_eq (g := g) (redraw C g false) (relaying F C) (host F C k) (fun s => (k, s))
    (fun s => (s.2.length, fun _ => none)) ?_ A (F.start, []))).trans ((mean_map' ..).trans ?_)
  on_goal 2 => exact mean_congr _ fun r _ => ind_congr decide_eq_true_iff
  · rintro (x | c) s
    · rw [host, relaying, Ladder.lawWith_map, law_look, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · rw [host, relaying, Ladder.lawWith_map, fixed_map, PMF.map_comp]
      exact (congrArg _ (serve_eq _ _ _ id _ (relay_false k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
theorem played_true : played F C g A true = fixed (V := fun _ => Out) g (written F C A) True := by
  simp only [played, written, toRedraw, Ladder.lawWith_bind, Ladder.lawWith_map, Ladder.lawWith_sample, PMF.map_comp, PMF.bind_map,
    fixed_bind, fixed_sample, bind_true, mean_bind, fixed_accepts (fixed_read g _), law_accepts, PMF.pure_map, PMF.pure_bind,
    fixed_pure, pure_true, comp_def, mean_pure]
  refine mean_congr _ fun k _ => ?_
  refine (congrArg (mean · _) (serve_eq (g := g) (redraw C g true) (relaying F C) (writing F C k)
    (fun s => (k, s.1, s.2.1)) (fun s => (s.2.1.length, s.2.2)) ?_ A (F.start, [], fun _ => none))).trans ((mean_map' ..).trans ?_)
  on_goal 2 => exact mean_congr _ fun r _ => ind_congr decide_eq_true_iff
  · rintro (x | c) s
    · rw [writing, relaying, Ladder.lawWith_map, law_look, fixed_map, fixed_read, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    · rw [writing, relaying, Ladder.lawWith_map, fixed_map, PMF.map_comp]
      exact (congrArg _ (serve_eq _ _ _ Prod.fst _ (relay_true k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
end Common.KeyOnly
