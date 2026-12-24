import Common.Hops.Proof.BoxBase
/-! # A game's run with each call marked, and its log -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
open scoped ENNReal
variable {I Q Z α β γ σ : Type} {R : Q → Type} {V : Z → Type}

theorem bind_congr_leaves {P : β → Prop} {t : Prog Z V β} (h : Leaves P t) {f g : β → Prog Z V γ} (e : ∀ b, P b → f b = g b) :
    t.bind f = t.bind g := by
  induction t with
  | ret a => exact e a h
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
theorem leaves_bind {P : β → Prop} {P' : γ → Prop} {t : Prog Z V β} {f : β → Prog Z V γ} (h : Leaves P t)
    (e : ∀ b, P b → Leaves P' (f b)) : Leaves P' (t.bind f) := by
  induction t with
  | ret a => exact e a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_true (t : Prog Z V β) : Leaves (fun _ => True) t := by
  induction t with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask z k ih => exact ih
theorem lazy_le (ν : (z : Z) → PMF (V z)) {t : Prog Z V β} {E E' : β → Bool} (h : Leaves (fun b => E b → E' b) t) (T : Tab V) :
    lazy ν (t.bind fun b => .ret (E b)) T true ≤ lazy ν (t.bind fun b => .ret (E' b)) T true := by
  refine (congrArg (· true) (lazy_bind t _ T)).trans_le (le_of_le_of_eq ?_ (congrArg (· true) (lazy_bind t _ T)).symm)
  simp only [PMF.bind_apply, lazy_ret]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (lazyT ν t T).support
  · refine mul_le_mul' le_rfl ?_
    have := leaves_of_path h r hr
    cases e : E r.1
    · simp
    · simp [this e]
  · simp [(PMF.apply_eq_zero_iff _ _).2 hr]
theorem lazy_play (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    {l l' : α → σ → Prog Z V β} (A : I → Prog Q R α) (e : ∀ a s T, lazy ν (l a s) T = lazy ν (l' a s) T) (T : Tab V) :
    lazy ν (play f h l A) T = lazy ν (play f h l' A) T := by
  simp only [play, lazy_bind, e]
theorem play_map (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (g : β → γ)
    (A : I → Prog Q R α) : play f h (fun a s => g <$> l a s) A = (play f h l A).bind fun b => .ret (g b) := by
  show f.bind _ = (f.bind _).bind _
  rw [Law.bind_assoc]; refine congrArg _ (funext fun y => ?_)
  exact (Law.bind_assoc ..).symm

/-- Each call with a bit. -/
def bit (m : Bool) (p : Prog Z V β) : Prog (Z × Bool) (fun c => V c.1) β := p.via fun z => .ask (z, m) .ret
variable (watch : Z → Bool)
def note (c : Z × Bool) (l : Seen V) : Prog Z V (V c.1 × Seen V) :=
  .ask c.1 fun y => .ret (y, if c.2 && watch c.1 then ⟨c.1, y⟩ :: l else l)
theorem note_true (p : Prog Z V β) (l : Seen V) : (bit true p).serve (note watch) l = p.serve (logger watch) l := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b l)
  | ask z k ih => exact congrArg _ (funext fun y => ih y _)
theorem note_false (p : Prog Z V β) (l : Seen V) : (bit false p).serve (note watch) l = (·, l) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem leaves_note (M : Prog (Z × Bool) (fun c => V c.1) β) (l : Seen V) (h : ∀ a ∈ l, watch a.1) :
    Leaves (fun r => ∀ a ∈ r.2, watch a.1) (M.serve (note watch) l) := by
  induction M generalizing l with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b l h
  | ask c k ih =>
    refine fun y => ih y _ ?_
    dsimp only; split_ifs with e
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact (Bool.and_eq_true_iff.1 e).2
      · exact h a ha
    · exact h
theorem drop_log (p : Prog Z V β) (l : Seen V) (K : β → Prog Z V γ) :
    ((p.serve (logger watch) l).bind fun r => K r.1) = p.bind K := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b l)
  | ask z k ih => exact congrArg _ (funext fun y => ih y _)
variable (o : Q → Bool) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (A : I → Prog Q R α)
/-- The run whose calls carry the bit true, but for those that answer a call of an oracle. -/
def marked : Prog (Z × Bool) (fun c => V c.1) β := play (bit true f) (fun x s => bit (!o x) (h x s)) (fun a s => bit true (l a s)) A
def logHost (x : Q) (s : σ × Seen V) : Prog Z V (R x × σ × Seen V) :=
  if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1 else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger watch) s.2
/-- The run with its log. -/
def logRun : Prog Z V (β × Seen V) := play ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger watch) []) (logHost watch o h)
  (fun a s => (l a s.1).serve (logger watch) s.2) A
theorem logHost_eq (x : Q) (s : σ) (L : Seen V) : logHost watch o h x (s, L) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (bit (!o x) (h x s)).serve (note watch) L := by
  unfold logHost; cases o x
  · rw [if_neg Bool.false_ne_true, Bool.not_false, note_true]
  · rw [if_pos rfl, Bool.not_true, note_false, Law.map_eq _ (_ <$> _), Law.map_bind]; rfl
theorem logRun_eq : logRun watch o f h l A = (marked o f h l A).serve (note watch) [] := by
  have all : ∀ (p : Prog Q R α) s L, ((p.serve (logHost watch o h) (s, L)).bind fun r => (l r.1 r.2.1).serve (logger watch) r.2.2) =
      ((p.serve (fun x s => bit (!o x) (h x s)) s).bind fun r => bit true (l r.1 r.2)).serve (note watch) L := by
    intro p
    induction p with
    | ret a => exact fun s L => (note_true watch _ _).symm
    | draw q k ih => exact fun s L => congrArg _ (funext fun b => ih b s L)
    | ask x k ih =>
      intro s L
      rw [Prog.serve, Prog.serve, Law.bind_assoc, Law.bind_assoc, Law.serve_bind, logHost_eq, Law.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
  show Prog.bind _ _ = (Prog.bind _ _).serve _ _
  rw [Law.serve_bind, Law.map_bind, note_true]
  exact congrArg _ (funext fun r => all _ _ _)
theorem logRun_fst : ((logRun watch o f h l A).bind fun r => .ret r.1) = play f h l A := by
  have all : ∀ (p : Prog Q R α) s L, (((p.serve (logHost watch o h) (s, L)).bind fun r => (l r.1 r.2.1).serve (logger watch) r.2.2).bind
      fun r => .ret r.1) = (p.serve h s).bind fun r => l r.1 r.2 := by
    intro p
    induction p with
    | ret a => exact fun s L => (drop_log watch _ L .ret).trans (bind_ret _)
    | draw q k ih => exact fun s L => congrArg _ (funext fun b => ih b s L)
    | ask x k ih =>
      intro s L
      rw [Prog.serve, Prog.serve, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc, logHost]
      split_ifs
      · rw [Law.map_bind]; exact congrArg _ (funext fun r => (Law.bind_assoc ..).symm.trans (ih _ _ _))
      · rw [Law.map_bind, ← drop_log watch (h x s) L]
        exact congrArg _ (funext fun r => (Law.bind_assoc ..).symm.trans (ih _ _ _))
  show (Prog.bind _ _).bind _ = f.bind _
  rw [Law.bind_assoc, Law.map_bind, ← drop_log watch f []]
  exact congrArg _ (funext fun r => all _ _ _)
end Common.Hop.Rule
