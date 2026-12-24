import Ogive.Proof.Pairs.CellsMid
import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.EvalBase
/-! # A nonce is a bit and a value, and a commitment is read from its padded parts -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
variable {slots : Bool} {Γ : Setting} (A : Mat) (s : Pair)
abbrev WrittenTab (slots : Bool) (Γ : Setting) (A : Mat) (s : Pair) := Tab (terms slots Γ A s).W

/-! ## Answers from tables -/
/-- The answer to a call from the oracle g, the values v and the looks w. -/
def sem (g : Table slots Γ) (v : Vals slots Γ) (w : (b : Look slots Γ) → b.Y) : (x : Op slots Γ) → WrittenTab slots Γ A s → x.Reply × WrittenTab slots Γ A s
  | .pub z, T => ((T z).getD (g z), T) | .get h, T | .once h, T => (v h, T) | .look b, T => (w b, T) | .test t, T => (decide (t.Holds v), T)
  | .unlock l, T => ((), Terms.write (𝒯 := terms slots Γ A s) v T l) | .make _, T | .note _, T | .check _, T | .mark _, T => ((), T)
def Hd.Far : Hd slots Γ → Prop | .str _ _ (.nonce ..) => False | _ => True
theorem far_needs {h d : Hd slots Γ} (m : d ∈ h.needs) : d.Far := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
    simp only [Hd.needs, Hd.pieces, Hd.starts, Hd.keys, Hd.prior, Sum.elim_inl, Sum.elim_inr, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false, if_true, Bool.false_eq_true, if_false] at m <;> (try rcases m with rfl | rfl | rfl | rfl) <;> trivial
theorem far_uses {t : Test slots Γ} {d : Hd slots Γ} (m : d ∈ t.uses) : d.Far := by
  cases t <;> simp only [Test.uses, Hd.pieces, List.mem_cons, List.not_mem_nil, or_false] at m <;> (try rcases m with rfl | rfl | rfl | rfl) <;> trivial
theorem solves_far {g : Table slots Γ} {o o' : Tab (terms slots Γ A s).V} {v v' : Vals slots Γ} (e : Terms.Solves (𝒯 := terms slots Γ A s) g o v)
    (e' : Terms.Solves (𝒯 := terms slots Γ A s) g o' v') (k : ∀ h : Hd slots Γ, h.Far → o h = o' h) (h : Hd slots Γ) (m : h.Far) : v h = v' h := by
  induction n : h.rank using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    rw [e h, e' h, k h m, Terms.cast_point (𝒯 := terms slots Γ A s) g (a := v) (a' := v') fun d hd =>
      ih _ (n ▸ (terms slots Γ A s).rank_lt h d hd) d (far_needs hd) rfl]
theorem sem_congr {g : Table slots Γ} {v v' : Vals slots Γ} {w} (e : ∀ h : Hd slots Γ, h.Far → v h = v' h) {ℓ} {x : Op slots Γ} (f : Fine ℓ x) (T) :
    sem A s g v w x T = sem A s g v' w x T := by
  cases x with
  | get h => exact congrArg (·, T) (e h (by rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _⟩ | _ <;> trivial))
  | once h => exact congrArg (·, T) (e h (by rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _⟩ | _ <;> first | trivial | exact f.1))
  | test t =>
    exact congrArg (·, T) (decide_eq_decide.2 (Terms.holds_iff (𝒯 := terms slots Γ A s) fun d hd => e d (far_uses hd)))
  | unlock l =>
    refine congrArg ((), ·) (Terms.write_congr (𝒯 := terms slots Γ A s) fun h hh => ⟨e h ?_, fun d hd => e d (far_needs hd)⟩)
    have := (f.2 h hh).1
    cases h <;> trivial
  | _ => rfl
section
variable {Q : Type} {R : Q → Type} (pub : (z : Ora slots Γ) → Prog Q R z.Ans) (r : (h : Hd slots Γ) → Prog Q R h.V) (w : (b : Look slots Γ) → Prog Q R b.Y)
def hostBy : (x : Op slots Γ) → WrittenTab slots Γ A s → Prog Q R (x.Reply × WrittenTab slots Γ A s)
  | .pub z, T => (·, T) <$> (T z).elim (pub z) pure | .get h, T | .once h, T => (·, T) <$> r h | .look b, T => (·, T) <$> w b
  | .test t, T => (fun v => (decide (t.Holds v), T)) <$> Terms.values (𝒯 := terms slots Γ A s) r t.uses
  | .unlock l, T => (fun v => ((), Terms.write (𝒯 := terms slots Γ A s) v T l)) <$> Terms.values (𝒯 := terms slots Γ A s) r (l.flatMap fun h => h :: h.needs)
  | .make _, T | .note _, T | .check _, T | .mark _, T => pure ((), T)
variable {pub r w}
theorem fixed_hostBy (hp : ∀ z, NoDraw (pub z)) (hr : ∀ h, NoDraw (r h)) (hw : ∀ b, NoDraw (w b)) (G : (c : Q) → R c) (x : Op slots Γ) (T) :
    fixed G (hostBy A s pub r w x T) = .pure (sem A s (fun z => eval G (pub z)) (fun h => eval G (r h)) (fun b => eval G (w b)) x T) := by
  have nv l := Terms.noDraw_values (𝒯 := terms slots Γ A s) hr l
  cases x with
  | pub z => simp only [hostBy, sem]; cases T z; exacts [(fixed_eval G (noDraw_map _ (hp z))).trans (congrArg _ (eval_map ..)), rfl]
  | get h => exact (fixed_eval G (noDraw_map _ (hr h))).trans (congrArg _ (eval_map ..))
  | once h => exact (fixed_eval G (noDraw_map _ (hr h))).trans (congrArg _ (eval_map ..))
  | look b => exact (fixed_eval G (noDraw_map _ (hw b))).trans (congrArg _ (eval_map ..))
  | test t => exact (fixed_eval G (noDraw_map _ (nv _))).trans (congrArg _ ((eval_map ..).trans (congrArg (·, T) (decide_eq_decide.2
      (Terms.holds_iff (𝒯 := terms slots Γ A s) fun d hd => Terms.eval_values (𝒯 := terms slots Γ A s) G hd)))))
  | unlock l => exact (fixed_eval G (noDraw_map _ (nv _))).trans (congrArg _ ((eval_map ..).trans (congrArg ((), ·)
      (Terms.write_congr (𝒯 := terms slots Γ A s) fun h hh => ⟨Terms.eval_values (𝒯 := terms slots Γ A s) G (List.mem_flatMap.2 ⟨h, hh, List.mem_cons_self ..⟩),
        fun d hd => Terms.eval_values (𝒯 := terms slots Γ A s) G (List.mem_flatMap.2 ⟨h, hh, List.mem_cons_of_mem _ hd⟩)⟩))))
  | _ => rfl
theorem eval_viewed (G : (c : Q) → R c) (b : Look slots Γ) :
    eval G (b.view A s <$> Terms.values (𝒯 := terms slots Γ A s) r b.reads) = b.view A s fun h => eval G (r h) :=
  (eval_map ..).trans ((terms slots Γ A s).view_local b _ _ fun _ hd => Terms.eval_values (𝒯 := terms slots Γ A s) G hd)
end

/-! ## Two hosts that agree on fine calls -/
section
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
  {h : (x : Op slots Γ) → σ → Prog Z V (x.Reply × σ)} {h' : (x : Op slots Γ) → σ → Prog Z' V' (x.Reply × σ)}
def loggedFrom (B : Below slots Γ Bool) (ℓ : Trace slots Γ) : Below slots Γ Bool :=
  (fun r => decide (r.1 ∧ Sound r.2)) <$> B.serve (fun x ℓ => (·, x :: ℓ) <$> Common.call x) ℓ
theorem from_ask (x : Op slots Γ) (k : x.Reply → Below slots Γ Bool) (ℓ) (T : σ) : fixed g (Prod.fst <$> (loggedFrom (.ask x k) ℓ).serve h T) =
    (fixed g (h x T)).bind fun r => fixed g (Prod.fst <$> (loggedFrom (k r.1) (x :: ℓ)).serve h r.2) :=
  (congrArg (fixed g) (Law.bind_assoc (h x T) _ _)).trans (fixed_bind g (h x T) _)
theorem from_lost (B : Below slots Γ Bool) {ℓ} (n : ¬ Sound ℓ) (T : σ) : fixed g (Prod.fst <$> (loggedFrom B ℓ).serve h T) true = 0 := by
  induction B generalizing ℓ T with
  | ret a => show PMF.pure (decide (a ∧ Sound ℓ)) true = 0; simp [n]
  | draw p k ih => exact (bind_true _ _).trans ((congrArg _ (funext fun b => ih b n T)).trans (avg_const ..))
  | ask x k ih => rw [from_ask, bind_true]; exact le_antisymm ((avg_le_avg fun r _ => (ih r.1 (ℓ := x :: ℓ) (fun c => n c.2) r.2).le).trans (avg_const ..).le) zero_le
theorem from_le (e : ∀ x T ℓ, Fine ℓ x → fixed g (h x T) = fixed g' (h' x T)) (B : Below slots Γ Bool) (ℓ) (T : σ) :
    fixed g (Prod.fst <$> (loggedFrom B ℓ).serve h T) true ≤ fixed g' (Prod.fst <$> (loggedFrom B ℓ).serve h' T) true := by
  induction B generalizing ℓ T with
  | ret a => exact le_rfl
  | draw p k ih => exact (bind_true _ _).trans_le ((avg_le_avg fun b _ => ih b ℓ T).trans_eq (bind_true _ _).symm)
  | ask x k ih =>
    rw [from_ask, from_ask, bind_true, bind_true]
    by_cases f : Fine ℓ x
    · rw [e x T ℓ f]; exact avg_le_avg fun r _ => ih r.1 _ r.2
    · exact ((avg_le_avg fun r _ => (from_lost (k r.1) (ℓ := x :: ℓ) (fun c => f c.1) r.2).le).trans (avg_const ..).le).trans zero_le
end

/-! ## The host between -/
abbrev OnMid (slots : Bool) (Γ : Setting) := Prog (Between slots Γ) Between.Ans
def midBase (z : Ora slots Γ) : OnMid slots Γ z.Ans := Common.call (R := Between.Ans) (.inl (.inl z))
def midNonce (pid : Hash) (S : Seats slots Γ) (j : ℕ) : OnMid slots Γ (Option Pair) := Common.call (R := Between.Ans) (.inr (.nonce pid S j))
def midCom (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ) : OnMid slots Γ (Hash × Pads Γ) := Common.call (R := Between.Ans) (.inr (.com pid S p a K))
def midOwn (h : Hd slots Γ) : OnMid slots Γ h.V :=
  if m : h.kept then Common.call (R := Between.Ans) (.inl (.inr ⟨h, m⟩)) else pure h.law.support_nonempty.choose
def midMine : (h : Hd slots Γ) → Option (OnMid slots Γ h.V)
  | .com pid S p a K => some (midCom pid S p a K) | h => if h.own then some (midOwn h) else none
def midValue (h : Hd slots Γ) : OnMid slots Γ h.V := Terms.worth (𝒯 := terms slots Γ A s) midBase midMine (h.rank + 1) h
def midView : (b : Look slots Γ) → OnMid slots Γ b.Y
  | .sent pid S p a K => do
    let x ← midCom pid S p a K; let y ← each 64 fun t => if t.val < K then midNonce pid S (a + t) else pure none
    pure (x.1, (padsOf K x.2).map fun pad => below K fun t => partFrom (slots := slots) A (y t) p + pad t)
  | .fails pid S j => Option.isNone <$> midNonce pid S j | .value pid S j => (fun y => Γ.ρ.value (image A (y.getD 0))) <$> midNonce pid S j
  | .flag pid S j c => do pure (Γ.ρ.accept s c ((← midNonce pid S j).getD 0) (← midOwn (.str pid S (.accept j))))
  | .resp pid S j c => (fun y => (y.getD 0).1 + scale c s.1) <$> midNonce pid S j
  | b => b.view A s <$> Terms.values (𝒯 := terms slots Γ A s) (midValue A s) b.reads
theorem noDraw_midOwn (h : Hd slots Γ) : NoDraw (midOwn h) := by unfold midOwn; split_ifs; exacts [fun _ => trivial, trivial]
theorem noDraw_some {Q α : Type} {R : Q → Type} {c : Prop} [Decidable c] {p q : Prog Q R α} (h : NoDraw q) (m : p ∈ if c then some q else none) : NoDraw p := by
  split_ifs at m <;> cases m; exact h
theorem noDraw_midMine (h : Hd slots Γ) : ∀ p ∈ midMine h, NoDraw p := fun p m => by
  cases h with
  | com => cases m; exact fun _ => trivial
  | _ => simp only [midMine] at m; exact noDraw_some (noDraw_midOwn _) m
theorem noDraw_midValue (h : Hd slots Γ) : NoDraw (midValue A s h) :=
  Terms.noDraw_worth (𝒯 := terms slots Γ A s) (pub := midBase) (fun _ _ => trivial) noDraw_midMine _ h
theorem noDraw_midView (b : Look slots Γ) : NoDraw (midView A s b) := by
  cases b with
  | sent => exact noDraw_bind (p := midCom ..) (fun _ => trivial) fun _ => noDraw_bind (noDraw_each fun t => noDraw_ite (fun _ => trivial) trivial) fun _ => trivial
  | flag => exact noDraw_bind (p := midNonce ..) (fun _ => trivial) fun _ => noDraw_bind (noDraw_midOwn _) fun _ => trivial
  | salted | string => exact noDraw_map _ (Terms.noDraw_values (𝒯 := terms slots Γ A s) (noDraw_midValue A s) _)
  | _ => exact fun _ => trivial
theorem far_view {v v' : Vals slots Γ} (e : ∀ h : Hd slots Γ, h.Far → v h = v' h) {b : Look slots Γ} (m : ∀ h ∈ b.reads, h.Far) : b.view A s v = b.view A s v' :=
  (terms slots Γ A s).view_local b v v' fun d hd => e d (m d hd)
theorem bare_mid (G : (terms slots Γ A s).Table) (x : Op slots Γ) (T ℓ) (f : Fine ℓ x) :
    fixed G (bareHost A s x T) = fixed (fun z => ofBox A s z (G (toBox A s z))) (hostBy A s midBase (midValue A s) (midView A s) x T) := by
  have nw (h : Hd slots Γ) : NoDraw (worthOf A s h) := Terms.noDraw_worth (𝒯 := terms slots Γ A s) Terms.noDraw_pub
    (fun h _ => noDraw_some (Terms.noDraw_cell h)) _ h
  have e : bareHost A s x T = hostBy A s (Terms.pub (𝒯 := terms slots Γ A s)) (worthOf A s)
      (fun b => b.view A s <$> Terms.values (𝒯 := terms slots Γ A s) (worthOf A s) b.reads) x T := by
    cases x with
    | look b => exact (Law.bind_assoc (Terms.values (𝒯 := terms slots Γ A s) (worthOf A s) b.reads) (fun v => .ret (b.view A s v)) fun y => .ret (y, T)).symm
    | _ => rfl
  have far := solves_far A s (Terms.solves_worth (𝒯 := terms slots Γ A s) (pub := Terms.pub)
    (mine := fun h => if true ∧ (terms slots Γ A s).own h then some (Terms.cell h) else none) G)
    (Terms.solves_worth (𝒯 := terms slots Γ A s) (pub := midBase) (mine := midMine) fun z => ofBox A s z (G (toBox A s z))) fun h m => by
      rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
        first | exact m.elim | rfl | (simp [terms, midMine, midOwn, Hd.own, Hd.kept, Terms.cell, ofBox, toBox]; rfl)
  refine (congrArg (fixed G) e).trans ((fixed_hostBy A s (Terms.noDraw_pub (𝒯 := terms slots Γ A s)) nw
    (fun b => noDraw_map _ (Terms.noDraw_values (𝒯 := terms slots Γ A s) nw _)) G x T).trans (Eq.trans ((congrArg _ (sem_congr A s far f T)).trans ?_)
    (fixed_hostBy A s (pub := midBase) (fun _ _ => trivial) (noDraw_midValue A s) (noDraw_midView A s) _ x T).symm))
  refine congrArg (fun w => PMF.pure (sem A s _ _ w x T)) (funext fun b => (eval_viewed A s G b).trans ?_)
  have own (h : Hd slots Γ) (m : h.own) : eval G (worthOf A s h) = G (.inr h) := Terms.val_own (𝒯 := terms slots Γ A s) G m
  cases b with
  | sent pid S p a K =>
    simp only [Look.view, midView, eval_bind, eval_pure, eval_each, nonceAt, own _ (show (Hd.com pid S p a K).own from rfl)]
    refine congrArg (Prod.mk _) (congrArg (Option.map · _) (funext fun pad => funext fun t => ?_))
    simp only [below]; split_ifs
    · rw [own _ rfl]; rfl
    · rfl
  | salted | string => exact (far_view A s far (by simp [Look.reads, Hd.Far])).trans (eval_viewed A s _ _).symm
  | flag pid S j c => simp only [Look.view, nonceAt]; rw [own _ rfl, own _ rfl]; simp only [midView, midOwn, eval_bind, eval_pure, dif_pos (show (Hd.str pid S (.accept j)).kept from trivial)]; rfl
  | _ => simp only [Look.view, nonceAt]; rw [own _ rfl]; rfl
theorem sent_eq (K : ℕ) (x r : Pads Γ) (c : Fin 64 → Γ.ρ.Half) :
    ((padsOf K fun t => if t.val < K then (x t).map (· - c t) else r t).map fun pad => below K fun t => c t + pad t) = padsOf K x := by
  unfold padsOf
  rw [if_congr (Q := ∀ t : Fin 64, t.val < K → (x t).isSome) (forall_congr' fun t => imp_congr_right fun m => by simp [m]) rfl rfl]
  split_ifs with h
  · refine congrArg some (funext fun t => ?_)
    by_cases m : t.val < K
    · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h t m)
      simp [below, m, e]
    · simp [below, m]
  · rfl
theorem noDraw_nonceAt (pid : Hash) (S : Seats slots Γ) (j : ℕ) : NoDraw (nonceOf pid S j) := fun b => by cases b; exacts [fun _ => trivial, trivial]
theorem noDraw_cellAt (c : Cell slots Γ) : NoDraw (cell c) := fun _ => trivial
theorem noDraw_mine (h : Hd slots Γ) : ∀ p ∈ mine A h, NoDraw p := fun p m => by
  cases h with
  | com => cases m; exact noDraw_bind (noDraw_cellAt _) fun _ => noDraw_bind (noDraw_cellAt _) fun _ =>
      noDraw_bind (noDraw_each fun t => noDraw_ite (noDraw_nonceAt _ _ _) trivial) fun _ => trivial
  | _ => simp only [mine] at m; exact noDraw_some (noDraw_cellAt (.own _)) m
theorem mid_cells (g : (c : Cell slots Γ) → c.Ans) (x : Op slots Γ) (T ℓ) (f : Fine ℓ x) :
    fixed (midOf A g) (hostBy A s midBase (midValue A s) (midView A s) x T) = fixed g (cellHost A s false x T) := by
  have nv (h : Hd slots Γ) : NoDraw (valueOf A s h) := Terms.noDraw_worth (𝒯 := terms slots Γ A s) (pub := fun z => cell (.base z)) (fun _ _ => trivial) (noDraw_mine A) _ h
  have nw (b : Look slots Γ) : NoDraw (viewOf A s b) := by
    cases b with
    | flag => exact noDraw_bind (noDraw_nonceAt _ _ _) fun _ => noDraw_bind (noDraw_cellAt _) fun _ => trivial
    | value | resp => exact noDraw_map _ (noDraw_nonceAt _ _ _)
    | salted | string => exact noDraw_map _ (Terms.noDraw_values (𝒯 := terms slots Γ A s) nv _)
    | _ => exact fun _ => trivial
  have e : cellHost A s false x T = hostBy A s (fun z => cell (.base z)) (valueOf A s) (viewOf A s) x T := by cases x <;> rfl
  have far := solves_far A s (Terms.solves_worth (𝒯 := terms slots Γ A s) (pub := midBase) (mine := midMine) (midOf A g))
    (Terms.solves_worth (𝒯 := terms slots Γ A s) (pub := fun z => cell (.base z)) (mine := mine A) g) fun h m => by
      rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
        first | exact m.elim | rfl | (simp [midMine, mine, midOwn, Hd.own, Hd.kept, cell]; rfl)
  refine (fixed_hostBy A s (pub := midBase) (fun _ _ => trivial) (noDraw_midValue A s) (noDraw_midView A s) _ x T).trans
    (Eq.trans ((congrArg _ (sem_congr A s far f T)).trans ?_) ((congrArg (fixed g) e).trans (fixed_hostBy A s (fun z => noDraw_cellAt (.base z)) nv nw g x T)).symm)
  refine congrArg (fun w => PMF.pure (sem A s _ _ w x T)) (funext fun b => ?_)
  cases b with
  | sent pid S p a K =>
    simp only [midView, viewOf, eval_bind, eval_map, eval_pure, eval_each]
    have c : eval (midOf A g) (midCom pid S p a K) = eval g (comOf A pid S p a K) := rfl
    simp only [c, comOf, eval_bind, eval_pure, eval_each]
    refine congrArg (Prod.mk _) (Eq.trans (congrArg (Option.map · _) (funext fun pad => funext fun t => ?_)) (sent_eq K _ _ _))
    simp only [below]; split_ifs <;> rfl
  | fails pid S j =>
    show (eval g (nonceOf pid S j)).isNone = g (.fail pid S j)
    rw [eval_nonceOf]; split_ifs with m
    exacts [m.symm, (Bool.eq_false_iff.2 m).symm]
  | salted | string => exact (eval_viewed A s _ _).trans ((far_view A s far (by simp [Look.reads, Hd.Far])).trans (eval_viewed A s _ _).symm)
  | flag pid S j c => simp only [midView, viewOf, midOwn, eval_bind, eval_pure, dif_pos (show (Hd.str pid S (.accept j)).kept from trivial)]; rfl
  | _ => simp only [midView, viewOf, eval_map]; rfl
theorem cells_le : Cells := fun slots Γ A s B => by
  rw [bare, cells, box_chance, box_chance]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let p : OnMid slots Γ Bool := Prod.fst <$> (loggedFrom B []).serve (hostBy A s midBase (midValue A s) (midView A s)) fun _ => none
  obtain ⟨q, a, a'⟩ := keeps_box A s p
  obtain ⟨q', c, c'⟩ := keeps_cells A p
  refine (lazy_le_fixed _ (p' := q) fun G => ?_).trans ((congrArg (· true) a).trans_le (c.trans_le (lazy_le_fixed _ fun g => ?_)))
  · rw [a']; exact from_le (fun x T ℓ => bare_mid A s G x T ℓ) B [] _
  · rw [c']; exact from_le (fun x T ℓ => mid_cells A s g x T ℓ) B [] _
end Ogive.Pairs.Sym
