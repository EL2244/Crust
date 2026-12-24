import Graupel.Proof.Resharing.KeyVault
import Graupel.Proof.Resharing.Plan
open Common Common.Hop
/-! # Graupel across resharing: a tag that was not sent passes by chance alone -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazyT laws)
open Common (Game Closed)
open Graupel.Proof.Text (map_then then_assoc leaves_then)
open scoped ENNReal
variable {Q Z K α σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-! ## Guesses at unread cells -/
section
variable (ν) (hit : (z : Z) → V z → K → Prop)
/-- The chance that the guess y is right, given the table. -/
def term (T : Tab V) (y : Z × K) : ℝ≥0∞ :=
  (T y.1).elim (avg (ν y.1) fun v => indB (decide (hit y.1 v y.2))) fun v => indB (decide (hit y.1 v y.2))
def terms (l : List (Z × K)) (T : Tab V) : ℝ≥0∞ := (l.map (term ν hit T)).sum
/-- Reads the cells of all guesses, and tells whether one was right. -/
def struck : List (Z × K) → Prog Z V Bool
  | [] => pure false
  | y :: l => call y.1 >>= fun v => (decide (hit y.1 v y.2) || ·) <$> struck l
variable {ν hit}
theorem terms_fill {z} {T : Tab V} (h : T z = none) (l) : avg (ν z) (fun v => terms ν hit l (set T z v)) = terms ν hit l T := by
  induction l with
  | nil => exact avg_const ..
  | cons y l ih =>
    simp only [terms, List.map_cons, List.sum_cons] at ih ⊢
    rw [Hyb.avg_add, ih]; congr 1
    obtain ⟨z', t⟩ := y
    by_cases e : z' = z
    · subst e; simp only [term, set_self, h, Option.elim]
    · simp only [term, set_ne _ _ e, avg_const]
theorem terms_run (p : Prog Z V α) (l) : ∀ T, avg (lazyT ν p T) (fun r => terms ν hit l r.2) = terms ν hit l T := by
  induction p with
  | ret a => exact fun T => avg_pure ..
  | draw q k ih => exact fun T => (Hyb.avg_bind' ..).trans ((congrArg _ (funext fun b => ih b T)).trans (avg_const ..))
  | ask z k ih =>
    intro T
    cases h : T z with
    | some v => rw [lazyT_ask_some k h, ih]
    | none => rw [lazyT_ask_none k h, Hyb.avg_bind', ← terms_fill h]; exact congrArg _ (funext fun v => ih v _)
theorem wins_or (b : Bool) (p : Prog Z V Bool) (T) : wins ν ((b || ·) <$> p) T ≤ indB b + wins ν p T := by
  cases b
  · simp only [Bool.false_or]; rw [show (fun x : Bool => x) <$> p = p from bind_pure p]; exact le_add_self
  · exact (PMF.coe_le_one ..).trans le_self_add
theorem struck_le (l : List (Z × K)) : ∀ T, wins ν (struck hit l) T ≤ terms ν hit l T := by
  induction l with
  | nil => exact fun T => (wins_pure false T).le
  | cons y l ih =>
    have old (T : Tab V) (v) (h : T y.1 = some v) : wins ν (struck hit (y :: l)) T ≤ terms ν hit (y :: l) T := by
      rw [struck, wins_old h]
      refine (wins_or ..).trans (add_le_add ?_ (ih T))
      simp only [term, h, Option.elim, le_refl]
    intro T
    cases h : T y.1 with
    | some v => exact old T v h
    | none => rw [wins_fill h, ← terms_fill h]; exact avg_le_avg fun v _ => old _ v (set_self ..)
theorem struck_sure (g : (z : Z) → V z) (l : List (Z × K)) (h : ∃ y ∈ l, hit y.1 (g y.1) y.2) : fixed g (struck hit l) true = 1 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    show fixed g ((decide (hit y.1 (g y.1) y.2) || ·) <$> struck hit l) true = 1
    by_cases e : hit y.1 (g y.1) y.2
    · rw [fixed_map, decide_eq_true e]; simp only [Bool.true_or]; exact (congrArg (fun q : PMF Bool => q true) (PMF.map_const ..)).trans (PMF.pure_apply_self _)
    · rw [decide_eq_false e]; simp only [Bool.false_or]
      rw [show (fun x : Bool => x) <$> struck hit l = struck hit l from bind_pure (struck hit l)]
      exact ih (by simpa [e] using h)
variable (hit) (guess : Q → σ → Option (Z × K)) (h' : (x : Q) → σ → Prog Z V (R x × σ))
/-- The run under h', which is won if a guess was right. -/
def guessed (p : Prog Q R α) (s : σ) (l : List (Z × K)) : Prog Z V Bool :=
  p.serve (fun x t => (fun y => (y.1, y.2, (guess x t.1).toList ++ t.2)) <$> h' x t.1) (s, l) >>= fun r => struck hit r.2.2
theorem guessed_ask (x : Q) (k : R x → Prog Q R α) (s l) : guessed hit guess h' (.ask x k) s l =
    h' x s >>= fun y => guessed hit guess h' (k y.1) y.2 ((guess x s).toList ++ l) :=
  (then_assoc ..).trans (map_then ..)
variable {hit guess h'}
theorem guessed_sure (g : (z : Z) → V z) (p : Prog Q R α) : ∀ s l, (∃ y ∈ l, hit y.1 (g y.1) y.2) →
    fixed g (guessed hit guess h' p s l) true = 1 := by
  induction p with
  | ret a => exact fun s l h => struck_sure g l h
  | draw q k ih => exact fun s l h => (bind_true ..).trans ((congrArg _ (funext fun b => ih b s l h)).trans (avg_const ..))
  | ask x k ih =>
    intro s l ⟨y, m, u⟩
    rw [guessed_ask, fixed_bind, bind_true]
    exact (congrArg _ (funext fun r => ih _ _ _ ⟨y, List.mem_append_right _ m, u⟩)).trans (avg_const ..)
theorem guessed_le {o : Q → Bool} {ε : ℝ≥0∞} {Inv : σ → Tab V → Prop}
    (keep : ∀ x s T, Inv s T → ∀ r ∈ (lazyT ν (h' x s) T).support, Inv r.1.2 r.2)
    (new : ∀ x s T, Inv s T → ∀ y ∈ guess x s, o x ∧ term ν hit T y ≤ ε) (p : Prog Q R α) :
    ∀ (n : ℕ) s l T, Law.Calls o p n → Inv s T → wins ν (guessed hit guess h' p s l) T ≤ terms ν hit l T + n * ε := by
  induction p with
  | ret a => exact fun n s l T _ _ => (struck_le l T).trans le_self_add
  | draw q k ih => exact fun n s l T c i => (bind_true ..).trans_le ((avg_le_avg fun b m => ih b n s l T (c b m) i).trans_eq (avg_const ..))
  | ask x k ih =>
    intro n s l T c i
    rw [guessed_ask, wins_bind]
    refine (avg_le_avg fun r m => ih _ _ _ _ _ (c.2 _) (keep x s T i r m)).trans ?_
    rw [Hyb.avg_add, avg_const, terms_run]
    cases e : guess x s with
    | none => exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _) _
    | some y =>
      obtain ⟨a, b⟩ := new x s T i y e
      have c1 := c.1
      rw [a] at c1 ⊢
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at c1; omega⟩
      simp only [Option.toList, List.singleton_append, terms, List.map_cons, List.sum_cons, Bool.toNat_true, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm (term ..), add_assoc, add_comm (term ..)]
      gcongr
theorem guessing [∀ z, Countable (V z)] {h : (x : Q) → σ → Prog Z V (R x × σ)} {fin : α → σ → Bool}
    (same : ∀ g x s, (∀ y ∈ guess x s, ¬ hit y.1 (g y.1) y.2) → fixed g (h x s) = fixed g (h' x s)) (p : Prog Q R α) (s : σ) :
    wins ν (ran h fin p s) (fun _ => none) ≤ wins ν (ran h' fin p s) (fun _ => none) + wins ν (guessed hit guess h' p s []) fun _ => none := by
  have all (g) (p : Prog Q R α) : ∀ s l, fixed g (ran h fin p s) true ≤ fixed g (ran h' fin p s) true + fixed g (guessed hit guess h' p s l) true := by
    induction p with
    | ret a => exact fun s l => le_self_add
    | draw q k ih =>
      exact fun s l => (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b s l).trans_eq ((Hyb.avg_add ..).trans
        (congrArg₂ _ (bind_true ..).symm (bind_true ..).symm)))
    | ask x k ih =>
      intro s l
      by_cases e : ∀ y ∈ guess x s, ¬ hit y.1 (g y.1) y.2
      · rw [ran_ask, ran_ask, guessed_ask, fixed_bind, fixed_bind, fixed_bind, same g x s e, bind_true, bind_true, bind_true,
          ← Hyb.avg_add]
        exact avg_le_avg fun r _ => ih _ _ _
      · push Not at e
        obtain ⟨y, m, u⟩ := e
        rw [guessed_ask, fixed_bind _ (h' x s), bind_true _ fun a => fixed g (guessed ..), funext fun r : R x × σ => guessed_sure g (k r.1) r.2 _
          ⟨y, List.mem_append_left _ (by simpa using m), u⟩, avg_const]
        exact (PMF.coe_le_one ..).trans le_add_self
  simpa only [one_mul, add_zero, wins] using lazy_le ν _ _ _ 1 0 fun g => (all g p s []).trans_eq (by rw [one_mul, add_zero])
end
/-- On each path the program reads only cells that P marks. -/
def Only (P : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only P (k b) | .ask z k => P z ∧ ∀ v, Only P (k v)
theorem Only.bind {β} {P} {p : Prog Z V α} {f : α → Prog Z V β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem Only.map {β} {P} {p : Prog Z V α} {f : α → β} (h : Only P p) : Only P (f <$> p) := h.bind fun _ => trivial
theorem Only.each {P} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Only P (f i)) : Only P (_root_.Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.ite {P} {c : Prop} {_ : Decidable c} {p q : Prog Z V α} (h : Only P p) (h' : Only P q) : Only P (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem Only.kept {P} {p : Prog Z V α} (h : Only P p) : ∀ T, ∀ r ∈ (lazyT ν p T).support, ∀ z, ¬ P z → r.2 z = T z := by
  induction p with
  | ret a => intro T r m z _; rw [(PMF.mem_support_pure_iff ..).1 m]
  | draw q k ih => intro T r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) T r m
  | ask y k ih =>
    intro T r m z u
    cases e : T y with
    | some v => rw [lazyT_ask_some k e] at m; exact ih v (h.2 v) T r m z u
    | none =>
      rw [lazyT_ask_none k e] at m
      obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact (ih v (h.2 v) _ r m z u).trans (update_of_ne (by rintro rfl; exact u h.1) ..)
theorem wins_first (q : Closed α) (f : α → Prog Z V Bool) (T) :
    wins ν (closed q >>= f) T = avg (fixed (fun _ => ()) q) fun a => wins ν (f a) T := by
  induction q with
  | ret a => exact (avg_pure a fun a => wins ν (f a) T).symm
  | draw d k ih => exact (bind_true ..).trans ((congrArg _ (funext ih)).trans (Hyb.avg_bind' ..).symm)
  | ask e => exact e.elim

/-! ## Tags -/
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} (F : Prims E L kem.CT) (C : Finset (Seat L))
instance : ∀ x : PrfIn CT, Countable x.Ans := by
  rintro (_ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _) <;> infer_instance
/-- A test of a tag that was not sent, with its cell. -/
def tagGuess : StoreCall L CT → Vault L CT → Option (Spot L CT × Key)
  | (s, .test ref x t), v => ((v.ring s).key ref).getRight?.bind fun n => if (n, x) ∈ v.sent then none else some ((.inl n, .tag x), t)
  | _, _ => none
def tagHit : (z : Spot L CT) → z.Ans → Key → Prop | (_, .tag _), y, t => y = t | _, _, _ => False
/-- No tag was read under a hidden key unless it was sent. -/
def Unread (v : Vault L CT) (T : Tab (Spot.Ans (L := L) (CT := CT))) : Prop := ∀ n x, (n, x) ∉ v.sent → T (.inl n, .tag x) = none
def useS : Use L CT (Spot.Ans (L := L) (CT := CT)) := fun n _ x => call ((.inl n, x) : Spot L CT)
theorem hidden_low {stage : ℕ} (h : stage < 2) : hidden (L := L) (CT := CT) stage call = useS := by
  funext n o x
  have e : (if stage = 3 ∧ (x matches .base _ | .point ..) then .inr o else .inl n : Name L CT ⊕ Option (Site L)) = .inl n :=
    if_neg (by omega)
  have (a b : Name L CT ⊕ Option (Site L)) (u : a = b) : (call ((a, x) : Spot L CT) : Prog _ Spot.Ans x.Ans) = call (b, x) := by rw [u]
  exact (if_neg (by omega)).trans (this _ _ e)
theorem only_call {P : Z → Prop} {z : Z} (h : P z) : Only P (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem only_pure {P : Z → Prop} {a : α} : Only P (pure a : Prog Z V α) := trivial
theorem only_ev (P : Spot L kem.CT → Prop) (k o x) (h : ∀ n, k = .inr n → P (.inl n, x)) : Only P (ev F useS k o x) := by
  cases k with
  | inl k => exact only_pure
  | inr n => exact only_call (V := Spot.Ans) (h _ rfl)
def isTag : PrfIn CT → Prop | .tag _ => True | _ => False
theorem unread_stays (k : Lasts L kem) (x v T) (i : Unread v T) : ∀ r ∈ (lazyT lawS
    (vault F C 6 true (means k useS) x v) T).support, Unread r.1.2 r.2 := by
  have quiet {β} {p : Prog (Spot L kem.CT) Spot.Ans (β × Vault L kem.CT)} (a : Only (fun z : Spot L kem.CT => ¬ isTag z.2) p)
      (b : Leaves (fun y => y.2.sent = v.sent) p) : ∀ r ∈ (lazyT lawS p T).support, Unread r.1.2 r.2 := fun r m n x u =>
    (Only.kept (P := fun z : Spot L kem.CT => ¬ isTag z.2) a T r m (.inl n, .tag x) fun w => w trivial).trans
      (i n x (leaves_of_path b r m ▸ u))
  have one (k o x) (h : ¬ isTag x) := only_ev F (fun z => ¬ isTag z.2) k o x fun _ _ => h
  obtain ⟨s, x⟩ := x
  cases x
  case tag ref x =>
    intro r m n y u
    have e := leaves_of_path (P := fun y => y.2.sent = (((v.ring s).key ref).getRight?.map (·, x)).toList ++ v.sent)
      (leaves_then (leaves_true _) fun _ _ => rfl) r m
    rw [e, List.mem_append, not_or] at u
    refine ((only_ev F (fun z => ∃ n, (v.ring s).key ref = .inr n ∧ z = (.inl n, .tag x)) _ none (.tag x)
      fun n e => ⟨n, e, rfl⟩).map.kept T r m _ ?_).trans (i n y u.2)
    rintro ⟨n', e, w⟩
    cases w; simp [e] at u
  case test ref x t =>
    rw [vault_test]
    split_ifs with c
    · exact quiet only_pure rfl
    intro r m n y u
    have e := leaves_of_path (P := fun y => y.2 = v) (leaves_then (leaves_true _) fun _ _ => rfl) r m
    rw [e] at u
    refine ((only_ev F (fun z => ∃ n, (v.ring s).key ref = .inr n ∧ z = (.inl n, .tag x)) _ none (.tag x)
      fun n e => ⟨n, e, rfl⟩).map.kept T r m _ ?_).trans (i n y u)
    rintro ⟨n', e, w⟩
    cases w; exact c ⟨rfl, n, by simp [e], u⟩
  case send =>
    exact quiet (Only.map (.ite (Only.map fun _ => trivial) (one _ none _ id).map)) (leaves_then (leaves_true _) fun _ _ => rfl)
  case link r me j tid got =>
    rw [vault_link]
    cases ((v.ring s).sent r j).filter fun _ => s ∉ C
    · exact quiet only_pure rfl
    · exact quiet (Only.map (.ite only_pure ((Only.ite only_pure only_pure).bind fun _ => (one _ none _ id).bind fun _ =>
        (one _ none _ id).bind fun _ => trivial))) (leaves_then (leaves_true _) fun _ _ => rfl)
  case keep r rid handle share N =>
    refine quiet (Only.map (.each fun j => .ite (.ite only_pure (one _ none _ id).map) ?_)) (leaves_then (leaves_true _) fun _ _ => rfl)
    split; exacts [trivial, (one _ none _ id).map]
  all_goals exact quiet (one _ none _ id).map (leaves_then (leaves_true _) fun _ _ => rfl)
theorem avg_hit (t : Key) : avg (unif Key) (fun y => indB (decide (y = t))) = (2 ^ 256)⁻¹ := by
  rw [avg, tsum_eq_single t fun y h => by simp [indB, h]]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, indB, decide_true, if_true, mul_one, Nat.cast_pow]
  norm_num
theorem tagged : Tagged := fun _ L kem F C B n calls => by
  rw [named_eq, named_eq, hidden_low (by omega), hidden_low (by omega), storeRun, storeRun, wins_first, wins_first]
  have e : (n : ℝ) / 2 ^ 256 = ((n : ℝ≥0∞) * (2 ^ 256)⁻¹).toReal := by simp [div_eq_mul_inv]
  have one {α} (q : PMF α) (f : α → Prog (Spot L kem.CT) Spot.Ans Bool) : avg q (fun a => wins lawS (f a) fun _ => none) ≠ ⊤ :=
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans_eq (avg_const q 1)).trans_lt ENNReal.one_lt_top |>.ne
  have fin : (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (by simp)
  rw [e, ← ENNReal.toReal_add (one _ _) fin]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one _ _, fin⟩) ?_
  rw [← avg_const (fixed _ (rings L kem)) (_ * _), ← Hyb.avg_add]
  refine avg_le_avg fun k _ => (guessing (hit := tagHit) (guess := tagGuess) (fun g x v miss => ?_) _ _).trans
    (add_le_add_right ((guessed_le (Inv := Unread) (unread_stays F C k) (fun x v T i y m => ?_) _ n _ [] _ (calls _)
      fun _ _ _ => rfl).trans_eq (zero_add _)) _)
  · obtain ⟨s, x⟩ := x
    cases x
    case test ref x t =>
      rw [vault_test, vault_test, if_neg (by simp)]
      split_ifs with c
      · obtain ⟨-, n, a, b⟩ := c
        have a' : (v.ring s).key ref = .inr n := by simpa using a
        have := miss ((.inl n, .tag x), t) (by simp [tagGuess, a', b])
        rw [a']
        exact congrArg (fun b : Bool => PMF.pure (b, v)) (decide_eq_false this)
      · rfl
    all_goals rfl
  · obtain ⟨s, x⟩ := x
    cases x
    case test ref x t =>
      simp only [tagGuess, Option.mem_def, Option.bind_eq_some_iff] at m
      obtain ⟨n, -, m⟩ := m
      split_ifs at m with c
      cases m
      refine ⟨rfl, ?_⟩
      have h : T (.inl n, .tag x) = none := i n x c
      rw [term, h, Option.elim, ← avg_hit t]
      exact avg_le_avg (p := unif Key) fun y _ => ind_le fun u => decide_eq_true (@of_decide_eq_true _ (propDecidable _) u)
    all_goals cases m
/-- The last part of Derived: the cells take their names. -/
theorem renamed (B : Asker L kem) : (prfs F false).chance ((toPrf F C 6).run B) ≤ Game.chance (named F C 0 sound) B := by
  rw [prfs_false, named_eq, hidden_low (by omega), ← wins_renamed (ν := lawL) (ν' := lawS) (fun c => (.inl c.1, c.2)) (fun _ => id)
    (fun a b h => by cases a; cases b; simpa using h) fun _ => PMF.map_id _, storeRun_via]
  exact le_rfl
end Graupel.Reshare.Keys
