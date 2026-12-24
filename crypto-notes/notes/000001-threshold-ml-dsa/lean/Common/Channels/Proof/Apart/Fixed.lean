import Common.Channels.Proof.Apart.Plan
import Common.Channels.Proof.RealShare
import Common.Channels.Proof.Joint
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.WholeTop
/-! # The common streams and the hash of commitments as fixed functions

Both tables are left open as calls, so a bound that holds under each pair of fixed functions holds under the tables. -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}

abbrev Fix (Γ : Suite ρ) := Γ.Handle × Γ.Input ⊕ ρ.Cx × τ.Id × Γ.Rnd
abbrev Fix.Ans : Fix Γ → Type := Two (fun _ => Γ.Stream) fun _ => Γ.Fp × Γ.W
def Fix.law : (z : Fix Γ) → PMF z.Ans | .inl _ => unif Γ.Stream | .inr _ => unif (Γ.Fp × Γ.W)
instance (z : Fix Γ) : Countable z.Ans := by cases z <;> infer_instance
abbrev Opened (Γ : Suite ρ) := Prog (Fix Γ) Fix.Ans

section
variable {Q Q' σ σ' υ υ' : Type} {R : Q → Type} {R' : Q' → Type} (E : Env O RO)
def besideOpen (k : (x : Q) → υ → Opened Γ (R x × υ)) : (x : O ⊕ Q) → E.σ × υ → Opened Γ (Two RO R x × E.σ × υ)
  | .inl y, u => (fun r => (r.1, r.2, u.2)) <$> sample (E.answer y u.1)
  | .inr x, u => (fun r => (r.1, u.1, r.2)) <$> k x u.2
/-- The host under the fixed functions `g`. -/
def under' (g : (z : Fix Γ) → z.Ans) (k : (x : Q) → υ → Opened Γ (R x × υ)) : (x : O ⊕ Q) → E.σ × υ → PMF (Two RO R x × E.σ × υ)
  | .inl y, u => (E.answer y u.1).map fun r => (r.1, r.2, u.2)
  | .inr x, u => (fixed g (k x u.2)).map fun r => (r.1, u.1, r.2)
theorem fixed_map {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind' g p _
theorem fixed_beside (g) (k : (x : Q) → υ → Opened Γ (R x × υ)) : (fun x u => fixed g (besideOpen E k x u)) = under' E g k := by
  funext x u
  rcases x with y | x
  · exact (fixed_map ..).trans (congrArg _ (PMF.bind_pure _))
  · exact fixed_map ..
/-- The host `h` is `k` over the tables. -/
def Opens (h : (x : Q) → σ → Draws (R x × σ)) (k : (x : Q) → υ → Opened Γ (R x × υ)) (abs : υ × Tab (Fix.Ans (Γ := Γ)) → σ) : Prop :=
  ∀ x u, (under (ro Fix.law) k x u).map (fun r => (r.1, abs r.2)) = (h x (abs u)).law
theorem chance_open {h : (x : Q) → σ → Draws (R x × σ)} {k : (x : Q) → υ → Opened Γ (R x × υ)} {abs} (e : Opens h k abs)
    (Z : Prog (O ⊕ Q) (Two RO R) Prop) (t : υ) : chance E h (abs (t, fun _ => none)) Z =
      mean E.start fun s => mean (lazy Fix.law (Z.serve (besideOpen E k) (s, t)) fun _ => none) fun r => ind r.1 := by
  refine mean_congr _ fun s _ => ?_
  rw [lazy_eq_lawWith, mean_map]
  erw [mean_lawWith_serve (ro Fix.law)]
  rw [← lawWith_abs (h := under (ro Fix.law) (besideOpen E k))
    (fun u => (u.1.1, abs (u.1.2, u.2))) (fun x u => ?_) Z ((s, t), fun _ => none), mean_map]
  rcases x with y | x
  · simp only [under, besideOpen, beside, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [beside, ← e x (u.1.2, u.2)]
    simp only [under, besideOpen, lawWith_map, PMF.map_comp]; rfl
theorem chance_le {h : (x : Q) → σ → Draws (R x × σ)} {k : (x : Q) → υ → Opened Γ (R x × υ)} {abs} (e : Opens h k abs)
    {h' : (x : Q') → σ' → Draws (R' x × σ')} {k' : (x : Q') → υ' → Opened Γ (R' x × υ')} {abs'} (e' : Opens h' k' abs')
    {Z : Prog (O ⊕ Q) (Two RO R) Prop} {Z' : Prog (O ⊕ Q') (Two RO R') Prop} {t t'} {δ : ℝ≥0∞}
    (le : ∀ g s, win (under' E g k) Z (s, t) ≤ win (under' E g k') Z' (s, t') + δ) :
    chance E h (abs (t, fun _ => none)) Z ≤ chance E h' (abs' (t', fun _ => none)) Z' + δ := by
  rw [chance_open E e, chance_open E e', ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [← mean_add_const]
  refine averaged _ _ _ _ Fix.law _ _ (fun r : Prop × _ => ind r.1) (fun r : Prop × _ => ind r.1 + δ) fun g => ?_
  show mean _ _ ≤ mean _ _
  rw [mean_add_const, fixed_serve, fixed_serve, fixed_beside, fixed_beside]
  exact le g s
end

variable (bad : τ.Id → Prop)
/-- The primitives, where cut sides alone read the table in the state. -/
def opens (cut : Cut Γ) (c : Option τ.Id) : (y : Γ.Prim) → Γ.Net × Points Γ → Opened Γ (y.Ans × Γ.Net × Points Γ)
  | .stream j x, z => match c with
    | some i => if bad i then pure ((0, 0, default), z) else
      if bad j then pure (Γ.F (z.1.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z)
      else if cut i (Γ.handle i j x) then (fun r => (r.1, z.1, r.2)) <$> lookup z.2 (some i, Γ.handle i j x, x)
      else .ask (.inl (Γ.handle i j x, x)) fun r => .ret (r, z)
    | none => pure ((0, 0, default), z)
  | .G a j r, z => .ask (.inr (a, j, r)) fun r => .ret (r, z)
  | .key n i j k, z => pure ((), { z.1 with named := update z.1.named n (update (z.1.named n) i (update (z.1.named n i) j k)) }, z.2)
def openRun (s : SplitSt Γ) (c : Option τ.Id) (p : Γ.Code β) : Opened Γ (β × SplitSt Γ) :=
  (fun r => (r.1, { s with net := r.2.1, tab := r.2.2 })) <$> p.serve (opens bad s.cut c) (s.net, s.tab)
def openCore (stop : Bool) : (x : Call Γ) → SplitSt Γ → Opened Γ (x.Ans × SplitSt Γ)
  | .inr p, s => pure ((), { s with cut := s.cut ⊔ p })
  | .inl (.hear i e), s => if bad i then pure (False, s) else let e := if stop then screen bad s.cut i e else e
      (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$>
        openRun bad s i (hear i (s.loc i) e)
  | .inl (.emit i n x), s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else
      (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$> openRun bad s i (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x)
  | .inl (.prim c y), s => if ∀ i ∈ c, bad i then openRun bad s c (.ask y .ret) else pure (y.idle, s)
def openReal (x : Core Γ) (s : SplitSt Γ) : Opened Γ (x.Ans × SplitSt Γ) := openCore bad false (.inl x) { s with cut := ⊥ }

def netOf (u : (Γ.Net × Points Γ) × Tab (Fix.Ans (Γ := Γ))) : Γ.Net := ⟨fun y => u.2 (.inr y), u.1.1.named⟩
def tabOf (u : (Γ.Net × Points Γ) × Tab (Fix.Ans (Γ := Γ))) : Points Γ := fun y => y.1.elim (u.2 (.inl y.2)) fun _ => u.1.2 y
theorem law_ro (z : Fix Γ) (T : Tab Fix.Ans) : ro Fix.law z T = ((T z).elim z.law .pure).map fun y => (y, update T z (some y)) := by
  cases h : T z with
  | some y => rw [ro_some _ h, Option.elim, PMF.pure_map, ← h, update_eq_self]
  | none => exact ro_none _ h
theorem law_ask {γ : Type} (z : Fix Γ) (f : z.Ans → γ) (T : Tab Fix.Ans) : lawWith (ro Fix.law) (.ask z fun r => .ret (f r)) T =
    ((T z).elim z.law .pure).map fun y => (f y, update T z (some y)) := by
  rw [show (Prog.ask z fun r => .ret (f r) : Opened Γ γ) = f <$> call z from rfl, lawWith_map, lawWith_call, law_ro, PMF.map_comp]; rfl
theorem peek_eq {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) :
    peek T x = ((T x).elim (unif Y) .pure).map fun y => (y, update T x (some y)) := by
  cases h : T x with
  | some y => rw [peek_some h, Option.elim, PMF.pure_map, ← h, update_eq_self]
  | none => exact peek_none h
theorem set_ne (T : Tab (Fix.Ans (Γ := Γ))) {z z' : Fix Γ} (h : z' ≠ z) (v) : update T z v z' = T z' := update_of_ne h ..
theorem hash_open (src : Γ.Source Empty fun _ => Unit) (t : (Γ.Net × Points Γ) × Tab Fix.Ans → src.κ) (cut c a j r u)
    (ht : ∀ y, t (u.1, update u.2 (.inr (a, j, r)) (some y)) = t u) :
    (under (ro Fix.law) (opens bad cut c) (.G a j r) u).map (fun r => (r.1, netOf r.2, t r.2)) =
      lawOf (serve src bad c) (.G a j r) (netOf u, t u) := by
  simp only [under, opens, law_ask, lawOf, serve, Draws.law_map, law_table, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (Prod.ext ?_ (ht y)))
  refine congrArg (Net.mk · u.1.1.named) (funext fun z => ?_)
  by_cases e : z = (a, j, r)
  · subst e; simp only [comp_apply, update_self]
  · simp only [comp_apply, update_of_ne e, update_of_ne (fun h => e (Sum.inr.inj h) : (Sum.inr z : Fix Γ) ≠ .inr (a, j, r))]; rfl
theorem pure_open {γ δ : Type} (a : β × γ) (T : Tab (Fix.Ans (Γ := Γ))) (f : β × γ × Tab Fix.Ans → δ) :
    ((lawWith (ro Fix.law) (pure a) T).map fun r => (r.1.1, r.1.2, r.2)).map f = Draws.law (pure (f (a.1, a.2, T))) :=
  (PMF.map_comp ..).trans ((PMF.pure_map ..).trans (Draws.law_pure _).symm)
theorem split_prim (cut : Cut Γ) (c) (y : Γ.Prim) (u) : (under (ro Fix.law) (opens bad cut c) y u).map (fun r => (r.1, netOf r.2, tabOf r.2)) =
    lawOf (serve (sided cut c) bad c) y (netOf u, tabOf u) := by
  rcases y with ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · cases c with
    | none => exact pure_open ..
    | some i =>
      simp only [under, opens, lawOf, serve]
      split_ifs with h1 h2 h3
      · exact pure_open ..
      · exact pure_open ..
      · have f : (some i).filter (cut · (Γ.handle i j x)) = some i := by simp [h3]
        simp only [sided, f, lawWith_map, lawWith_lookup, Draws.law_map, law_table, PMF.map_comp, peek_eq]
        refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (Prod.ext rfl (funext fun z => ?_)))
        by_cases e : z = (some i, Γ.handle i j x, x)
        · subst e; simp only [comp_apply, update_self, tabOf, Option.elim]
        · simp only [comp_apply, update_of_ne e, tabOf]
      · have f : (some i).filter (cut · (Γ.handle i j x)) = none := by simp [h3]
        simp only [sided, f, law_ask, Draws.law_map, law_table, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (Prod.ext ?_ (funext fun z => ?_)))
        · exact congrArg (Net.mk · u.1.1.named) (funext fun z => set_ne u.2 Sum.inr_ne_inl _)
        by_cases e : z = (none, Γ.handle i j x, x)
        · subst e; simp only [comp_apply, update_self, tabOf, Option.elim]
        · simp only [comp_apply, update_of_ne e, tabOf]
          rcases z with ⟨_ | k, z⟩
          exacts [set_ne u.2 (fun h => e (congrArg (none, ·) (Sum.inl.inj h))) _, rfl]
  · refine hash_open bad (sided cut c) tabOf cut c a j r u fun y => funext fun z => ?_
    rcases z with ⟨_ | i, z⟩
    exacts [set_ne u.2 Sum.inl_ne_inr _, rfl]
  · exact pure_open ..
theorem real_prim (c) (y : Γ.Prim) (u) : (under (ro Fix.law) (opens bad ⊥ c) y u).map (fun r => (r.1, netOf r.2, fun z => r.2.2 (.inl z))) =
    lawOf (serve Γ.random bad c) y (netOf u, fun z => u.2 (.inl z)) := by
  rcases y with ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · cases c with
    | none => exact pure_open ..
    | some i =>
      simp only [under, opens, lawOf, serve]
      split_ifs with h1 h2 h3
      · exact pure_open ..
      · exact pure_open ..
      · exact h3.elim
      · simp only [Suite.random, law_ask, Draws.law_map, law_table, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (Prod.ext ?_ (funext fun z => ?_)))
        · exact congrArg (Net.mk · u.1.1.named) (funext fun z => set_ne u.2 Sum.inr_ne_inl _)
        by_cases e : z = (Γ.handle i j x, x)
        · subst e; simp only [comp_apply, update_self]
        · simp only [comp_apply, update_of_ne e]
          exact set_ne u.2 (fun h => e (Sum.inl.inj h)) _
  · exact hash_open bad Γ.random (fun u z => u.2 (.inl z)) ⊥ c a j r u fun y => funext fun z => set_ne u.2 Sum.inl_ne_inr _
  · exact pure_open ..
def splitOf (u : SplitSt Γ × Tab (Fix.Ans (Γ := Γ))) : SplitSt Γ :=
  { u.1 with net := netOf ((u.1.net, u.1.tab), u.2), tab := tabOf ((u.1.net, u.1.tab), u.2) }
def realOf (u : SplitSt Γ × Tab (Fix.Ans (Γ := Γ))) : RealSt Γ := ⟨u.1.loc, u.1.cur, netOf ((u.1.net, u.1.tab), u.2), fun z => u.2 (.inl z)⟩
theorem law_openRun {γ : Type} (s : SplitSt Γ) (c) (p : Γ.Code β) (T) (f : (β × SplitSt Γ) × Tab Fix.Ans → γ) :
    (lawWith (ro Fix.law) (openRun bad s c p) T).map f = (lawWith (under (ro Fix.law) (opens bad s.cut c)) p ((s.net, s.tab), T)).map
      fun r => f ((r.1, { s with net := r.2.1.1, tab := r.2.1.2 }), r.2.2) := ext_mean fun φ => by
  rw [mean_map, mean_map, openRun, mean_lawWith_map, mean_lawWith_serve]
theorem split_run {γ : Type} (u : SplitSt Γ × Tab Fix.Ans) (c) (p : Γ.Code β) (f : β × SplitSt Γ → γ) :
    (lawWith (ro Fix.law) (openRun bad u.1 c p) u.2).map (fun r => f (r.1.1, splitOf (r.1.2, r.2))) =
      Draws.law (f <$> (splitOf u).run bad c p) := by
  rw [law_openRun, Draws.law_map, SplitSt.run, Draws.law_map, Draws.law_serve]
  erw [← lawWith_abs (fun u => (netOf u, tabOf u)) (split_prim bad u.1.cut c) p ((u.1.net, u.1.tab), u.2)]
  refine .trans ?_ ((PMF.map_comp ..).trans (PMF.map_comp ..)).symm; rfl
theorem real_run {γ : Type} (u : SplitSt Γ × Tab Fix.Ans) (c) (p : Γ.Code β) (f : β × RealSt Γ → γ) :
    (lawWith (ro Fix.law) (openRun bad { u.1 with cut := ⊥ } c p) u.2).map (fun r => f (r.1.1, realOf (r.1.2, r.2))) =
      Draws.law (f <$> (realOf u).run bad c p) := by
  rw [law_openRun, Draws.law_map, RealSt.run, Draws.law_map, Draws.law_serve]
  erw [← lawWith_abs (fun u => (netOf u, fun z => u.2 (.inl z))) (real_prim bad c) p ((u.1.net, u.1.tab), u.2)]
  refine .trans ?_ ((PMF.map_comp ..).trans (PMF.map_comp ..)).symm; rfl
theorem opens_split (stop : Bool) : Opens (splitCore (Γ := Γ) bad stop) (openCore bad stop) splitOf := by
  rintro ((⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩) | p) u <;> simp only [under, openCore, splitCore]
  · by_cases h : bad i
    · simp only [if_pos h]; exact pure_open ..
    · simp only [if_neg h, lawWith_map, PMF.map_comp]; refine .trans ?_ (split_run bad u _ _ _); rfl
  · by_cases h : bad i ∨ ¬ Allowed (u.1.cur i) (u.1.loc i) x
    · erw [if_pos h, if_pos h]; exact pure_open ..
    · erw [if_neg h, if_neg h]; simp only [lawWith_map, PMF.map_comp]; refine .trans ?_ (split_run bad u _ _ _); rfl
  · split_ifs
    · rw [PMF.map_comp, ← id_map (SplitSt.run ..)]; refine .trans ?_ (split_run bad u _ _ _); rfl
    · exact pure_open ..
  · exact pure_open ..
theorem opens_real : Opens (realCore (Γ := Γ) bad) (openReal bad) realOf := by
  rintro (⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩) u <;> simp only [under, openReal, openCore, realCore]
  · by_cases h : bad i
    · simp only [if_pos h]; exact pure_open ..
    · simp only [if_neg h, lawWith_map, PMF.map_comp]; refine .trans ?_ (real_run bad u _ _ _); rfl
  · by_cases h : bad i ∨ ¬ Allowed (u.1.cur i) (u.1.loc i) x
    · erw [if_pos h, if_pos h]; exact pure_open ..
    · erw [if_neg h, if_neg h]; simp only [lawWith_map, PMF.map_comp]; refine .trans ?_ (real_run bad u _ _ _); rfl
  · split_ifs
    · rw [PMF.map_comp, ← id_map (RealSt.run ..)]; refine .trans ?_ (real_run bad u _ _ _); rfl
    · exact pure_open ..
theorem splitOf_init : splitOf (Γ := Γ) (.init, fun _ => none) = .init :=
  congrArg (SplitSt.mk _ _ _ · _) (funext fun y => by rcases y with ⟨_ | _, _⟩ <;> rfl)
theorem realOf_init : realOf (Γ := Γ) (.init, fun _ => none) = .init := rfl
end Common.Channels.Apart
