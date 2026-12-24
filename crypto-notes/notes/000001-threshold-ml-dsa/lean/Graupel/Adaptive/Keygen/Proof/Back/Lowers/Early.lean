import Graupel.Adaptive.Keygen.Proof.Back.Hosts
/-! # The way back: the three layers before the change -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Adaptive.After (fill)

/-! ## One layer -/
section
variable {I I' Q Q' α α' β C D D' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem Floor.side_left (G : Floor R' α') (ν : (z : Z) → PMF (V z)) (y t u) :
    G.side ν (.inl y) (t, u) = (G.law y u).map fun r => (r.1, t, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem Floor.side_call (G : Floor R' α') (ν : (z : Z) → PMF (V z)) (y) (f : R' y → β) (t u) :
    lawWith (G.side ν) (f <$> call (R := Two R' V) (Sum.inl y)) (t, u) = (G.law y u).map fun r => (f r.1, t, r.2) := by
  rw [lawWith_map, lawWith_call, side_left, PMF.map_comp]; rfl
variable (G : Floor R' α') (L : Layer I R α I' R' α')
/-- An answer that is one call below, and an answer with no call. -/
theorem law_call {x s y} (f : R' y → R x × L.σ) (e : L.host x s = f <$> call (R := Two R' L.V) (Sum.inl y)) (t u) :
    (G.bear L).law x (s, t, u) = (G.law y u).map fun r => ((f r.1).1, (f r.1).2, t, r.2) :=
  (congrArg (fun p => PMF.map _ (lawWith _ p _)) e).trans ((congrArg _ (G.side_call ..)).trans (PMF.map_comp ..))
theorem law_pure {x s} (a) (e : L.host x s = pure a) (t u) : (G.bear L).law x (s, t, u) = .pure (a.1, a.2, t, u) :=
  (congrArg (fun p => PMF.map _ (lawWith _ p _)) e).trans (PMF.pure_map ..)
end

/-! ## The states before the change -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (x : Party → RQ) (G : Floor (After.Signing After.ideal) Sign.Output)
abbrev Tops := Prog (Sign.Top ⊕ Wide.Cell) (Two (Sign.Top.Ans Graupel.engine) Wide.Cell.Ans)
def up (z : Sign.Top) : Tops (z.Ans Graupel.engine) := call (Sum.inl z)
def own (z : Wide.Cell) : Tops z.Ans := call (Sum.inr z)
/-- The oracles before the change, on the oracles of the signer and the private ones of imitate. -/
def early : (z : Query) → Tops z.Ans
  | .inl (.H x) => up (.inl (.inl (.inl (.h x))))
  | .inl (.expandA ρ) => up (.inr (.a ρ))
  | .inl (.halvesSk seed) => up (.inr (.main seed))
  | .inl (.halvesOk seed) => up (.inr (.sub seed))
  | .inl (.coinCommit tid i o) => (fun y => (y.1, y.2.1)) <$> (Commit.factored (Wide.seals caps Graupel.engine) (.inl (Up.Stem.coin tid i, o))).via fun z => own (.seal z)
  | .inl (.coin tid L pieces) => own (.coin (tid, L, pieces))
  | .inl (.blockId coin b) => up (.inl (.inr (.name coin b)))
  | .inl (.streams id) => up (.inl (.inr (.gen id)))
  | .inl (.wCommit rid a i o) => (fun y => (y.1, y.2.2)) <$> (Commit.factored (Wide.seals caps Graupel.engine) (.inl (Up.Stem.w rid a i, o))).via fun z => own (.seal z)
  | .inl (.gate view i κ a) => own (.gate (.inl (view, i, κ, a)))
  | .inl (.lockMatrix rid a ct tag) => up (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .inl (.zMask rid a i uk) => up (.inl (.inl (.inl (.hide (rid, a) i uk))))
  | .inr (k, x) => own (.prf k x)
def passing : (y : Sign.Top ⊕ Wide.Cell) → Wide.Below (Two (Sign.Top.Ans Graupel.engine) Wide.Cell.Ans y) | .inl z => Wide.top z | .inr z => Wide.cell z
theorem via_via {Q Q' Q'' α : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog Q R α) (f : (x : Q) → Prog Q' R' (R x))
    (g : (x : Q') → Prog Q'' R'' (R' x)) : (p.via f).via g = p.via fun x => (f x).via g := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind g (f x) _).trans (congrArg _ (funext ih))
theorem oracle_eq (P : Wide.Setting E) (C f z) : (Wide.imitating P).oracle P (After.fresh C) (store f) z =
    (·, After.fresh C, store f) <$> (early z).via passing := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  case inr => simp only [Wide.Code.oracle]; rw [if_neg nofun]; rfl
  case inl.coinCommit | inl.wCommit => simp only [early, via_map, via_via, Functor.map_map]; rfl
  all_goals rfl
/-- The state of the stack before the change, with the tables W, the fallen parties C in the order l, and the shares f of imitate. -/
def before (b : Bool) (W : Table) (l : List (Event (scheme F T N))) (C : Finset Party) (f : Party → RQ) (t : Tab Wide.Cell.Ans) (g : G.σ) :
    (stack F T N x G).σ :=
  (.inl (b, ⟨W, l⟩), fun _ => none, .inl (b, W, After.fresh C, store f), t, .inl (b, W, tries C, held C x), fun _ => none, g)
/-- The oracles of the floor, beside the private ones of imitate. -/
def tops := under (fun (z : Sign.Top) g => G.law (.inl (.inl (.ora z))) g) (keeps Wide.Cell.law)
variable {F T N x G} {b : Bool} {W : Table} {l : List (Event (scheme F T N))} {C : Finset Party} {f : Party → RQ} {t : Tab Wide.Cell.Ans} {g : G.σ}
theorem sums_ora (z s) : (G.bear (toSign E T x)).law (.inl (.inl (.ora z))) (.inl (b, s), fun _ => none, g) =
    (G.law (.inl (.inl (.ora z))) g).map fun r => (r.1, .inl (b, s), fun _ => none, r.2) :=
  law_call G (toSign E T x) (x := .inl (.inl (.ora z))) (y := .inl (.inl (.ora z))) (·, .inl (b, s)) rfl ..
theorem wide_ora (z) : ((G.bear (toSign E T x)).bear (After.imitate After.ideal F T N)).law (.inl (.inl (.ora z)))
      (.inl (b, W, After.fresh C, store f), t, .inl (b, W, tries C, held C x), fun _ => none, g) =
    (lawWith (tops G) (early z) (t, g)).map fun r =>
      (r.1, .inl (b, W, After.fresh C, store f), r.2.1, .inl (b, W, tries C, held C x), fun _ => none, r.2.2) := by
  have e : (After.imitate After.ideal F T N).host (.inl (.inl (.ora z))) (.inl (b, W, After.fresh C, store f)) =
      (·, .inl (b, W, After.fresh C, store f)) <$> (early z).via fun y => (passing y).via After.widen := by
    refine (congrArg (fun p => _ <$> Prog.via After.widen (_ <$> p)) (oracle_eq ..)).trans ?_
    simp only [via_map, via_via, Functor.map_map]; rfl
  refine (congrArg (fun p => PMF.map _ (lawWith _ p _)) e).trans ((congrArg _ (lawWith_map ..)).trans ((PMF.map_comp ..).trans
    ((congrArg _ (lawWith_via ..)).trans ?_)))
  refine (congrArg _ (lawWith_abs (h := tops G) (τ := Tab Wide.Cell.Ans × (G.bear (toSign E T x)).σ)
    (fun s => (s.1, .inl (b, W, tries C, held C x), fun _ => none, s.2)) ?_ (early z) (t, g)).symm).trans
    (PMF.map_comp ..)
  rintro (y | y) ⟨t, g⟩
  · refine Eq.trans ?_ ((lawWith_call ..).trans ((Floor.side_left ..).trans (congrArg _ (sums_ora ..)))).symm
    simp only [tops, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · refine Eq.trans ?_ (lawWith_call ((G.bear (toSign E T x)).side Wide.Cell.law) (Sum.inr y) _).symm
    simp only [tops, under, keeps]
    cases t y
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
theorem before_ora (z) : (stack F T N x G).law (.inl (.inl (.oracle z))) (before F T N x G b W l C f t g) =
    (lawWith (tops G) (early z) (t, g)).map fun r => (r.1, before F T N x G b W l C f r.2.1 r.2.2) :=
  (law_call _ (After.front After.ideal F T N) (x := .inl (.inl (.oracle z))) (y := .inl (.inl (.ora z))) (·, .inl (b, ⟨W, l⟩)) rfl ..).trans ((congrArg _ (wide_ora z)).trans (PMF.map_comp ..))
theorem before_step (i n m) : (stack F T N x G).law (.inl (.inl (.step i n m))) (before F T N x G b W l C f t g) =
    .pure (none, before F T N x G b W l C f t g) :=
  law_pure _ (After.front After.ideal F T N) (x := .inl (.inl (.step i n m))) (s := .inl (b, ⟨W, l⟩)) (none, .inl (b, ⟨W, l⟩)) rfl ..
theorem held_insert (i) : update (held C x).share i (some (x i)) = (held (insert i C) x).share := funext fun j => by
  by_cases e : j = i
  · subst e; simp [held]
  · simp [held, e]
theorem before_fall (same : ∀ j, j ∈ C ↔ Event.corrupt j ∈ l) (i) :
    (stack F T N x G).law (.inl (.inl (.corrupt i))) (before F T N x G b W l C f t g) = .pure (if i ∉ C ∧ #C + 1 < T then
      (some ((⟨⟨i, T, N, fill 0 W, 0, x i, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), []),
        before F T N x G b W (.corrupt i :: l) (insert i C) (update f i (x i)) t g) else (none, before F T N x G b W l C f t g)) := by
  have ok : (model F T N).corruptible ⟨W, l⟩ i ∧ ¬ Log.Corrupt (S := scheme F T N) ⟨W, l⟩ i ↔ i ∉ C ∧ #C + 1 < T := by
    have : ({j | Log.Corrupt (S := scheme F T N) ⟨W, l⟩ j} : Finset Party) = C := Finset.ext fun j => mem_filter.trans ((and_iff_right (mem_univ _)).trans (same j).symm)
    rw [and_comm, same]; exact and_congr_right' (by rw [← this]; rfl)
  split_ifs with c
  swap
  · exact law_pure _ (After.front After.ideal F T N) (x := .inl (.inl (.corrupt i))) (s := .inl (b, ⟨W, l⟩)) (none, .inl (b, ⟨W, l⟩))
      (congrArg (fun p => _ <$> Prog.via After.widen p) (if_neg (mt ok.1 c))) ..
  refine (law_call _ (After.front After.ideal F T N) (x := .inl (.inl (.corrupt i))) (y := .inl (.inl (.mark i))) (fun v =>
    (some ((⟨⟨i, T, N, fill 0 W, 0, v.getD 0, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), []), .inl (b, ⟨W, .corrupt i :: l⟩)))
    (congrArg (fun p => _ <$> Prog.via After.widen p) (if_pos (ok.2 c))) ..).trans ?_
  have e : (G.bear (toSign E T x)).law (.inl (.inl (.fall i))) (.inl (b, W, tries C, held C x), fun _ => none, g) =
      .pure (some (x i), .inl (b, W, tries (insert i C), held (insert i C) x), fun _ => none, g) := by
    refine (congrArg (fun p => PMF.map _ (lawWith _ (_ <$> Prog.via After.widen (_ <$> p)) _)) (if_pos c)).trans ?_
    simp only [showing, held_insert, Pi.zero_apply, add_zero]
    exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)
  refine (congrArg _ ((law_call _ (After.imitate After.ideal F T N) (x := .inl (.inl (.mark i))) (y := .inl (.inl (.fall i)))
    (fun r => (some (r.getD 0), .inl (b, W, After.fresh (insert i C), store (update f i (r.getD 0)))))
    (congrArg (fun p => _ <$> Prog.via After.widen (_ <$> p))
      ((After.before_mark ⟨F, T, N, W⟩ (Wide.imitating ⟨F, T, N, W⟩) C i (store f)).trans (if_pos c))) ..).trans
      ((congrArg _ e).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..)
theorem before_choice (c) : (stack F T N x G).law (.inr c) (before F T N x G false W l C f t g) = (G.law (.inr c) g).map fun r =>
    (some (r.1.getD 0), before F T N x G true (fill (r.1.getD 0) W) l C f t r.2) := by
  refine (law_call _ (After.front After.ideal F T N) (x := .inr c) (y := .inr c)
    (fun r => (some (r.getD 0), .inl (true, ⟨fill (r.getD 0) W, l⟩))) rfl ..).trans ((congrArg _ ((law_call _ (After.imitate After.ideal F T N)
      (x := .inr c) (y := .inr c) (fun r => (some (r.getD 0), .inl (true, fill (r.getD 0) W, After.fresh C, store f))) rfl ..).trans
    (congrArg _ (law_call G (toSign E T x) (x := .inr c) (y := .inr c)
      (fun r => (some (r.getD 0), .inl (true, fill (r.getD 0) W, tries C, held C x))) rfl ..)))).trans ?_)
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem before_change (d) : (stack F T N x G).law (.inl (.inr d)) (before F T N x G true W l C f t g) =
    (G.law (.inl (.inr d.shift)) g).map fun r => ((), frontAt F T N (d.table W) (After.handle F T N d (d.table W)) l, fun _ => none,
      imitateAt F T N (d.table W) (After.handle F T N d (d.table W)) d C (f + d.shares), t, signAt x (d.table W) d.shares C, fun _ => none, r.2) := by
  refine (law_call _ (After.front After.ideal F T N) (x := .inl (.inr d)) (y := .inl (.inr d))
    (fun _ => ((), frontAt F T N (d.table W) (After.handle F T N d (d.table W)) l)) rfl ..).trans
    ((congrArg _ ((law_call _ (After.imitate After.ideal F T N) (x := .inl (.inr d)) (y := .inl (.inr d))
      (fun _ => ((), imitateAt F T N (d.table W) (After.handle F T N d (d.table W)) d C (f + d.shares))) rfl ..).trans
    (congrArg _ (law_call G (toSign E T x) (x := .inl (.inr d)) (y := .inl (.inr d.shift))
      (fun _ => ((), signAt x (d.table W) d.shares C)) rfl ..)))).trans ?_)
  rw [PMF.map_comp, PMF.map_comp]; rfl

/-! ## Written values, and the first steps -/
theorem wide_expand (z : Sign.Fixed) (s t s' t') : ((G.bear (toSign E T x)).bear (After.imitate After.ideal F T N)).law
    (.inl (.inl (.ora (.inl (expanding z))))) (s, t, s', t', g) = (G.law (.inl (.inl (.ora (.inr z)))) g).map fun r => (expanded z r.1, s, t, s', t', r.2) :=
  (Floor.law_pass _ (After.imitate After.ideal F T N) (y := .inl (.inl (.ora (.inr z)))) (f := expanded z)
    (by rcases s with s | s <;> cases z <;> rfl) ..).trans ((congrArg _ (Floor.law_pass G (toSign E T x) (y := .inl (.inl (.ora (.inr z))))
      (f := id) (by rcases s' with s | s <;> rfl) ..)).trans (PMF.map_comp ..))
theorem stack_expand (z : Sign.Fixed) (s₀ t₀ s t s' t') : (stack F T N x G).law (.inl (.inl (.oracle (.inl (expanding z))))) (s₀, t₀, s, t, s', t', g) =
    (G.law (.inl (.inl (.ora (.inr z)))) g).map fun r => (expanded z r.1, s₀, t₀, s, t, s', t', r.2) :=
  (Floor.law_pass _ (After.front After.ideal F T N) (y := .inl (.inl (.ora (.inl (expanding z))))) (f := id)
    (by rcases s₀ with s | s <;> rfl) ..).trans ((congrArg _ (wide_expand ..)).trans (PMF.map_comp ..))
theorem three {Q' α' β Z : Type} {R' : Q' → Type} {V : Z → Type} {H : Floor R' α'} {ν : (z : Z) → PMF (V z)} {y₁ y₂ y₃ v₁ v₂ v₃ u}
    (e₁ : H.law y₁ u = .pure (v₁, u)) (e₂ : H.law y₂ u = .pure (v₂, u)) (e₃ : H.law y₃ u = .pure (v₃, u)) (k : R' y₁ → R' y₂ → R' y₃ → β) (t) :
    lawWith (H.side ν) (.ask (.inl y₁) fun a => .ask (.inl y₂) fun b => .ask (.inl y₃) fun c => .ret (k a b c)) (t, u) =
      .pure (k v₁ v₂ v₃, t, u) := by
  simp only [lawWith, Floor.side_left, e₁, e₂, e₃, PMF.pure_map, PMF.pure_bind]
theorem worth_central {i : After.Public Graupel.engine} {A a a'} (e₁ : G.law (.inl (.inl (.ora (.inr (.a i.rho))))) g = .pure (A, g))
    (e₂ : G.law (.inl (.inl (.ora (.inr (.main i.seed))))) g = .pure (a, g)) (e₃ : G.law (.inl (.inl (.ora (.inr (.sub i.seed))))) g = .pure (a', g))
    (B : After.Adversary After.ideal F T N) : G.worth (central F T N x B i) g = (stack F T N x G).worth
      (B (Table.above ⟨i, A, a, a'⟩, fun _ => none)) (before F T N x G false (Table.above ⟨i, A, a, a'⟩) [] ∅ 0 (fun _ => none) g) := by
  refine (G.worth_run (toSign E T x) ..).trans ((congrArg (mean · _) (three e₁ e₂ e₃ _ _)).trans ((mean_pure ..).trans ?_))
  refine (Floor.worth_run _ (After.imitate After.ideal F T N) ..).trans ((congrArg (mean · _) (three
    ((sums_ora ..).trans ((congrArg _ e₁).trans (PMF.pure_map ..))) ((sums_ora ..).trans ((congrArg _ e₂).trans (PMF.pure_map ..)))
    ((sums_ora ..).trans ((congrArg _ e₃).trans (PMF.pure_map ..))) _ _)).trans ((mean_pure ..).trans ?_))
  exact (Floor.worth_run _ (After.front After.ideal F T N) ..).trans ((congrArg (mean · _) (three
    ((wide_expand (.a _) ..).trans ((congrArg _ e₁).trans (PMF.pure_map ..))) ((wide_expand (.main _) ..).trans ((congrArg _ e₂).trans (PMF.pure_map ..)))
    ((wide_expand (.sub _) ..).trans ((congrArg _ e₃).trans (PMF.pure_map ..))) _ _)).trans (mean_pure ..))
end Graupel.Adaptive.Keygen.Back
