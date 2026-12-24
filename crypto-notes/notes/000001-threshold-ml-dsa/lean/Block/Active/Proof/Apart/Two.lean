import Block.Active.Proof.Apart.Plan
/-! # One table as four tables -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
open Suite (lookup)
open scoped ENNReal

section
variable {Q Q₁ Q₂ σ₁ σ₂ τ₁ τ₂ β : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Two layers over two hosts, coupled on each call that the program can make. -/
theorem couple_serve {h : (x : Q₁) → τ₁ → PMF (R₁ x × τ₁)} {h' : (x : Q₂) → τ₂ → PMF (R₂ x × τ₂)} {k : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)}
    {k' : (x : Q) → σ₂ → Prog Q₂ R₂ (R x × σ₂)} {I : σ₁ → τ₁ → σ₂ → τ₂ → Prop} {bad : Q → Bool}
    (step : ∀ x a b a' b', bad x = false → I a b a' b' → Coupled (fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith h (k x a) b) (lawWith h' (k' x a') b')) {p : Prog Q R β} (hp : p.Calls bad 0) {a b a' b'} (i : I a b a' b') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) 1 0 (lawWith h (p.serve k a) b) (lawWith h' (p.serve k' a') b') := by
  induction p generalizing a b a' b' with
  | ret x => exact .pure ⟨rfl, i⟩
  | draw l f ih => simpa [Prog.serve, lawWith] using (Coupled.refl l).bind (k₂ := 1) (ε₂ := 0) fun x _ e => e ▸ ih x (hp x) i
  | ask x f ih =>
    have m : bad x = false := by have := hp.1; cases e : bad x <;> simp_all
    show Coupled _ _ _ (lawWith h (k x a >>= _) b) (lawWith h' (k' x a' >>= _) b')
    rw [lawWith_seq, lawWith_seq]
    simpa using (step x a b a' b' m i).bind (k₂ := 1) (ε₂ := 0) fun ⟨⟨y, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨e, j⟩ => by
      obtain rfl : y = _ := e
      exact ih y (by simpa [m] using hp.2 y) j
variable {X Y X' Y' : Type} [Fintype Y] [Nonempty Y] [Fintype Y'] [Nonempty Y']
theorem law_lookup (h : (x : Q) → τ₁ → PMF (R x × τ₁)) (T : X → Option Y) (x : X) (t) :
    lawWith h (lookup T x) t = (value (unif Y) T x).map (·, t) := by
  unfold lookup
  rcases e : T x with _ | y
  · rw [value_none_r _ e, PMF.map_comp]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [value_some_r _ e, PMF.pure_map]; rfl
theorem law_keeps {O : Type} {RO : O → Type} (E : Env O RO) (T : X → Option Y) (x : X) (e) :
    under E.answer (keeps (V := RO) fun _ : X => unif Y) (.inr x) (T, e) = (value (unif Y) T x).map fun r => (r.1, r.2, e) := by
  rcases c : T x with _ | y
  · rw [under_keeps_none E c, value_none_r _ c, PMF.map_comp]; rfl
  · rw [under_keeps_some E c, value_some_r _ c, PMF.pure_map]
/-- A read in a table, and a read of its image in another. -/
theorem value_pair {T : X → Option Y} {T' : X' → Option Y'} {x x'} (f : Y → Y') (hf : ∀ g, mean (unif Y) (fun y => g (f y)) = mean (unif Y') g)
    (e : (T x).map f = T' x') : Coupled (fun r r' => f r.1 = r'.1 ∧ (∀ z, r.2 z = if z = x then some r.1 else T z) ∧
      ∀ z, r'.2 z = if z = x' then some r'.1 else T' z) 1 0 (value (unif Y) T x) (value (unif Y') T' x') := by
  rcases c : T x with _ | y <;> rw [c] at e
  · rw [value_none_r _ c, value_none_r _ e.symm]
    intro F F' _ hF
    rw [mean_map, mean_map, one_mul, add_zero, ← hf]
    exact mean_mono _ fun y _ => hF _ _ ⟨rfl, fun z => upd .., fun z => upd ..⟩
  · rw [value_some_r _ c, value_some_r _ e.symm]
    exact .pure ⟨rfl, fun z => by split_ifs with q; exacts [q ▸ c, rfl], fun z => by split_ifs with q; exacts [q ▸ e.symm, rfl]⟩
theorem mean_first (g : Y → ℝ≥0∞) : mean (unif (Y × Y')) (fun y => g y.1) = mean (unif Y) g := by
  rw [mean_unif_prod]; simp only [mean_const]
end

variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α) (E : Env K.Z K.V)
/-- The input is that of a tag from another party. -/
def Tested (i : Party G) : In G → Prop | .inl x => x.2.1 ≠ i | .inr _ => False
abbrev Probes (Γ : Suite G) := Party G × In G → Option Γ.Tag
structure Fits (T : Pads Γ) (C : Table Γ) (P : Probes Γ) (U : Own Γ) (D : Pads Γ) : Prop where
  common : ∀ x, (T (none, .inl x)).map (·.1) = C (handle x, x)
  tests : ∀ i x, Tested i x → (T (some i, .inl x)).map (·.1.1) = P (i, x)
  own : ∀ i x, ¬ Tested i x → (T (some i, .inl x)).map (·.1) = U (i, x)
  pads : ∀ o p, T (o, .inr p) = D (o, .inr p)
abbrev lawOne := under E.answer (keeps (V := K.V) fun _ : Read G => unif (Wide.Ans Γ))
abbrev lawTwo := under (under E.answer (keeps (V := K.V) fun _ : Handle G × In G => unif (Γ.Tag × Dealt))) (probe (X := Party G × In G) (Tag := Γ.Tag))
theorem two_left (y) (P : Probes Γ) (t) : lawTwo K E (.inl y) (P, t) =
    (under E.answer (keeps (V := K.V) fun _ : Handle G × In G => unif (Γ.Tag × Dealt)) y t).map fun r => (r.1, P, r.2) := by
  rw [lawTwo, under, show probe (.inl y) (P, t).1 = (·, P) <$> call y from rfl, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem one_ora (p : Prog K.Z K.V β) (T : Pads Γ) (e) :
    lawWith (lawOne K E) (p.via fun y => .ask (.inl y) .ret) (T, e) = (lawWith E.answer p e).map fun r => (r.1, T, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := E.answer) (fun e => (T, e)) fun x e => ?_]
  exact ((lawWith_call _ (Sum.inl x) _).trans (under_keeps_inl E ..)).symm
theorem two_ora (p : Prog K.Z K.V β) (P : Probes Γ) (C : Table Γ) (e) :
    lawWith (lawTwo K E) (p.via fun y => .ask (.inl (.inl y)) .ret) (P, C, e) = (lawWith E.answer p e).map fun r => (r.1, P, C, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := E.answer) (fun e => (P, C, e)) fun x e => ?_]
  refine .symm ((lawWith_call _ (Sum.inl (Sum.inl x)) _).trans ?_)
  rw [two_left, under_keeps_inl, PMF.map_comp]; rfl
theorem law_ask {Q τ γ : Type} {R : Q → Type} (h : (x : Q) → τ → PMF (R x × τ)) (x) (f : R x → γ) (t) :
    lawWith h (.ask x fun r => .ret (f r)) t = (h x t).map fun r => (f r.1, r.2) := rfl
/-- The states below the layers agree. -/
def Under (D : Pads Γ) (U : Own Γ) (b : Pads Γ × E.σ) (b' : Probes Γ × Table Γ × E.σ) : Prop := b.2 = b'.2.2 ∧ Fits b.1 b'.2.1 b'.1 U D
def odd (c : Cut G) (o : Option (Party G)) (y : Handle G × In G) : Bool :=
  decide (y.1 ≠ handle y.2 ∨ ∃ i ∈ o, c i (handle y.2) ∧ Tested i y.2)
theorem keyed_odd (c : Cut G) (x : Prim Γ) (k : Named Γ) (hx : ∀ e j i d l t, x = .test e j i d l t →
    ¬ (j ∉ G.C ∧ j ≠ i ∧ c i (handle (.inl (e, j, i, between j i d, l))))) : (keyed x k).Calls (odd c x.reader) 0 := by
  have one (i j) (y : In G) (h : j ∉ G.C → ¬ (c i (handle y) ∧ Tested i y)) : (stream k i j y).Calls (odd c (some i)) 0 := by
    unfold stream; split_ifs with q
    exacts [trivial, .call_zero (by simpa [odd] using h q) 0]
  refine .map ?_
  cases x with
  | tag e i j d l => exact (one i j (.inl (e, i, j, between i j d, l)) fun _ q => q.2 rfl).map
  | test e j i d l t => exact (one i j (.inl (e, j, i, between j i d, l)) fun q q' => hx _ _ _ _ _ _ rfl ⟨q, q'.2, q'.1⟩).map
  | encrypt n i j m => exact (one i j (.inr (n, i, j)) fun _ q => q.2).map
  | receive n i m => exact Prog.Calls.map ((calls_mapM (a := 0) (fun j => (one i j (.inr (n, j, i)) fun _ q => q.2).map) _).mono (by simp))
  | toss y => exact fun _ => trivial
  | key => trivial
theorem couple_read (D : Pads Γ) (c : Cut G) (o : Option (Party G)) (y : Handle G × In G) (T : Sides G) (b) (u : Sides G × Own Γ) (b')
    (hy : odd c o y = false) (h : T = u.1 ∧ T.cut = c ∧ Under K E D u.2 b b') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = r'.1.2.1 ∧ r.1.2.cut = c ∧ Under K E D r'.1.2.2 r.2 r'.2) 1 0
      (lawWith (lawOne K E) (.ask (.inr (o.filter (T.cut · (handle y.2)), .inl y.2)) fun r => .ret (r.1, T.mark o (handle y.2))) b)
      (lawWith (lawTwo K E) (readBy K o y u) b') := by
  obtain ⟨_, U⟩ := u; obtain ⟨W, e⟩ := b; obtain ⟨P, C, _⟩ := b'; obtain ⟨k, x⟩ := y
  obtain ⟨rfl, rfl, rfl, f⟩ : T = _ ∧ T.cut = c ∧ e = _ ∧ Fits W C P U D := h
  obtain ⟨rfl, hz⟩ : k = handle x ∧ ∀ i ∈ o, T.cut i (handle x) → ¬ Tested i x := by simpa [odd] using hy
  rw [law_ask, lawOne, law_keeps, PMF.map_comp, readBy]
  dsimp only
  rcases q : o.filter (T.cut · (handle x)) with _ | i
  · rw [Option.elim, law_ask, two_left, law_keeps, PMF.map_comp, PMF.map_comp]
    refine coupled_map (value_pair (·.1) mean_first (f.common x)) fun r r' ⟨a, t, t'⟩ => ⟨a, rfl, rfl, rfl,
      fun z => ?_, fun i z m => ?_, fun i z m => ?_, fun i z => ?_⟩ <;> simp only [Function.comp, t, t']
    · by_cases w : z = x
      · subst w; simp [a]
      · rw [if_neg (by simpa using w), if_neg (by simp [w])]; exact f.common z
    exacts [by rw [if_neg (by simp)]; exact f.tests i z m, by rw [if_neg (by simp)]; exact f.own i z m, by rw [if_neg (by simp)]; exact f.pads i z]
  · have n : ¬ Tested i x := by obtain ⟨m, m'⟩ := Option.filter_eq_some_iff.1 q; exact hz i m (by simpa using m')
    rw [Option.elim, lawWith_map, law_lookup, PMF.map_comp]
    refine coupled_map (value_pair (·.1) mean_first (f.own i x n)) fun r r' ⟨a, t, t'⟩ => ⟨a, rfl, rfl, rfl,
      fun z => ?_, fun j z m => ?_, fun j z m => ?_, fun j z => ?_⟩ <;> simp only [Function.comp, t, t']
    · rw [if_neg (by simp)]; exact f.common z
    · rw [if_neg (by rintro ⟨⟩; exact n m)]; exact f.tests j z m
    · by_cases w : (j, z) = (i, x)
      · cases w; simp [a]
      · rw [if_neg (by rintro ⟨⟩; exact w rfl), if_neg w]; exact f.own j z m
    · rw [if_neg (by simp)]; exact f.pads j z
def Level (D : Pads Γ) (u : Named Γ × Sides G) (b : Pads Γ × E.σ) (u' : Named Γ × Sides G × Own Γ) (b' : Probes Γ × Table Γ × E.σ) : Prop :=
  u.1 = u'.1 ∧ u.2 = u'.2.1 ∧ Under K E D u'.2.2 b b'
theorem couple_prim (D : Pads Γ) (y : K.Z ⊕ Prim Γ) (u b u' b') (h : Level K E D u b u' b') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Level K E D r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (lawOne K E) (primOne K y u) b) (lawWith (lawTwo K E) (primTwo K y u') b') := by
  obtain ⟨k, T⟩ := u; obtain ⟨_, _, U⟩ := u'; obtain ⟨W, e⟩ := b; obtain ⟨P, C, _⟩ := b'
  obtain ⟨rfl, rfl, rfl, f⟩ : k = _ ∧ T = _ ∧ e = _ ∧ Fits W C P U D := h
  rcases y with y | x
  · rw [primOne, primTwo, law_ask, law_ask, two_left, lawOne, under_keeps_inl, under_keeps_inl, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact coupled_map (.refl _) fun _ _ q => q ▸ ⟨rfl, rfl, rfl, rfl, f⟩
  have all (x : Prim Γ) (hx : (keyed x k).Calls (odd T.cut x.reader) 0) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Level K E D r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (lawOne K E) (primOne K (.inr x) (k, T)) (W, e)) (lawWith (lawTwo K E) (readAll K x (k, T, U)) (P, C, e)) := by
    rw [primOne, readAll, lawWith_map, lawWith_map]
    exact coupled_map (couple_serve (I := fun T' b u b' => T' = u.1 ∧ T'.cut = T.cut ∧ Under K E D u.2 b b')
      (couple_read K E D T.cut x.reader) hx ⟨rfl, rfl, rfl, f⟩) fun r r' q => ⟨congrArg Prod.fst q.1, congrArg Prod.snd q.1, q.2.1, q.2.2.2⟩
  cases x with
  | test c j i d l t =>
    rw [primTwo]
    dsimp only
    split_ifs with q
    swap
    · exact all _ (keyed_odd _ _ _ fun _ _ _ _ _ _ w => by cases w; exact q)
    let x : In G := .inl (c, j, i, between j i d, l)
    have a : primOne K (.inr (.test c j i d l t)) (k, T) = .ask (.inr (some i, .inl x)) fun r => .ret (r.1.1 = t, k, T.mark i (handle x)) := by
      simp only [primOne, keyed, primitives, stream, if_neg q.1, Prim.reader, Functor.map_map, serve_map, serve_call, Option.filter]
      rw [if_pos (decide_eq_true q.2.2)]; rfl
    rw [a, law_ask, law_ask, lawOne, law_keeps, PMF.map_comp, lawTwo, under, probe, lawWith_map, law_lookup, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine coupled_map (value_pair (·.1.1) (fun g => (mean_first fun y : Γ.Tag × Dealt => g y.1).trans (mean_first g)) (f.tests i x q.2.1))
      fun r r' ⟨a, w, w'⟩ => ⟨congrArg (· = t) a, rfl, rfl, rfl, fun z => ?_, fun j z m => ?_, fun j z m => ?_, fun j z => ?_⟩ <;>
      simp only [Function.comp, w, w']
    · rw [if_neg (by simp)]; exact f.common z
    · by_cases v : (j, z) = (i, x)
      · cases v; rw [if_pos rfl, if_pos rfl]; exact congrArg some a
      · rw [if_neg (by rintro ⟨⟩; exact v rfl), if_neg v]; exact f.tests j z m
    · rw [if_neg (by rintro ⟨⟩; exact m q.2.1)]; exact f.own j z m
    · rw [if_neg (by simp)]; exact f.pads j z
  | tag => exact all _ (keyed_odd _ _ _ nofun)
  | encrypt => exact all _ (keyed_odd _ _ _ nofun)
  | receive => exact all _ (keyed_odd _ _ _ nofun)
  | toss => exact all _ (keyed_odd _ _ _ nofun)
  | key => exact all _ (keyed_odd _ _ _ nofun)
/-- A read of the layer of pads at an input that is no pad. -/
def astray : Padded F Γ → Bool | .inr (_, .inl _) => true | _ => false
def High (u : Floor K Γ × Named Γ × Sides G) (b : Pads Γ × E.σ) (u' : StTwo K Γ) (b' : Probes Γ × Table Γ × E.σ) : Prop :=
  u.1 = u'.2.1 ∧ Level K E u'.1 u.2 b u'.2.2 b'
theorem couple_host (x : Padded F Γ) (u b u' b') (hx : astray x = false) (h : High K E u b u' b') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ High K E r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (lawOne K E) (hostOne ρ L s K x u) b) (lawWith (lawTwo K E) (hostTwo ρ L s K x u') b') := by
  obtain ⟨z, u⟩ := u; obtain ⟨D, _, u'⟩ := u'
  obtain ⟨rfl, h⟩ : z = _ ∧ Level K E D u b u' b' := h
  rcases x with (x | p) | ⟨o, x | x⟩
  · rw [hostOne, hostTwo, lawWith_map, lawWith_map]
    exact coupled_map (couple_serve (I := Level K E D) (fun y u b u' b' _ => couple_prim K E D y u b u' b') (.none _ 0) h)
      fun r r' q => ⟨congrArg Prod.fst q.1, congrArg Prod.snd q.1, q.2⟩
  · exact .pure ⟨rfl, rfl, h.1, congrArg (·.more p) h.2.1, h.2.2⟩
  · cases hx
  · obtain ⟨W, e⟩ := b
    obtain ⟨h1, h2, h3, f⟩ := h
    rw [hostOne, hostTwo, law_ask, lawOne, law_keeps, PMF.map_comp, lawWith_map, law_lookup, PMF.map_comp]
    refine coupled_map (value_pair id (fun _ => rfl) (Option.map_id'.trans (f.pads o x))) fun r r' ⟨a, w, w'⟩ => ⟨a, rfl, h1, h2, h3,
      fun z => ?_, fun j z m => ?_, fun j z m => ?_, fun j z => ?_⟩ <;> simp only [Function.comp, w, w']
    exacts [by rw [if_neg (by simp)]; exact f.common z, by rw [if_neg (by simp)]; exact f.tests j z m,
      by rw [if_neg (by simp)]; exact f.own j z m, by split_ifs; exacts [congrArg some a, f.pads j z]]
theorem padded_astray (Φ : Wider Γ) (x) (b : Book Γ × Cut G) : (padded (F := F) Φ x b).Calls astray 0 := by
  rcases x with x | p
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  let o : (Move F Γ ⊕ Small Γ) ⊕ Read G → Bool | .inr (_, .inl _) => true | _ => false
  refine .map (Prog.Calls.via (o := o) (k := 1) (m := 0) (fun y => by rcases y with y | ⟨_, _ | _⟩ <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_)
  have ps (x : Move F Γ) : (Named.pass x).Calls o 0 := ⟨le_rfl, fun _ => trivial⟩
  rcases x with x | y
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | reply c r held sum tags =>
    simp only [Named.padding]
    split
    · refine .ite (Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun z => (ps _).map) le_rfl) (ps _).map
      refine Prog.Calls.map (Prog.Calls.mono (calls_mapM (a := 0) (fun j => Prog.Calls.map ?_) _) (by simp))
      split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact (ps _).map
  | _ => exact (ps _).map
attribute [local irreducible] constants in
theorem toTwo : ToTwo := fun G α F Γ Φ ρ L K A => by
  beta_reduce
  generalize Env.random K.ν = E
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve,
    gameOne, gameTwo, play, play, mean_lawWith_seq, mean_lawWith_seq, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_seq, one_ora, two_ora, mean_map, mean_map]
  refine mean_mono _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_seq]
  refine (couple_serve (I := High K E) (couple_host ρ L s K E) (Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0)
    (padded_astray Φ) (.none _ 0) _)) ?_ _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rintro ⟨⟨a, z, k, T⟩, W, e⟩ ⟨⟨_, D, _, _, _, U⟩, P, C, _⟩ ⟨rfl, rfl, rfl, rfl, rfl, -⟩
  simp only [mean_lawWith_map, one_ora, two_ora, mean_map]
  exact le_rfl
end MoulinBlock.EngineWire.Apart
