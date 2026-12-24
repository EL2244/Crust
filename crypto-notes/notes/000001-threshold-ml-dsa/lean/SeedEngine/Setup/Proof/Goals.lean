import SeedEngine.Setup.Proof.Base
/-! The games between the real and the ideal world, the bad events, and the steps of the proof. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

/-! ## General tools -/
section Tools
variable {Q Z σ τ α : Type} {R : Q → Type} {V : Z → Type}

theorem mean_update [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (c : Z) (φ : ((z : Z) → V z) → ℝ≥0∞) :
    mean (unif ((z : Z) → V z)) φ = mean (unif (V c)) fun v => mean (unif ((z : Z) → V z)) fun u => φ (update u c v) := by
  let e : Equiv.Perm (V c × ((z : Z) → V z)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => φ z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-- The table, filled up from a function. -/
def fill (T : Tab V) (u : (z : Z) → V z) : (z : Z) → V z := fun z => (T z).getD (u z)
@[simp] theorem fill_none (u : (z : Z) → V z) : fill (fun _ => none) u = u := rfl
theorem fill_update {T : Tab V} {c : Z} (h : T c = none) (v : V c) (u : (z : Z) → V z) :
    fill (update T c (some v)) u = fill T (update u c v) := by
  funext x; by_cases hx : x = c
  · subst hx; simp [fill, h]
  · simp [fill, hx]

/-- `fetch` is the draw of a random oracle, under any host. -/
theorem lawWith_fetch (h : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (s : σ) :
    lawWith h (fetch ν z T) s = (ro ν z T).map (·, s) := by
  unfold fetch
  cases e : T z with
  | some v => rw [ro_some ν e, PMF.pure_map]; rfl
  | none => simp only [ro_none ν e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

/-- A private random function on a finite domain may be drawn whole at the start. -/
theorem keeps_eager [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (h : (x : Q) → σ → PMF (R x × σ))
    (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (p.serve (keeps fun z => unif (V z)) T) s) (fun r => φ (r.1.1, r.2)) =
      mean (unif ((z : Z) → V z)) fun u => mean (lawWith h (p.via (answering (fill T u))) s) φ := by
  induction p generalizing T s with
  | ret a => simp [Prog.via, Prog.serve, lawWith]
  | draw μ k ih => simp only [Prog.via, Prog.serve, lawWith, mean_bind, ih]; exact mean_comm _ _ _
  | ask c k ih =>
    rcases c with x | z
    · have a : (Prog.ask (R := Two R V) (.inl x) k).serve (keeps fun z => unif (V z)) T =
        .ask x fun r => (k r).serve (keeps fun z => unif (V z)) T := rfl
      have b (g) : (Prog.ask (R := Two R V) (.inl x) k).via (answering g) = .ask x fun r => (k r).via (answering g) := rfl
      simp only [a, b, lawWith, mean_bind, ih]; exact mean_comm _ _ _
    · have b (g) : (Prog.ask (R := Two R V) (.inr z) k).via (answering g) = (k (g z)).via (answering g) := rfl
      simp only [b]
      cases e : T z with
      | some v =>
        have a : (Prog.ask (R := Two R V) (.inr z) k).serve (keeps fun z => unif (V z)) T =
          (k v).serve (keeps fun z => unif (V z)) T := by simp only [Prog.serve, keeps, e]; rfl
        simp only [a, ih, fill, e, Option.getD_some]
      | none =>
        have a : (Prog.ask (R := Two R V) (.inr z) k).serve (keeps fun z => unif (V z)) T =
          .draw (unif (V z)) fun v => (k v).serve (keeps fun z => unif (V z)) (update T z (some v)) := by
          simp only [Prog.serve, keeps, e]; rfl
        rw [a, lawWith, mean_bind, mean_update z]
        refine mean_congr _ fun v _ => (ih v _ s).trans (mean_congr _ fun u _ => ?_)
        rw [fill_update e]; simp [fill, e]

/-- A random oracle on a finite domain may be drawn whole at the start. -/
theorem ro_eager [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (p : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro fun z => unif (V z)) p T) (fun r => φ r.1) =
      mean (unif ((z : Z) → V z)) fun u => mean (fixed (fill T u) p) φ := by
  induction p generalizing T with
  | ret a => simp [lawWith, fixed]
  | draw μ k ih => simp only [lawWith, fixed, mean_bind, ih]; exact mean_comm _ _ _
  | ask c k ih =>
    rw [lawWith, mean_bind]
    cases e : T c with
    | some v => simp only [ro_some _ e, mean_pure, ih, fixed, fill, e, Option.getD_some]
    | none =>
      rw [ro_none _ e, mean_map, mean_update c]
      refine mean_congr _ fun v _ => (ih v _).trans (mean_congr _ fun u _ => ?_)
      rw [fill_update e]; simp [fixed, fill, e]

/-- Two hosts that agree until a bad event of the first. -/
theorem run_while {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (step : ∀ x s t, Inv s t → ¬ Bad s → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) (E : α → Prop) {s : σ} {t : τ} (hs : Inv s t) :
    mean (lawWith h p s) (fun r => ind (E r.1 ∧ ¬ Bad r.2)) ≤ mean (lawWith h' p t) fun r => ind (E r.1) := by
  have dead (p : Prog Q R α) (s) (b : Bad s) : mean (lawWith h p s) (fun r => ind (E r.1 ∧ ¬ Bad r.2)) = 0 :=
    (mean_ind_eq_zero _ _).2 fun r hr k => k.2 (lawWith_inv stays p b r hr)
  induction p generalizing s t with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono And.left
  | draw p k ih => simp only [lawWith, mean_bind]; exact mean_mono p fun b _ => ih b hs
  | ask x k ih =>
    by_cases b : Bad s
    · rw [dead _ s b]; exact zero_le
    simp only [lawWith, mean_bind]
    refine (step x s t hs b _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro r r' (b | ⟨e, i⟩)
    · rw [dead _ _ b]; exact zero_le
    · rw [← e]; exact ih r.1 i

/-- A host with a flag that a call may raise. -/
def flag (h : (x : Q) → σ → PMF (R x × σ)) (bad : (x : Q) → σ → R x → Prop) (x : Q) (u : σ × Prop) : PMF (R x × σ × Prop) :=
  (h x u.1).map fun r => (r.1, r.2, u.2 ∨ bad x u.1 r.1)
theorem mean_flag (h : (x : Q) → σ → PMF (R x × σ)) (bad) (p : Prog Q R α) (s : σ) (b : Prop) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (flag h bad) p (s, b)) (fun r => φ (r.1, r.2.1)) = mean (lawWith h p s) φ := by
  rw [← lawWith_abs (h := flag h bad) Prod.fst (h' := h) (fun x u => by
    simp only [flag, PMF.map_comp]; exact PMF.map_id _) p (s, b), mean_map]
end Tools

variable {G : Setting} {L O α : Type}

/-! ## The games -/
variable (G) in
/-- Environments for ideal pair keys. -/
abbrev Player (O : Type) := Prog (G.Call (G.Link O)) Call.Ans
variable (G) in
/-- A table of answers by origin and plain input. -/
abbrev Plains (O : Type) := Tab fun y : O × G.Plain => y.2.Ans
variable (G) in
/-- The state in which no run is used. -/
abbrev blank (L : Type) : G.State L := fun _ => .unused

/-- The honest parties over a random function of origin, pair and label. -/
def top : (c : G.Call (G.Link O)) → G.State (G.Link O) × Tab (Keyed.Ans (G := G) (O := O)) →
    PMF (c.Ans × G.State (G.Link O) × Tab (Keyed.Ans (G := G) (O := O))) :=
  under (ro fun y => unif y.Ans) fun c s => (honest c s).via hashed
/-- The honest parties over a random function of origin and plain input. -/
def mid : (c : G.Call (G.Link O)) → G.State (G.Link O) × Plains G O → PMF (c.Ans × G.State (G.Link O) × Plains G O) :=
  under (ro fun y => unif y.2.Ans) fun c s => (honest c s).via plain

/-- The answers that links give, on a function of origin and plain input. -/
def pull (g : (y : O × G.Plain) → y.2.Ans) : Fn G (G.Link O) := fun y => if Quiet y.2.2.1 then g (y.1.1, y.2) else y.1.2 y.2.label

theorem eval_plain (g : (y : O × G.Plain) → y.2.Ans) (y) : eval g (plain y) = pull g y := by
  unfold plain reach pull; split_ifs <;> rfl

/-- Each answer of the middle game is a move, and the table grows by the inputs of honest pairs that it asks. -/
theorem mid_move {c : G.Call (G.Link O)} {s T r} (hr : r ∈ (mid c (s, T)).support) {g} (hg : Fits g r.2.2) :
    Grows T r.2.2 ∧ ∃ W, Move (pull g) s c r.1 r.2.1 W ∧
      ∀ z, r.2.2 z ≠ none ↔ T z ≠ none ∨ ∃ y ∈ W, Quiet y.2.2.1 ∧ z = (y.1.1, y.2) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine ⟨run_grows _ _ _ u hu, ?_⟩
  dsimp only at hu hg ⊢
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [honest_start a b d, via_map, via_sample, mem_lawWith_map] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨∅, .start m i τ _ a b d, fun z => by simp [(mem_lawWith_sample.1 hx).2]⟩
  · have nd : ∀ y : G.Link O × G.Plain, NoDraw (plain y) := fun y => noDraw_ite (noDraw_call _) trivial
    obtain ⟨e, d⟩ := run_eval _ (noDraw_via n nd) hu hg
    rw [eval_via] at e
    simp only [mem_asked_via, eval_plain] at d e
    refine ⟨_, by rw [e]; exact k _, fun z => (d z).trans (or_congr_right (exists_congr fun y => and_congr_right fun _ => ?_))⟩
    unfold plain reach; split_ifs with q <;> simp [q]

/-! ## Facts on all states that are reached -/

/-- Party and terms of a run. -/
def owner' : G.Run L → Option (G.H × G.Terms)
  | .unused => none
  | .salted i τ _ => some (i, τ)
  | .named i x => some (i, x.1)
  | .dealt r | .echoed r | .stored r | .failed r => some (r.party, r.named.1)
/-- Party and salt of a run. -/
def saltOf : G.Run L → Option (G.H × Option G.Dg)
  | .salted i _ a => some (i, some a)
  | r => r.input.map fun p => (p.1, p.2.2 p.1)
/-- Each run belongs to an honest holder. -/
def Fine (s : G.State L) : Prop := ∀ m i τ, owner' (s m) = some (i, τ) → i ∉ G.corrupt ∧ i ∈ G.holders τ

theorem fine_blank : Fine (blank G L) := fun _ _ _ h => nomatch h
theorem Move.owner {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (m) (k : s m ≠ .unused) : owner' (s' m) = owner' (s m) := by
  cases h with
  | idle | result | read => rfl
  | start n _ _ _ e | name n _ _ _ e | deal n _ _ _ _ e d | echo n _ _ _ e d | finish n _ _ e =>
    by_cases c : m = n
    · subst c
      first
        | exact absurd e k
        | (rw [update_self, e]; subst_vars; first | rfl | (split_ifs <;> rfl))
    · rw [update_of_ne c]
theorem Move.fine {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (f : Fine s) : Fine s' := fun m i τ e => by
  by_cases k : s m = .unused
  · cases h with
    | idle | result | read => exact f m i τ e
    | start n j _ _ _ a b =>
      by_cases c : m = n
      · subst c; rw [update_self] at e; cases e; exact ⟨a, b⟩
      · rw [update_of_ne c] at e; exact f m i τ e
    | name n _ _ _ d | deal n _ _ _ _ d | echo n _ _ _ d | finish n _ _ d =>
      rw [update_of_ne fun c : m = n => by rw [← c, k] at d; cases d] at e; exact f m i τ e
  · exact f m i τ (h.owner m k ▸ e)

/-! ## Bad events -/

/-- A pair in `W` holds two distinct inputs with one digest. -/
def Collide {Z : Type} (h : Z → G.Dg) (W : Set (Z × Z)) : Prop := ∃ p ∈ W, p.1 ≠ p.2 ∧ h p.1 = h p.2
/-- A collision of names. -/
abbrev Named2 (s : G.State L) : Prop := Collide G.hashName (s.names ×ˢ s.names)
theorem named2_of {s : G.State L} {m m' i i' x x'} (a : (s m).input = some (i, x)) (b : (s m').input = some (i', x')) (n : x ≠ x')
    (e : G.hashName x = G.hashName x') : Named2 s := ⟨(x, x'), ⟨⟨m, i, a⟩, m', i', b⟩, n, e⟩
/-- A collision of one of the three hashes. -/
def Coll (s : G.State L) : Prop := Named2 s ∨ Collide G.hashKey s.keys ∨ Collide G.hashList s.lists
/-- A party has drawn one salt in two runs. -/
def Repeat (s : G.State L) : Prop := ∃ m m' y, m ≠ m' ∧ saltOf (s m) = some y ∧ saltOf (s m') = some y
/-- Party `l` has sent the MAC that the run `r` tests. -/
def Matched (s : G.State (G.Link O)) (r : G.Live (G.Link O)) (l : G.H) : Prop :=
  ∃ m u, (s m).sent = some u ∧ u.party = l ∧ u.named = r.named ∧ (u.links r.party).1 = (r.links l).1 ∧ u.both r.party = r.both l
/-- A run passes though an honest peer has not sent its MAC. -/
def Forges : (c : G.Call (G.Link O)) → G.State (G.Link O) × Plains G O → c.Ans → Prop
  | .inl (.finish m _), s, ok => ok ∧ ∃ r, s.1 m = .echoed r ∧ ∃ l ∈ r.peers, l ∉ G.corrupt ∧ ¬ Matched s.1 r l
  | _, _, _ => False

/-- What the events on names and salts read of a state. -/
def heads (s : G.State L) : G.Id → Option (G.H × G.Named) × Option (G.H × Option G.Dg) := fun m => ((s m).input, saltOf (s m))

/-! ## Hidden keys, moved -/

/-- A result with its hidden keys moved by `δ`. -/
def moved (δ : G.S → G.K) (a : G.Result) : G.Result :=
  ⟨a.toHead, fun U => (a.keys U).map fun k => if Hidden a.terms U then k + δ U else k⟩
/-- Results are moved by a value that is asked by name. -/
def moving : (c : G.Call L) → Prog (G.Call L ⊕ G.Dg) (Two Call.Ans fun _ => G.S → G.K) c.Ans
  | .inr (.result m) => .ask (.inl (.inr (.result m))) fun
    | none => pure none
    | some a => .ask (.inr a.name) fun δ => pure (some (moved δ a))
  | c => .ask (.inl c) .ret
/-- The environment with moved results, on a fixed function. -/
def movedBy (δ : G.Dg → G.S → G.K) (A : Prog (G.Call L) Call.Ans α) : Prog (G.Call L) Call.Ans α := (A.via moving).via (answering δ)
/-- The environment with moved results, on a random function. -/
def movedAll (A : Prog (G.Call L) Call.Ans α) : Prog (G.Call L) Call.Ans α := aside (fun _ => unif (G.S → G.K)) (A.via moving)

/-! ## The steps for ideal pair keys -/
section Steps
variable (G O)
/-- Labels give way to plain inputs. -/
def Unhash : Prop := ∀ (α : Type) (A : Player G O α) (E : α → G.State (G.Link O) → Prop),
  mean (lawWith top A (blank G _, fun _ => none)) (fun r => ind (E r.1 r.2.1)) ≤
    mean (lawWith mid A (blank G _, fun _ => none)) fun r => ind (E r.1 r.2.1 ∨ Coll r.2.1)
/-- Moving hidden keys by a fixed function changes nothing. -/
def Shift : Prop := ∀ (α : Type) (A : Player G O α) (δ : G.Dg → G.S → G.K) (φ : α → _ → ℝ≥0∞),
  mean (lawWith mid A (blank G _, fun _ => none)) (fun r => φ r.1 (heads r.2.1)) =
    mean (lawWith mid (movedBy δ A) (blank G _, fun _ => none)) fun r => φ r.1 (heads r.2.1)
/-- Off the bad events, the ideal world follows the game with moved keys. -/
def Follow : Prop := ∀ (α : Type) (A : Player G O α) (E : α → Prop),
  mean (lawWith (flag mid Forges) (movedAll A) ((blank G _, fun _ => none), False))
      (fun r => ind (E r.1 ∧ ¬ (Named2 r.2.1.1 ∨ Repeat r.2.1.1 ∨ r.2.2))) ≤ mean ((G.ideal O).law A) fun a => ind (E a)
/-- Repeated salts are rare. -/
def RareSalt : Prop := ∀ (α : Type) (A : Player G O α),
  mean (lawWith mid A (blank G _, fun _ => none)) (fun r => ind (Repeat r.2.1)) ≤ (Fintype.card G.Id : ℝ≥0∞) ^ 2 / Fintype.card G.Dg
/-- Guessed MACs are rare. -/
def RareMac : Prop := ∀ (α : Type) (A : Player G O α),
  mean (lawWith (flag mid Forges) A ((blank G _, fun _ => none), False)) (fun r => ind (r.2.2 ∧ ¬ Repeat r.2.1.1)) ≤
    (Fintype.card G.Id : ℝ≥0∞) / Fintype.card G.K
/-- The claim in a stronger form, which also covers a name that a party forms twice. -/
def Strong : Prop := ∀ (α : Type) (A : Player G O α) (E : α → Prop),
  (mean (lawWith top A (blank G _, fun _ => none)) fun r => ind (E r.1 ∨ r.2.1.Twice)).toReal ≤
    (mean ((G.ideal O).law A) fun a => ind (E a)).toReal + bound A
/-- The hybrid over keys in the order of first use. -/
def Hybrid : Prop := ∀ (F : G.K → G.Known) (α : Type) (A : Player G O α) (out : α × G.State (G.Link O) → Prop) (k : ℕ),
  (Fintype.card G.Id * Fintype.card G.H ≤ k ∨ Nat.card O * G.pairs ≤ k ∧ Finite O) →
  (underKeys F).Pr (game out A) =
    (mean (lawWith top A (blank G _, fun _ => none)) fun r => ind (out (r.1, r.2.1))).toReal + prfTerms F k (game out A)
end Steps

/-! ## The steps for pair keys from a KEM -/
section Kem
variable (W : G.Wiring)
/-- Encapsulations may be drawn at the start. -/
def Ahead : Prop := ∀ A : Network W Prop, wired A = GyreHelped.Links.Kem.chance Slot.host false (client A)
/-- Uniform secrets give way to marks, and keys of honest pairs are drawn by origin and pair. -/
def Marks : Prop := ∀ (A : Network W Prop) (q : ℕ), A.Calls Wire.isHash q →
  GyreHelped.Links.Kem.chance Slot.host true (client A) ≤
    (underKeys W.F).Pr (game (fun r => r.1 ∨ r.2.Twice) (inner A)) +
      2 * (q + (Fintype.card G.Id * Fintype.card G.H : ℕ)) / 2 ^ 256
/-- The ideal world is that for ideal pair keys, seen through the layer. -/
def Through : Prop := ∀ (α : Type) (A : Network W α), (wiredIdeal W).law A = (G.ideal G.Origin).law (inner A)
end Kem

end SeedEngine.Setup.Proof
