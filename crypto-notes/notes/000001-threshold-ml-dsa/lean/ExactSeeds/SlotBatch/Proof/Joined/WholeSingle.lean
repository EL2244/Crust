import ExactSeeds.SlotBatch.Proof.Joined.WholeSingleLazy
import ExactSeeds.SlotBatch.Proof.Joined.KeysOne
/-! # From reads of streams in runs to the game for one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
namespace Single
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real)
open Keys (truePoints oneKey single)
open Keys.One (host_known host_cold)
open Keys.Ends (lazily mean_lazily)
open WholeCounts (isAct asking_eq)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid} {s : Pair}
  {O : (l : Use G) → l.Ans}

variable (C O) in
/-- The calls of the parties, with the values `O` at hidden labels. -/
def answered (known : Known kid) : (c : Needs kid) → kid.J.Code c.Ans
  | .inl (.inl (.fix _)) => Setup.engine (.fix known.1)
  | .inl c => call c
  | .inr (_, l) => pure (valueAt C O known.2 l)
theorem floor_inl {J : Setup Γ G} (c : J.E.Call) (t : Keys.One.Floor J) :
    Keys.One.floor J (.inl c) t = ((real J.X).answer c t.2).map fun y => (y.1, t.1, y.2) := by
  simp only [Keys.One.floor, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem floor_inr {J : Setup Γ G} (z : G.Hash) (t : Keys.One.Floor J) :
    Keys.One.floor J (.inr z) t = (ro G.uniform z t.1).map fun y => (y.1, y.2, t.2) := by
  cases e : t.1 z with
  | some v => simp only [Keys.One.floor, under, keeps, e, ro_some _ e, lawWith_pure, PMF.pure_map]
  | none => simp only [Keys.One.floor, under, keeps, e, ro_none _ e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem fixed_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure _
theorem fixed_lower {α : Type} (known : Known kid) (p : Prog (Needs kid) (Needs.Ans kid) α) (w : Low kid) :
    fixed O (p.serve (lower C kid known) w) =
      (lawWith (Keys.One.floor kid.J) (p.via (answered C O known)) w.swap).map fun r => (r.1, r.2.swap) := by
  rw [fixed_serve, lawWith_via]
  refine (lawWith_abs (h := fun c t => lawWith (Keys.One.floor kid.J) (answered C O known c) t) Prod.swap (fun c t => ?_) p w.swap).symm
  obtain ⟨T, e⟩ := t
  rcases c with (c | z) | ⟨i, l⟩
  · cases c <;> simp only [answered, Setup.engine, lawWith_call, floor_inl, lower, Prod.swap, fixed_map, fixed_sample, PMF.map_comp] <;> rfl
  · simp only [answered, lawWith_call, floor_inr, lower, Prod.swap, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · simp only [answered, lawWith_pure, PMF.pure_map, lower, valueAt]
    split_ifs <;> rfl

variable (H C kid s) in
/-- The game for one key, where the ask that names streams takes the points that come with it. -/
def oneAt (c : Handed kid.J) : kid.J.World → PMF (c.Ans × kid.J.World) :=
  match c with
  | (y, .inr (.fix t u _)) => oneKey H C kid.pk.1 s (.inr (.fix t u y))
  | (_, x) => oneKey H C kid.pk.1 s x
variable (O) in
def view (u : Core kid) : kid.J.World := ((named (u.2.2.1.2, u.2.2.2) u.1, u.2.1.swap), Use.table O)
/-- Nothing has begun before streams are named. -/
def Fine (u : Core kid) : Prop := u.1.known = none → Keys.One.Bare u.1 ∧ Keys.One.Shut u.2.1.1.1
theorem named_none {J : Setup Γ G} {k} {st : J.State} : (named k st).known = none ↔ st.known = none := Option.map_eq_none_iff

theorem step_view (t : kid.2.2 = image kid.pk.1.2 s) (c : Handed kid.J) (u : Core kid) (f : Fine u) :
    (fixed O (step H C kid s c u)).map (fun r => (r.1, view O r.2)) = oneAt H C kid s c (view O u) := by
  obtain ⟨st, w, k, y⟩ := u
  obtain ⟨y', x⟩ := c
  have pk : kid.pk = (kid.pk.1, image kid.pk.1.2 s) := Prod.ext rfl t
  by_cases n : ∃ a b d, x = .inr (.fix a b d)
  · obtain ⟨a, b, d, rfl⟩ := n
    simp only [step, fixed_map, fixed_lower, oneAt, oneKey, under, view, PMF.map_comp, asking, Setup.hostOn, Setup.host, pointed,
      knownAfter, named_none]
    by_cases e : st.known = none
    · simp only [if_pos e, via_map, Setup.engine, via_call, answered, lawWith_map, PMF.map_comp]
      rfl
    · simp only [if_neg e, via_pure, lawWith_pure, PMF.pure_map]
      rfl
  · have n' (a b d) : x ≠ .inr (.fix a b d) := fun e => n ⟨a, b, d, e⟩
    have e₁ : pointed kid st y y' x = y := by
      rcases x with _ | ask
      · rfl
      · cases ask <;> first | rfl | exact absurd rfl (n' _ _ _)
    have e₂ : knownAfter kid st k x = k := by
      rcases x with _ | ask
      · rfl
      · cases ask <;> first | rfl | exact absurd rfl (n' _ _ _)
    have e₃ : oneAt H C kid s (y', x) = oneKey H C kid.pk.1 s x := by
      rcases x with _ | ask
      · rfl
      · cases ask <;> first | rfl | exact absurd rfl (n' _ _ _)
    have e₄ := host_same (H := H) (C := C) (a := kid.pk.1) (s := s) (k := (k.2, y)) (st := st) (O := O) (g := answered C O k)
      (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (read := gathers kid) (fun c h => by
        rw [via_call]
        rcases c with c | z
        · cases c <;> first | rfl | cases h
        · rfl) (fun i u => gathers_via (fun _ _ => rfl) st i u) n'
      ((ne_or_eq _ _).imp_right fun e i => ⟨((f e).1 i).1, ((f e).1 i).2.2⟩)
    rw [e₃]
    simp only [step, fixed_map, fixed_lower, e₁, e₂, (asking_eq x st).resolve_left n, oneKey, under, view, e₄, lawWith_map,
      PMF.map_comp]
    rw [← pk]
    rfl
theorem step_fine (t : kid.2.2 = image kid.pk.1.2 s) (c : Handed kid.J) (u : Core kid) (f : Fine u) :
    ∀ r ∈ (fixed O (step H C kid s c u)).support, Fine r.2 := by
  intro r hr k
  have m : (r.1, view O r.2) ∈ (oneAt H C kid s c (view O u)).support :=
    step_view t c u f ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
  have key (x : kid.J.Calls) (a) (m : (a, view O r.2) ∈ (oneKey H C kid.pk.1 s x (view O u)).support) : Keys.One.Bare r.2.1 ∧ Keys.One.Shut r.2.2.1.1.1 := by
    obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    have e₁ : v.1.2 = named _ r.2.1 := congrArg (·.2.1.1) e
    have e₂ : v.2 = r.2.2.1.swap := congrArg (·.2.1.2) e
    have k' : v.1.2.known = none := e₁ ▸ named_none.2 k
    have k₀ := lawWith_leaves (host_known x) _ v hv k'
    have := host_cold x k₀ (f (named_none.1 k₀)).1 (f (named_none.1 k₀)).2 v hv k'
    rw [e₁, e₂] at this
    exact this
  obtain ⟨y, x⟩ := c
  rcases x with _ | ask
  · exact key _ _ m
  · cases ask <;> exact key _ _ m
theorem given_named {J : Setup Γ G} {a k} {st : J.State} (f : st.known = none → Keys.One.Bare st) {m σ}
    (g : (named k st).Given H C a s m σ) : st.GivenOn H C (a, image a.2 s) (truePoints J a.2 s k.2) m σ := by
  obtain ⟨i, hi, u, hu, c, b, x, l, e₁, e₂, e₃, ran, e⟩ := g
  have n : st.known ≠ none := fun n => by
    have : u ∈ (st.party i).mind.runs := hu
    rw [(f n i).2.1] at this; cases this
  refine ⟨i, hi, u, hu, c, b, x, l, e₁, e₂, e₃, ran,
    e.trans (congrArg _ (funext fun _ => sum_congr rfl fun _ _ => sum_congr rfl fun j _ => ?_))⟩
  rw [points_named n]
  rfl
variable (H C kid s) in
/-- The pair is a forgery in the game for one key. -/
def Beaten (cap : ℕ) (strong : Bool) (st : kid.J.State) (m : Bytes) (σ : Sig) : Prop :=
  accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 (image kid.pk.1.2 s)) m σ = pure True ∧ st.attempts C ≤ cap ∧
    if strong then ¬ st.Given H C kid.pk.1 s m σ else ¬ st.Signed C m
theorem beaten (t : kid.2.2 = image kid.pk.1.2 s) {cap strong k} {st : kid.J.State} (f : st.known = none → Keys.One.Bare st) {m σ}
    (w : Forged H C cap strong kid (truePoints kid.J kid.pk.1.2 s k.2) st m σ) : Beaten H C kid s cap strong (named k st) m σ := by
  have pk : kid.pk = (kid.pk.1, image kid.pk.1.2 s) := Prod.ext rfl t
  obtain ⟨w₁, w₂, w₃⟩ := w
  refine ⟨t ▸ w₁, w₂, ?_⟩
  cases strong
  · rw [if_neg Bool.false_ne_true] at w₃ ⊢
    exact fun ⟨r, q⟩ => w₃ ⟨r, q⟩
  · rw [if_pos rfl] at w₃ ⊢
    exact fun q => w₃ (pk ▸ given_named f q)
theorem calls_acts {J : Setup Γ G} {α : Type} {D : Prog (Handed J) Handed.Ans α} {n} (K : Counted D n) :
    D.Calls (fun c => isAct c.2) (n.steps + n.approvals) := (K.steps.or K.approvals).of_le fun ⟨_, x⟩ h => by
  rcases x with _ | ask
  · cases h
  · cases ask <;> first | rfl | cases h
variable (kid) in
def first (e : (real kid.J.X).σ) : Core kid := (.start _, (e, fun _ => none), Classical.arbitrary _, 0)
variable (H C kid s) in
def won (cap : ℕ) (strong : Bool) (r : Bytes × Sig) (b : kid.J.State × (G.H → G.Wires)) : ℝ≥0∞ :=
  ind (Forged H C cap strong kid (truePoints kid.J kid.pk.1.2 s b.2) b.1 r.1 r.2)
variable {cap : ℕ} {strong : Bool} (D : Prog (Handed kid.J) Handed.Ans (Bytes × Sig)) {e : (real kid.J.X).σ}
theorem on_table (t : kid.2.2 = image kid.pk.1.2 s) (he : e ∈ (real kid.J.X).start.support) :
    mean (fixed O (D.serve (step H C kid s) (first kid e))) (fun r => won H C kid s cap strong r.1 (r.2.1, r.2.2.2.2)) ≤
      mean (lawWith (oneAt H C kid s) D ((.start _, fun _ => none, e), Use.table O))
        fun r => ind (Beaten H C kid s cap strong r.2.1.1 r.1.1 r.1.2) := by
  have f : Fine (first kid e) := fun _ => by
    obtain ⟨t, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
    obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩
  have c := Coupled.run (Inv := fun _ u w => w = view O u ∧ Fine u) (c := fun _ => 0) (κ := 1) (δ := 0)
    (h := fun x u => fixed O (step H C kid s x u)) (h' := oneAt H C kid s) le_rfl (fun x u w _ _ i => by
      rw [i.1, ← step_view t x u i.2, pow_zero, mul_zero]
      exact (Keys.One.coupled_map _ (step_fine t x u i.2)).mono (fun a b e => by rw [e.1]; exact ⟨rfl, rfl, e.2⟩) le_rfl le_rfl)
    (p := D) (n := 0) (by clear * -; induction D with
      | ret => trivial
      | draw _ _ ih => exact ih
      | ask _ _ ih => exact ⟨le_rfl, ih⟩) (s := first kid e) (t := view O (first kid e)) ⟨rfl, f⟩
  rw [fixed_serve]
  have := c (fun r => won H C kid s cap strong r.1 (r.2.1, r.2.2.2.2))
    (fun r => ind (Beaten H C kid s cap strong r.2.1.1 r.1.1 r.1.2)) (fun _ => ind_le_one _) fun a b ⟨e₁, _, e₂, f⟩ => by
      rw [← e₁, e₂]
      exact ind_mono (beaten (k := (a.2.2.2.1.2, a.2.2.2.2)) (st := a.2.1) t fun k => (f k).1)
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this
theorem on_values (t : kid.2.2 = image kid.pk.1.2 s) (he : e ∈ (real kid.J.X).start.support) :
    mean (lawWith (under values (step H C kid s)) D (first kid e, fun _ => none))
        (fun r => won H C kid s cap strong r.1 (r.2.1.1, r.2.1.2.2.2)) ≤
      mean (unif G.Streams) fun hid => mean (lawWith (oneAt H C kid s) D ((.start _, fun _ => none, e), hid))
        fun r => ind (Beaten H C kid s cap strong r.2.1.1 r.1.1 r.1.2) := by
  have z := ro_eager (D.serve (step H C kid s) (first kid e)) (fun r => won H C kid s cap strong r.1 (r.2.1, r.2.2.2.2)) fun _ => none
  rw [lawWith_serve, mean_map] at z
  refine z.trans_le ?_
  rw [← mean_unif_congr tableEquiv]
  exact mean_mono _ fun O _ => on_table D t he
theorem on_streams {Y : S.Keyring} {δ : ℝ} (near : ∀ u, statDist ((unif (Y.Raw₂ u)).map (Y.read₂ u)) (unif u.Ans) ≤ δ) {n}
    (K : Counted D n) :
    mean (lawWith (mid Y H C kid s) D (.start _, (e, fun _ => none, fun _ => none), Classical.arbitrary _, 0))
        (fun r => won H C kid s cap strong r.1 (r.2.1, r.2.2.2.2)) ≤
      mean (lawWith (under values (step H C kid s)) D (first kid e, fun _ => none))
        (fun r => won H C kid s cap strong r.1 (r.2.1.1, r.2.1.2.2.2)) +
      (n.steps + n.approvals : ℕ) * ((2 * (G.most + 4 * Γ.N ^ 3 + G.family.card) : ℕ) * .ofReal δ) := by
  have c := Coupled.run (Inv := fun _ => Beside) le_rfl (fun x a a' _ _ i => step_near (C := C) H s near x a a' i)
    (.of_calls (calls_acts K)) (s := (.start _, (e, fun _ => none, fun _ => none), Classical.arbitrary _, 0))
    (t := (first kid e, fun _ => none)) ⟨rfl, rfl, ⟨rfl, fun _ => rfl⟩, fun _ _ _ => nofun⟩
  have := c (fun r => won H C kid s cap strong r.1 (r.2.1, r.2.2.2.2)) (fun r => won H C kid s cap strong r.1 (r.2.1.1, r.2.1.2.2.2))
    (fun _ => ind_le_one _) fun a b ⟨e₁, _, e₂, e₃, _⟩ => by rw [e₁, e₂, e₃]
  rwa [one_pow, one_mul] at this
variable (Y : S.Keyring) (rho : Rho)
theorem midway_eq : hands (midway Y H C cap strong rho s) = lazily (mid Y H C (kidOf S rho s) s)
    ((real (kidOf S rho s).J.X).start.map fun e => (.start _, (e, fun _ => none, fun _ => none), Classical.arbitrary _, 0)) := by
  funext ⟨y, x⟩ u
  simp only [hands, midway, lazily, mid, PMF.map_bind, PMF.map_comp]
  rcases x with _ | ask
  · rfl
  · cases ask <;> rfl
theorem single_eq : hands (single S H C cap strong rho s) = lazily (oneAt H C (kidOf S rho s) s) Setup.World.start := by
  funext ⟨y, x⟩ u
  have one (x) := lawWith_call (lazily (oneKey (J := (kidOf S rho s).J) H C (kidOf S rho s).pk.1 s) Setup.World.start) x u
  rcases x with _ | ask
  · exact one _
  · cases ask
    case fix t v _ => exact one (.inr (.fix t v y))
    all_goals exact one _
variable (D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig))
theorem midway_mean : mean (lawWith (hands (midway Y H C cap strong rho s)) D none)
      (fun z => ind ((midway Y H C cap strong rho s).wins z.2 z.1.1 z.1.2)) =
    mean (real (kidOf S rho s).J.X).start fun e => mean (lawWith (mid Y H C (kidOf S rho s) s) D
      (.start _, (e, fun _ => none, fun _ => none), Classical.arbitrary _, 0))
      fun r => won H C (kidOf S rho s) s cap strong r.1 (r.2.1, r.2.2.2.2) := by
  have m := mean_lazily (mid Y H C (kidOf S rho s) s) ((real (kidOf S rho s).J.X).start.map fun e =>
    (.start _, (e, fun _ => none, fun _ => none), Classical.arbitrary _, 0)) (fun u => (u.1, u.2.2.2)) (.start _, 0)
    (fun u hu => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl) D (won H C (kidOf S rho s) s cap strong)
  rw [← midway_eq (cap := cap) (strong := strong), mean_map] at m
  exact Eq.trans (congrArg _ (funext fun r => by rcases r with ⟨r, _ | u⟩ <;> rfl)) m.symm
theorem single_mean : mean (lawWith (hands (single S H C cap strong rho s)) D none)
      (fun z => ind ((single S H C cap strong rho s).wins z.2 z.1.1 z.1.2)) =
    mean (real (kidOf S rho s).J.X).start fun e => mean (unif G.Streams) fun hid =>
      mean (lawWith (oneAt H C (kidOf S rho s) s) D ((.start _, fun _ => none, e), hid))
        fun r => ind (Beaten H C (kidOf S rho s) s cap strong r.2.1.1 r.1.1 r.1.2) := by
  have m := mean_lazily (oneAt H C (kidOf S rho s) s) Setup.World.start (·.1.1) (.start _) (fun w hw => by
    obtain ⟨e, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨h, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    rw [(PMF.mem_support_pure_iff _ _).1 hw]) D fun r st => ind (Beaten H C (kidOf S rho s) s cap strong st r.1 r.2)
  rw [← single_eq (cap := cap) (strong := strong)] at m
  refine Eq.trans (congrArg _ (funext fun r => by rcases r with ⟨r, _ | u⟩ <;> rfl)) (m.symm.trans ?_)
  refine (mean_bind _ _ _).trans (congrArg _ (funext fun e => (mean_bind _ _ _).trans (congrArg _ (funext fun h => mean_pure _ _))))
end Single
open Common Single
open scoped ENNReal

theorem toSingle : ToSingle := by
  intro Γ G S Y H C k δ apart cap strong rho s D n g K
  have δ₀ := g.reads.key.pos
  have e : ((n.steps + n.approvals : ℕ) * ((2 * (G.most + 4 * Γ.N ^ 3 + G.family.card) : ℕ) * .ofReal δ) : ℝ≥0∞) =
      .ofReal (2 * (G.most + 4 * Γ.N ^ 3 + G.family.card) * (n.steps + n.approvals) * δ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  refine (midway_mean Y rho D).trans_le (le_trans ?_ (add_le_add (single_mean rho D).ge e.le))
  rw [← mean_add_const]
  exact mean_mono _ fun e he => (on_streams (kid := kidOf S rho s) D g.reads.runs K).trans
    (add_le_add_left (on_values (kid := kidOf S rho s) D rfl he) _)
end ExactSeeds.SlotBatch.Joined.Proof.Whole
