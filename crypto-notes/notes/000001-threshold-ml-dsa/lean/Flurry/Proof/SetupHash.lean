import Flurry.Proof.SetupIdeal
import Flurry.Proof.QuantumRun
import Flurry.Proof.Hashed
/-! # From hashes of uniform secrets to uniform keys, and on to the game with ideal set-up -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong Flurry.Count
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI : ℕ} {α : Type}

/-! ## The strict game, with the inputs of G for pair keys apart -/
abbrev Rest (G : Setting) := Bytes × Party G × Party G
abbrev Spot (G : Setting) := ((PairKey × Rest G) ⊕ Rest G) ⊕ (Bytes ⊕ GIn G)
abbrev Wide (G : Setting) : Spot G → Type := Two (Hashed.Asks PairKey (Rest G) PairKey) (Low G)
def askAt (s : PairKey) (n : Bytes) (i j : Party G) : Prog (Spot G) (Wide G) PairKey := call (R := Wide G) (.inl (.inl (s, n, i, j)))
def route : (z : Bytes ⊕ GIn G) → Prog (Spot G) (Wide G) (Low G z)
  | .inr (.pair s (.key n i j)) => askAt s n i j
  | z => call (R := Wide G) (.inr z)
def wideH (p : P α) : Prog (Spot G) (Wide G) α := p.via fun y => call (R := Wide G) (.inr (.inl y))
/-- An honest pair takes its key at its hidden secret. -/
def steps (sk : Party G → I.SK) (dk : Party G → K.DK) : (x : Ext G K) → Prog (Spot G) (Wide G) (x.Ans I)
  | .encaps n i j k => wideH (K.encaps k) >>= fun c =>
      (c.1, ·) <$> if (i, j) ∈ pairs G then call (R := Wide G) (.inl (.inr (n, i, j))) else askAt c.2 n i j
  | x => wideH (keyed sk dk x) >>= x.hashed askAt
abbrev Drawn (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) :=
  Keys G I K × (Party G → Party G → PairKey) × Rho × Mat
def beneath (u : Drawn G I K) : (x : Call G ⊕ Ext G K) → Mem G × Secrets G → Prog (Spot G) (Wide G) (Below G I K x × Mem G × Secrets G)
  | .inl x, s => ((step (real u.2.2.2) u.2.2.1 u.2.2.2 x).run s).via route
  | .inr x, s => (·, s) <$> steps (fun i => (u.1.1 i).2) (fun i => (u.1.2 i).2) x
def drawn : Prog (Spot G) (Wide G) (Drawn G I K) := do
  let id ← wideH (each G.N fun _ => I.keygen); let kem ← wideH (each G.N fun _ => K.keygen)
  let v ← sample (unif _); let a ← sample (unif _); pure ((id, kem), v, a)
variable (S : Strings G K)
def ending (u : Drawn G I K) (f : Many G w) (s : Mem G × Secrets G) : Prog (Spot G) (Wide G) Bool :=
  (fun v => decide (v.1 s.1 v.2)) <$>
    (readingAll (real u.2.2.2) u.2.2.2 (fun _ ok _ m _ => Beyond f ok m) u.2.2.1 f s.2).via route
def whole (𝒜 : Adversary G I K w) : Prog (Spot G) (Wide G) Bool := do
  let u ← drawn (I := I) (K := K)
  let y ← (front S True (fun i => (u.1.2 i).1) (fun j => u.2.1 j j) (fun i => (u.1.1 i).1) 𝒜 u.2.2).serve (beneath u) first
  ending u y.1.1 y.2

/-! ## At fixed oracles -/
/-- The oracles of the game that a table of all points gives. -/
def glue (γ : (z : Spot G) → Wide G z) : Ora G
  | .inr (.pair s (.key n i j)) => γ (.inl (.inl (s, n, i, j)))
  | z => γ (.inr z)
theorem fixed_route (γ : (z : Spot G) → Wide G z) (z) : fixed γ (route z) = .pure (glue γ z) := by
  rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
theorem fixed_wideH (γ : (z : Spot G) → Wide G z) (p : P α) : fixed γ (wideH p) = onH (glue γ) p := fixed_via (fun _ => rfl) p
theorem whole_at (𝒜 : Adversary G I K w) (γ : (z : Spot G) → Wide G z) : let g := glue γ
    mean (fixed γ (whole S 𝒜)) (fun b => ind (b = true)) =
    mean (onH g (each G.N fun _ => I.keygen)) fun id => mean (onH g (each G.N fun _ => K.keygen)) fun kem =>
      mean (unif (Party G → Party G → PairKey)) fun v => value S (fun i => (kem i).1) (fun j => v j j) g 𝒜 (fun i => (id i).1)
        (given g (fun n i j => γ (.inl (.inr (n, i, j)))) (keyed (fun i => (id i).2) fun i => (kem i).2)) := by
  intro g
  simp only [whole, drawn, fx_bind, fixed_wideH, fx_sample, fx_pure, mean_bind, mean_pure, value]
  refine congrArg _ (funext fun id => congrArg _ (funext fun kem => congrArg _ (funext fun v => congrArg _ (funext fun a => ?_))))
  rw [worth_abs (L := fun x s => fixed γ (beneath ((id, kem), v, a) x s)) (fun s => (s, ())) ?_ _ _ first, fixed_serve, worth]
  · refine congrArg _ (funext fun r => ?_)
    obtain ⟨s', -, e⟩ := gives_readingAll (real_fips g a.2) a.2 (fun _ ok _ m (_ : Secrets G) => Beyond r.1.1 ok m) a.1 r.1.1 r.2.2 trivial
    rw [ending, fx_map, fixed_via (fixed_route γ), e, PMF.pure_map, mean_pure]; simp; rfl
  · rintro (x | x) s
    · rw [beneath, fixed_via (fixed_route γ)]; rfl
    · have k (x : Ext G K) : fixed γ (wideH (keyed (I := I) (fun i => (id i).2) (fun i => (kem i).2) x) >>= x.hashed askAt) =
          (onH g (keyed (fun i => (id i).2) (fun i => (kem i).2) x)).map (x.at g) := by
        rw [fx_bind, fixed_wideH]; exact congrArg _ (funext (fixed_hashed (g := g) (fun _ _ _ _ => rfl) x))
      rw [beneath, fx_map, lowK, PMF.map_comp]
      cases x with
      | encaps n i j e =>
        rw [steps, fx_bind, fixed_wideH, given, PMF.map_comp, PMF.map_bind]
        refine congrArg _ (funext fun c => ?_)
        split_ifs with h <;> simp only [fx_map, PMF.map_comp, comp_apply] <;> exact PMF.pure_map ..
      | _ => simp only [steps, k, given, still, PMF.map_comp]; rfl
theorem given_congr {g : Ora G} {κ κ' : Bytes → Party G → Party G → PairKey} (h : ∀ n, ∀ x ∈ pairs G, κ n x.1 x.2 = κ' n x.1 x.2)
    (e : (x : Ext G K) → P (x.Ans I)) : given g κ e = given g κ' e := by
  funext x t
  cases x with
  | encaps n i j k => exact congrArg (PMF.map · _) (funext fun c => by rw [if_ctx_congr Iff.rfl (h n (i, j)) fun _ => rfl])
  | _ => rfl
/-- The keys on the diagonal may be drawn apart from the others. -/
theorem mean_apart {F : (Party G → PairKey) → (Party G × Party G → PairKey) → ℝ≥0∞}
    (h : ∀ v t t', (∀ x ∈ pairs G, t x = t' x) → F v t = F v t') :
    (mean (unif (Party G → Party G → PairKey)) fun u => F (fun j => u j j) (uncurry u)) =
      mean (unif (Party G × Party G → PairKey)) fun t => mean (unif (Party G → Party G → PairKey)) fun v => F (fun j => v j j) t := by
  let f' (y : (Party G × Party G → PairKey) × (Party G → Party G → PairKey)) :
      (Party G × Party G → PairKey) × (Party G → Party G → PairKey) :=
    (fun x => if x.1 = x.2 then y.1 x else y.2 x.1 x.2, fun i j => if i = j then y.2 i j else y.1 (i, j))
  have inv : Involutive f' := fun y => by ext <;> simp only [f'] <;> split_ifs <;> rfl
  rw [← mean_unif_prod fun y : (Party G × Party G → PairKey) × (Party G → Party G → PairKey) => F (fun j => y.2 j j) y.1, ← mean_unif_equiv inv.toPerm, mean_unif_prod, mean_comm,
    ← mean_const (unif (Party G × Party G → PairKey)) (mean _ _), mean_comm]
  refine congrArg _ (funext fun u => congrArg _ (funext fun t => ?_))
  simp only [Involutive.coe_toPerm, f', if_true]
  exact h _ _ _ fun x hx => (if_neg (mem_filter.1 hx).2.1.ne).symm
theorem mean_put {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (F : (ι → β) → ℝ≥0∞) (i : ι) :
    mean (unif (ι → β)) F = mean (unif (ι → β)) fun t => mean (unif β) fun b => F (update t i b) := by
  let f (y : (ι → β) × β) : (ι → β) × β := (update y.1 i y.2, y.1 i)
  have inv : Involutive f := fun y => by simp [f]
  rw [← mean_unif_prod fun y => F (f y).1, ← mean_unif_equiv inv.toPerm]
  simp only [Involutive.coe_toPerm, inv _, mean_unif_prod, mean_const]
/-- Uniform keys stay uniform when values that read the list's name are added. -/
theorem value_moved (ek own) (g : Ora G) (𝒜 : Adversary G I K w) (vk sk dk) (δ : Rest G → PairKey) :
    (mean (unif (Party G × Party G → PairKey)) fun t =>
      value S ek own g 𝒜 vk (given g (fun n i j => δ (n, i, j) + t (i, j)) (keyed sk dk))) =
    mean (unif (Party G × Party G → PairKey)) fun t => value S ek own g 𝒜 vk (given g (fun _ i j => t (i, j)) (keyed sk dk)) := by
  let E (s : Finset (Party G × Party G)) (t : Party G × Party G → PairKey) : Steps G I K Unit :=
    given g (fun n i j => (if (i, j) ∈ s then δ (n, i, j) else 0) + t (i, j)) (keyed sk dk)
  have all (s : Finset (Party G × Party G)) : s ⊆ pairs G → (mean (unif _) fun t => value S ek own g 𝒜 vk (E s t)) =
      mean (unif _) fun t => value S ek own g 𝒜 vk (E ∅ t) := by
    refine Finset.induction_on s (fun _ => rfl) fun x s nx ih sub => ?_
    have hx := sub (mem_insert_self ..)
    rw [← ih ((subset_insert ..).trans sub), mean_put _ x, mean_put (fun t => value S ek own g 𝒜 vk (E s t)) x]
    refine congrArg _ (funext fun t => ?_)
    let F : Steps G I K Unit := fun y u => if ∃ n k, y = .encaps n x.1 x.2 k then (unif _).bind fun b => E s (update t x b) y u else E s t y u
    have off (s' : Finset (Party G × Party G)) (e : ∀ z, z ≠ x → (z ∈ s' ↔ z ∈ s)) (b y) (n : ∀ n k, y ≠ .encaps n x.1 x.2 k) :
        E s' (update t x b) y = F y := by
      funext u
      simp only [F, if_neg (show ¬ ∃ n k, y = .encaps n x.1 x.2 k from fun ⟨m, k, e⟩ => n m k e)]
      cases y with
      | encaps m i j k =>
        have ne : (i, j) ≠ x := by rintro rfl; exact n m k rfl
        simp only [E, given, update_of_ne ne, e _ ne]
      | _ => rfl
    have hit (n k H) : mean (F (.encaps n x.1 x.2 k) ()) H = mean (unif _) fun b => mean (E s (update t x b) (.encaps n x.1 x.2 k) ()) H := by
      simp only [F]; rw [if_pos ⟨n, k, rfl⟩, mean_bind]
    rw [value_ahead S ek own hx 𝒜 vk (off s fun _ _ => .rfl) fun n H => (hit n _ H).symm]
    refine value_ahead S ek own hx 𝒜 vk (off _ fun z hz => by simp [hz]) fun n H => ?_
    rw [hit, ← mean_unif_equiv (Equiv.addLeft (δ (n, x.1, x.2))) fun b => mean (E s (update t x b) (.encaps n x.1 x.2 _) ()) H]
    simp only [E, given, update_self, mem_insert_self, nx, if_true, if_false, zero_add, Equiv.coe_addLeft]
  have := all _ Subset.rfl
  simp only [E, notMem_empty, if_false, zero_add] at this
  rw [← this]
  exact congrArg _ (funext fun t => congrArg _ (given_congr (fun n x hx => by simp only [hx, if_true]) _))

/-! ## The rules pass to the game -/
/-- Calls at a secret that the caller names. -/
abbrev named : Spot G → Bool := onBelow Sum.isLeft
def isKey : Bytes ⊕ GIn G → Bool | .inr (.pair _ (.key ..)) => true | _ => false
theorem route_calls {p : Prog (Bytes ⊕ GIn G) (Low G) α} {n : ℕ} (h : Law.Calls isKey p n) : Law.Calls named (p.via route) n :=
  calls_via (o := isKey) route
    (fun z => by rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> exact ⟨le_rfl, fun _ => trivial⟩) h
/-- No step of the parties calls G for a pair key. -/
theorem step_named_calls (rho A) (x : Call G) (s) :
    Law.Calls named (((step (real A) rho A x).run s).via route) (if x.isHash then 1 else 2 * 1) := by
  refine route_calls ?_
  let o := isKey (G := G)
  let c : Code G (Secrets G) (Low G) := { real A with g := fun
    | .pair .., _ => sample (GIn.law _)
    | x, _ => call (Sum.inr x) }
  have g (x : GIn G) (h : o (.inr x) = false) : Law.Calls (R := Low G) o (call (Sum.inr x)) 0 :=
    ⟨(congrArg Bool.toNat h).le, fun _ => trivial⟩
  have p (m : Mem G) (i j x) (h : ∀ s, o (.inr (.pair s x)) = false) : ACalls o (paired m i j x) 0 := bind0 .get fun _ => .up (g _ (h _))
  have cl (m : Mem G) (st v) : ACalls o (close m st v) 0 :=
    bind0 (.sample _) fun _ => bind0 (.up (g _ rfl)) fun _ => bind0 (.modify _) fun _ => .pure _
  have sh (m : Mem G) (κ k r e u) : ACalls o (share m κ k r e u) 0 :=
    bind0 (each0 fun _ => .ite _ (p _ _ _ _ fun _ => rfl) (.pure _)) fun _ => bind0 (.modify _) fun _ => p _ _ _ _ fun _ => rfl
  have parts : Count.Parts o c 0 0 0 := {
    h := fun x _ => by cases x <;> first | exact g _ rfl | exact calls_sample _
    f := fun _ _ => ⟨le_rfl, fun _ => trivial⟩
    offer := fun _ _ _ => bind0 (.sample _) fun _ => bind0 (cl _ _ _) fun _ => bind0 (each0 fun _ => p _ _ _ _ fun _ => rfl) fun _ => .pure _
    «open» := fun _ _ _ => bind0 .get fun _ => .pure _
    keep := sh
    enter := fun _ _ _ _ _ _ _ => bind0 (sh _ _ _ _ _ _) fun _ => bind0 (.test _) fun _ => .sample _
    commit := fun _ _ => bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => cl _ _ _
    reveal := fun _ _ _ _ _ => bind0 .get fun _ => .pure _
    answer := fun _ _ _ _ _ _ _ _ => bind0 (each0 fun _ => .ite _ (p _ _ _ _ fun _ => rfl) (.pure _)) fun _ => bind0 .get fun _ => .pure _
    give := fun _ _ _ _ => p _ _ _ _ fun _ => rfl
    take := fun _ _ _ _ _ => bind0 (p _ _ _ _ fun _ => rfl) fun _ => .pure _ }
  by_cases hx : ∃ y, x = .g y
  · obtain ⟨y, rfl⟩ := hx; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  rw [show step (real A) rho A x = step c rho A x by cases x <;> first | exact absurd ⟨_, rfl⟩ hx | rfl]
  exact Law.calls_mono (parts.step rho A x s) (by split_ifs <;> omega)
theorem wideH_calls (p : P α) : Law.Calls named (wideH (G := G) p) 0 :=
  calls_via (o := fun _ => false) _ (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0).law
theorem steps_calls (sk dk) (x : Ext G K) : Law.Calls named (steps (I := I) sk dk x) (qI + 1) := by
  refine Law.calls_mono (n := 0 + 1) ?_ (by omega)
  cases x with
  | encaps n i j k =>
    exact calls_add (wideH_calls _) fun _ => Law.calls_map.2 (by split_ifs <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩)
  | _ => exact calls_add (wideH_calls _) (calls_hashed (fun _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
def hashHost (u : Drawn G I K) (x : Move G I K) (s : Desk G I K × Mem G × Secrets G) :
    Prog (Spot G) (Wide G) (x.Reply × Desk G I K × Mem G × Secrets G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((host S True (fun i => (u.1.2 i).1) (fun j => u.2.1 j j) x).run s.1).serve (beneath u) s.2
def hashL : Layer ((Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)) (Move.Reply (G := G) (I := I) (K := K)) (Output G I w) Unit
    (Hashed.Asks PairKey (Rest G) PairKey) Bool :=
  ⟨Drawn G I K × Desk G I K × Mem G × Secrets G, Bytes ⊕ GIn G, Low G, lowLaw,
    fun _ => (fun u => ((u.2.2, fun i => (u.1.1 i).1, fun i => (u.1.2 i).1), u, .first fun i => (u.1.1 i).1, first)) <$> drawn,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> hashHost S s.1 x s.2,
    fun o s => ((certified S o).run s.2.1).serve (beneath s.1) s.2.2 >>= fun r => ending s.1 o.f r.2⟩
theorem run_hashL (𝒜 : Adversary G I K w) : (hashL S).run 𝒜 = fun _ => aside lowLaw (whole S 𝒜) := by
  funext i
  refine congrArg (aside lowLaw) ((bind_map_left ..).trans (congrArg _ (funext fun u => ?_)))
  refine (congrArg (· >>= _) (serve_const (hashHost S) _ u _)).trans ((bind_map_left ..).trans ?_)
  simp only [front, serve_seq, serve_serve_pair, bind_map_left, LawfulMonad.bind_assoc, serve_pure, pure_bind]
  rfl
theorem bounds_whole (N0 : 0 < G.N) (bd : Bounded I K qI) {𝒜 : Adversary G I K w} {qS n : ℕ} (hs : ∀ i, (𝒜 i).Calls (!·.isHash) qS)
    {r : Gains} (hr : r.Bounds Move.isHash 𝒜) (l : (4 + 2 * G.N ^ 2 * (qI + 1)) * qS + G.N * (qI + 1) ≤ n) :
    (r.under (max · 1) n).Bounds Sum.isLeft fun _ : Unit => aside lowLaw (whole S 𝒜) := by
  rw [← run_hashL]
  obtain ⟨y, -⟩ := (fixed (fun z => (Common.laws (fun _ => unif PairKey) lowLaw z).support_nonempty.some)
    ((hashL (I := I) (w := w) S).first ())).support_nonempty
  have he : 1 * qI ≤ qI + 1 := by omega
  have h1 (u : Drawn G I K) (x s) : Law.Calls named (beneath u (.inl x) s) (if x.isHash then 1 else 2 * 1) := step_named_calls ..
  have h2 (u : Drawn G I K) (x s) : Law.Calls named (beneath u (.inr x) s) (qI + 1) := Law.calls_map.2 (steps_calls ..)
  refine (Hop.passes _ _ _ _ _ _ _ _ (hashL S) Move.isHash Sum.isLeft _ fun x s hx => ?_).1 ⟨y.2⟩ 𝒜 r n ?_ hr
  · rcases x with x | _ | _ | _ | _ <;> try cases hx
    cases x with
    | g x =>
      refine ⟨some <$> route (.inr x), ?_, fun k => ?_⟩
      · simp only [hashL, hashHost, host, below, act_run_bind, get_run, test_run, up_run, pure_bind, if_true, need_run, bind_map_left]
        rcases x with _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
      · rcases x with _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;>
          first | exact ⟨le_max_right .., fun _ => trivial⟩ | exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    | h y =>
      refine ⟨some <$> route (.inl y), ?_, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
      simp only [hashL, hashHost, host, below, act_run_bind, get_run, test_run, up_run, pure_bind, if_true, need_run, bind_map_left]; rfl
    | _ => cases hx
  · refine (Hop.owns _ _ _ _ _ _ _ _ _ Move.isHash _ 𝒜 qS fun i => (hs i).law).2.1
      (fun _ m => (4 + 2 * G.N ^ 2 * (qI + 1)) * m + G.N * (qI + 1)) n ⟨fun _ => ?_, fun x s m hx => ?_, fun o s m => ?_⟩
    · have : Law.Calls named (drawn (G := G) (I := I) (K := K)) 0 :=
        calls_add (a := 0) (b := 0) (wideH_calls _) fun _ => calls_add (a := 0) (b := 0) (wideH_calls _) fun _ _ _ _ _ => trivial
      exact Law.spends_of_calls (Law.calls_map.2 this) (Nat.zero_le _) fun _ _ _ => by omega
    · have := pays_host (h1 s.1) (h2 s.1) bd he S True (fun i => (s.1.1.2 i).1) (fun j => s.1.2.1 j j) N0 x s.2.1 s.2.2
      rw [if_neg hx] at this
      exact Law.spends_of_calls (Law.calls_map.2 (Law.calls_map.2 this)) (by rw [Nat.mul_add_one _ m]; omega)
        fun _ _ _ => by rw [Nat.mul_add_one _ m] at *; omega
    · have P := graded_pays (o := named) (H := beneath s.1)
      have c : Pays named (beneath s.1) (G.N * (qI + 1)) _ (certified S o) :=
        P.front pays_get fun _ => P.front (P.need _ _) fun _ => P.front (P.need _ _) fun _ => P.back
          (P.each fun _ => Graded.ite _ (pays_passes (h1 _) bd he _ _ _) (P.mono _ _ _ _ (P.pure _) (Nat.zero_le _))) _
      refine Law.calls_mono (calls_add (b := 0) (c _ _) fun r => Law.calls_map.2 ?_) (by omega)
      exact Law.calls_mono (route_calls (readingAll_calls (c := real _) (a := 0) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _)) (by simp)

/-! ## The step -/
section
variable {X : Type} (ι : PairKey × Rest G → X)
/-- The points of the game among those of the two worlds. -/
def spot : Bytes ⊕ GIn G → X ⊕ (Bytes ⊕ GIn G)
  | .inr (.pair s (.key n i j)) => .inl (ι (s, n, i, j))
  | z => .inr z
def back : (z : Bytes ⊕ GIn G) → Two (fun _ => PairKey) (Low G) (spot ι z) → Low G z
  | .inr (.pair _ (.key ..)), v => v
  | .inl _, v => v | .inr (.commit ..), v => v | .inr (.key _), v => v | .inr (.turn _), v => v | .inr (.spin ..), v => v
  | .inr (.bind ..), v => v | .inr (.pair _ (.deal ..)), v => v | .inr (.pair _ (.keep ..)), v => v
  | .inr (.pair _ (.mask ..)), v => v | .inr (.pair _ (.tag ..)), v => v
theorem lazy_spot (inj : Injective ι) (q : Prog (Bytes ⊕ GIn G) (Low G) α) : lazy (Common.laws (fun _ => unif PairKey) lowLaw)
    (q.via fun z => back ι z <$> call (spot ι z)) (fun _ => none) = lazy lowLaw q fun _ => none := by
  refine Hop.tables.1 _ _ _ _ _ _ _ (spot ι) (back ι) q (LeftInverse.injective (g := Sum.elim
    (extend ι (fun p => .inr (keyAt p.1 p.2.1 p.2.2.1 p.2.2.2)) fun _ => .inl []) id) fun z => ?_) fun z => ?_ <;>
    rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩
  iterate 10 rfl
  · simp only [spot, Sum.elim_inl, inj.extend_apply]
  all_goals exact PMF.map_id _
end
theorem given_mixed (g : Ora G) (u) (e : (x : Ext G K) → P (x.Ans I)) :
    still g (mixed (fun _ => True) u e) = given g (fun n i j => g.key (u i j) n i j) e := by
  funext x t
  cases x with
  | encaps n i j k =>
    simp only [still, mixed, given, onH, fx_map, PMF.map_comp, and_true]
    exact congrArg (PMF.map · _) (funext fun c => by simp only [comp_apply, Ext.at]; split_ifs <;> rfl)
  | _ => rfl
theorem lazy_drawn {Z β γ δ : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (l : PMF δ) (p : Prog Z V β)
    (f : δ → Prog Z V γ) (φ : β → ℝ≥0∞) (ψ : γ → ℝ≥0∞) :
    ((∀ g, mean (fixed g p) φ ≤ mean l fun t => mean (fixed g (f t)) ψ) →
      mean (lazy ν p fun _ => none) φ ≤ mean l fun t => mean (lazy ν (f t) fun _ => none) ψ) ∧
    ((∀ g, (mean l fun t => mean (fixed g (f t)) ψ) ≤ mean (fixed g p) φ) →
      (mean l fun t => mean (lazy ν (f t) fun _ => none) ψ) ≤ mean (lazy ν p fun _ => none) φ) :=
  ⟨fun h => (averaged _ _ _ _ ν p (.draw l f) φ ψ fun g => (h g).trans_eq (mean_bind ..).symm).trans_eq (mean_bind ..),
    fun h => (mean_bind ..).ge.trans (averaged _ _ _ _ ν (.draw l f) p ψ φ fun g => (mean_bind ..).trans_le (h g))⟩
theorem ideals : Ideals := by
  intro G I K S qI w 𝒜 qS qD v r N0 bd mv hr r' m
  have : Nonempty (Party G) := ⟨⟨0, N0⟩⟩
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have k := Hashed.near (H := Party G × Party G) (·.2) lowLaw (whole S 𝒜) _ (bounds_whole S N0 bd (fun i => (mv i).1) hr.1
    (n := m + 1 * (2 * (qI + 1) * G.N ^ 2 * (qS + 2))) (by simp only [m, mine]; nlinarith [Nat.mul_le_mul_right (qI + 1) l1]))
  have card : (1 : ℝ) / Fintype.card PairKey = 1 / 2 ^ 256 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  have cnt {X : Type} (z : X ⊕ (Bytes ⊕ GIn G)) : Countable (Two (fun _ => PairKey) (Low G) z) := by
    cases z <;> infer_instance
  simp only [card, Gains.under, max_self, zero_add, one_mul, ← mean_ind_eq] at k
  refine le_trans (Real.sqrt_le_sqrt ?_) (le_trans k (add_le_add (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) ?_))
  · obtain ⟨μ, p, e, ⟨q, rfl, h⟩, v⟩ := at_hybrid S 𝒜 fun _ => True
    rw [e, Pr_low, ← lazy_spot id injective_id, ← mean_ind_true]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
      ((lazy_drawn _ _ _ _ _ _).1 fun γ => le_of_eq ?_)
    let g : Ora G := fun z => back id z (γ (spot id z))
    rw [fixed_via (g' := g) (fun _ => rfl), h, v]
    let γ' (t : Party G × Party G → PairKey) : (z : Spot G) → Wide G z := fun
      | .inl (.inl p) => γ (.inl p) | .inl (.inr x) => γ (.inl (t x.2, x)) | .inr z => γ (.inr z)
    have e1 (t) : glue (γ' t) = g := funext fun z => by rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
    have e2 (t) : fixed γ ((whole S 𝒜).via (PairHide.under (Hashed.real (·.2) t))) = fixed (γ' t) (whole S 𝒜) :=
      fixed_via (by rintro ((_ | _) | _) <;> exact rfl) _
    simp only [e2, whole_at, e1, given_mixed]
    rw [mean_comm (unif (Party G × Party G → PairKey))]
    refine congrArg _ (funext fun id => ?_)
    rw [mean_comm (unif (Party G × Party G → PairKey))]
    exact congrArg _ (funext fun kem => mean_apart (F := fun v t => value S _ v g 𝒜 _ (given g (fun n i j => g.key (t (i, j)) n i j) _))
      fun v t t' e => congrArg _ (given_congr (fun n x hx => by rw [e x hx]) _))
  · obtain ⟨q, e, h⟩ := given_le S 𝒜
    rw [e, Pr_low, ← lazy_spot (X := (PairKey × Rest G) ⊕ Rest G) Sum.inl Sum.inl_injective, ← mean_ind_true]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _))
      ((lazy_drawn _ _ _ _ _ _).2 fun γ => ?_)
    let g : Ora G := fun z => back Sum.inl z (γ (spot Sum.inl z))
    rw [fixed_via (g' := g) (fun _ => rfl)]
    refine le_of_eq_of_le ?_ (h g)
    let γ' (t : Party G × Party G → PairKey) : (z : Spot G) → Wide G z := fun
      | .inl (.inl p) => γ (.inl (.inl p)) | .inl (.inr x) => (show PairKey from γ (.inl (.inr x))) + t x.2 | .inr z => γ (.inr z)
    have e1 (t) : glue (γ' t) = g := funext fun z => by rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
    have e2 (t) : fixed γ ((whole S 𝒜).via (PairHide.under (Hashed.moved (·.2) t))) = fixed (γ' t) (whole S 𝒜) :=
      fixed_via (by rintro ((_ | _) | _) <;> rfl) _
    simp only [e2, whole_at, e1]
    rw [mean_comm (unif (Party G × Party G → PairKey))]
    refine congrArg _ (funext fun id => ?_)
    rw [mean_comm (unif (Party G × Party G → PairKey))]
    refine congrArg _ (funext fun kem => ?_)
    refine Eq.trans ?_ (mean_apart (F := fun v t => value S _ v g 𝒜 _ (given g (fun _ i j => t (i, j)) _))
      fun v t t' e => congrArg _ (given_congr (fun n x hx => e x hx) _)).symm
    exact (mean_comm ..).trans ((congrArg _ (funext fun v => value_moved S _ _ g 𝒜 _ _ _ fun x => γ (.inl (.inr x)))).trans (mean_comm ..))
  · simp only [r', Rules.under, Gains.under, id, one_mul, le_refl]
  · simp only [r', Rules.under, Gains.under, id, one_mul, le_refl]
end Flurry.Setup
