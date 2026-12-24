import RobustTables.Proof.Chain.Over.Basic
import RobustTables.Proof.Batches.Over.Join
import RobustTables.Proof.Batches.Over.Law

/-! # The steps joined. Both games stop when the adversary has won -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}
open MoulinCores (coupled_binds coupled_seq)

section General
variable {Q α τ τ' : Type} {A : Q → Type}
/-- The host keeps a state in which the game has stopped. -/
def halted (k : (x : Q) → τ → PMF (A x × τ)) (stop : τ → Prop) (x : Q) (s : τ) : PMF (A x × τ) := (k x s).map fun r => (r.1, if stop s then s else r.2)
theorem halted_go {k : (x : Q) → τ → PMF (A x × τ)} {stop : τ → Prop} (s) (h : ¬ stop s) (x : Q) : halted k stop x s = k x s := by
  simp only [halted, if_neg h]; exact PMF.map_id _
theorem halted_stop {k : (x : Q) → τ → PMF (A x × τ)} {stop : τ → Prop} (s) (h : stop s) (x : Q) : ∀ a ∈ (halted k stop x s).support, a.2 = s := fun a m => by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact if_pos h
/-- Two hosts on one kind of state agree until the second has stopped. -/
theorem run_stop {h h' : (x : Q) → τ → PMF (A x × τ)} {stop : τ → Prop} (stays : ∀ x s, stop s → ∀ a ∈ (h' x s).support, stop a.2)
    (step : ∀ x s, ¬ stop s → Coupled (fun a b => stop b.2 ∨ a = b) 1 0 (h x s) (h' x s)) (P : Prog Q A α) (s : τ) :
    Coupled (fun a b => stop b.2 ∨ a = b) 1 0 (lawWith h P s) (lawWith h' P s) := by
  induction P generalizing s with
  | ret a => exact Coupled.pure (.inr rfl)
  | draw l k ih => exact coupled_binds l fun b _ => ih b s
  | ask x k ih =>
    by_cases d : stop s
    · exact Coupled.of_forall _ fun b hb _ => .inl (lawWith_inv stays _ d b hb)
    refine coupled_seq (step x s d) ?_
    rintro a b (d | rfl)
    · exact Coupled.of_forall _ fun y hy _ => .inl (lawWith_inv stays _ d y hy)
    · exact ih _ _
/-- Two hosts agree until the left state is lost or both have stopped. -/
theorem run_ends {h : (x : Q) → τ → PMF (A x × τ)} {h' : (x : Q) → τ' → PMF (A x × τ')} {D : τ → Prop} {W Rel : τ → τ' → Prop}
    (stays : ∀ x s, D s → ∀ a ∈ (h x s).support, D a.2) (still : ∀ x s t, W s t → (∀ a ∈ (h x s).support, a.2 = s) ∧ ∀ a ∈ (h' x t).support, a.2 = t)
    (step : ∀ x s t, Rel s t → Coupled (fun a b => D a.2 ∨ W a.2 b.2 ∨ (a.1 = b.1 ∧ Rel a.2 b.2)) 1 0 (h x s) (h' x t)) (P : Prog Q A α) {s t} (r : Rel s t) :
    Coupled (fun a b => D a.2 ∨ W a.2 b.2 ∨ (a.1 = b.1 ∧ Rel a.2 b.2)) 1 0 (lawWith h P s) (lawWith h' P t) := by
  induction P generalizing s t with
  | ret a => exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
  | draw l k ih => exact coupled_binds l fun b _ => ih b r
  | ask x k ih =>
    refine coupled_seq (step x s t r) ?_
    rintro ⟨a, s'⟩ ⟨b, t'⟩ (d | w | ⟨rfl, r'⟩)
    · exact coupled_dead _ fun y hy _ => .inl (lawWith_inv stays _ d y hy)
    · refine (coupled_support (coupled_dead (Rel := fun _ _ => True) _ fun _ _ _ => trivial)).mono (fun y z m => .inr (.inl ?_)) le_rfl le_rfl
      rw [lawWith_inv (Inv := (· = s')) (fun x _ e => e ▸ (still x s' t' w).1) _ rfl y m.2.1,
        lawWith_inv (Inv := (· = t')) (fun x _ e => e ▸ (still x s' t' w).2) _ rfl z m.2.2]
      exact w
    · exact ih a r'
end General

variable {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {τ : Type}
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem final_le (o : Ora Y) (w B y) : final o key w B y ≤ 1 := by
  unfold final; split_ifs; exacts [le_rfl, last_le ..]
theorem chance_stop {o : Ora Y} {k k' : (x : Act E R) → τ → PMF (x.Reply × τ)} {won : τ → Prop} (stays : ∀ x s, won s → ∀ a ∈ (k' x s).support, won a.2)
    (step : ∀ x s, ¬ won s → Coupled (fun a b => won b.2 ∨ a = b) 1 0 (k x s) (k' x s)) (P book s) :
    chance o key P k book won s ≤ chance o key P k' book won s := by
  have run := run_stop (h := hostBy o k) (h' := hostBy o k') (stop := won) ?_ ?_ P s
  · refine (run _ _ (fun _ => final_le ..) ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
    rintro a b (w | rfl)
    · exact (final_le ..).trans_eq (if_pos w).symm
    · exact le_rfl
  · rintro (z | x) s w a m
    · cases (PMF.mem_support_pure_iff _ _).1 m; exact w
    · exact stays x s w a m
  · rintro (z | x) s w
    exacts [Coupled.pure (.inr rfl), step x s w]
/-- The left side gains if it stops at a win, and if a pass on a false reply counts. -/
theorem stop_left (υ t u P) : chanceL g key (actL X N code g sd key υ) t u P ≤ chanceL g key (halted (marked X N code g sd key υ) (·.1.split)) t u P := by
  refine chance_stop (fun x s w a m => by rw [halted_stop s w x a m]; exact w) (fun x s w => ?_) ..
  rw [halted_go s w, marked]
  conv => arg 4; rw [← PMF.map_id (actL X N code g sd key υ x s)]
  refine MoulinCores.coupled_maps _ fun a _ => ?_
  by_cases f : Fails g key x s a.1
  · exact .inl (.inr f)
  · exact .inr (by simp only [f, or_false, id])
theorem inGame_broken (x : R.Turn C) (r : HallR E R σ) (h : r.2.broken) : ∀ a ∈ (inGame g sd key x r).support, a.2.2.broken := fun a m => by
  obtain ⟨⟨⟨_, _, _ | _⟩, _⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exacts [h, .inl h]
theorem formBy_broken (k) (x : Act E R) (r : HallR E R σ) (h : r.2.broken) : ∀ a ∈ (formBy code g sd key k x r).support, a.2.2.broken := fun a m => by
  have same {β : Type} {a : β × HallR E R σ} {b} (m : a ∈ (PMF.pure (b, r)).support) : a.2.2.broken := by cases (PMF.mem_support_pure_iff _ _).1 m; exact h
  rcases x with x | x | _
  · cases x
    case move y => cases y <;> first | exact same m | (obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h)
    all_goals first | exact same m | (obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h)
  · cases x with
    | ask z => exact inGame_broken (.ask z) r h a m
    | fix k => exact inGame_broken (.fix k) r h a m
    | offer b o => simp only [formBy, runBy] at m; split_ifs at m; exacts [inGame_broken (.offer b _) (r.1, { r.2 with cut := update r.2.cut b (some ((r.2.cut b).getD (spare r.1.1.home b))) }) h a m, same m]
    | start j b y => simp only [formBy, runBy] at m; split_ifs at m; exacts [inGame_broken (.start j b y) r h a m, same m]
    | root j b y => simp only [formBy, runBy] at m; split_ifs at m; exacts [inGame_broken (.root j b y) r h a m, same m]
    | reply j b y =>
      simp only [formBy, runBy] at m; split_ifs at m
      · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact inGame_broken (.reply j b y) r h z hz
      · exact same m
    | list j b y =>
      simp only [formBy, runBy] at m; split_ifs at m
      · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact inGame_broken (.list j b y) r h z hz
      · exact same m
  · exact same m
/-- The right side loses nothing if it goes on after a win. -/
theorem stop_right (k u P) : chanceR g key (halted (formBy code g sd key k) (·.2.broken)) u P ≤ chanceR g key (formBy code g sd key k) u P :=
  chance_stop (formBy_broken k) (fun x s w => by rw [halted_go s w]; exact (Coupled.refl _).mono (fun _ _ e => .inr e) le_rfl le_rfl) ..
theorem chance_parts (o : Ora Y) (P : Player E R (Bytes × Sig)) (k : (x : Act E R) → τ → PMF (x.Reply × τ)) (book won) (s : τ)
    (fn : τ → (F.setting C C').Func) : chance o key P k book won s =
    ∑ c : Guess F, mean (lawWith (hostBy o k) P s) fun r => ind (guessOf (fn r.2) = c) * final o key (won r.2) (book r.2) r.1 := by
  rw [chance, ← mean_sum]
  refine congrArg _ (funext fun r => ?_)
  rw [← sum_mul, sum_eq_single (guessOf (fn r.2)) (fun c _ h => ind_neg h.symm) fun h => (h (mem_univ _)).elim, ind_pos rfl, one_mul]
theorem marked_dead {c} (υ x) (l : HallL E R σ) (d : Dead c l.2.1.2) : ∀ a ∈ (marked X N code g sd key υ x l).support, Dead c a.2.2.1.2 := fun a m => by
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  refine lawWith_inv (Inv := fun s : Eng E × σ => Dead c s.1.2) (fun z s d a m => ?_) _ d r hr
  rcases z with (z | z) | z <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  · exact runL_dead g (call z) s.1 d y (by rwa [runL, lawWith_call])
  all_goals exact d
theorem ties_first {c υ t ω} (L : Linked g c υ t ω) (u : σ) : Ties X code g key c υ ω (startL (R := R) t u) (startR u) :=
  ⟨rel_first L, rfl, rfl, rfl, fun _ => rfl, fun _ h => (h rfl).elim, nofun, fun _ _ h => h.elim nofun nofun, fun _ _ => .inl rfl,
    fun _ h => absurd h not_nonempty_empty, nofun, nofun, rfl, id, id, nofun⟩
/-- Under one guess, the left part is at most the right part. -/
theorem part_le {c υ t ω} (S : Shared g) (L : Linked g c υ t ω) (A : ∀ x, Agrees X N code g sd key c υ ω x) (u : σ) (P : Player E R (Bytes × Sig)) :
    mean (lawWith (hostBy g.left (halted (marked X N code g sd key υ) (·.1.split))) P (startL t u))
        (fun r => ind (guessOf r.2.2.1.2 = c) * final g.left key r.2.1.split r.2.1.home.held.desk.book r.1) ≤
      mean (lawWith (hostBy g.right (halted (formBy code g sd key (ahead X N g key true ω)) (·.2.broken))) P (startR u))
        fun r => ind (guessOf r.2.1.1.func = c) * final g.right key r.2.2.broken r.2.1.2.2.1.desk.book r.1 := by
  have H : g.left.H = g.right.H := funext fun z => S.same _ id
  have run := run_ends (h := hostBy g.left (halted (marked X N code g sd key υ) (·.1.split)))
    (h' := hostBy g.right (halted (formBy code g sd key (ahead X N g key true ω)) (·.2.broken))) (D := fun l => Dead c l.2.1.2) (W := Won)
    (Rel := Ties X code g key c υ ω) ?_ ?_ ?_ P (ties_first L u)
  · refine (run _ _ (fun r => mul_le_one' (ind_le_one _) (final_le ..)) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro a b (d | w | ⟨e, r⟩)
    · rw [ind_neg fun e => not_dead _ (e ▸ d), zero_mul]; exact zero_le
    · rw [w.2.2, final, final, if_pos w.1, if_pos w.2.1]
    · rw [guess_eq r.base.twin, e, final, final, if_neg r.whole, if_neg r.unbroken, last, last, H, r.base.desks.held]; exact le_rfl
  · rintro (z | x) l d a ha
    · cases (PMF.mem_support_pure_iff _ _).1 ha; exact d
    · simp only [hostBy] at ha
      by_cases w : l.1.split
      · exact (congrArg (fun l : HallL E R σ => Dead c l.2.1.2) (halted_stop (k := marked X N code g sd key υ) l w x a ha)).mpr d
      · exact marked_dead υ x l d a (by rwa [halted_go l w] at ha)
  · rintro (z | x) l r w
    · constructor <;> intro a ha <;> cases (PMF.mem_support_pure_iff _ _).1 ha <;> rfl
    · simp only [hostBy]; exact ⟨halted_stop (k := marked X N code g sd key υ) l w.1 x, halted_stop (k := formBy code g sd key (ahead X N g key true ω)) r w.2.1 x⟩
  · rintro (z | x) l r T
    · exact Coupled.pure (.inr (.inr ⟨congrFun H z, T⟩))
    · simp only [hostBy]
      rw [halted_go l T.whole, halted_go r T.unbroken]; exact A x l r T

theorem over_of (n : Fixed) (fm : Formed) (e : First) (l : Entered) (a₁ : OnBatch) (a₂ : OnOffer) (a₃ : OnReply) (a₄ : OnList) : Chain.OverRuns := by
  intro p F Y C C' E R _ _ X code N ε T ν P
  refine n p F Y C C' E R X code N ε T ν P fun g σ sd u S => ?_
  have A (g : Fns Y E) (S : Shared g) (key c υ ω) (x : Act E R) : Agrees X N code g sd key c υ ω x := by
    rcases x with x | x | _
    case run =>
      cases x
      case reply | root => exact a₃ p F Y C C' E R X code N ε T g σ sd key c υ ω _ S trivial
      case list => exact a₄ p F Y C C' E R X code N ε T g σ sd key c υ ω _ S trivial
      all_goals exact a₂ p F Y C C' E R X code N ε T g σ sd key c υ ω _ S trivial
    all_goals exact a₁ p F Y C C' E R X code N ε T g σ sd key c υ ω _ S trivial
  simp only [worthL, worthR]
  rw [mean_comm, mean_comm (unif (Place F → CoinKeys F.R × KitKeys F.R))]
  refine mean_mono _ fun key _ => ?_
  rw [mean_comm, mean_comm (unif (Place F → CoinKeys F.R × KitKeys F.R))]
  refine mean_mono _ fun v _ => ?_
  calc _ = mean (unif (FirstL F)) fun a => chanceL (g.lay a.1) key (actL X N code (g.lay a.1) sd key a.2.1) a.2.2 u (P v) := by
        rw [mean_unif_prod]
        exact congrArg _ (funext fun ρ => (mean_unif_prod fun a : _ × _ => chanceL (g.lay ρ) key (actL X N code (g.lay ρ) sd key a.1) a.2 u (P v)).symm)
    _ ≤ mean (unif (FirstL F)) fun a => chanceL (g.lay a.1) key (halted (marked X N code (g.lay a.1) sd key a.2.1) (·.1.split)) a.2.2 u (P v) :=
        mean_mono _ fun a _ => stop_left ..
    _ ≤ mean (unif (FirstR F)) fun b => chanceR (g.keyed b.1) key
          (halted (formBy code (g.keyed b.1) sd key (ahead X N (g.keyed b.1) key true b.2)) (·.2.broken)) u (P v) := by
        simp only [chanceL, chanceR]
        simp only [chance_parts (τ := HallL E R σ) (fn := fun l => l.2.1.2), chance_parts (τ := HallR E R σ) (fn := fun r => r.1.1.func), mean_sum]
        refine sum_le_sum fun c _ => ?_
        refine (lawGuess p F Y C C' E X N ε T.joined g c _ _ (fun _ => mean_le_one _ fun r => mul_le_one' (ind_le_one _) (final_le ..)) fun a b L => ?_).trans_eq
          (by rw [one_mul, add_zero])
        exact part_le (shared_set S a.1 b.1) L (A _ (shared_set S a.1 b.1) key c _ _) u (P v)
    _ ≤ _ := by
        rw [mean_unif_prod]
        refine mean_mono _ fun τ _ => le_trans ?_ ((e p F Y C C' E R X code N ε T (g.keyed τ) σ sd u key (P v)).trans
          (fm p F Y C C' E R X code N ε T (g.keyed τ) σ sd u key (P v)))
        exact mean_mono _ fun ω _ => (stop_right ..).trans (l p F Y C C' E R X code N ε T (g.keyed τ) σ sd u key ω (P v))

end RobustTables.Chain.Onto
