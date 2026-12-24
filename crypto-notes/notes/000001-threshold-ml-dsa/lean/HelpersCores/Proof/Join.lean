import HelpersCores.Proof.Top
import HelpersCores.Proof.Locks
import NunatakCores.Plain.Main
/-! # One key, many keys and the theorem -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Vault)
open NunatakCores.Plain (Widths Seen truly Shut newKey ruled accepted law_draw pr_matrix law_play seeds trueEntry game)
open LowerBounds.Exact (law)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {L : Locks} (ω : Widths) (g : Bytes → Out) (Q : ℕ) {K : ℕ}

/-- One call under one key, where `h` answers the calls of the book. -/
def stepLaw (key : Key) (h : (y : Need p Γ L) → Cells Γ L × Seen p × Vault p → PMF (y.Reply × Cells Γ L × Seen p × Vault p)) (x : Call p Γ L)
    (s : KeyState p Γ × Cells Γ L) : PMF (x.Reply × KeyState p Γ × Cells Γ L) :=
  (lawWith h (Book.step ω g Q key.pub x s.1.1) (s.2, s.1.2)).map fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)
abbrev aloneLaw (key : Key) := stepLaw (p := p) (Γ := Γ) (L := L) ω g Q key (freeLaw ω g key)
theorem law_whole (key : Key) (x : Call p Γ L) (s : KeyState p Γ) (c : Cells Γ L) :
    lawWith noKey (whole ω g Q key x s) c = (aloneLaw ω g Q key x (s, c)).map fun r => ((r.1, r.2.1), r.2.2) := by
  have := lawWith_abs (h := freeLaw ω g key) (h' := Common.under noKey (functionality ω g key)) (fun u => (u.2, u.1)) (fun y u => by
    cases y <;> simp only [freeLaw, Common.under, functionality, lawWith_sample, lawWith_pure, lawWith_map, lawWith_call, PMF.map_comp, PMF.pure_map,
      comp_def]) (Book.step ω g Q key.pub x s.1) (c, s.2)
  rw [whole, lawWith_map, lawWith_serve]
  simp only [aloneLaw, stepLaw, PMF.map_comp, comp_def]
  exact (congrArg (PMF.map _) this.symm).trans (PMF.map_comp ..)
theorem lawWith_sampled {Q₁ Q₂ α σ τ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} (h : (x : Q₂) → τ → PMF (R₂ x × τ)) (H : (y : Q₁) → σ → PMF (R₁ y × σ))
    (c : Prog Q₁ R₁ α) (u : σ) (t : τ) : lawWith h (c.serve (fun y u => sample (H y u)) u) t = (lawWith H c u).map (·, t) := by
  induction c generalizing u with
  | ret a => exact (PMF.pure_map (·, t) (a, u)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b u)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact (congrArg (H y u).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
theorem lawWith_alone {Q' τ : Type} {R' : Q' → Type} (h : (x : Q') → τ → PMF (R' x × τ)) (key : Key) (x : Call p Γ L) (s : KeyState p Γ × Cells Γ L) (t : τ) :
    lawWith h (alone ω g Q key x s) t = (aloneLaw ω g Q key x s).map (·, t) := by
  rw [alone, lawWith_map, lawWith_sampled, law_whole]
  simp only [PMF.map_comp, comp_def]
theorem law_alone (key : Key) (x : Call p Γ L) (s : KeyState p Γ × Cells Γ L) : law (alone ω g Q key x s : Shut _) = aloneLaw ω g Q key x s := by
  rw [alone, Gyre.Online.law_map, NunatakCores.Plain.law_serve, law_whole, PMF.map_comp]
  exact PMF.map_id _

/-- The win of a run under one key. -/
def won (key : Key) (r : (Bytes × Sig) × KeyState p Γ × Cells Γ L) : ℝ≥0∞ := accepted g key.pub.pk r.1 * ind (r.1.1 ∉ r.2.1.1.signed)
variable (expandA : Rho → Mat)
theorem law_signing (A : Network p Γ L) : law (signing ω g expandA Q A) True = mean (newKey expandA) fun key =>
    mean (lawWith (aloneLaw ω g Q key) (A key.pub) (({}, {}, {}), fun _ => {})) (won g key) := by
  refine (law_draw (newKey expandA) _).trans (congrArg _ (funext fun key => ?_))
  let f (r : (Bytes × Sig) × KeyState p Γ × Cells Γ L) : Shut Prop := accepts (LowerBounds.Exact.fixedHash g) 55 key.pub.pk r.1.1 r.1.2 >>=
    fun b => pure (b ∧ r.1.1 ∉ r.2.1.1.signed)
  have e := (Gyre.Online.law_bind ((A key.pub).serve (alone ω g Q key) (({}, {}, {}), fun _ => {})) f).trans
    (congrArg (PMF.bind · _) (NunatakCores.Plain.Late.law_served ..))
  refine (congrFun (congrArg _ e) True).trans ?_
  rw [← mean_ind_true, mean_bind]
  simp only [law_alone, f, Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul_const, mean_ind_true]
  rfl
theorem same_value (ok : Γ.Ok) (key : Key) (A : Network p Γ L) :
    mean (lawWith (aloneLaw ω g Q key) (A key.pub) (({}, {}, {}), fun _ => {})) (won g key) =
      NunatakCores.Plain.value ω Q (truly ω g key) {} (around ω g Q A key.pub) (NunatakCores.Plain.wins g key.pub.pk) := by
  let I (s : KeyState p Γ × Cells Γ L) := Whole ω Q g key s.1.1 s.2 s.1.2.1 s.1.2.2
  have keeps (x : Call p Γ L) (s) (i : I s) : ∀ r ∈ (aloneLaw ω g Q key x s).support, I r.2 := fun r hr => by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (Whole.step ok i x).same.2 u hu
  have same := lawWith_congr (h := aloneLaw ω g Q key) (h' := stepLaw ω g Q key (keptLaw ω Q g key)) (fun x s i => congrArg (PMF.map _) (Whole.step ok i x).same.1) keeps
    (A key.pub) (s := (({}, {}, {}), fun _ => {})) Whole.start
  have abs := lawWith_abs (h' := stepLaw ω g Q key (keptLaw ω Q g key)) (h := Common.under (ruled ω Q (truly ω g key))
      fun x (s : Book p Γ × Cells Γ L) => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step ω g Q key.pub x s.1).serve (relay key.1.2) s.2)
    (fun u => ((u.1.1, u.2), u.1.2)) (fun x u => by
      simp only [Common.under, stepLaw, lawWith_map, lawWith_serve, PMF.map_comp, comp_def]; rfl) (A key.pub) (({}, fun _ => {}), {}, {})
  rw [NunatakCores.Plain.value, around, mean_lawWith_map, mean_lawWith_serve]
  refine (mean_congr (g' := fun r => NunatakCores.Plain.wins g key.pub.pk (r.1, r.2.1.2.1)) _ fun r hr => ?_).trans ?_
  · simp only [won, NunatakCores.Plain.wins, (lawWith_inv keeps _ Whole.start r hr).base.linked.signed]
  · rw [same, ← abs, mean_map]; rfl

theorem oneReader : OneReader := fun p Γ L ω H expandA Q A ok => by
  intro W
  rw [show game ω H expandA Q (around ω H Q A) = W.matrix >>= fun a => (sample Stock.key >>= fun s =>
    NunatakCores.Plain.play ω H expandA Q (around ω H Q A) (a, s) (fun _ => trueEntry ω a.2) fun _ => True : Shut Prop) from rfl, pr_matrix]
  refine congrArg ENNReal.toReal ((law_signing ω H Q expandA A).trans ?_)
  simp only [law_play ω H expandA Q _ (fun M _ => trueEntry ω M), same_value ω H Q ok, newKey, seeds, mean_bind', mean_pure', mean_map]

/-! ## Many keys -/
/-- All keys. -/
def anyHost (key : Fin K → Key) (x : Fin K × Call p Γ L) (st : Fin K → KeyState p Γ × Cells Γ L) : PMF (x.2.Reply × (Fin K → KeyState p Γ × Cells Γ L)) :=
  (aloneLaw ω g Q (key x.1) x.2 (st x.1)).map fun r => (r.1, update st x.1 r.2)
/-- All keys but the one at the place `k`. -/
def restHost (k : Fin K) (key : Fin K → Key) (x : Fin K × Call p Γ L) (st : Fin K → KeyState p Γ × Cells Γ L) :
    Prog (Call p Γ L) Call.Reply (x.2.Reply × (Fin K → KeyState p Γ × Cells Γ L)) :=
  if x.1 = k then (·, st) <$> call x.2 else (fun r => (r.1, update st x.1 r.2)) <$> alone ω g Q (key x.1) x.2 (st x.1)
theorem law_renamed {α ν : Type} (k : Fin K) (P : Prog (ν × Op L) Named α) (c : Fin K × ν → Cell L) :
    lawWith noKey (P.via fun y : ν × Op L => call (R := Named) ((k, y.1), y.2)) c =
      (lawWith noKey P fun n => c (k, n)).map fun r => (r.1, fun i => if i.1 = k then r.2 i.2 else c i) := by
  rw [lawWith_via, lawWith_abs (fun (c₁ : ν → Cell L) (i : Fin K × ν) => if i.1 = k then c₁ i.2 else c i)
    (h' := fun y t => lawWith noKey (call (R := Named) ((k, y.1), y.2)) t) fun y c₁ => ?_]
  · congr 1; funext i; split_ifs with e
    exacts [by rw [← e], rfl]
  · simp only [lawWith_call, onCells, PMF.monad_map_eq_map, PMF.map_comp, comp_def, if_true]
    refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (funext fun i => ?_))
    obtain ⟨k', n⟩ := i
    by_cases e : k' = k <;> by_cases e' : n = y.1 <;> simp [e, e']
/-- The verdict of the verifier under a fixed hash. -/
def Accepts (pk : PK) (r : Bytes × Sig) : Prop := match (accepts (LowerBounds.Exact.fixedHash g) 55 pk r.1 r.2 : Shut Prop) with | .ret b => b | _ => False
theorem accepts_eq {Q' : Type} {R' : Q' → Type} (pk : PK) (m : Bytes) (σ : Sig) :
    (accepts (fun x => pure (g x)) 55 pk m σ : Prog Q' R' Prop) = pure (Accepts g pk (m, σ)) := rfl
theorem accepted_eq (pk : PK) (r : Bytes × Sig) : accepted g pk r = ind (Accepts g pk r) := by
  rw [accepted, ← mean_ind_true, show (accepts (LowerBounds.Exact.fixedHash g) 55 pk r.1 r.2 : Shut Prop) = pure (Accepts g pk r) from rfl,
    Gyre.Online.law_pure, mean_pure]
variable (A : AnyNetwork p Γ L K)
theorem law_many : (idealLocks L _).law (play ω g expandA Q A) True = mean (each K fun _ => newKey expandA) fun key =>
    mean (lawWith (anyHost ω g Q key) (A fun k => (key k).pub) fun _ => (({}, {}, {}), fun _ => {})) fun r => won g (key r.1.1) (r.1.2, r.2 r.1.1) := by
  rw [Env.law_true]
  simp only [idealLocks, mean_pure', play, mean_lawWith_sample, mean_lawWith_seq, mean_lawWith_serve, accepts_eq, mean_lawWith_pure]
  refine congrArg _ (funext fun key => ?_)
  rw [← lawWith_abs (h' := anyHost ω g Q key) (h := Common.under noKey fun x (st : Fin K → KeyState p Γ) =>
      (fun r => (r.1, update st x.1 r.2)) <$> under ω g Q x.1 (key x.1) x.2 (st x.1)) (fun u k => (u.1 k, fun n => u.2 (k, n))) (fun x u => ?_) _
      (fun _ => ({}, {}, {}), fun _ => {}), mean_map]
  · simp only [won, accepted_eq, ind_and]
  · simp only [Common.under, under, anyHost, lawWith_map, law_renamed, law_whole, PMF.map_comp, comp_def]
    refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (funext fun k => ?_))
    by_cases e : k = x.1 <;> simp [e]
/-- The run of the guessing adversary at the place `k₀` is the run with many keys. -/
theorem run_place {α : Type} (D : Prog (Fin K × Call p Γ L) (fun x => x.2.Reply) α) (n : Fin K) (k : Fin K → Key) (k₀ : Key)
    (φ : α × (Fin K → KeyState p Γ × Cells Γ L) → ℝ≥0∞) :
    mean (lawWith (aloneLaw ω g Q k₀) (D.serve (restHost ω g Q n k) fun _ => (({}, {}, {}), fun _ => {})) (({}, {}, {}), fun _ => {}))
      (fun r => φ (r.1.1, update r.1.2 n r.2)) = mean (lawWith (anyHost ω g Q (update k n k₀)) D fun _ => (({}, {}, {}), fun _ => {})) φ := by
  have := lawWith_abs (h := Common.under (aloneLaw ω g Q k₀) (restHost ω g Q n k)) (h' := anyHost ω g Q (update k n k₀))
    (fun u => update u.1 n u.2) (by
      rintro ⟨j, c⟩ ⟨s, t⟩
      simp only [Common.under, restHost, anyHost, PMF.map_comp]
      by_cases e : j = n
      · subst e
        simp only [if_true, lawWith_map, lawWith_call, update_self, PMF.map_comp, comp_def, update_idem]
      · simp only [if_neg e, lawWith_map, lawWith_alone, update_of_ne e, PMF.map_comp, comp_def, update_comm e]) D
    (fun _ => (({}, {}, {}), fun _ => {}), (({}, {}, {}), fun _ => {}))
  rw [update_eq_self] at this
  rw [mean_lawWith_serve, ← this, mean_map]
theorem law_places [NeZero K] : (idealLocks L _).law (play ω g expandA Q A) True ≤ K * law (signing ω g expandA Q (anyKey ω g expandA Q A)) True := by
  have one (k₀ : Key) : mean (lawWith (aloneLaw ω g Q k₀) (anyKey ω g expandA Q A k₀.pub) (({}, {}, {}), fun _ => {})) (won g k₀) =
      mean (unif (Fin K)) fun n => mean (each K fun _ => newKey expandA) fun k =>
        mean (lawWith (anyHost ω g Q (update k n k₀)) (A fun j => (update k n k₀ j).pub) fun _ => (({}, {}, {}), fun _ => {})) fun r =>
          won g k₀ (r.1.2, r.2 n) := by
    simp only [anyKey, mean_lawWith_sample_seq, mean_lawWith_map]
    refine congrArg _ (funext fun n => congrArg _ (funext fun k => ?_))
    rw [← run_place, show (fun j => (update k n k₀ j).pub) = update (fun j => (k j).pub) n k₀.pub from
      funext fun j => apply_update (fun _ (x : Key) => x.pub) k n k₀ j]
    simp only [update_self]; rfl
  rw [law_many, law_signing]
  simp only [one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun n => won g (k n) (r.1.2, r.2 n)) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun n _ => le_of_eq ?_
  rw [mean_each_update _ n]; simp only [update_self]

/-! ## Calls at covers -/
def Need.isCover : Need p Γ L → Bool | .lock y => y.2.isCover | _ => false
theorem lift_calls {β : Type} (B : Book p Γ) (c : Prog (NunatakCores.Plain.Ask p) NunatakCores.Plain.Ask.Reply (β × NunatakCores.Plain.Book p Γ)) :
    (B.lift (L := L) c).Calls Need.isCover 0 :=
  (Prog.Calls.via (k := 0) (o := fun _ => false) (o' := Need.isCover) (g := fun y => need (.old y)) (fun _ => Prog.Calls.call_zero rfl _)
    (Prog.Calls.none c 0)).map
theorem step_calls (k : Public) (x : Call p Γ L) (B : Book p Γ) : (Book.step ω g Q k x B).Calls Need.isCover x.isCover.toNat := by
  have one {β γ : Type} {f : β → γ} {P : Code p Γ L β} (h : P.Calls Need.isCover 0) : (f <$> P).Calls Need.isCover 0 := h.map
  have ask (y : Need p Γ L) (h : y.isCover = false := by rfl) : (need y).Calls Need.isCover 0 := Prog.Calls.call_zero h _
  cases x with
  | propose | drop | restart => exact lift_calls ..
  | cover a j γ => exact (Prog.Calls.call_one _).map
  | move n x =>
    simp only [Book.step]
    cases B.requests[n]? with
    | none => trivial
    | some r =>
      cases x <;> simp only [Book.move, Option.elim_some]
      case same | vouch | pass | spoil => split_ifs <;> first | trivial | exact lift_calls ..
      case take => split_ifs <;> first | trivial | exact lift_calls ..
      case reply | fourth => split <;> trivial
      case bits | third => split <;> (try split_ifs) <;> trivial
      case low k b => cases Book.common (Γ.honest r.crew) (B.replies (n, k)) <;> simp only [Option.elim] <;> (try split_ifs) <;> first | trivial | exact one (ask _)
      case resp k => cases Book.common (Γ.honest r.crew) (B.replies (n, k)) <;> simp only [Option.elim] <;> (try split_ifs) <;> first | trivial | exact one (ask _)
      case stored k => cases B.rounds (n, k) <;> simp only [Option.elim] <;> (try split_ifs) <;> first | trivial | exact one (ask _)
      case locks => split_ifs <;> (try split) <;> first | trivial | exact one (ask _)
      case uncover => exact one (ask _)
      case release => split_ifs <;> first | trivial | exact one (ask _)
theorem play_calls {Qg : ℕ} (h : A.Covers Qg) : (play ω g expandA Q A).Calls (·.2.isCover) Qg := by
  refine Prog.Calls.sample_bind fun key => Prog.Calls.bind_le (b := 0) (Prog.Calls.serve (k := 1) (fun x st => ?_) (h _) _) (fun _ => trivial) (by omega)
  refine Prog.Calls.map ((Prog.Calls.via (k := 1) (o := (·.2.isCover)) (fun y => (Prog.Calls.call _).mono (by simp))
    (Prog.Calls.map (Prog.Calls.serve (k := 1) (fun y t => ?_) (step_calls ω g Q _ x.2 _) _))).mono (by simp))
  cases y with
  | old x => exact Prog.Calls.sample _ _
  | stored => trivial
  | lock y => exact ((Prog.Calls.call _).mono (by simp [Need.isCover])).map

theorem wins_le [NeZero K] {ε : ℝ} {Qg : ℕ} (ok : Γ.Ok) (okL : L.Ok ε) (h : A.Covers Qg) : wins ω g expandA Q A ≤
    K * (World.plain g expandA).Pr (game ω g expandA Q (around ω g Q (anyKey ω g expandA Q A))) + Qg * ε := by
  have many := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (PMF.apply_ne_top _ _)) (law_places ω g Q expandA A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at many
  rw [← oneReader p Γ L ω g expandA Q _ ok]
  exact (locksHold L ε _ _ _ _ Qg okL (play_calls ω g Q expandA A h)).trans (add_le_add many le_rfl)
theorem unforgeable : Unforgeable := fun p _ _ _ ω H expandA Q P _ _ _ A ok ok' okL h hP =>
  (wins_le ω H Q expandA A ok' okL h).trans (add_le_add (mul_le_mul_of_nonneg_left
    (NunatakCores.Plain.Main.unforgeable p ω H expandA Q P _ ok hP) (Nat.cast_nonneg _)) le_rfl)
set_option exponentiation.threshold 300 in
theorem inNumbers : InNumbers := by
  intro p Γ L ω H expandA Q P K Qg _ A μ δ ok ok' okL h hP W A' B prep
  refine ⟨fun lt => (unforgeable p Γ L _ ω H expandA Q P K Qg A ok ok' okL h hP).trans (add_le_add le_rfl ?_), fun hQ hg hδ small => ?_⟩
  · have : (Qg : ℝ) < q ^ 11 := by exact_mod_cast lt
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sub_pos.2 this) (sub_le_self _ (Nat.cast_nonneg _))
  · refine (wins_le ω H Q expandA A ok' okL h).trans (add_le_add (mul_le_mul_of_nonneg_left
      (NunatakCores.Plain.Main.inNumbers p ω H expandA Q P A' μ δ ok hP hQ hδ small) (Nat.cast_nonneg _)) ?_)
    have : (Qg : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hg
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num [q])
end HelpersCores
