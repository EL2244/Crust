import RobustTables.Witness.Chain.Played.Rounds
import RobustTables.Witness.Chain.Played.Held
import RobustTables.Witness.Chain.Played.Shares
import RobustTables.Witness.Batches.Run.Chance
import RobustTables.Proof.Chain.Leaves.Runs

/-! # An honest batch and its run for `u`: the whole script, under functions and over random oracles -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Wording Tallying Committing)
open RobustTools.Witness.Batch (Fn Sure host begin)
open Firm Firm.Course Batch
open RobustTables.Batch.Witness.Run (Choice Host Behind Goes Misses turns known)
open RobustTables.Witness.Run (collect message entered Served trueReply)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {Q : Type} {A : Q → Type} {α β : Type}
open Common.Prog
open RobustTools.Witness.Batch (oracles)
open RobustTables.Batch.Witness.Run (reaches chained' chains Struck struck_le exists_misses parse_eq calls_asks calls_none calls_tally calls_rounds)
open RobustTables.Batch.Leaves (Passes inCode zero_bind bind_zero calls_lift calls_own calls_aside calls_foldlM calls_hashed calls_turn)
open RobustTables.Chain.Leaves (inMove calls_below calls_tooled)
open MoulinCores.Run.Honest (mem_aside answered)
open scoped ENNReal
variable {X : Rules F ∅ C'} {N : ℕ} {late : Bool} {W : Ports E Q A} {code : F.Dg → Bytes} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds}
  {h : Host E A} {ε : ℝ} {c : Choice Y E} {K : F.Dg → Finset Name} {k : R.Known} {o : R.Offer}

section Ends
variable (b : Behind X W h) (T : Tied E R X ε) (fits : c.Fits X) (hk : KeyTest key.2)
  (hK : ∀ rid, ↑(K rid) ⊆ made Y c.o rid)
include b T fits hk hK
/-- The ends of the script under functions for all oracles. -/
theorem script_point {ω : Point E R} (miss : Misses (c.prog X) ω.g) (t₀) : Ends X N late W code key υ ω h (fun rid w =>
    Done C' key (Y.lot rid c.o.crew) (K rid) (made Y c.o rid) w.1 ∧ (Clear ω.x → Passed C' key (Y.lot rid c.o.crew) (K rid) (made Y c.o rid) w.1))
    (script X c code K k o) ({}, begin t₀, .start _) := by
  obtain ⟨plain, go⟩ := prepares p F Y C' E R Q A X N late W code key υ h c ω.g ε t₀ b T.joined fits miss hk
  refine ends_then (lifts p F Y C' E R Q A X N late W code key υ h _ _ ω {} _ _ _ plain (Holding.goes_few fits go)) ?_
  rintro y u ⟨⟨⟨salt, taken⟩, few⟩, track, whole, chosen, tallies⟩
  have share := shares p F Y C' E R Q A X N late W code key υ h _ _ ε y _ _ T (fits.asks salt) taken
  have many : p.T ≤ #c.o.crew := by
    have := fits.asks salt
    rw [Rules.request, Option.filter_eq_some_iff] at this
    exact (of_decide_eq_true this.2).2.1
  obtain ⟨crew, items⟩ := T.joined.names.lots y.1 _ many
  have sub : K y.1 ⊆ (Y.firm.attempts (Y.lot y.1 c.o.crew)).toFinset := fun a ha =>
    List.mem_toFinset.2 (List.mem_filterMap.2 ⟨.attempt a, (items _).2 ((hK y.1 ha).imp fun _ z => z.1), rfl⟩)
  have holds (j) (hj : j ∈ Y.crew (Y.lot y.1 c.o.crew)) (a) (ha : a ∈ Y.firm.attempts (Y.lot y.1 c.o.crew)) : .attempt a ∈ u.1.home.has j ↔ a ∈ made Y c.o y.1 := by
    refine ⟨fun z => ?_, (taken.ready j (crew ▸ hj)).2.2.2 _⟩
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 ha
    obtain rfl : x = .attempt a := by cases x <;> cases e <;> rfl
    obtain ⟨i, at'⟩ := (items _).1 hx
    obtain ⟨rid, S, l, e, lt⟩ := few.2 j a z
    have : a = Y.name y.1 c.o.crew i := by rcases at' with v | v | v <;> cases v; rfl
    exact ⟨i, at', (T.joined.names.names _ _ _ _ _ _ (e.symm.trans this)).2.2 ▸ lt⟩
  obtain ⟨j₀, h₀⟩ : c.o.crew.Nonempty := card_pos.1 (by have := T.joined.fine.ok.holders.2.1; omega)
  refine ends_then (serves p F Y C' E R Q A X N late W code key υ h _ ε _ _ _ k o _ u b T sub (hK y.1)
    ⟨fun j hj => ⟨⟨(taken.ready j (crew ▸ hj)).1, (taken.ready j (crew ▸ hj)).2.2.1⟩, ?_⟩, ⟨j₀, (taken.ready j₀ h₀).2.2.1⟩, holds, share, track, whole ▸ id, by rw [chosen], tallies⟩) fun _ _ z => ends_pure z
  obtain ⟨v, T', -, now, all⟩ := taken.results
  obtain ⟨L, -, -, view, -, -, -, out, -⟩ := all j (crew ▸ hj)
  exact ⟨_, (congrArg _ (taken.ready j (crew ▸ hj)).2.1).trans out, congrArg code (now.symm.trans (congrArg View.now view.symm))⟩

/-- The script ends in `Done` under each function for the hashes of batches whose coins meet no node. -/
theorem script_ends {g : Fn E} (miss : Misses (c.prog X) g) (ν w t t₀) :
    ∀ r ∈ (fixed g ((played X N late W code key υ ν w t (script X c code K k o)).serve h (begin t₀))).support,
      Done C' key (Y.lot r.1.1 c.o.crew) (K r.1.1) (made Y c.o r.1.1) r.1.2 :=
  fromPoints p F Y C' E R Q A X N late W code key υ h _ _ (fun rid s => Done C' key (Y.lot rid c.o.crew) (K rid) (made Y c.o rid) s) g ν w t _ fun f x =>
    (script_point (ω := ⟨g, f, x, w, t⟩) b T fits hk hK miss t₀).mono fun _ _ z => z.1
omit b T fits hk hK
/-- An end under functions is an end of the run. -/
theorem of_point {ω : Point E R} {ν} (full : ∀ z, ω.o z ∈ (Inner.law ν z).support) {S : Player E R α} {e y}
    (hy : y ∈ (lawWith (ω.tools h) (S.serve (acts X N late W code key υ) {}) (e, .start _)).support) :
    (y.1, y.2.1) ∈ (fixed ω.g ((played X N late W code key υ ν ω.w ω.t S).serve h e)).support := by
  have low : (fun z e => lawWith (fun z e => fixed ω.g (h z e)) (answered ω.o z) e) = ω.low h := by
    funext z e; cases z; exacts [lawWith_call .., rfl]
  rw [fixed_serve]
  refine mem_aside full _ ?_
  rw [lawWith_via, low]
  refine mem_aside (g := ω.x) (fun z => by rcases z with (_ | _) | _ <;> exact PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via, lawWith_map, lawWith_serve, PMF.map_comp]
  rw [← lawWith_abs (h' := ω.tools h) (fun u : ((R.tallying ∅).commits.State × Unit) × E.Mem × E.Held => (u.2, u.1.1)) (fun z u => ?_) _ ((.start _, ()), e)] at hy
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  rw [PMF.map_comp]
  rcases z with (z | z) | z | z
  · simp only [lawWith_map, lawWith_call, answered, PMF.map_comp]; rfl
  · simp only [lawWith_map, lawWith_call, answered, PMF.map_comp]; exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · refine (congrArg (PMF.map _) (law_still (g := ω.hash) (fun z => lawWith_call ..) _)).trans ?_
    rw [PMF.map_comp]; rfl
theorem some_end {g o x w t ν} (full : ∀ z, o z ∈ (Inner.law ν z).support) {S : Player E R α} {e} {P : α → Hall R → Prop}
    (k : Ends X N late W code key υ ⟨g, o, x, w, t⟩ h (fun a s => P a s.1) S ({}, e, .start _)) :
    ∃ r ∈ (fixed g ((played X N late W code key υ ν w t S).serve h e)).support, P r.1.1 r.1.2 :=
  let ⟨y, hy⟩ := PMF.support_nonempty _
  ⟨_, of_point (ω := ⟨g, o, x, w, t⟩) full hy, ends_iff.1 k y hy⟩
theorem exists_clear (wide : 16 ≤ residues R.Λ) : ∃ x : (z : R.Extra ∅) → z.Val, Clear x := by
  obtain ⟨z, hz⟩ : ∃ z, ¬ SeedEngine.Meets R.node z := by
    by_contra! all
    have : Finite (IsLocalRing.ResidueField R.Λ) := .of_surjective _ IsLocalRing.residue_surjective
    have onto : Surjective fun k : Fin 15 => IsLocalRing.residue _ (R.node k) := fun y => by
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨k, hk, no⟩ := all z
      exact ⟨⟨k, hk⟩, (not_not.1 (mt (SeedEngine.Proof.Check.isUnit_sub_iff _ _).2 no)).symm⟩
    have := wide.trans (Nat.card_le_card_of_surjective _ onto)
    simp at this
  exact ⟨fun | .inl (.step ..) => (Classical.arbitrary _, 0, z) | .inl (.name _) | .inr _ => Classical.arbitrary R.Dg, fun _ _ _ => hz⟩
include b T fits hk hK
/-- Some end of the run is a pass of all preparers, also if the check folds. -/
theorem script_passes (wide : 16 ≤ R.least) {g : Fn E} (miss : Misses (c.prog X) g) (ν w t t₀) :
    ∃ r ∈ (fixed g ((played X N late W code key υ ν w t (script X c code K k o)).serve h (begin t₀))).support,
      ¬ r.1.2.split ∧ Passed C' key (Y.lot r.1.1 c.o.crew) (K r.1.1) (made Y c.o r.1.1) r.1.2 := by
  obtain ⟨x, clear⟩ := exists_clear (wide.trans T.course.ring.2.2)
  exact some_end (P := fun rid s => ¬ s.split ∧ Passed C' key (Y.lot rid c.o.crew) (K rid) (made Y c.o rid) s) (fun z => (Inner.law ν z).support_nonempty.some_mem)
    ((script_point (ω := ⟨g, _, x, w, t⟩) b T fits hk hK miss t₀).mono fun _ _ z => ⟨z.1.1, z.2 clear⟩)
end Ends

/-! ## Calls of the chain of batches -/
/-- The move may reach the chain of batches. -/
def reaching : Bytes ⊕ Act E R → Bool | .inr (.batch x) => reaches (.inr x) | _ => false
theorem calls_turn' (x : R.Turn ∅) : Prog.Calls reaching (turn E x) 0 := Calls.call_zero rfl 0
theorem calls_all {b} {f : p.Party → Player E R (Option β)} (z : ∀ j, Prog.Calls reaching (f j) 0) : Prog.Calls reaching (all b f) 0 := by
  rw [all]
  generalize (fun _ => none : p.Party → Option β) = m
  induction (Y.crew b).toList generalizing m with
  | nil => trivial
  | cons j l ih => exact zero_bind (z j) fun _ => ih _
theorem calls_serving (b K x) : Prog.Calls reaching (serving E b K k o x) 0 := by
  have one (n g m) : Prog.Calls reaching (round E (R := R) b K n g m) 0 := zero_bind (calls_turn' _) fun _ => zero_bind (calls_all fun _ => calls_turn' _) fun _ => trivial
  have many (i) : ∀ n g m, Prog.Calls reaching (rounds E (R := R) b K i n g m) 0 := by
    induction i with
    | zero => exact fun _ _ _ => zero_bind (one ..) fun _ => zero_bind (calls_turn' _) fun _ => zero_bind (calls_all fun _ => calls_turn' _) fun _ =>
        zero_bind (calls_all fun _ => calls_turn' _) fun _ => trivial
    | succ i ih => exact fun _ _ _ => zero_bind (one ..) fun _ => Calls.ite (ih ..) trivial
  exact zero_bind (calls_turn' _) fun _ => zero_bind (calls_turn' _) fun _ => zero_bind (calls_turn' _) fun _ => zero_bind (calls_all fun _ => calls_turn' _) fun _ => many ..
theorem calls_script : Prog.Calls reaching (script X c code K k o) ((c.prog X).last * (#c.o.crew + 1)) := by
  have low : Prog.Calls reaches (preparing X c) ((c.prog X).last * (#c.o.crew + 1)) :=
    zero_bind (calls_asks rfl) fun _ => zero_bind (calls_asks rfl) fun _ => zero_bind (calls_none fun _ => (calls_asks rfl).map) fun _ => zero_bind (calls_asks rfl) fun _ =>
      zero_bind (calls_none fun _ => calls_asks rfl) fun _ => zero_bind (calls_tally ..) fun _ => bind_zero (calls_rounds ..) fun _ => zero_bind (calls_tally ..) fun _ =>
        zero_bind (calls_none fun _ => (calls_asks rfl).map) fun _ => zero_bind (calls_none fun _ => calls_asks rfl) fun _ => trivial
  refine bind_zero ((Calls.via (k := 1) (fun z => ?_) low).mono (by omega)) fun _ => zero_bind (calls_serving ..) fun _ => trivial
  rw [one_mul]
  cases z <;> exact Calls.call _
theorem calls_acts {m : Q → Bool} (ports : Passes W m (reaches (Y := Y))) (x : Bytes ⊕ Act E R) (s : Hall R) :
    (acts X N late W code key υ x s).Calls (inMove m) (reaching x).toNat := by
  have cut (s : Home Y) (b) : (below (pieces C' s b) : Chain.Over R ∅ Q A _).Calls (inMove m) 0 := calls_below (calls_foldlM (fun _ _ => (calls_own _ 0).map) ..)
  have ex (z : R.Extra ∅) : (extra z : Chain.Over R ∅ Q A _).Calls (inMove m) 0 := calls_lift (calls_own _ 0)
  have tl (z : R.Tool ∅) : (tool z : Chain.Over R ∅ Q A _).Calls (inMove m) 0 := calls_own _ 0
  have ow {γ : Type} {j b} {no : γ} {f : R.Ground → Chain.Over R ∅ Q A γ} (z : ∀ G, (f G).Calls (inMove m) 0) :
      (onOwn (C' := C') key s.home s.track j b no f).Calls (inMove m) 0 := by
    unfold onOwn; split
    exacts [Calls.ite (zero_bind (cut ..) fun _ => z _) trivial, trivial]
  rcases x with z | x | x | _
  · exact (calls_below (calls_hashed ..)).map
  · have all := (calls_below (R := R) (C := ∅) (calls_turn X N late key ports υ x s.home)).map
      (f := fun r => (r.1, ({ s with home := r.2, said := telling s.home.front s.said x r.1 } : Hall R)))
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | x
    case move => cases x <;> first | exact all | trivial
    all_goals first | exact all | trivial
  · refine zero_bind ?_ fun ⟨_, _, y⟩ => by cases y; exacts [trivial, (calls_below (calls_foldlM (fun _ _ => (calls_own _ 0).map) ..).map).map]
    cases x <;> simp only [running]
    case ask => exact Calls.map (Calls.ite trivial (ex _).map)
    case fix => trivial
    case offer => exact Calls.ite (Calls.sample _ _).map trivial
    case start => exact ow fun _ => zero_bind (calls_below (calls_lift (ports.result ..))) fun _ => Calls.ite (zero_bind (ex _) fun _ => zero_bind (tl _) fun _ => trivial) trivial
    case reply =>
      refine ow fun _ => ?_
      split
      exacts [Calls.ite (zero_bind (ex _) fun _ => Calls.ite trivial (Calls.ite (zero_bind (tl _) fun _ => trivial) (zero_bind (tl _) fun _ => trivial))) trivial, trivial]
    case root =>
      refine ow fun _ => ?_
      split
      exacts [(tl _).map, trivial]
    case list =>
      refine ow fun _ => ?_
      split
      exacts [Calls.ite (tl _).map trivial, trivial]
  · trivial

/-! ## Random oracles -/
/-- A run over the random oracles in which no coin meets a node is a run under a function whose coins meet none. -/
theorem fixed_off {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} {P : G.Program} {x : RobustTools.Witness.Batch.Code E α} {g₀ : Fn E} (miss : Misses P g₀) :
    ∀ r ∈ (lawWith (oracles E) x (fun _ => none, fun _ => none)).support, ¬ Struck P r.2.1 → ∃ g, Misses P g ∧ r.1 ∈ (fixed g x).support := by
  have key (x : RobustTools.Witness.Batch.Code E α) (s : Tab (Setting.Hash.Ans G) × (E.Hash → Option G.Dg)) :
      ∀ r ∈ (lawWith (oracles E) x s).support, ((∀ z a, s.1 z = some a → r.2.1 z = some a) ∧
        ∀ z a, s.2 z = some a → r.2.2 z = some a) ∧ ∀ g : Fn E, (∀ z a, r.2.1 z = some a → g (.inl z) = a) →
          (∀ z a, r.2.2 z = some a → g (.inr z) = a) → r.1 ∈ (fixed g x).support := by
    induction x generalizing s with
    | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨fun _ _ => id, fun _ _ => id⟩, fun _ _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
    | draw l k ih =>
      intro r hr
      obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ⟨(ih b s r hr).1, fun g a a' => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b s r hr).2 g a a'⟩⟩
    | ask x k ih =>
      intro r hr
      obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨h1, h2⟩ := ih o.1 o.2 r hr
      rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      · refine ⟨⟨fun z a e => h1.1 _ _ (SeedEngine.Proof.Chain.ro_extends hy z a e), h1.2⟩, fun g a a' => ?_⟩
        show _ ∈ (fixed g (k (g (.inl x)))).support
        rw [a x _ (h1.1 _ _ (SeedEngine.Proof.Chain.ro_holds hy))]; exact h2 g a a'
      · refine ⟨⟨h1.1, fun z a e => h1.2 _ _ (SeedEngine.Proof.Chain.ro_extends hy z a e)⟩, fun g a a' => ?_⟩
        show _ ∈ (fixed g (k (g (.inr x)))).support
        rw [a' x _ (h1.2 _ _ (SeedEngine.Proof.Chain.ro_holds hy))]; exact h2 g a a'
  intro r hr no
  refine ⟨fun | .inl z => (r.2.1 z).getD (g₀ (.inl z)) | .inr z => (r.2.2 z).getD (g₀ (.inr z)), fun k d e c hit => ?_,
    (key x _ r hr).2 _ (fun z a e => by simp [e]) fun z a e => by simp [e]⟩
  cases y : r.2.1 (.chain k d e) with
  | none => exact miss k d e c (by simpa only [y, Option.getD_none] using hit)
  | some a => exact no ⟨k, d, e, a, c, y, by simpa only [y, Option.getD_some] using hit⟩
/-- What holds under each such function fails over the random oracles only if a coin meets a node. -/
theorem chance_off {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} {P : G.Program} {x : RobustTools.Witness.Batch.Code E α} {Φ : α → Prop} {n : ℕ} (fair : P.Fair)
    (wide : ∀ c, 16 ≤ residues (G.ring c).Λ) (count : x.Calls chained' n) (all : ∀ g, Misses P g → ∀ r ∈ (fixed g x).support, Φ r) :
    mean ((E.beside G.oracle).law x) (fun r => ind (¬ Φ r)) ≤ n * ∑ y, 15 / (residues (G.ring y).Λ : ℝ≥0∞) := by
  obtain ⟨g₀, miss⟩ := exists_misses (E := E) fair wide
  rw [Env.mean_law]
  refine ((mean_map ..).trans (mean_pure ..)).le.trans (le_trans (mean_ind_mono _ fun r hr no => by_contra fun z => no ?_) (struck_le fair count))
  obtain ⟨g, m, hg⟩ := fixed_off miss r hr z
  exact all g m _ hg
theorem calls_played {m : Q → Bool} (ports : Passes W m (reaches (Y := Y))) {S : Player E R α} {n} (count : Prog.Calls reaching S n) (ν w t) :
    (played X N late W code key υ ν w t S).Calls m n :=
  calls_aside (Inner.law ν) (calls_tooled w t _ ((Calls.serve (k := 1) (fun x s => (calls_acts ports x s).mono (one_mul _).ge) count _).mono (one_mul _).le))
theorem served_off {P : (F.setting ∅ C').Program} {x : Prog Q A α} {Φ : α → Prop} {n : ℕ} {m : Q → Bool} {e} (fair : P.Fair)
    (wide : ∀ y, 16 ≤ residues ((F.setting ∅ C').ring y).Λ) (calls : ∀ z e, (h z e).Calls chained' (m z).toNat) (count : x.Calls m n)
    (all : ∀ g, Misses P g → ∀ r ∈ (fixed g (x.serve h e)).support, Φ r.1) :
    mean ((E.beside (F.setting ∅ C').oracle).law (Prod.fst <$> x.serve h e)) (fun r => ind (¬ Φ r)) ≤ n * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) := by
  have outer := Calls.serve (k := 1) (o := m) (o' := chained') (h := h) (fun z e => (one_mul (m z).toNat).symm ▸ calls z e) count e
  rw [one_mul] at outer
  refine chance_off fair wide outer.map fun g miss r hr => ?_
  rw [fixed_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact all g miss y hy
theorem script_chance (b : Behind X W h) (T : Tied E R X ε) (fits : c.Fits X) (hk : KeyTest key.2)
    (hK : ∀ rid, ↑(K rid) ⊆ made Y c.o rid) (wide : 16 ≤ E.least) {m : Q → Bool} (ports : Passes W m (reaches (Y := Y)))
    (calls : ∀ z e, (h z e).Calls chained' (m z).toNat) (ν w t t₀) :
    mean ((E.beside (F.setting ∅ C').oracle).law (Prod.fst <$> (played X N late W code key υ ν w t (script X c code K k o)).serve h (begin t₀)))
      (fun r => ind (¬ Done C' key (Y.lot r.1 c.o.crew) (K r.1) (made Y c.o r.1) r.2)) ≤
      ((c.prog X).last * (#c.o.crew + 1) : ℕ) * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) :=
  have J := T.joined
  have fair : (c.prog X).Fair := ((programGood p F ∅ C' X J.frame J.rules J.fine.ok.holders.2.1.ge).1.good _ _ (parse_eq fits c.o.salt)).1.shape.fair
  served_off (Φ := fun r : F.Dg × Hall R => Done C' key (Y.lot r.1 c.o.crew) (K r.1) (made Y c.o r.1) r.2) fair (fun y => wide.trans (J.fields.2 y)) calls
    (calls_played ports (calls_script (X := X) (c := c) (code := code) (K := K) (k := k) (o := o)) ν w t) fun _ miss => script_ends b T fits hk hK miss ν w t t₀

end RobustTables.Chain.Witness.Played
