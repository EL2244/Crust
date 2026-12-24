import Ml87.Nilas.Statement.LeakQuantum
import Ml87.Nilas.Proof.LeakTop
import Ml87.Nilas.Proof.Steps.Quantum
import Ml87.Nilas.Proof.Steps.Rows
-- A copy of `Nilas.Proof.LeakQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The reductions of the game with Leak as quantum programs, and the bound at the rows -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Leak
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Nilas.Layers Nilas.Steps Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

theorem oracle_point {x : Call P I} (h : x.isOracle) : ∃ y, x = .inl (.point y) := by
  rcases x with x | ℓ
  · cases x with
    | point y => exact ⟨y, rfl⟩
    | _ => cases h
  · cases h
def onCall {Q : Type} {R : Q → Type} (f : (x : Point I.PK P.b) → Prog Q R x.Ans) : (x : Call P I) → Prog Q R (Reply P I x)
  | .inl x => onPoint f x
  | .inr _ => pure none
theorem small_movesL : Hop.Small Call.isOracle (Reply P I) :=
  let ⟨M, h⟩ := small_moves (P := P) (I := I)
  ⟨M, fun x hx => by obtain ⟨y, rfl⟩ := oracle_point hx; exact h (.point y) rfl⟩
theorem calls_answeredL {Q : Type} {R : Q → Type} {c : Q → Bool}
    {f : (x : Point I.PK P.b ⊕ ℕ × Bytes) → Prog Q R (Two Point.Ans (fun _ => Option I.Sig) x)}
    (h1 : ∀ x, (f (.inl x)).Calls c 1) (h2 : ∀ y, (f (.inr y)).Calls c qI) (a) {x : Call P I} (hx : ¬ x.isOracle)
    (g : Seen P I) (n : ℕ) : ((host P I a x g).via f).Calls c (perMove P n qI) := by
  rcases x with x | ℓ
  · simp only [host, Common.via_map]; exact (calls_answered h1 h2 a hx g.1 n).map
  · trivial

section Playing
variable {I' Q α' C : Type} {R : Q → Type}
  (first : I' → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) (((Rho × Mat) × List I.PK) × C × Seen P I))
  (step : C → (x : Call P I) → Seen P I → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) (Reply P I x × Seen P I))
  (last : C → Output I → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) α')
def playingL : Layer ((Rho × Mat) × List I.PK) (Reply P I) (Output I) I' R α' :=
  ⟨C × Seen P I, Point I.PK P.b, Point.Ans, Point.law, first, fun x s => (fun r => (r.1, s.1, r.2)) <$> step s.1 x s.2,
    fun out s => last s.1 out⟩
theorem playing_runL (𝒜 : Adversary P I) (i : I') : (playingL first step last).run 𝒜 i =
    aside Point.law (first i >>= fun y => (𝒜 y.1).serve (step y.2.1) y.2.2 >>= fun r => last y.2.1 r.1) := by
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun y => ?_))
  exact (congrArg (Prog.bind · _) (ShortLived.Layers.serve_const step y.2.1 (𝒜 y.1) y.2.2)).trans (Law.map_bind ..)
variable {o' : Q → Bool} {f : (x : Point I.PK P.b) → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) x.Ans}
theorem shaped_playingL {c : ℕ → ℕ} {w j : ℕ} {adds : Prop} (hp : ∀ k x g, step k (.inl (.point x)) g = (·, g) <$> f x)
    (hw : ∀ x k, Weigh o' k (f x) (c k)) (h1 : ∀ i, (first i).Calls (Sum.elim o' fun _ => true) w)
    (h2 : ∀ k x g, ¬ x.isOracle → (step k x g).Calls (Sum.elim o' fun _ => true) w)
    (h3 : ∀ k out, Law.Calls (Sum.elim o' fun _ => true) (last k out) w)
    (ha : adds → Added Call.isOracle o' (fun _ : Unit => onCall (P := P) (I := I) f) j) :
    Shaped (playingL first step last) Call.isOracle o' (fun _ => ()) (fun _ : Unit => True) c w j adds := by
  refine ⟨fun _ => onCall f, fun _ => True, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => spends_of (P := fun _ => True) (h1 i).law (leaves_true _),
      fun x s hx _ => spends_of (P := fun _ => True) (h2 _ x _ hx).map.law (leaves_true _), fun out s _ => h3 _ out⟩,
    fun _ _ => trivial, ha⟩
  · obtain ⟨x, rfl⟩ := oracle_point hx
    show (fun r => (r.1, s.1, r.2)) <$> step s.1 (.inl (.point x)) s.2 = _
    rw [hp]
    exact Functor.map_map ..
  · obtain ⟨x, rfl⟩ := oracle_point hx
    exact hw x k
theorem point_playingL (hp : ∀ k x g, step k (.inl (.point x)) g = (·, g) <$> f x) (x s) :
    (playingL first step last).host (.inl (.point x)) s = (·, s) <$> f x := by
  show (fun r => (r.1, s.1, r.2)) <$> step s.1 (.inl (.point x)) s.2 = _
  rw [hp]
  exact Functor.map_map ..
/-- A layer with its routine named. -/
theorem pinnedL {T : Type} (L : Layer ((Rho × Mat) × List I.PK) (Reply P I) (Output I) I' R α')
    (data : L.σ → T) {F fits route k n c} (h : ∀ x s, L.host (.inl (.point x)) s = (·, s) <$> route (data s) x)
    (r : ∃ ans, Hop.Reduction L Call.isOracle o' F data fits ans (kinds P) k n c) : Solves P I L.ν o' F fits route k n c :=
  let ⟨ans, r⟩ := r; ⟨L.σ, L.first, L.host, L.last, data, ans, h, r⟩
theorem forwards_playingL (hp : ∀ k x g, step k (.inl (.point x)) g = (·, g) <$> f x)
    (hf : ∀ x, ∃ (y : Q ⊕ Point I.PK P.b) (e : Two R Point.Ans y = x.Ans), Sum.elim o' (fun _ => true) y = true ∧
      f x = .ask y fun r => .ret (cast e r)) : Forwards (playingL first step last) Call.isOracle o' := fun x s hx => by
  obtain ⟨x, rfl⟩ := oracle_point hx
  obtain ⟨y, e, hy, h⟩ := hf x
  refine .inr ⟨y, e, hy, ?_⟩
  show (fun r => (r.1, s.1, r.2)) <$> step s.1 (.inl (.point x)) s.2 = _
  rw [hp, h]; rfl
end Playing
theorem serve_cutL {Q σ β : Type} {R : Q → Type} (w : ℕ) (h : (x : Call P I) → σ → Prog Q R (Reply P I x × σ)) (𝒜 : Adversary P I) (i s)
    (f : Output I × σ → Prog Q R β) :
    (cut w 𝒜 i).serve h s >>= f = (𝒜 i).serve h s >>= fun r => f ({ r.1 with sigs := r.1.sigs.take w }, r.2) :=
  (congrArg (Prog.bind · f) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
theorem point_viaL {Q : Type} {R : Q → Type}
    (f : (x : Point I.PK P.b ⊕ ℕ × Bytes) → Prog Q R (Two Point.Ans (fun _ => Option I.Sig) x)) (a x) (g : Seen P I) :
    (host P I a (.inl (.point x)) g).via f = (·, g) <$> f (.inl x) := rfl

variable (P I) in
def msisFirstL (n : ℕ) (a : Rho × Mat) : Prog (Bytes ⊕ Point I.PK P.b) (Two (fun _ => Out) Point.Ans)
    (((Rho × Mat) × List I.PK) × ((Rho × Mat) × List (I.PK × I.SK)) × Seen P I) :=
  up ((fun ks => ((a, (List.ofFn ks).map (·.1)), (a, List.ofFn ks), ⟨List.ofFn ks, [], fun _ => none, 0, []⟩, [])) <$>
    each n fun _ => I.keygen)
variable (P I) in
def msisLayerL (n w : ℕ) := playingL (msisFirstL P I n) (fun c x g => (host P I c.1 x g).via (plainly P I c.2))
  fun c out => up (Layers.msisEnd w c.1 out)
theorem toMsis_eqL (n w : ℕ) (𝒜 : Adversary P I) : toMsis P I n (cut w 𝒜) = (msisLayerL P I n w).run 𝒜 := funext fun a => by
  refine Eq.trans ?_ (playing_runL ..).symm
  refine Eq.trans ?_ ((aside_up_bind ..).trans (Law.map_bind ..)).symm
  refine congrArg (Prog.bind _) (funext fun ks => ?_)
  refine (aside_bind_up ..).symm.trans (congrArg (aside _) ?_)
  exact (congrArg (Prog.bind · _) (Hop.via_serve ..)).trans (serve_cutL w ..)
theorem solves_msisL (hI : Bounded I qI) (n w : ℕ) : Solves P I Point.law (fun _ : Bytes => true)
    (fun 𝒜 => toMsis P I n (cut w 𝒜)) (fun _ : Unit => True) (fun _ x => plainly P I [] (.inl x)) 1 (perMove P n qI + 3 * w) 1 := by
  have hp (k : (Rho × Mat) × List (I.PK × I.SK)) (x) (g : Seen P I) :
      (host P I k.1 (.inl (.point x)) g).via (plainly P I k.2) = (·, g) <$> plainly P I [] (.inl x) := by
    rw [point_viaL]; cases x <;> rfl
  refine pinnedL (msisLayerL P I n w) (fun _ => ()) (point_playingL _ _ _ hp) (Shaped.reduction (c := fun k => max k 1) (adds := False) (shaped_playingL _ _ _
    (f := fun x => plainly P I [] (.inl x)) hp (fun x k => ?_) (fun a => calls_up' ?_) (fun k x g hx => ?_)
    (fun k out => (calls_up' ?_).law) False.elim) (toMsis_eqL n w) rfl ⟨uniform_point, kinds_point⟩ small_movesL (small_const _)
    (.inr (.inr ⟨forwards_playingL _ _ _ hp fun x => ?_, le_rfl⟩)))
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact (Prog.Calls.each fun _ => hI.1).map.mono (by unfold perMove; nlinarith)
  · exact (calls_answeredL (calls_plainly hI _).1 (calls_plainly hI _).2 _ hx g n).mono (by omega)
  · exact Prog.Calls.bind_le (b := 0) (calls_list (c := 3 * 1) fun s =>
      (Prog.Calls.recompute (fun _ => Prog.Calls.call_one _) _ _ s).map) (fun _ => trivial)
      (by have := List.length_take_le w out.sigs; omega)
  · cases x with
    | h y => exact ⟨.inl y, rfl, rfl, rfl⟩
    | _ => exact ⟨.inr _, rfl, rfl, rfl⟩

section Forger
variable (P I) [Inhabited I.Sig] (n p : ℕ)
def eufFirstL (pk : I.PK) : Prog ((Bytes ⊕ Bytes) ⊕ Point I.PK P.b) (Layers.Below P I)
    (((Rho × Mat) × List I.PK) × (I.PK × (Rho × Mat) × List (I.PK × I.SK)) × Seen P I) := do
  let a ← sample (unif (Rho × Mat))
  let made ← each n fun _ => I.keygen.via fun y => call (R := Layers.Below P I) (.inl (.inl y))
  let keys := List.ofFn fun i => if i.val = p then (pk, (made i).2) else made i
  pure ((a, keys.map (·.1)), (pk, a, keys), ⟨keys, [], fun _ => none, 0, []⟩, [])
def eufLayerL := playingL (eufFirstL P I n p) (fun c x g => (refusing P I p c.2.1 x g).via (byOracle P I p c.2.2)) (Layers.eufEnd P I)
variable {P I}
theorem toEuf_eqL (𝒜 : Adversary P I) : toEuf P I n p 𝒜 = (eufLayerL P I n p).run 𝒜 := funext fun pk => by
  refine Eq.trans ?_ (playing_runL ..).symm
  refine congrArg (aside _) (Eq.trans ?_ (Law.bind_assoc ..).symm)
  refine congrArg (Prog.bind _) (funext fun a => Eq.trans ?_ (Law.bind_assoc ..).symm)
  refine congrArg (Prog.bind _) (funext fun made => ?_)
  exact congrArg (Prog.bind · _) (Hop.via_serve ..)
theorem solves_eufL (hI : Bounded I qI) :
    Solves P I Point.law Sum.isLeft (toEuf P I n p) (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x))
      1 (perMove P n qI) 1 := by
  have one (keys x) : (byOracle P I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle P I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (k : I.PK × (Rho × Mat) × List (I.PK × I.SK)) (x) (g : Seen P I) :
      (refusing P I p k.2.1 (.inl (.point x)) g).via (byOracle P I p k.2.2) = (·, g) <$> byOracle P I p [] (.inl x) := by
    refine (point_viaL _ k.2.1 x g).trans ?_; cases x <;> rfl
  refine pinnedL (eufLayerL P I n p) (fun _ => ()) (point_playingL _ _ _ hp) (Shaped.reduction (c := fun k => max k 1) (adds := False) (shaped_playingL _ _ _
    (f := fun x => byOracle P I p [] (.inl x)) hp (fun x k => ?_) (fun a => ?_) (fun k x g hx => ?_)
    (fun k out => ?_) False.elim) (toEuf_eqL n p) rfl ⟨uniform_point, kinds_point⟩ small_movesL
    (small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance) fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h)
    (.inr (.inr ⟨forwards_playingL _ _ _ hp fun x => ?_, le_rfl⟩)))
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ =>
      Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1) (fun _ => trivial) (by unfold perMove; nlinarith)
  · rcases x with x | ℓ
    · cases x with
      | corrupt q =>
        unfold refusing
        dsimp only
        split
        · trivial
        · exact calls_answeredL (one _) (two _) k.2.1 hx g n
      | _ => exact calls_answeredL (one _) (two _) k.2.1 hx g n
    · trivial
  · exact ⟨by unfold perMove; simp; omega, fun _ => trivial⟩
  · cases x with
    | h y => exact ⟨.inl (.inl y), rfl, rfl, rfl⟩
    | _ => exact ⟨.inr _, rfl, rfl, rfl⟩
end Forger

/-! ## The lattice solvers -/
theorem above_coreC (hI : Bounded I qI) (n U u : ℕ) : ShapedAbove (coreLayerC P I n U u) Move.isOracle ShortLived.Move.isHash
    (fun s => (s.2.shareCells, s.2.nonceCells))
    (fun t : Layers.Cells P => {x | t.1 x ≠ none}.encard + {x | t.2 x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ))
    (fun k => max k 2) (perMove P n qI) 1 2 True := by
  have steps {c kH kP kM w} (m : LowMarks (P := P) (I := I) c kH kP kM) (h1 : n * (kH * qI) ≤ w)
      (h2 : coreCost P.T qI kH kP kM ≤ w) : (coreLayerC P I n U u).Steps Move.isOracle c (fun s => Steps.Kept U s.2) w :=
    ⟨fun a => spends_of (P := fun y : _ × (Rho × Mat) × Desk P I => Steps.Kept U y.2.2) ((calls_coreFirstC m hI n U u a).mono h1).law
      (leaves_seq _ fun _ => leaves_pure ⟨fun _ _ h => (nomatch h), fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩),
      (steps_core hI n U u m h1 h2).host, fun _ _ _ => trivial⟩
  exact ⟨fun t => onPoint (answerG P I (deskOf t)), fun s => Steps.Kept U s.2,
    ⟨(reads_core (P := P) (I := I) n U u).host, (reads_core (P := P) (I := I) n U u).weigh⟩,
    steps (.all _) (by unfold perMove; nlinarith) (by unfold perMove coreCost; nlinarith [Nat.zero_le (n * qI)]),
    steps lowMarks_msg (by simp) (by simp [coreCost]), fun _ hs => hs.small,
    fun _ => ⟨coded_core, fun y hy => by
      cases y with
      | hash y => exact ⟨.point (.h y), rfl, rfl⟩
      | _ => cases hy⟩⟩
/-- The list of runs that stand below is no longer than the count of runs, which stays at most `U`. -/
def Short (U : ℕ) (s : Kept P I) : Prop := s.2.length ≤ s.1.next ∧ s.1.next ≤ U
theorem next_onKept {a} {x : Move P I} (hx : x.isOffer = false) (s : Kept P I) :
    Leaves (fun r => r.2.1.next = s.1.next ∧ r.2.2 = s.2) (onKept P I a x s) := by
  refine Leaves.map _ (Nilas.leaves_via (Nilas.leaves_via (X := fun r => r.2.next = s.1.next) ?_ _) _ |>.mono fun r h => ⟨h, rfl⟩)
  have onr {β : Type} (ℓ) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b β)) :
      Leaves (fun r => r.2.next = s.1.next) (onRun P I ℓ s.1 f) :=
    (leaves_onRun (X := fun _ _ => True) ℓ s.1 fun _ => Hop.leaves_true _).mono fun y hy => by
      rcases hy with rfl | ⟨_, _, -, -, -, e⟩
      · rfl
      · rw [e]
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => rfl
  | offer => cases hx
  | «open» => exact onr ..
  | commit => exact leaves_seq _ fun _ => leaves_seq _ fun _ => onr ..
  | finish =>
    refine Leaves.bind (onr ..) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | reveal => refine Leaves.bind (onr ..) fun y hy => leaves_pure ?_; dsimp only; split <;> exact hy
  | answer => exact onr ..
  | other =>
    simp only [Nilas.host]; split
    · exact leaves_ite (fun _ => Hop.leaves_map _ fun _ => rfl) fun _ => rfl
    · rfl
  | corrupt => simp only [Nilas.host]; split <;> rfl
theorem short_takeOver {n U pick} {s : Kept P I} (h : Short U s) : Leaves (Short U) (takeOver P I n pick s) := by
  have k (l : List (ℕ × ℕ)) (g : State P I) : Leaves (fun g' => g'.next = g.next) (l.foldlM (fun (g : State P I) e => (do
      let r ← call (Move.corrupt (n * (e.1 + 1) + e.2))
      pure { g with runs := update g.runs e.1 ((r.bind (·.2.head?)).map fun r => { r with p := e.2 }) } : Below P I _)) g) := by
    induction l generalizing g with
    | nil => rfl
    | cons e l ih => 
      rw [List.foldlM_cons]
      exact Leaves.bind (P := fun g' : State P I => g'.next = g.next) (fun r => rfl) fun g' e => (ih g').mono fun _ h => h.trans e
  refine Leaves.bind (k _ _) fun g e => ?_
  exact ⟨(List.length_filter_le _ _).trans (h.1.trans e.ge), e ▸ h.2⟩
theorem short_relay {n U a} (x : Call P I) {s : Kept P I} (h : Short U s) : Leaves (fun r => Short U r.2) (relay P I n U a x s) := by
  have kept {x : Move P I} (hx : x.isOffer = false) {s : Kept P I} (h : Short U s) :
      Leaves (fun r => Short U r.2) (onKept P I a x s) := (next_onKept hx s).mono fun r e => by
    unfold Short; rw [e.1, e.2]; exact h
  have run (ℓ) (x : Move P I) (hx : x.isOffer = false) : Leaves (fun r => Short U r.2) (toRun P I a ℓ x s) :=
    leaves_ite (fun _ => kept hx h) fun _ => Hop.leaves_map _ fun _ => h
  rcases x with x | ℓ
  swap
  · exact Leaves.map _ (short_takeOver h)
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => h
  | offer p L i =>
    refine leaves_ite (fun c => leaves_seq _ fun y => ?_) fun _ => h
    cases y
    · exact h
    · exact ⟨Nat.succ_le_succ h.1, c.2.2⟩
  | other p ctx M => exact kept (x := .other p ctx M) rfl h
  | corrupt p => exact Leaves.bind (short_takeOver h) fun _ h => kept (x := .corrupt p) rfl h
  | «open» ℓ S ds salt sum τ => exact run ℓ (.open ℓ S ds salt sum τ) rfl
  | commit ℓ => exact run ℓ (.commit ℓ) rfl
  | finish ℓ ops => exact run ℓ (.finish ℓ ops) rfl
  | reveal ℓ k salt ds sum ctx M => exact run ℓ (.reveal ℓ k salt ds sum ctx M) rfl
  | answer ℓ k ops => exact run ℓ (.answer ℓ k ops) rfl
theorem calls_left' {Q Z α : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} {b : Z → Bool} {p : Prog Q R α} {k : ℕ}
    (h : p.Calls c k) : (Split.left p : Prog (Q ⊕ Z) (Two R V) α).Calls (Sum.elim c b) k := by
  induction p generalizing k with
  | ret x => trivial
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem above_spread (hI : Bounded I qI) (n U : ℕ) : ShapedAbove (spreadLayer P I n U) Call.isOracle Move.isOracle
    (fun _ => ()) (fun _ : Unit => True) id (P.T + 5 + qI) (U + n + 1) 2 True := by
  have fst (i) : Leaves (fun y => Short U y.2.2) ((spreadLayer P I n U).first i) :=
    Nilas.leaves_via (Hop.leaves_map _ fun _ => ⟨le_rfl, Nat.zero_le _⟩) _
  have hst (x s) (h : Short U s.2) : Leaves (fun y => Short U y.2.2) ((spreadLayer P I n U).host x s) :=
    Nilas.leaves_via (Hop.leaves_bind (short_relay x h) fun r hr => by exact hr) _
  refine ⟨fun _ => onCall fun x => call (R := Two Move.Reply Nothing) (.inl (.point x)), fun s => Short U s.2,
    ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => spends_of (calls_left' ((calls_fetch (k := 0) (fun _ => le_rfl) _).mono (by omega)).map).law (fst i),
      fun x s hx h => spends_of (calls_left' (relay_oracles hI hx s.2).map).law (hst x s h), fun _ _ _ => trivial⟩,
    ⟨fun i => spends_of (calls_left' ((calls_fetch (k := 1) (fun _ => Bool.toNat_le _) _).mono (by omega)).map).law (fst i),
      fun x s hx h => spends_of (calls_left' (Prog.Calls.map ?_)).law (hst x s h), fun _ _ _ => trivial⟩,
    fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun e => e.elim, fun _ e => e.elim, fun _ x hx => ?_⟩, fun y hy => ⟨.inl y, hy, rfl⟩⟩⟩
  · obtain ⟨x, rfl⟩ := oracle_point hx; rfl
  · obtain ⟨x, rfl⟩ := oracle_point hx; exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · have q (x s') := quiet_onKept (a := s.1) (o := fun x : Move P I => !x.isOracle) (fun _ => rfl) x s'
    have t (pick) : (takeOver P I n pick s.2).Calls (fun x => !x.isOracle) U :=
      (calls_takeOver (k := 1) (fun _ => Bool.toNat_le _) pick s.2).mono
        (by have := List.length_filter_le pick s.2.2; have := h.1; have := h.2; omega)
    rcases x with x | ℓ
    swap
    · exact ((t _).mono (by omega)).map
    cases x with
    | point x => exact (hx rfl).elim
    | offer p L i => exact calls_relayOffer fun _ => (Bool.toNat_le _).trans (by omega)
    | other p ctx M => exact (q ..).mono (Nat.zero_le _)
    | corrupt p => exact Prog.Calls.bind_le (t _) (fun _ => q ..) (by omega)
    | _ => exact calls_toRun ((q ..).mono (Nat.zero_le _)) ((Bool.toNat_le _).trans (by omega))
  · obtain ⟨x, rfl⟩ := oracle_point hx; exact .inl ⟨.point x, id, rfl, rfl, fun _ => rfl⟩
theorem solves_latticeL (hI : Bounded I qI) (n U u : ℕ) {α' : Type} [Nonempty α'] {fix : (Rho × Mat) × Vec 8 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 8 Fq → Bytes × List Sig → Sim → Prg α'}
    {F : ShortLived.Adversary (signer P) → (Rho × Mat) × Vec 8 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer (signer P) Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Solves P I (laws (V₀ := Nothing) (fun e => e.elim) (laws Priv.law fun e => e.elim)) (fun _ : Bytes => true)
      (fun 𝒜 => F (toCore P I n U u 𝒜)) (fun t : Unit × Tables P => Nilas.Small P U t.2)
      (fun t x => right (fromTables P I t.2 x)) 2 (perMoveL P n U qI k) 3 := by
  have s₀ := (Shaped.comp one_le_two (above_coreC hI n U u)
    (shaped (signer P) Prod.fst fix fin (c := id) (fun _ => le_rfl) one_le_two True h2 hf hl)).mono
    (w' := perMove P n qI + 2 * k) (fits' := Nilas.Small P U) (by simp) fun _ h => h
  have s := (Shaped.comp one_le_two (above_spread hI n U) s₀).mono (w' := perMoveL P n U qI k)
    (fits' := fun t : Unit × Tables P => Nilas.Small P U t.2) (by simp [perMoveL, Nat.mul_comm]) fun _ h => h.2
  have pin (x) (t : ((coreLayerC P I n U u).comp (simLayer (signer P) Prod.fst fix fin)).σ) :
      ((coreLayerC P I n U u).comp (simLayer (signer P) Prod.fst fix fin)).host (.point x) t =
        (·, t) <$> fromTables P I ((t.1.2.shareCells, t.1.2.nonceCells), t.2.2.table) x := by
    obtain ⟨⟨a, d⟩, c, st⟩ := t
    cases x with
    | h y =>
      dsimp only [Layer.comp, Law.nest, coreLayerC, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ ((Common.serve_map ..).trans
        (congrArg _ (Common.serve_call ..)))))).trans ?_
      dsimp only [Layer.inner, simLayer, simStep, look]
      cases st.table y <;> rfl
    | share h i op =>
      dsimp only [Layer.comp, Law.nest, coreLayerC, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      cases d.shareCells (h, i, op) <;> rfl
    | nonce h i op =>
      dsimp only [Layer.comp, Law.nest, coreLayerC, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      cases d.nonceCells (h, i, op) <;> rfl
    | _ => rfl
  refine pinnedL ((spreadLayer P I n U).comp ((coreLayerC P I n U u).comp (simLayer (signer P) Prod.fst fix fin))) _
    (fun x t => ?_) (s.reduction (fun 𝒜 => ?_) rfl ⟨fun z => ?_, fun z => ?_⟩ small_movesL (small_const _)
      (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩)))
  · have r {β γ : Type} (f : β → γ) (p : Prog (Bytes ⊕ Priv I.PK P.b ⊕ Empty) (Two (fun _ => Out) (Two Priv.Ans Nothing)) β) :
        (right (f <$> p) : Prog (Bytes ⊕ Empty ⊕ Priv I.PK P.b ⊕ Empty) (Two (fun _ => Out) (Two Nothing (Two Priv.Ans Nothing))) γ) =
          f <$> right p := by
      induction p with
      | ret x => rfl
      | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
      | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
    show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (((coreLayerC P I n U u).comp
      (simLayer (signer P) Prod.fst fix fin)).host (.point x) t.2)) (fun r => Prog.ret ((r.1, t.1), r.2)) = _
    rw [pin]
    refine (congrArg (fun p => _ <$> Prog.bind p _) (r _ _)).trans ?_
    exact (congrArg _ (Law.map_bind ..)).trans (Functor.map_map ..)
  · rw [hF, toCore, toCore_eqC, spread_eq, composes, composes]
  · rcases z with z | z | z
    exacts [z.elim, uniform_priv z, z.elim]
  · rcases z with z | z | z
    exacts [z.elim, kinds_priv z, z.elim]
theorem solvers_all : Solvers := fun P I _ W n U w qI hI =>
  ⟨fun a keys x s hx => by
      obtain ⟨y, rfl⟩ := oracle_point hx
      exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
    fun 𝒜 h => ⟨funext fun i => map_fixed (leaves_weaken (h i) fun r hr => by rw [List.take_of_length_le hr]),
      fun u => cut_eq w _ (leaves_toCoreC n U u fun i => leaves_seq _ fun _ => Leaves.map _ (Split.leaves_served (h _) _ _))⟩,
    fun p => solves_eufL n p hI, solves_msisL hI n w, fun u =>
    ⟨solves_latticeL hI n U u (by omega) (toKey_eq W w) (fun i => (calls_keyFix W i).mono (by simp; omega)) fun i out st =>
      (calls_keyEnd w i out st).mono (by omega),
    solves_latticeL hI n U u (by omega) (toSis_eq W w) (fun i => (calls_sisFix W i).mono (by simp; omega)) fun i out st =>
      (calls_sisEnd w i out st).mono (by omega)⟩⟩
theorem boundQuantum_all : BoundQuantum := fun P I _ W eS μ n qS U w qI q d k 𝒜 fit hI moves caps =>
  boundRules_all P I W eS μ n qS U w qI 𝒜.shadow _ fit hI moves ((rulesMeet _ _ _ _ _).2 𝒜 q d k caps)

/-! ## The rows -/
open ShortLived.Rows Nilas.Rows Finset Real in
theorem sum_rowL {w : Row} (hw : w ∈ rows) (T L n U : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)) {x e : ℝ} (h : x ≤ e) :
    ∑ u ∈ range U, (x + latticeAt (rowParams w T) (stock L) w.widths (1 / 2 ^ 77) n U u 𝒜) ≤
      1.004 * lattice w T L n U 𝒜 + U * e := sum_le _ _ _ fun u => by
  have := lattice_row hw T (World.rom.mlwe87 (toKey w.widths (toCore _ _ n U u 𝒜)))
    (stmsis_nonneg (toSis w.widths (toCore _ _ n U u 𝒜)))
  unfold latticeAt
  linarith
open ShortLived.Rows Nilas.Rows Finset Real in
theorem atRows_all : AtRows := by
  intro w hw T L n q₀ qS₀ U m 𝒜 hA hq hN hU
  have b := bound_all _ _ _ _ _ n q₀ qS₀ U m _ 𝒜 (fit hw T) (stock_bounded L) hA hq
  simp only [classicalSide] at b
  generalize q₀ + extra (rowParams w T) qS₀ (2 * L + 4) = q at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ calls (rowParams w T) n q qS m (2 * L + 4) := by unfold calls; nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set N := calls (rowParams w T) n q qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  have c1 := cap_row hw T
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm.trans hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : handles (rowParams w T) U ≤ 2 ^ 40 * 3964 := by linarith
  have e1 : (N * (2 * N + handles (rowParams w T) U) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 512 := by gcongr
  have e2 : (handles (rowParams w T) U * (N + handles (rowParams w T) U) / 2 ^ 384 : ℝ) ≤
      2 ^ 40 * 3964 * (2 ^ 128 + 2 ^ 40 * 3964) / 2 ^ 384 := by gcongr
  have e3 : ((rowParams w T).cap * (N + 4 * (rowParams w T).cap + 8 * m + 4) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (3963 * (2 ^ 128 + 4 * 3963 + 8 * 2 ^ 128 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := sum_rowL hw T L n U 𝒜 e3
  linarith
open ShortLived.Rows Nilas.Rows Finset Real in
theorem atRowsQuantum_all : AtRowsQuantum := by
  intro w hw T L n q d h qS₀ U m N 𝒜 caps hA hN hd hU hN'
  have b := boundQuantum_all _ _ _ _ _ n qS₀ U m _ q d h 𝒜 (fit hw T) (stock_bounded L) hA caps
  simp only [rulesSide] at b
  generalize extra (rowParams w T) qS₀ (2 * L + 4) = e at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ own (rowParams w T) n qS m (2 * L + 4) ∧ 40 ≤ own (rowParams w T) n qS m (2 * L + 4) := by
    unfold own; constructor <;> nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set o := own (rowParams w T) n qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  set H := handles (rowParams w T) U
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + (o + e) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have hN₁ : q + h + (o + 1 * e) ≤ N := by omega
  have g1 := factor_le (d := d) hN₁
  have g2 := collide_le hN₁ hd
  have g3 : (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 3964 / 2 ^ 384)) :=
    (hideX_sq hN₁ (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 (o + 1 * e) (H / 2 ^ 384) ≤ N * (U * 3964 / 2 ^ 384) :=
    (hideE_le hN₁ (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 3964) / 2 ^ 512 := by gcongr
  have g6 : (((Rules.quantum q d h).under id e).under (fun k => max k 2) o).set 1 (4 * (rowParams w T).cap + 8 * m + 4) (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      push_cast
      rw [show max (1 : ℝ) 2 = 2 from max_eq_right one_le_two]
      linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (3963 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 3964 * (N * 3964) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have s := sum_rowL hw T L n U 𝒜.shadow g6
  have p : 0 ≤ lattice w T L n U 𝒜.shadow := sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
  refine b.trans ((add_le_add le_rfl (root_le (y := 1.004 * lattice w T L n U 𝒜.shadow + U * (2 * (1 / 2 ^ 361)) +
    N * (U * 3964 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 3964) / 2 ^ 512) (add_le_add (add_le_add (add_le_add s g4) g1) g5) (by positivity) g3')).trans ?_)
  have k : ((Rules.quantum q d h).under id e).collide 1 o (1 / 2 ^ 512) = (Rules.quantum q d h).collide 1 (o + 1 * e) (1 / 2 ^ 512) := rfl
  linarith
end Nilas.Leak
