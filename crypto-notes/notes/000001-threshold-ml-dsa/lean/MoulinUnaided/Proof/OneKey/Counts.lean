import MoulinUnaided.Proof.OneKey.Board
/-! # The calls of the reduction under one key -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Join
open Common Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type} {g r v : Bool}

theorem law_or {Q : Type} {R : Q → Type} {o o₁ o₂ : Q → Bool} (h : ∀ x, o x → o₁ x ∨ o₂ x) {p : Prog Q R α} {a b : ℕ}
    (h₁ : Law.Calls o₁ p a) (h₂ : Law.Calls o₂ p b) : Law.Calls o p (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x m => ih x (h₁ x m) (h₂ x m)
  | ask x k ih =>
    have e₁ := h₁.1; have e₂ := h₂.1
    have e : (o x).toNat ≤ (o₁ x).toNat + (o₂ x).toNat := by have := h x; cases _ : o x <;> cases _ : o₁ x <;> cases _ : o₂ x <;> simp_all
    exact ⟨by omega, fun y => Law.calls_mono (ih y (h₁.2 y) (h₂.2 y)) (by omega)⟩
theorem serve_both {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c c' : Q → Bool} {o : Q' → Bool} {k k' m m' : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o (k * (c x).toNat + k' * (c' x).toNat)) {p : Prog Q R α}
    (hp : p.Calls c m) (hp' : p.Calls c' m') (s : σ) : (p.serve h s).Calls o (k * m + k' * m') := by
  simpa using Prog.Calls.serve_sum (o' := o) (Finset.univ : Finset Bool) (fun b => if b then c else c') (fun b => if b then k else k')
    (h := h) (by simpa using hh) (p := p) (m := fun b => if b then m else m') (fun b _ => by cases b <;> simpa) s
/-- Marks calls of `G` for a whole value, honest reads of a toss and openings. -/
def tossMark (g r v : Bool) : Op F ⊕ Prim Γ → Bool
  | .inr (.toss (.G (.toss ..))) | .inr (.toss (.G (.crs _))) => g | .inr (.toss (.read ..)) => r | .inr (.toss (.reveal ..)) => v | _ => false
def tossWeight (g r v : Bool) : Move F Γ → ℕ | .G (.toss ..) | .G (.crs _) => g.toNat | .reply .. => r.toNat + v.toNat | _ => 0
theorem toss_op (x : Op F) : (op x : Code F Γ _).Calls (tossMark g r v) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem toss_prim (x : Prim Γ) {n} (h : (tossMark (F := F) g r v (.inr x)).toNat ≤ n) : (prim x : Code F Γ _).Calls (tossMark g r v) n :=
  ⟨h, fun _ => trivial⟩
theorem toss_tested (i e d x tags) : (tested i e d x tags : Code F Γ _).Calls (tossMark g r v) 0 := by
  unfold tested
  exact Prog.Calls.map (calls_mapM (fun j => by exact toss_prim _ le_rfl) _)
theorem toss_hear (i d c sum tags e) : (hear i d c sum tags e : Code F Γ _).Calls (tossMark g r v) r.toNat := by
  cases e with
  | none => trivial
  | some e =>
    refine (toss_tested i e d _ _).bind_le (b := r.toNat) (fun ok => .ite (.ite ?_ (.mono ?_ (Nat.zero_le _))) trivial) (Nat.zero_add _).le
    · refine (toss_prim _ (n := r.toNat) le_rfl).bind_le (b := 0) (fun y => ?_) le_rfl
      cases y with
      | none => trivial
      | some y => exact .ite ((toss_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((toss_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem toss_emit (i) (d : Digest G) (m : Said G) : (emit i d m : Code F Γ _).Calls (tossMark g r v) v.toNat := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (tossMark g r v) 0) : Prog.Calls (tossMark g r v)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact toss_prim _ le_rfl) _) hk le_rfl
  have last {k : List Moulin.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (tossMark g r v) 0) : Prog.Calls (tossMark g r v)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact toss_prim _ le_rfl) _) hk le_rfl
  refine .ite ((toss_prim _ (n := v.toNat) le_rfl).map.bind_le (b := 0) (fun x => ?_) le_rfl) (Prog.Calls.mono ?_ (Nat.zero_le _))
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
theorem toss_wire (L W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (tossMark g r v) (tossWeight g r v x) := by
  cases x with
  | base x => exact (toss_op _).map
  | G x => cases x <;> exact (toss_prim _ le_rfl).map
  | key n i j k => exact (toss_prim _ le_rfl).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := 0) (fun l => ?_) le_rfl
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((toss_op _).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (toss_prim _ le_rfl).map trivial
  | reply k c held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := r.toNat + v.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((toss_hear ..).bind (b := v.toNat) fun y => ?_) trivial
    rcases y with _ | ⟨u, y⟩
    · trivial
    refine (toss_op _).bind_le (b := v.toNat) (fun m => ?_) (Nat.zero_add _).le
    cases m with
    | none => trivial
    | some m => exact (toss_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k u tags =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((toss_tested ..).bind_le (b := 0) (fun _ => .ite (toss_op _).map trivial) le_rfl) trivial
theorem toss_wired (L : Limits) {A : Asker F Γ α} {o : Move F Γ ⊕ Small Γ → Bool} {n} (ho : ∀ x, tossWeight g r v x ≤ (o (.inl x)).toNat)
    (hA : ∀ i, (A i).Calls o n) (x) : (wiredParts L A x).Calls (Sum.elim (tossMark g r v) fun _ => false) n := by
  refine ((Prog.Calls.serve (k := 1) (fun y w => ?_) (hA x) _).mono (one_mul n).le).map
  rcases y with y | y
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (toss_wire L _ y w)).mono
      (Nat.mul_le_mul_left _ (ho y))
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
def wholeCall {S : Parts.Shape} : Parts.Call S → Bool | .whole _ => true | _ => false
section
variable {P : Tosses.Plan} (σ : Parts.Split P.V) (σ' : Parts.Split P.U)
theorem whole_writing (s j k c u u' z) : (Tosses.writing σ σ' s j k c u u' z).Calls wholeCall 0 :=
  fun _ _ => Prog.Calls.ite ⟨le_rfl, fun _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => trivial⟩ trivial)⟩ trivial
theorem whole_steps (real x z) : (Tosses.steps σ σ' real x z).Calls wholeCall
    (match x with | .G (.toss ..) | .G (.crs _) => 1 | .read .. => 2 | _ => 0) := by
  have reads (s m) : (Tosses.reading σ σ' s m).Calls wholeCall 2 :=
    ⟨one_le_two, fun _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => trivial⟩ trivial)⟩
  rcases x with (_ | _ | _) | _ | _ | _
  · exact fun _ => trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ => trivial
  · simp only [Tosses.steps]; split
    exacts [trivial, .sample_bind fun _ => .sample_bind fun _ => whole_writing _ _ _ _ _ _ _ _ _, trivial]
  · refine .sample_bind fun y => ?_
    split
    exacts [trivial, .ite trivial (reads _ _).map, (reads _ _).map]
end
variable (L : Limits) (S : Crs (naming L G).N)
theorem whole_compiling (y : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) : (compilingParts L S y z).Calls (· matches .inr (.whole _))
    (1 * (Sum.elim (tossMark true false false) (fun _ => false) y).toNat + 2 * (Sum.elim (tossMark false true false) (fun _ => false) y).toNat) := by
  have base {γ : Type} (p : Net F γ) (m) : (toBase (Γ := Γ) p).Calls (· matches .inr (.whole _)) m := by
    unfold toBase; exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)).mono (Nat.zero_le _)
  have tabs {γ : Type} {p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ} {m} (h : p.Calls wholeCall m) :
      (toTables (R := Moulin.Engine.Move.Reply (F := F)) p).Calls (· matches .inr (.whole _)) m := by
    unfold toTables; exact (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul _).le
  rcases y with (y | y) | y
  · exact base _ _
  · cases y with
    | toss y =>
      refine Prog.Calls.map ?_
      rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _
      · cases y <;> exact tabs (whole_steps _ _ false _ _)
      all_goals try exact tabs (whole_steps _ _ _ _ _)
      rw [tossingParts]
      split
      · exact (base _ 0).bind fun _ => (base _ 0).bind (b := 0) fun _ => .sample_bind fun _ => .sample_bind fun _ => tabs (whole_writing _ _ _ _ _ _ _ _ _)
      · exact tabs (whole_steps _ _ _ _ _)
    | _ => exact base _ _
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem coin_compiling (y : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) : (compilingParts L S y z).Calls (· matches .inl (.coin ..))
    (1 * (Sum.elim (tossMark false false true) (fun _ => false) y).toNat) := by
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (· matches .coin ..) m) : (toBase (Γ := Γ) p).Calls (· matches .inl (.coin ..)) m := by
    unfold toBase; exact (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := Moulin.Engine.Move.Reply (F := F)) p).Calls (· matches .inl (.coin ..)) m := by
    unfold toTables; exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)).mono (Nat.zero_le _)
  have quiet (y : Prim Γ) (h : mark (F := F) (fun _ => false) true (.inr y) = false) : (compiling L S (.inr y : Op F ⊕ Prim Γ) z).Calls
      (· matches .coin ..) 0 := (((calls_compiling (b := fun _ => false) (t := true) L S (.inr y) z).of_le fun x => by
    cases x <;> first | exact id | exact nofun).mono (by rw [h]; rfl))
  rcases y with (y | y) | y
  · refine base (Prog.Calls.map ?_)
    cases y with
    | step c x held u y =>
      refine ⟨le_rfl, fun m => ⟨le_rfl, fun l => ?_⟩⟩
      show Prog.Calls _ (match l[c]? with | some (i, d, e) => _ | _ => _) _
      split <;> trivial
    | start => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
  · cases y with
    | toss y =>
      refine Prog.Calls.map ?_
      rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
      rw [tossingParts]
      split
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => tabs _ _⟩⟩
      · exact tabs _ _
    | _ => exact base (quiet _ rfl)
  · exact ⟨le_rfl, fun _ => trivial⟩
end MoulinUnaided.EngineWire.Join

namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open EngineWire (Limits compileParts calls_drawingParts)
open EngineWire.Join
open JoinedWhole (Want isBase translate_calls calls_compileParts)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants

def isStep {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} : Move S → Bool | .step .. => true | _ => false
/-- The simulator makes at most `b + 3` steps and looks for each step of the adversary. -/
theorem steps_looks {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
    {A : Adversary (Real P Γ) α} {b m : ℕ} (hA : ∀ w, (A w).Calls isStep m) (w) :
    (simulator b A w).Calls (· matches .step .. | .ideal _ (.inr _)) ((b + 3) * m) := by
  refine .map (.serve (fun x s => ?_) (hA _) _)
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine (looking_calls (k := 1) (m := 1) (fun _ => le_rfl) ((run_free ..).bind_le (b := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) le_rfl)).bind_le
      (b := b + 2) (fun r => ⟨by simp, fun o => ?_⟩) (by simp [isStep]; omega)
    cases o with
    | none => trivial
    | some o =>
      refine (looking_calls (k := 1) (m := 1 + b) (fun _ => le_rfl) ((Prog.Calls.call_one _).bind fun h =>
        (emitAll_calls ..).mono (List.length_take_le _ _))).bind_le (fun _ => .pure _ 0) (by simp; omega)
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [Sim.answer]
    split_ifs
    exacts [((looking_calls (k := 1) (fun _ => le_rfl) (run_free ..)).mono (by simp)).map, trivial]
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {A : Player Q T L n (Forgery τ)}
theorem lower_calls {c : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine → Bool} {d : Move (opened Q T L n).onBoard → Bool}
    (h1 : ∀ z, (c (.inl (.base (.inl (.oracle z))))).toNat ≤ (d (.oracle (.inl z))).toNat)
    (h2 : ∀ i k x, (c (.inl (.base (.inl (.step i k x))))).toNat ≤ (d (.step i k x)).toNat)
    (h3 : ∀ e y, (c (.inl (.base (.inl (.ideal e (.inr y)))))).toNat ≤ (d (.ideal e (.inr y))).toNat)
    (h4 : ∀ e y, ¬ isBase Q T.engine y → (c y).toNat ≤ (d (.ideal e (.inl (.engine y)))).toNat) {k}
    (hB : ∀ i, (simulator (τ := τ) 2 (lifted A) i).Calls d k) (i) : (lower A i).Calls c k := by
  refine ((Prog.Calls.serve (k := 1) (fun x w => ?_) (hB _) _).mono (one_mul k).le).map
  rw [one_mul]
  rcases x with (z | z) | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨h1 z, fun _ => trivial⟩
  · trivial
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h2 .., fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨h4 _ _ h, fun _ => trivial⟩]
    · trivial
  · exact ⟨h3 .., fun _ => trivial⟩
/-- Moves in the engine that `a` marks reach the network as often. -/
theorem lower_wants {a : Want Q T.engine → Bool} {k} (hA : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false a) k)
    {c : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine → Bool} (hb : ∀ x, c (.inl (.base x)) = false)
    (hc : ∀ y, (c y).toNat ≤ (a (.engine y)).toNat) (i) : (lower A i).Calls c k :=
  lower_calls (fun _ => by rw [hb]; rfl) (fun _ _ _ => by rw [hb]; rfl) (fun _ _ => by rw [hb]; rfl) (fun _ y _ => hc y)
    ((sameCalls τ _ _ _ rounds (opened Q T L n) T.suite (lifted A) 2 k).1 (fun _ => false) false a (lifted_calls (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA)) i
variable {k s m w p : ℕ} (hA : Bounded A k s m w p)
include hA
theorem lifted_steps (x) : (lifted A x).Calls isStep s :=
  lifted_calls (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.steps x
theorem lower_messages (i) : (lower A i).Calls (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) m :=
  lower_wants hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lower A i).Calls (fun y => isWhole (.engine y)) w := lower_wants hA.whole (fun _ => rfl) (fun _ => le_rfl) i
omit hA
theorem asking : Asking := fun Q Z C R T L n A k s m w p hA =>
  ⟨⟨fun i => (lower_messages hA i).of_le fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact id,
    fun i => ((lower_whole hA i).or (lower_wants (c := fun y => isSmall (.engine y)) hA.parts (fun _ => rfl) (fun _ => le_rfl) i)).of_le fun y => by
      rcases y with (_ | _ | _ | _ | _ | (_ | _ | _) | _) | _ <;> exact id, hA.caps.2⟩,
  fun x => (lifted_steps hA x).of_le fun y => by cases y <;> exact id,
  lifted_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.hashes,
  fun i k x c z => by
    rw [opened_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (JoinedWhole.acts_joined i k x c z)⟩
attribute [local irreducible] Law.Calls compileParts in
theorem counted : Counted := fun Q Z C R T L n A k s m w p hA => by
  have h1 : ∀ i, (lower A i).Calls JoinedWhole.isOracle k := lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
    ((sameCalls τ _ _ _ rounds (opened Q T L n) T.suite (lifted A) 2 k).1 (fun _ => true) false (fun _ => false) (lifted_calls (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles))
  let b : (rest Q Z C R).face.Q → Bool := Sum.elim (!Move.isOracle ·) fun _ => true
  let o : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine → Bool | .inl (.base x) => b x | _ => false
  have h2 : ∀ i, (lower A i).Calls o (5 * s) := lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
    (steps_looks (b := 2) (lifted_steps hA))
  refine ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => one_mul k ▸ calls_compileParts L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl)
      (fun i => (calls_drawingParts T.wider (fun _ _ _ _ _ _ => rfl) h1 i).law) i) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => law_or (o₁ := netMark b false)
      (o₂ := netMark (fun _ => false) true) (fun x => by cases x <;> first | exact .inl | exact .inr) ?_ ?_) i⟩
  · exact one_mul (5 * s) ▸ calls_compileParts L (k := 1) (o := o) (fun x => by cases x <;> first | exact (one_mul _).ge | exact le_rfl)
      (fun i => (calls_drawingParts T.wider (fun _ _ _ _ _ _ => rfl) h2 i).law) i
  · exact calls_compileParts L (k := 2) (fun x => by cases x <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun i => (calls_drawingParts T.wider (fun _ _ _ _ _ _ => rfl) (lower_messages hA) i).law) i
theorem draws : Draws := fun Q Z C R T L n A k s m w p hA x => by
  have ms := calls_drawingParts T.wider (fun _ _ _ _ _ _ => rfl) (lower_messages hA)
  refine ⟨rfl, ((serve_both (whole_compiling L x.2) (toss_wired L (fun y => by rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> exact le_rfl)
    (calls_drawingParts T.wider (fun _ _ _ _ _ _ => rfl) (lower_whole hA)) _)
    (toss_wired L (fun y => by rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono (b := w + 2 * m) (by omega),
    ((Prog.Calls.serve (coin_compiling L x.2) (toss_wired L (fun y => by rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono
      (one_mul m).le⟩
  · rcases y with _ | y; exacts [id, by cases y <;> exact id]
  · rcases y with y | _; exacts [by cases y <;> exact id, id]
end MoulinUnaided.OneKey
