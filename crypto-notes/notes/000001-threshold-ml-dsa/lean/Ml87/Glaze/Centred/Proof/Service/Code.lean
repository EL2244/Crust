import Ml87.Glaze.Centred.Proof.Service.Rules
-- A copy of `Glaze.Centred.Proof.Service.Code` at the constants of ML-DSA-87.
/-! # One step of a party: its uses of the primitives, and the coins that it opens -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {α : Type} {D : Draws Γ.Δ Γ.R} {own binds : Prop}

/-- Marks the uses of the primitives that `κ` marks, among the operations of a run. -/
def marks (κ : Crypt Γ π → Bool) : Op₅ π Γ → Bool | .crypt x => κ x | _ => false
/-- The same among the calls that answer them. An enrolment is marked too. -/
def uses (κ : Crypt Γ π → Bool) : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π → Bool | .inr x => κ x | .inl (.inr (.enrol ..)) => true | _ => false
/-- The command starts key generation. -/
def Starts : Command (types₅ Γ) ⊕ In₅ π Γ → Prop | .inl (.keygen ..) => True | _ => False
/-- The party opens its coin. -/
def Opens : Said₅ π Γ → Prop | .two .. => True | _ => False
/-- Prices of a signature, a decapsulation and an opened coin, a reserve for the first rounds from a run number on, and the price of a commitment. -/
structure Fee where (a b d : ℕ) (ψ : ℕ → ℕ) (c : ℕ)
def Fee.start (F : Fee) (Γ : Setting) : ℕ := F.a + ((Γ.ρ.N - 1) * F.b + F.d) + F.c
/-- What a run may still spend. -/
def Fee.run (F : Fee) (r : Option (Run π Γ.ρ)) : ℕ := 
  r.elim 0 fun r => F.a + (if r.round = 2 then (Γ.ρ.N - 1) * F.b + F.d else 0) + if r.round ≤ 3 then F.c else 0
def Fee.said (F : Fee) (y : Said₅ π Γ) : ℕ := if Opens y then F.d else 0
/-- The prices cover the marks, on the listed keys. -/
structure Fee.Pays (F : Fee) (κ : Crypt Γ π → Bool) (keys : Listed Γ π) : Prop where
  verify : ∀ l m s, κ (.verify l (keys l).1 m s) = false
  sign : ∀ m, (κ (.sign m)).toNat ≤ F.a
  decaps : ∀ c, (κ (.decaps c)).toNat ≤ F.b
  encaps : ∀ k, ∑ j, (κ (.encaps k j (keys j).2)).toNat + F.ψ (k + 1) ≤ F.ψ k

/-- The same for marks on operations, apart from the first round. -/
structure Fee.Meets (F : Fee) (μ : Op₅ π Γ → Bool) (keys : Listed Γ π) : Prop where
  quiet : ∀ x, (x matches .crypt _ | .toss | .commit _) = false → μ x = false
  verify : ∀ l m s, μ (.crypt (.verify l (keys l).1 m s)) = false
  sign : ∀ m, (μ (.crypt (.sign m))).toNat ≤ F.a
  decaps : ∀ c, (μ (.crypt (.decaps c))).toNat ≤ F.b
  commit : ∀ r, (μ (.commit r)).toNat ≤ F.c
/-- The marks in the first round. -/
def opener (μ : Op₅ π Γ → Bool) (keys : Listed Γ π) (k : ℕ) : ℕ := (μ .toss).toNat + ∑ j, (μ (.crypt (.encaps k j (keys j).2))).toNat

variable {κ : Crypt Γ π → Bool} {μ : Op₅ π Γ → Bool} {F : Fee} {keys : Listed Γ π} (i : Party Γ.ρ)
theorem op_calls (x : Op₅ π Γ) {n} (h : (μ x).toNat ≤ n) : (op₅ x).Calls μ n := (Prog.Calls.call _).mono h
theorem Fee.Meets.op (h : F.Meets μ keys) (x : Op₅ π Γ) (e : (x matches .crypt _ | .toss | .commit _) = false := by rfl) {n} : (op₅ x).Calls μ n :=
  Prog.Calls.call_zero (h.quiet x e) n
theorem Fee.Meets.hash (h : F.Meets μ keys) (z : Ora₅ π Γ.ρ) {n} : (hashed z).Calls μ n := h.op _
theorem others_calls {β : Type} {d : β} {f : Party Γ.ρ → Code₅ π Γ β} {c : Party Γ.ρ → ℕ} (h : ∀ j, (f j).Calls μ (c j)) :
    (others i d f).Calls μ (∑ j ∈ univ.erase i, c j) := by
  rw [← univ_inter (univ.erase i), ← sum_ite_mem]
  refine each_sum fun j => ?_
  split
  exacts [h j, trivial]
theorem others₀ {β : Type} {d : β} {f : Party Γ.ρ → Code₅ π Γ β} (h : ∀ j, (f j).Calls μ 0) : (others i d f).Calls μ 0 :=
  each₀ fun j => .ite (h j) trivial
theorem run_le (r : Option (Run π Γ.ρ)) : F.run r ≤ F.start Γ := by
  cases r
  · exact Nat.zero_le _
  · simp only [Fee.run, Fee.start, Option.elim]; split_ifs <;> omega

theorem advance_owes (h : F.Meets μ keys) (r : Run π Γ.ρ) (f : Folder) (y : In₅ π Γ) : Owes μ (advance i own binds r f y) (F.run (some r))
    fun y m => y.2.2.count = f.count ∧ F.run y.2.1 + F.said y.1 ≤ m := by
  have stop {n} : Owes μ (pure (.quiet, none, f) : Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder)) n
      fun y m => y.2.2.count = f.count ∧ F.run y.2.1 + F.said y.1 ≤ m := .ret (m := 0) ⟨rfl, by simp [Fee.run, Fee.said, Opens]⟩ (Nat.zero_le _)
  have top : F.a ≤ F.run (some r) := by simp only [Fee.run, Option.elim]; omega
  cases y with
  | two cms parcels =>
    refine .branch (fun e => .after (∑ _j ∈ univ.erase i, F.b) (F.a + F.c + F.d) ?_ (others_calls i fun j => ?_) fun got => .branch (fun _ =>
      .free (h.hash _) fun sid => .free (each₀ fun _ => h.hash _) fun roots => .free (others₀ i fun j => elim₀ trivial fun _ => h.hash _) fun same =>
      .free (h.op _) fun c => .ret ⟨rfl, ?_⟩ le_rfl) fun _ => stop) fun _ => stop
    · simp [Fee.run, e.1]; omega
    · exact (op_calls _ (h.decaps _)).bind_le (b := 0) (fun _ => bind₀ (h.hash _) fun _ => .ite (h.hash _).map trivial) le_rfl
    · simp [Fee.run, Fee.said, Opens]
  | three coins same =>
    refine .branch (fun e => .free (each₀ fun _ => h.hash _) fun d => .free (others₀ i fun j => elim₀ trivial fun _ => (h.hash _).map) fun _ =>
      .branch (fun _ => .free (h.hash _) fun ⟨rho, salt⟩ => .free (h.hash _) fun A => .free (h.op _) fun ok => .branch (fun _ =>
      .after F.c F.a ?_ (op_calls _ (h.commit _)) fun com => .free (others₀ i fun j => h.op _) fun agree => .ret ⟨rfl, ?_⟩ le_rfl) fun _ => stop)
      fun _ => stop) fun _ => stop
    · simp [Fee.run, e]; omega
    · simp [Fee.run, Fee.said, Opens]
  | four coms agree =>
    refine .branch (fun _ => .free (others₀ i fun j => h.op _) fun e => .branch (fun _ => .free (h.op _) fun o => .ret ⟨rfl, ?_⟩ top) fun _ => stop)
      fun _ => stop
    simp [Fee.run, Fee.said, Opens]
  | five ops =>
    refine .branch (fun _ => .free (each₀ fun _ => h.hash _) fun d => ?_) fun _ => stop
    split
    · refine .free (h.hash _) fun _ => .free (h.hash _) fun kid => .free (h.op _) fun _ =>
        .after F.a 0 top (op_calls _ (h.sign _)) fun _ => .ret ⟨rfl, ?_⟩ le_rfl
      simp [Fee.run, Fee.said, Opens]
    · exact stop
  | _ => exact stop
theorem parcels_calls (h : F.Meets μ keys) (k : ℕ) (cm s) : (others i none fun j => do
    let e ← op₅ (.crypt (.encaps k j (keys j).2)); let box := Box.only i j (s + (← hashed (.pad i j cm e)))
    pure (some (e, (⟨e.1, box, ← hashed (.tag i j cm e box)⟩ : Parcel π Γ.ρ)))).Calls μ (∑ j, (μ (.crypt (.encaps k j (keys j).2))).toNat) :=
  .mono (others_calls i fun _ => (op_calls _ le_rfl).bind_le (b := 0) (fun _ => bind₀ (h.hash _) fun _ => bind₀ (h.hash _) fun _ => .pure _ _) le_rfl)
    (sum_le_sum_of_subset (erase_subset i _))
theorem first_owes (h : F.Meets μ keys) (k n : ℕ) : Owes μ (first i keys k) (opener μ keys k + n) fun y m => ¬ Opens y.1 ∧ m = n :=
  .after _ _ (Nat.add_assoc ..).ge (op_calls _ le_rfl) fun _ => .free (Prog.Calls.sample _ _) fun _ => .after _ n le_rfl (parcels_calls i h ..)
    fun _ => .ret ⟨id, rfl⟩ le_rfl
/-- A step reads the description first. -/
theorem control_owes (x : Command (types₅ Γ) ⊕ In₅ π Γ) (r : Option (Run π Γ.ρ)) (f : Folder) :
    ∃ body, control₅ i own binds x r f = op₅ .describe >>= body ∧ ∀ keys μ (F : Fee), F.Meets μ keys →
      (Starts x → opener μ keys f.count + F.ψ (f.count + 1) ≤ F.ψ f.count) →
      Owes μ (body keys) (F.run r + F.ψ f.count + if Starts x then F.start Γ else 0) fun y m => F.run y.2.1 + F.ψ y.2.2.count + F.said y.1 ≤ m := by
  refine ⟨_, rfl, fun keys μ F h first => ?_⟩
  have still {y : Said₅ π Γ} (o : ¬ Opens y) {f' : Folder} (e : f'.count = f.count) {k} :
      F.run r + F.ψ f'.count + F.said y ≤ F.run r + F.ψ f.count + k := by simp [Fee.said, o, e]
  have quiet {k} : Owes μ (pure (.quiet, r, f) : Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder)) (F.run r + F.ψ f.count + k)
      fun y m => F.run y.2.1 + F.ψ y.2.2.count + F.said y.1 ≤ m := .ret (still id rfl) le_rfl
  have inner (kid y) {k} : Owes μ (if kid ∈ f.loaded then (fun o => (.inner o, r, f)) <$> op₅ (.session kid y) else pure (.quiet, r, f) :
      Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder)) (F.run r + F.ψ f.count + k) fun y m => F.run y.2.1 + F.ψ y.2.2.count + F.said y.1 ≤ m :=
    .branch (fun _ => .mapped (h.op _) le_rfl fun _ => still id rfl) fun _ => quiet
  have next (y) {k} : Owes μ (r.elim (pure (.quiet, none, f)) (advance i own binds · f y)) (F.run r + F.ψ f.count + k)
      fun y m => F.run y.2.1 + F.ψ y.2.2.count + F.said y.1 ≤ m := by
    cases r with
    | none => exact quiet
    | some r => exact (advance_owes i h r f y).frame (k := F.ψ f.count) (Nat.le_add_right _ _) fun y m e => ⟨_, le_rfl, by rw [e.1]; omega⟩
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | ⟨kid, sigs⟩ | _)
  · have := first trivial
    refine .branch (fun _ => ((first_owes i h f.count (F.start Γ + F.ψ (f.count + 1))).mono ?_).map fun y m e => ?_) fun _ => .ret ?_ le_rfl
    · split
      · omega
      next n => exact (n trivial).elim
    · have := run_le (F := F) y.2
      simp only [Fee.said, e.1, e.2, if_false]; omega
    · simp [Fee.run, Fee.said, Opens]; omega
  · exact quiet
  · exact inner ..
  · exact quiet
  · exact quiet
  iterate 4 exact next _
  · show Owes _ ((f.stored kid).elim _ _) _ _
    cases f.stored kid
    · exact quiet
    · exact .free (each₀ fun l => op_calls _ (by simp [h.verify])) fun ok => .branch (fun _ => .free (h.op _) fun _ => .ret (still id rfl) le_rfl) fun _ => quiet
  · exact inner ..

variable (test : ℕ → Pair → Prop)
theorem ora₀ (z : Hash₅ Γ π) {n} : (ora₅ z).Calls (uses κ) n := Prog.Calls.call_zero rfl n
theorem operate_calls (run : ℕ) (x : Op₅ π Γ) (s : Secrets Γ.ρ × Stored D) : (operate₅ i test run x s).Calls (uses κ) (marks κ x).toNat := by
  cases x with
  | ora z => exact (ora₀ _).map
  | crypt x => exact (Prog.Calls.call _).map
  | describe => exact (Prog.Calls.call_zero rfl _).map
  | toss => exact fun _ => (ora₀ _).map
  | draw r =>
    refine bind₀ (across₀ fun _ => ?_) fun _ => bind₀ (across₀ fun _ => ?_) fun _ => trivial
    · exact .ite trivial (bind₀ (ora₀ _) fun _ => ora₀ _)
    · exact .ite trivial (bind₀ (ora₀ _) fun _ => (ora₀ _).map)
  | commit r =>
    refine .sample_bind fun _ => bind₀ (each₀ fun _ => ?_) fun _ => .sample_bind fun _ => (ora₀ _).map
    exact .ite (.ite (.pure _ _) (ora₀ _)) (.pure _ _)
  | agree r j out => exact (ora₀ _).map
  | store r kid k u => exact bind₀ (each₀ fun _ => ora₀ _) fun _ => trivial
  | session kid y => exact elim₀ trivial fun _ => (via₀ (fun | .inl _ => ora₀ _ | .inr _ => Prog.Calls.call_zero rfl _) _).map
  | _ => trivial

variable (π D) in
/-- The state of a party beside its two secret keys. -/
abbrev Kept := (ℕ → Option (Run π Γ.ρ) × Secrets Γ.ρ) × Folder × Stored D
variable (own binds) in
/-- One step of party `i`. -/
def wired (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (s : Kept π D) : Calls₅ π Γ ((Said₅ π Γ × List (Note (types₅ Γ))) × Kept π D) :=
  (fun r => ((r.1.1, match r.1.1 with | .loaded k => [.key k] | _ => []), update s.1 run (r.1.2.1, r.2.1), r.1.2.2, r.2.2)) <$>
    (control₅ i own binds x (s.1 run).1 s.2.1).serve (operate₅ i test run) ((s.1 run).2, s.2.2)
/-- What is left covers the run, the reserve and the coin that the step opened. Other runs stay. -/
def Fee.Left (F : Fee) (run : ℕ) (s : Kept π D) (r : (Said₅ π Γ × List (Note (types₅ Γ))) × Kept π D) (m : ℕ) : Prop :=
  F.run (r.2.1 run).1 + F.ψ r.2.2.1.count + F.said r.1.1 ≤ m ∧ ∀ n ≠ run, r.2.1 n = s.1 n
theorem wired_owes (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (s : Kept π D) :
    ∃ body, wired own binds i test run x s = ask₅ .describe >>= body ∧ ∀ keys κ (F : Fee), F.Pays κ keys →
      Owes (uses κ) (body keys) (F.run (s.1 run).1 + F.ψ s.2.1.count + if Starts x then F.start Γ else 0) (F.Left run s) := by
  obtain ⟨body, e, h⟩ := control_owes (own := own) (binds := binds) i x (s.1 run).1 s.2.1
  refine ⟨_, by rw [wired, e, serve_seq, op₅, serve_call, operate₅, bind_map_left, map_bind], fun keys κ F p => ?_⟩
  exact ((h keys (marks κ) F ⟨fun x e => by cases x <;> first | rfl | exact Bool.noConfusion e, p.verify, p.sign, p.decaps, fun _ => Nat.zero_le _⟩
    fun _ => by simpa [opener, marks] using p.encaps _).serve (operate_calls i test run) _).map fun r m k => ⟨by simpa only [update_self] using k, fun n hn => update_of_ne hn _ _⟩
theorem wired_pays (pays : ∀ keys, F.Pays κ keys) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (s : Kept π D) : Owes (uses κ) (wired own binds i test run x s)
    (F.run (s.1 run).1 + F.ψ s.2.1.count + if Starts x then F.start Γ else 0) (F.Left run s) := by
  obtain ⟨body, e, h⟩ := wired_owes (own := own) (binds := binds) i test run x s
  exact e ▸ .free (Prog.Calls.call_zero rfl _) fun keys => h keys κ F (pays keys)

end Glaze.Game.Generated.Serves
