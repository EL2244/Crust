import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Plan
import MoulinMajority.Sealed.OnBytes.Proof.CoreRead
import MoulinMajority.Sealed.OnBytes.Tables.Atoms
/-! # Walks through the code of a machine -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

section Runs
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {U : α → Prop} {U' : β → Prop}
/-- Each call meets P, and each result meets U. -/
def Runs (P : Q → Prop) (U : α → Prop) : Prog Q R α → Prop
  | .ret a => U a | .draw _ k => ∀ b, Runs P U (k b) | .ask x k => P x ∧ ∀ r, Runs P U (k r)
abbrev Any : α → Prop := fun _ => True
theorem Runs.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Runs P U p) (h' : ∀ a, U a → Runs P U' (f a)) : Runs P U' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Runs.then {p : Prog Q R α} {f : α → Prog Q R β} (h : Runs P Any p) (h' : ∀ a, Runs P U' (f a)) : Runs P U' (p >>= f) := h.bind fun a _ => h' a
theorem Runs.ite {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (h : Runs P U p) (h' : Runs P U q) : Runs P U (if c then p else q) := by split <;> assumption
theorem calls_ite {o : Q → Bool} {n} {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (h : Law.Calls o p n) (h' : Law.Calls o q n) : Law.Calls o (if c then p else q) n := by
  split <;> assumption
theorem Runs.map {p : Prog Q R α} (f : α → β) (h : Runs P Any p) : Runs P Any (f <$> p) := h.then fun _ => trivial
theorem Runs.mono {P' : Q → Prop} {V : α → Prop} {p : Prog Q R α} (h : Runs P U p) (u : ∀ x, P x → P' x) (v : ∀ a, U a → V a) : Runs P' V p := by
  induction p with
  | ret a => exact v a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨u x h.1, fun r => ih r (h.2 r)⟩
theorem Runs.via {P' : Q' → Prop} {η : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} (h : Runs P U p) (e : ∀ x, P x → Runs P' Any (η x)) : Runs P' U (p.via η) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (e x h.1).then fun r => ih r (h.2 r)
theorem runs_of {p : Prog Q R α} (h : Leaves U p) : Runs Any U p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem runs_any (p : Prog Q R α) : Runs Any Any p := runs_of (Rule.leaves_true p)
theorem runs_mapM {A : Type} {f : A → Prog Q R α} (l : List A) (h : ∀ a, Runs P Any (f a)) : Runs P Any (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).then fun _ => ih.then fun _ => trivial
theorem runs_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ j, Runs P Any (f j)) : Runs P Any (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).then fun _ => (ih fun j => h j.succ).then fun _ => trivial
theorem Runs.calls {c : Q → Bool} {p : Prog Q R α} (h : Runs (c · = false) U p) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨(congrArg Bool.toNat h.1).le, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.zero_le _)⟩
theorem Runs.congr {η η' : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} (h : Runs P U p) (e : ∀ x, P x → η x = η' x) : p.via η = p.via η' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg₂ Prog.bind (e x h.1) (funext fun r => ih r (h.2 r))
theorem Runs.serve {σ : Type} {P' : Q' → Prop} {η : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} (h : Runs P U p)
    (e : ∀ x s, P x → Runs P' Any (η x s)) (s : σ) : Runs P' Any (p.serve η s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (e x s h.1).then fun r => ih r.1 (h.2 r.1) r.2
end Runs

/-! ## The code away from the hash of a task -/
variable {P : Wish G → Prop} {W : Wire G} {i : Party G} {a : Seat G}
/-- P holds for each call under the names κ, but for ciphertexts and the hashes of tasks and committees. -/
structure Free (P : Wish G → Prop) (κ : Ring G) : Prop where
  (old : ∀ x, P (.old κ x)) (flow : ∀ j rid out R, P (.flow j (κ j) rid out R)) (cts : ∀ c, P (.cts c)) (wide : ∀ s th, P (.wide s th))
theorem Free.runs {κ : Ring G} (F : Free P κ) {U : α → Prop} {p : Steps G α} (h : Leaves U p) : Runs P U (ChosenMoves.old κ p) :=
  (runs_of h).via fun x _ => ⟨F.old x, fun _ => trivial⟩
theorem Free.any {κ : Ring G} (F : Free P κ) (p : Steps G α) : Runs P Any (ChosenMoves.old κ p) := F.runs (Rule.leaves_true p)
theorem runs_needs (F : Free P a.ring) (u) (p : Code G α) : Runs P Any (p.via (a.needs i W u)) := (runs_any p).via fun x _ => by
  cases x <;> first | exact ⟨F.flow .., fun _ => trivial⟩ | exact F.any _
/-- The step keeps the task and its parts, and each name that it leaves is one of κ. -/
def Remains (a : Seat G) (κ : Ring G) (y : Result G) : Prop := ∀ z ∈ y, z.2.1.ring = κ ∧ z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.parts = a.proc.parts ∧
  ∀ r ∈ z.2.2, ∀ j, r.2.2 j = none ∨ r.2.2 j = κ j
theorem runs_none {κ} : Runs P (Remains a κ) (pure none : Acts G (Result G)) := fun _ m => by cases m
theorem runs_drop : Runs P (Remains a a.ring) a.drop := fun z m => by cases m; exact ⟨rfl, rfl, rfl, nofun⟩
theorem runs_reply (F : Free P a.ring) (r handed tags sum list own) : Runs P (Remains a a.ring) (a.reply i W r handed tags sum list own) := by
  refine (F.any _).then fun _ => Runs.ite runs_drop ?_
  extract_lets late
  suffices h : ∀ b, Runs P (Remains a a.ring) (late b) from .ite (h _) (Runs.then (by cases sum; exacts [trivial, F.any _]) h)
  refine fun b => Runs.ite runs_drop ((F.any _).then fun th => ?_)
  extract_lets last
  suffices h : ∀ b, Runs P (Remains a a.ring) (last b) from .ite ⟨F.wide .., h⟩ (h _)
  refine fun b => (runs_needs F _ _).then fun y => ?_
  dsimp only; split
  swap; · exact fun z m => by cases m; exact ⟨rfl, rfl, rfl, nofun⟩
  refine Runs.then (Runs.ite (runs_each fun _ => F.any _) trivial) fun _ => (F.any _).then fun _ z m => ?_
  cases m
  refine ⟨rfl, rfl, rfl, fun r m j => ?_⟩
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 m
  dsimp only; split
  exacts [.inr rfl, .inl rfl]
theorem runs_layer (F : Free P a.ring) (armed x) : Runs P (Remains a a.ring) (a.take i W armed (.layer x)) := by
  refine Runs.ite ((F.runs (OnBytes.Core.take_keeps armed x)).bind fun y u z m => ?_) ?_
  · obtain ⟨v, n, rfl⟩ := Option.map_eq_some_iff.1 m
    exact ⟨rfl, (u v n).1, (u v n).2, nofun⟩
  · cases x
    case reply => exact .ite (runs_reply F ..) runs_none
    case drop => exact .ite runs_drop runs_none
    all_goals exact runs_none
theorem runs_reads (F : Free P a.ring) (y) : Runs P Any (a.reads i W y) := by
  unfold Seat.reads
  extract_lets p
  generalize (match y with | .reply _ => _ | _ => _ : Given G) = z
  exact Runs.ite ((F.any _).map _) True.intro

/-! ## A step reads at most two hashes whose first bytes it notes -/
def isTask : Wish G → Bool | .context .. | .cohort .. => true | _ => false
theorem free_task (κ : Ring G) : Free (isTask · = false) κ := ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem take_tasks (armed x) : Law.Calls isTask (a.take i W armed x) 1 := by
  cases x with
  | layer x => exact Law.calls_mono (runs_layer (free_task _) armed x).calls (Nat.zero_le _)
  | greet nonces cts list own =>
    refine calls_ite ⟨Nat.zero_le _, fun _ => calls_ite trivial ?_⟩ trivial
    refine calls_le (m := 1) ((free_task _).any _).calls (fun _ => calls_le (m := 1) ((free_task _).any _).calls (fun _ => calls_le (n := 1) (m := 0) ?_
      (fun _ => calls_le (m := 0) (runs_needs (free_task _) _ _).calls (fun _ => trivial) le_rfl) le_rfl) le_rfl) le_rfl
    exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
theorem give_tasks (d : Desk G) (p x) : Law.Calls isTask (d.give i W p x) 1 := by
  unfold Desk.give
  cases d.procs p with
  | none => trivial
  | some a => exact calls_le (m := 0) (take_tasks _ x) (fun r => by rcases r with _ | ⟨w, b, y⟩ <;> trivial) le_rfl
theorem step_tasks (d : Desk G) (o) : Law.Calls isTask (d.step i W o) 2 := by
  rcases o with c | ⟨p, t, s, parts, about⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases c <;> trivial
  · simp only [Desk.step]
    split
    swap; · trivial
    split
    swap; · trivial
    refine calls_le (n := 2) (m := 0) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ (fun _ => Runs.calls (U := Any) ?_) le_rfl
    split
    exacts [trivial, ⟨rfl, fun _ => (runs_mapM _ fun _ => by exact ⟨rfl, fun _ => trivial⟩).then fun _ => trivial⟩]
  · trivial
  · exact Law.calls_mono (give_tasks d p x) one_le_two
  · refine calls_le (n := 0) (m := 1) ?_ (fun _ => calls_le (m := 0) (give_tasks d p _) (fun _ => trivial) le_rfl) one_le_two
    cases d.procs p
    exacts [trivial, (runs_reads (free_task _) y).calls]

/-! ## The calls below a wish -/
/-- The point is no hash of a task or a committee, a half has a name that meets H, and coins have a deal that meets D. -/
def Plainly (H : Handle G → Prop) (D : Deal G → Prop) : Oracle G → Prop
  | .inr (.half _ _ _ h) => H h | .inr (.coins _ d ..) => D d | .inr (.context ..) | .inr (.cohort ..) => False | _ => True
/-- The names of the call meet H. -/
def Named' (H : Handle G → Prop) (D : Deal G → Prop) : Wish G → Prop
  | .old κ _ => ∀ j, ∀ h ∈ κ j, H h | .flow _ h .. => ∀ x ∈ h, H x | .send _ d _ => D d | .context .. | .cohort .. => False | _ => True
theorem runs_real {H : Handle G → Prop} {D} (bare : ∀ h, H h → H h.bare) {K : MoulinMajority.Kem} (spare hedge) {x : Wish G} (h : Named' H D x) (b) :
    Runs (Plainly H D) Any ((Wish.real i spare hedge x).serve (RealKem.Purse.use K i) b) := by
  have key (j) (o : Option (Handle G)) (u : ∀ x ∈ o, H x) : Runs (Sum.elim (Plainly H D) Any) Any (keyOf i spare j o) := by
    cases o with
    | none => trivial
    | some y =>
      exact Runs.ite ⟨bare _ (u y rfl), fun _ => ⟨trivial, fun _ => ⟨bare _ (u y rfl), fun _ => trivial⟩⟩⟩ ⟨trivial, fun _ => ⟨u y rfl, fun _ => ⟨trivial, fun _ => ⟨u y rfl, fun _ => trivial⟩⟩⟩⟩
  refine Runs.serve (P := Sum.elim (Plainly H D) Any) (U := Any) ?_ (fun z s u => by
    rcases z with z | _ | _
    exacts [⟨u, fun _ => trivial⟩, trivial, trivial]) b
  cases x with
  | old κ x =>
    refine (runs_mapM _ fun j => (key j _ (h j)).map _).then fun _ => (runs_any _).via fun z _ => ?_
    cases z
    exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  | cts => exact ⟨trivial, fun _ => trivial⟩
  | send => exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨h, fun _ => Runs.ite trivial ⟨trivial, fun _ => trivial⟩⟩⟩⟩
  | flow j o rid out R => exact (key j o h).then fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  | wide => exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩
  | context => exact h.elim
  | cohort => exact h.elim

/-! ## Inputs of hashes of tasks -/
variable {T : Site} {w : Pinned G} {f : Fun}
set_option exponentiation.threshold 2100 in
theorem task_inj {parts l : List Bytes} (h : Brief parts) (e : encode (label "task" :: parts) = encode l) : label "task" :: parts = l :=
  Byte.encode_inj _ _ (encode_short (by have := h.1; simp only [List.length_cons]; omega) fun p m => (List.mem_cons.1 m).elim
    (fun u => u ▸ (by decide +kernel : (label "task").length < 2 ^ 64)) (h.2 p)) e
theorem context_form {pk : Party G → Bytes} {parts ρ ρ' top} (e : further (G := G) pk top (.context parts ρ ρ') = some f) :
    f = hashIn "task" parts ∧ ∃ S key, key.committee = ρ ∧ Names (G := G) top (.reshare S key ρ') parts := (ite_some e).symm.imp_left Eq.symm
theorem task_form {ρ} (e : taskAt T w f = some ρ) : ∃ parts, Brief parts ∧ f = hashIn "task" parts ∧
    further (G := G) w.1 (w.top T) (.context parts ρ.1 ρ.2) = some f := by
  unfold taskAt at e; split_ifs at e with c
  cases e
  obtain ⟨u, _, _, -, v⟩ := context_form c.choose_spec
  exact ⟨_, v.1, u, c.choose_spec⟩
theorem cohort_form {pk : Party G → Bytes} {ρ} (e : cohortAt pk f = some ρ) : ∃ y, f = hashIn "cohort" [y] ∧ Lists pk y ρ.1 ∧ ρ.2 = ρ.1 ∧ y.length < 2 ^ 64 := by
  unfold cohortAt at e; split_ifs at e with c
  cases e
  exact ⟨_, c.choose_spec.2.symm, c.choose_spec.1.1, rfl, c.choose_spec.1.2⟩
theorem not_task {word : String} {l} (n : label "task" ≠ label word) : taskAt T w (hashIn word l) = none := by
  cases e : taskAt T w (hashIn word l) with
  | none => rfl
  | some ρ => obtain ⟨parts, b, u, -⟩ := task_form e; exact (n (List.cons.inj (task_inj b (Fun.hash.inj u).symm)).1).elim
theorem not_hash (n : ∀ y, f ≠ .hash y) : taskAt T w f = none ∧ cohortAt w.1 f = none := by
  constructor
  · cases e : taskAt T w f with
    | none => rfl
    | some ρ => obtain ⟨parts, b, u, -⟩ := task_form e; exact (n _ u).elim
  · cases e : cohortAt w.1 f with
    | none => rfl
    | some ρ => obtain ⟨y, u, -⟩ := cohort_form e; exact (n _ u).elim
set_option exponentiation.threshold 2100 in
theorem cohort_inj {y : Bytes} {l : List Bytes} (h : y.length < 2 ^ 64) (e : encode [label "cohort", y] = encode l) : [label "cohort", y] = l :=
  Byte.encode_inj _ _ (encode_short (by simp) fun p m => (List.mem_cons.1 m).elim (fun u => u ▸ (by decide +kernel : (label "cohort").length < 2 ^ 64))
    fun u => List.mem_singleton.1 u ▸ h) e
theorem not_cohort {pk : Party G → Bytes} {word : String} {l} (n : label "cohort" ≠ label word) : cohortAt pk (hashIn word l) = none := by
  cases e : cohortAt pk (hashIn word l) with
  | none => rfl
  | some ρ => obtain ⟨y, u, -, -, s⟩ := cohort_form e; exact (n (List.cons.inj (cohort_inj s (Fun.hash.inj u).symm)).1).elim
theorem pin_task {parts} : pinLeft T w (.inr (.inl (hashIn "task" parts))) = fn (hashIn "task" parts) := by
  rw [pinLeft, not_cohort (by decide +kernel)]; rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
