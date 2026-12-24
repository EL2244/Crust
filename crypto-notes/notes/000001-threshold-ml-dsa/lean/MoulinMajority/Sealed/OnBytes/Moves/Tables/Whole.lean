import MoulinMajority.Sealed.OnBytes.Moves.Tables.Walk
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Order
import MoulinMajority.Sealed.OnBytes.Tables.Cuts
import Common.Ladder.Proof.Each
/-! # The game as one program, and the calls that it makes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem} {w : Pinned G}
/-! ## The game as one program -/
section Whole
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (left : (z : Octet G) → Prog Q R (Octet.Ans G z)) (right : (z : Oracle G) → Tops → Prog Q R (Oracle.Ans G z × Tops))
theorem answering_via (r : (x : Q) → Prog Q' R' (R x)) (x c) :
    (answering T K w left right x c).via r = answering T K w (fun z => (left z).via r) (fun z l => (right z l).via r) x c := by
  cases x with
  | oracle z => exact Hop.via_map ..
  | corrupt => rfl
  | ideal => rfl
  | step i run x =>
    simp only [answering]; split_ifs
    swap; · rfl
    rw [Hop.via_bind, Common.via_via]
    exact congrArg _ (funext fun o => by rw [Hop.via_map, Hop.via_serve])
theorem ending_via (r : (x : Q) → Prog Q' R' (R x)) (win : Goal (layered (wire G)) α) (a c) :
    (ending T K w left win a c).via r = ending T K w (fun z => (left z).via r) win a c := by rw [ending, ending, Hop.via_map, Common.via_via (h := left)]
variable (T K w) in
/-- The run after the set-up y. -/
def wholly (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt T K G) : Prog Q R Prop :=
  (A (begun (onBytes T K G) G.corrupt y).1).serve (answering T K w left right) (begun (onBytes T K G) G.corrupt y).2 >>= fun r => ending T K w left win r.1 r.2
theorem wholly_via (r : (x : Q) → Prog Q' R' (R x)) (win : Goal (layered (wire G)) α) (A y) :
    (wholly T K w left right win A y).via r = wholly T K w (fun z => (left z).via r) (fun z l => (right z l).via r) win A y := by
  simp only [wholly, Hop.via_bind, Hop.via_serve, answering_via, ending_via]
end Whole
theorem serve_beside {Q Z σ τ : Type} {R : Q → Type} {V : Z → Type} (h : τ → (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R β) (s t) :
    p.serve (fun x (u : σ × τ) => (fun y => (y.1, y.2, u.2)) <$> h u.2 x u.1) (s, t) = (fun y => (y.1, y.2, t)) <$> p.serve (h t) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show ((_ <$> h t x s) >>= _) = _ <$> (h t x s >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
section Par
variable {Z : Type} {V : Z → Type} (win : Goal (layered (wire G)) α) (left : Pinned G → (z : Octet G) → Prog Z V (Octet.Ans G z))
  (right : Pinned G → (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops))
theorem play_par (A) : play (drawn T K fun y w => pure ((begun (onBytes T K G) G.corrupt y).1, (begun (onBytes T K G) G.corrupt y).2, w))
    (fun x s => (fun y => (y.1, y.2, s.2)) <$> answering T K s.2 (left s.2) (right s.2) x s.1) (fun a s => (fun b => decide b) <$> ending T K s.2 (left s.2) win a s.1) A =
    (fun b => decide b) <$> drawn T K fun y w => wholly T K w (left w) (right w) win A y := by
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x => congrArg (Prog.draw _) (funext fun c => ?_))))
  show (Prog.serve _ _ (_, _) >>= _) = _ <$> (_ >>= _)
  rw [serve_beside (fun w => answering T K w (left w) (right w)), bind_map_left, _root_.map_bind]
theorem chance_par (ν : (z : Z) → PMF (V z)) (A) : (parGame T K win ν left right).chance A =
    (lazy ν (drawn T K fun y w => wholly T K w (left w) (right w) win A y) (fun _ => none) True).toReal := by rw [parGame, chance_on, play_par, lazy_decide]
end Par
/-- The run over the three kinds of calls. -/
abbrev kept (T : Site) (K : MoulinMajority.Kem) (w : Pinned G) (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt T K G) : Kepts G Prop :=
  wholly T K w (fun z => .ask (.inl z) .ret) (keeping w) win A y
theorem chance_kept {Z : Type} {V : Z → Type} (win : Goal (layered (wire G)) α) (ν : (z : Z) → PMF (V z)) (r A) : (keptGame T K win ν r).chance A =
    (lazy ν (drawn T K fun y w => (kept T K w win A y).via (r w)) (fun _ => none) True).toReal := by
  rw [keptGame, chance_par]
  refine congrArg (fun k => (lazy ν (drawn T K k) (fun _ => none) True).toReal) (funext fun y => funext fun w => ?_)
  rw [wholly_via]
  exact congrArg (fun l => wholly T K w l _ win A y) (funext fun z => (bind_pure (r w (.inl z))).symm)
theorem drawn_eq {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {k : Dealt T K G → Pinned G → Prog Z V β}
    {k' : Dealt T K G → Pinned G → Prog Z' V' β} (h : ∀ y w, lazy ν (k y w) (fun _ => none) = lazy ν' (k' y w) fun _ => none) :
    lazy ν (drawn T K k) (fun _ => none) = lazy ν' (drawn T K k') fun _ => none := by simp only [drawn, lazy, h]

/-! ## The calls of a run -/
/-- A machine reads the hash of a task by the third kind of call alone. -/
def Sorted (w : Pinned G) : Kept G → Prop
  | .inl _ => True | .inr (.inl x) => ∀ parts ρ ρ', x.1 = .inr (.context parts ρ ρ') → further (G := G) w.1 w.cx x.2 (.context parts ρ ρ') = none
  | .inr (.inr parts) => Brief parts ∧ (taskAt w (hashIn "task" parts)).isSome
theorem task_some {parts ρ ρ'} (h : (further (G := G) w.1 w.cx (fun _ => []) (.context parts ρ ρ')).isSome) : Brief parts ∧ (taskAt w (hashIn "task" parts)).isSome := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨rfl, _, _, -, v⟩ := context_form e
  exact ⟨v.1, by rw [taskAt, dif_pos ⟨(parts, ρ, ρ'), e⟩]; rfl⟩
theorem sorted_keeping (z l) : Runs (Sorted w) Any (keeping w z l) := by
  rcases z with z | _ | _ | _ | _ | _ | ⟨parts, ρ, ρ'⟩
  iterate 6 exact ⟨nofun, fun _ => trivial⟩
  rw [keeping]; split_ifs with c
  · exact ⟨task_some c, fun _ => trivial⟩
  · exact ⟨fun _ _ _ e => by cases e; exact Option.not_isSome_iff_eq_none.1 c, fun _ => trivial⟩
theorem sorted_kept (win : Goal (layered (wire G)) α) (A y) : Runs (Sorted w) Any (kept T K w win A y) := by
  have l {γ} (p : Octets G γ) : Runs (Sorted w) Any (p.via fun z => (.ask (.inl z) .ret : Kepts G _)) := (runs_any p).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  refine ((runs_any _).serve (fun x c _ => ?_) _).then fun _ => (l _).map _
  cases x with
  | oracle z => exact ⟨trivial, fun _ => trivial⟩
  | corrupt => trivial
  | ideal => trivial
  | step i run x => exact Runs.ite ((l _).then fun _ => ((runs_any _).serve (fun z l _ => sorted_keeping z l) _).map _) trivial
/-- The call is none of the hash of a task. -/
def Taskless (w : Pinned G) (z : Octet G) : Prop := ∀ f, z = .inr (.inl f) → taskAt w f = none
theorem taskless_fn {f} (h : taskAt w f = none) : Runs (Taskless w) Any (fn (G := G) f) := ⟨fun _ e => by cases e; exact h, fun _ => trivial⟩
theorem taskless_drawn {o : Option Fun} (h : ∀ f ∈ o, taskAt w f = none) (b) : Runs (Taskless w) Any (drawnAt (G := G) o b) := by
  cases o
  exacts [trivial, (taskless_fn (h _ rfl)).map _]
theorem input_taskless {x : Spot G} {f} (e : T.input w.1 x = some f) : taskAt w f = none := by
  have m {A} {o : Option A} {g : A → Fun} (e : o.map g = some f) (n : ∀ a y, g a ≠ .hash y) : taskAt w f = none := by
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact not_hash (n a)
  rcases x with (_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Site.input] at e
  all_goals first
    | cases e | exact m e fun _ _ => nofun
    | (split_ifs at e <;> first | cases e | exact m e fun _ _ => nofun)
  all_goals first | exact not_task (by decide +kernel) | exact not_hash nofun
theorem taskless_oracle {z : Oracle G} {top} (h : ∀ parts ρ ρ', z = .inr (.context parts ρ ρ') → further (G := G) w.1 w.cx top (.context parts ρ ρ') = none) :
    Runs (Taskless w) Any (T.oracle w.1 w.cx top z) := by
  have spare (y) : Runs (Taskless w) Any (.ask (.inr (.inr y)) .ret : Octets G _) := ⟨nofun, fun _ => trivial⟩
  rcases z with (z | x) | x
  · exact ⟨nofun, fun _ => trivial⟩
  · have one (x : Spot G) : Runs (Taskless w) Any ((T.input w.1 x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
      cases e : T.input w.1 x
      exacts [spare _, (taskless_fn (input_taskless e)).map _]
    replace one := one x
    cases x
    case streams rk n =>
      have s (u b) : ∀ f ∈ streamIn rk n u b, taskAt w f = none := fun f e => by
        unfold streamIn at e; split at e
        · split_ifs at e
          · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact not_hash nofun
          · cases e
        · cases e
      refine ⟨nofun, fun _ => (runs_mapM _ fun u => ?_).then fun _ => trivial⟩
      rw [seq_eq_bind_map]
      exact ((taskless_drawn (s u _) _).map _).then fun _ => (taskless_drawn (s u _) _).map _
    case dither => exact Runs.ite (runs_each fun _ => taskless_fn (not_hash nofun)) (spare _)
    all_goals exact one
  · have one (x : More G) (h : ∀ f ∈ further w.1 w.cx top x, taskAt w f = none) : Runs (Taskless w) Any
        ((further w.1 w.cx top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
      cases e : further w.1 w.cx top x
      exacts [spare _, (taskless_fn (h _ e)).map _]
    replace one := one x
    cases x
    case wide k => exact runs_each (f := fun j => fn (wideIn k j)) fun _ => taskless_fn (not_hash fun _ e => by cases e)
    case pad k rid n =>
      have s (b) : ∀ f ∈ padIn k rid n b, taskAt w f = none := fun f e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact not_hash nofun
      exact ⟨nofun, fun _ => (taskless_drawn (s _) _).then fun _ => (taskless_drawn (s _) _).then fun _ => trivial⟩
    case context => exact one fun f e => by rw [h _ _ _ rfl] at e; cases e
    all_goals
      refine one fun f e => ?_
      simp only [further, Option.mem_def] at e
      first | (cases e; exact not_hash nofun) | (split_ifs at e <;> cases e <;> exact not_hash nofun)
theorem taskless_pin {z} (h : Taskless w z) : Runs (Taskless w) Any (pinLeft T w z) := by
  rcases z with z | f | x
  · exact ⟨h, fun _ => trivial⟩
  · rw [pinLeft]; split_ifs
    exacts [trivial, ⟨h, fun _ => trivial⟩]
  · exact ⟨h, fun _ => trivial⟩
end MoulinMajority.Sealed.OnBytes.Moves.Making
