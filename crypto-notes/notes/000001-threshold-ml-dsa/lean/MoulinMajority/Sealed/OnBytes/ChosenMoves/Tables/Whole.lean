import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Walk
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Order
import MoulinMajority.Sealed.OnBytes.Tables.Cuts
import Common.Ladder.Proof.Each
/-! # The game as one program, and the calls that it makes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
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
    (answering K w left right x c).via r = answering K w (fun z => (left z).via r) (fun z l => (right z l).via r) x c := by
  cases x with
  | oracle z => exact Hop.via_map ..
  | corrupt => rfl
  | ideal => rfl
  | step i run x =>
    simp only [answering]; split_ifs
    swap; · rfl
    rw [Hop.via_bind, Common.via_via]
    exact congrArg _ (funext fun o => by rw [Hop.via_map, Hop.via_serve])
theorem ending_via (r : (x : Q) → Prog Q' R' (R x)) (win : Goal (layered (wire K G)) α) (a c) :
    (ending K w left win a c).via r = ending K w (fun z => (left z).via r) win a c := by rw [ending, ending, Hop.via_map, Common.via_via (h := left)]
variable (K w) in
/-- The run after the set-up y. -/
def wholly (win : Goal (layered (wire K G)) α) (A : Threshold.Adversary (onBytes K G) α) (y : Dealt K G) : Prog Q R Prop :=
  (A (begun (onBytes K G) G.corrupt y).1).serve (answering K w left right) (begun (onBytes K G) G.corrupt y).2 >>= fun r => ending K w left win r.1 r.2
theorem wholly_via (r : (x : Q) → Prog Q' R' (R x)) (win : Goal (layered (wire K G)) α) (A y) :
    (wholly K w left right win A y).via r = wholly K w (fun z => (left z).via r) (fun z l => (right z l).via r) win A y := by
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
variable {Z : Type} {V : Z → Type} (win : Goal (layered (wire K G)) α) (left : Pinned G → (z : Octet G) → Prog Z V (Octet.Ans G z))
  (right : Pinned G → (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops))
theorem play_par (A) : play (drawn K fun y w => pure ((begun (onBytes K G) G.corrupt y).1, (begun (onBytes K G) G.corrupt y).2, w))
    (fun x s => (fun y => (y.1, y.2, s.2)) <$> answering K s.2 (left s.2) (right s.2) x s.1) (fun a s => (fun b => decide b) <$> ending K s.2 (left s.2) win a s.1) A =
    (fun b => decide b) <$> drawn K fun y w => wholly K w (left w) (right w) win A y := by
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x => congrArg (Prog.draw _) (funext fun c => ?_))))
  show (Prog.serve _ _ (_, _) >>= _) = _ <$> (_ >>= _)
  rw [serve_beside (fun w => answering K w (left w) (right w)), bind_map_left, _root_.map_bind]
theorem chance_par (ν : (z : Z) → PMF (V z)) (A) : (parGame K win ν left right).chance A =
    (lazy ν (drawn K fun y w => wholly K w (left w) (right w) win A y) (fun _ => none) True).toReal := by rw [parGame, chance_on, play_par, lazy_decide]
end Par
/-- The run over the three kinds of calls. -/
abbrev kept (K : MoulinMajority.Kem) (w : Pinned G) (win : Goal (layered (wire K G)) α) (A : Threshold.Adversary (onBytes K G) α) (y : Dealt K G) : Askeds G Prop :=
  wholly K w (fun z => .ask (.inl z) .ret) (keeping w.1) win A y
theorem chance_kept {Z : Type} {V : Z → Type} (win : Goal (layered (wire K G)) α) (ν : (z : Z) → PMF (V z)) (r A) : (keptGame K win ν r).chance A =
    (lazy ν (drawn K fun y w => (kept K w win A y).via (r w)) (fun _ => none) True).toReal := by
  rw [keptGame, chance_par]
  refine congrArg (fun k => (lazy ν (drawn K k) (fun _ => none) True).toReal) (funext fun y => funext fun w => ?_)
  rw [wholly_via]
  exact congrArg (fun l => wholly K w l _ win A y) (funext fun z => (bind_pure (r w (.inl z))).symm)
theorem drawn_eq {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {k : Dealt K G → Pinned G → Prog Z V β}
    {k' : Dealt K G → Pinned G → Prog Z' V' β} (h : ∀ y w, lazy ν (k y w) (fun _ => none) = lazy ν' (k' y w) fun _ => none) :
    lazy ν (drawn K k) (fun _ => none) = lazy ν' (drawn K k') fun _ => none := by simp only [drawn, lazy, h]

/-! ## The calls of a run -/
/-- A machine reads the hash of a task or a committee by the third kind of call alone. -/
def Sorted (w : Pinned G) : Asked G → Prop
  | .inr (.inl x) => (∀ parts ρ ρ', x.1 = .inr (.context parts ρ ρ') → further (G := G) w.1 x.2 (.context parts ρ ρ') = none) ∧ ∀ y ρ, x.1 = .inr (.cohort y ρ) → ¬ Lists w.1 y ρ
  | _ => True
theorem sorted_keeping (z l) : Runs (Sorted w) Any (keeping w.1 z l) := by
  rcases z with z | _ | _ | _ | _ | _ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩
  iterate 6 exact ⟨⟨nofun, nofun⟩, fun _ => trivial⟩
  · rw [keeping]; split_ifs with c
    · exact ⟨trivial, fun _ => trivial⟩
    · exact ⟨⟨fun _ _ _ e => by cases e; exact Option.not_isSome_iff_eq_none.1 c, nofun⟩, fun _ => trivial⟩
  · rw [keeping]; split_ifs with c
    · exact ⟨trivial, fun _ => trivial⟩
    · exact ⟨⟨nofun, fun _ _ e => by cases e; exact c⟩, fun _ => trivial⟩
theorem sorted_kept (win : Goal (layered (wire K G)) α) (A y) : Runs (Sorted w) Any (kept K w win A y) := by
  have l {γ} (p : Octets G γ) : Runs (Sorted w) Any (p.via fun z => (.ask (.inl z) .ret : Askeds G _)) := (runs_any p).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  refine ((runs_any _).serve (fun x c _ => ?_) _).then fun _ => (l _).map _
  cases x with
  | oracle z => exact ⟨trivial, fun _ => trivial⟩
  | corrupt => trivial
  | ideal => trivial
  | step i run x => exact Runs.ite ((l _).then fun _ => ((runs_any _).serve (fun z l _ => sorted_keeping z l) _).map _) trivial
/-- The input is that of no hash of a task or a committee. -/
def Free' (T : Site) (w : Pinned G) (f : Fun) : Prop := taskAt T w f = none ∧ cohortAt w.1 f = none
def Taskless (T : Site) (w : Pinned G) (z : Octet G) : Prop := ∀ f, z = .inr (.inl f) → Free' T w f
theorem taskless_fn {f} (h : Free' T w f) : Runs (Taskless T w) Any (fn (G := G) f) := ⟨fun _ e => by cases e; exact h, fun _ => trivial⟩
theorem taskless_drawn {o : Option Fun} (h : ∀ f ∈ o, Free' T w f) (b) : Runs (Taskless T w) Any (drawnAt (G := G) o b) := by
  cases o
  exacts [trivial, (taskless_fn (h _ rfl)).map _]
theorem input_taskless {x : Spot G} {f} (e : input w.1 x = some f) : Free' T w f := by
  have m {A} {o : Option A} {g : A → Fun} (e : o.map g = some f) (n : ∀ a y, g a ≠ .hash y) : Free' T w f := by
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact not_hash (n a)
  rcases x with (_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [input] at e
  all_goals first
    | cases e | exact m e fun _ _ => nofun
    | (split_ifs at e <;> first | cases e | exact m e fun _ _ => nofun)
  all_goals first | exact ⟨not_task (by decide +kernel), not_cohort (by decide +kernel)⟩ | exact not_hash nofun
theorem taskless_oracle {z : Oracle G} {top} (h : Sorted w (.inr (.inl (z, top)))) :
    Runs (Taskless T w) Any (oracle w.1 top z) := by
  have spare (y) : Runs (Taskless T w) Any (.ask (.inr (.inr y)) .ret : Octets G _) := ⟨nofun, fun _ => trivial⟩
  rcases z with (z | x) | x
  · exact ⟨nofun, fun _ => trivial⟩
  · have one (x : Spot G) : Runs (Taskless T w) Any ((input w.1 x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
      cases e : input w.1 x
      exacts [spare _, (taskless_fn (input_taskless e)).map _]
    replace one := one x
    cases x
    case streams rk n =>
      have s (u b) : ∀ f ∈ streamIn rk n u b, Free' T w f := fun f e => by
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
  · have one (x : More G) (h : ∀ f ∈ further w.1 top x, Free' T w f) : Runs (Taskless T w) Any
        ((further w.1 top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
      cases e : further w.1 top x
      exacts [spare _, (taskless_fn (h _ e)).map _]
    replace one := one x
    cases x
    case wide k => exact runs_each (f := fun j => fn (wideIn k j)) fun _ => taskless_fn (not_hash fun _ e => by cases e)
    case pad k rid n =>
      have s (b) : ∀ f ∈ padIn k rid n b, Free' T w f := fun f e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact not_hash nofun
      exact ⟨nofun, fun _ => (taskless_drawn (s _) _).then fun _ => (taskless_drawn (s _) _).then fun _ => trivial⟩
    case context => exact one fun f e => by rw [h.1 _ _ _ rfl] at e; cases e
    case cohort => exact one fun f e => (h.2 _ _ rfl (ite_some e).1).elim
    all_goals
      refine one fun f e => ?_
      simp only [further, Option.mem_def] at e
      first | (cases e; exact not_hash nofun) | (split_ifs at e <;> cases e <;> exact not_hash nofun)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
