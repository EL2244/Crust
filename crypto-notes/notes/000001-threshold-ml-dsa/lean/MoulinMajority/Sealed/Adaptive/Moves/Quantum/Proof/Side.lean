import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Statement
import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Own
/-! # The adversary under code that answers a query by two private calls: its law and its counts -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Function Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed (plus)
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside (queried tally tally_true codeOf through_live through_trimmed)
open MoulinMajority.Adaptive.OnBytes.Superposed.Lifting (first' law_random lazy_aside lazy_same serve_unit via_then pr_true play_nest)
open Common (Game)
variable {G : Setup} {α β Z τ : Type} {V : Z → Type} {T : Site} {K : MoulinMajority.Kem} {U : Above T K G α}

theorem kemRead_eq : kemRead (G := G) (Z := Z) = Keys.Superposed.kemRead := by funext x; rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
/-- The PRF at the label of pair keys. -/
abbrev pairAt (key y : Bytes) : Octet G := .inr (.inl (.prf key (label "pair") y))
/-- How the code answers a call of an oracle. -/
structure Shape (U : Above T K G α) : Prop where
  pair : ∀ key y s, U.host (.oracle (pairAt key y)) s = .ask (.inl (.ask key y)) fun u => .ret (u, s)
  other : ∀ z s, (∀ key y, z ≠ pairAt key y) → ∃ f, Law.Plain Sum.isRight f 2 ∧ U.host (.oracle z) s = (·, s) <$> f
theorem host_msg (x : Threshold.Move (onBytes T K G)) (s : U.σ) (h : ¬ x.isOracle) : (toRing U).host x s = (U.host x s).via (spread U) := by
  cases x <;> first | rfl | exact absurd rfl h
theorem host_prf (key w y : Bytes) (s : U.σ) : (toRing U).host (.oracle (.inr (.inl (.prf key w y)))) s =
    if w = label "pair" then .ask (.inl (.ask key y)) fun u => .ret (u, s)
    else .ask (.inr (.inr (s, .inr (.inl (.prf key w y))))) fun u => .ret (u, s) := rfl
theorem host_pair (key y : Bytes) (s : U.σ) : (toRing U).host (.oracle (pairAt key y)) s = .ask (.inl (.ask key y)) fun u => .ret (u, s) :=
  (host_prf ..).trans (if_pos rfl)
theorem host_other (z : Octet G) (s : U.σ) (ne : ∀ key y, z ≠ pairAt key y) : (toRing U).host (.oracle z) s = .ask (.inr (.inr (s, z))) fun u => .ret (u, s) := by
  rcases z with z | (_ | _ | ⟨key, w, y⟩) | z
  exacts [rfl, rfl, rfl, (host_prf ..).trans (if_neg fun e => ne key y (by rw [e])), rfl]
theorem ring_pointwise : Law.Pointwise Threshold.Move.isOracle queried 1 (toRing U).host := fun x s o => by
  cases x with
  | oracle z =>
    by_cases e : ∃ key y, z = pairAt key y
    · obtain ⟨key, y, rfl⟩ := e
      exact ⟨.ask (.inl (.ask key y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, host_pair ..⟩
    · exact ⟨.ask (.inr (.inr (s, z))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, host_other z s fun key y q => e ⟨key, y, q⟩⟩
  | _ => cases o

/-! ## Counts -/
/-- The code as a layer. -/
def lay (U : Above T K G α) : Above T K G α :=
  ⟨U.σ, Side U, Side.Reply U, fun | .inl z => U.ν z | .inr x => Octet.law G x.2, (toRing U).first, (toRing U).host, (toRing U).last⟩
theorem spends_spread {all} {p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {P : β → ℕ → Prop} {n : ℕ} (u : Law.Spends (tally all) p n P) :
    Law.Spends (tally all) (p.via (spread U)) n P := by
  induction p generalizing n with
  | ret b => exact u
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask y k ih => rcases y with (_ | _ | _ | _ | _) | z <;> exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem mine_lay {all} {p : Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α} {s : U.σ} {n : ℕ} (u : U.Mine Threshold.Move.isOracle (tally all) p s n) :
    (lay U).Mine Threshold.Move.isOracle (tally all) p s n := by
  induction p generalizing s n with
  | ret b => exact Law.calls_iff.2 (spends_spread (Law.calls_iff.1 u))
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask x k ih =>
    by_cases o : x.isOracle
    · exact (if_pos o).mpr fun r => ih r ((if_pos o).mp u r)
    · refine (if_neg o).mpr ?_
      rw [show (lay U).host x s = _ from host_msg x s o]; exact (spends_spread ((if_neg o).mp u)).imp fun r _ v => ih r.1 v
theorem own_lay {all A n} (u : U.Own Threshold.Move.isOracle (tally all) A n) : (lay U).Own Threshold.Move.isOracle (tally all) A n :=
  fun i => (spends_spread (u i)).imp fun _ _ v => mine_lay v
theorem ringed_meets (A : Foe T K G α) {q d h n} (caps : A.Caps Threshold.Move.isOracle 1 q d h) (u : U.Own Threshold.Move.isOracle (tally true) A.shadow n) :
    (ringed U A (h + n)).Meets Keys.Superposed.kemRead (Law.Plain queried · 1) q d (h + n) ∧ ∀ j, Quantum.Same ((toRing U).run A.shadow j) ((ringed U A (h + n)).shadow j) := by
  rw [Nat.add_comm, ringed, kemRead_eq]
  exact through_trimmed (L := lay U) A false ring_pointwise caps (tally_true ▸ own_lay u)

/-! ## The environment -/
/-- Calls of the KEM get no answer. -/
def alone (U : Above T K G α) : (y : RingCall G ⊕ U.Z) → Prog U.Z U.V (Two RingCall.Reply U.V y) | .inl y => pure y.idle | .inr z => .ask z .ret
/-- The answer to a call of the environment. -/
def routine (U : Above T K G α) : (y : Side U) → Prog U.Z U.V (Side.Reply U y)
  | .inl z => .ask z .ret
  | .inr (s, x) => Prod.fst <$> (U.host (.oracle x) s).via (alone U)
theorem answer_eq : Side.answer U = fun y _ => (·, ()) <$> routine U y := by
  funext y t
  rcases y with z | ⟨s, x⟩
  · rfl
  · simp only [Side.answer, routine, Functor.map_map]
    congr 2
theorem plain_idle {f : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {n : ℕ} (h : Law.Plain Sum.isRight f n) :
    Law.Plain (fun _ => true) (f.via (alone U)) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw q k ih => exact h
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩]
theorem routine_other {x : Octet G} {s : U.σ} {f} (q : U.host (.oracle x) s = (·, s) <$> f) : routine U (.inr (s, x)) = f.via (alone U) := by
  show Prod.fst <$> (U.host (.oracle x) s).via _ = _
  rw [q, Hop.via_map, Functor.map_map]; exact id_map' _
theorem side_pointwise (sh : Shape U) : Law.Pointwise (fun _ => true) (fun _ => true) 2 (Side.answer U) := fun y t _ => by
  refine ⟨routine U y, ?_, by rw [answer_eq]⟩
  rcases y with z | ⟨s, x⟩
  · exact ⟨rfl, two_pos, fun _ => trivial⟩
  by_cases e : ∃ key y, x = pairAt key y
  · obtain ⟨key, y, rfl⟩ := e
    rw [routine_other (f := .ask (.inl (.ask key y)) .ret) (sh.pair ..)]; trivial
  · obtain ⟨f, pl, q⟩ := sh.other x s fun key y q => e ⟨key, y, q⟩
    rw [routine_other q]; exact plain_idle pl
theorem tabled (sh : Shape U) : Quantum.Tabled (side U) fun _ => true :=
  (Quantum.Lift.lift.1.2.2 _ _ _ _ _ (Env.random U.ν) (Side.answer U) () (fun _ => true) (fun _ => true) 2).2 ((Quantum.Lift.lift.1.1 _ _ _).2 _) (side_pointwise sh)

/-! ## The law beside a game -/
variable (h : (x : RingCall G) → τ → Prog Z V (x.Reply × τ))
/-- The game's host, and the answers of the environment. -/
def joint (U : Above T K G α) : (y : RingCall G ⊕ Side U) → τ → Prog (U.Z ⊕ Z) (Two U.V V) (Two RingCall.Reply (Side.Reply U) y × τ)
  | .inl x, t => second (h x t) | .inr y, t => (·, t) <$> first' (routine U y)
theorem spread_serve (p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β) (t : τ) :
    (p.via (spread U)).serve (joint h U) t = p.serve (Hop.under U.V h) t := by
  rw [via_then]
  refine congrArg (p.serve · t) (funext fun y => funext fun t => ?_)
  rcases y with x | z
  · exact bind_pure (second (h x t))
  · rfl
theorem plain_serve {f : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {n : ℕ} (u : Law.Plain Sum.isRight f n) (t : τ) :
    f.serve (Hop.under U.V h) t = (·, t) <$> first' (f.via (alone U)) := by
  induction f generalizing n with
  | ret b => rfl
  | draw q k ih => exact u.elim
  | ask y k ih =>
    rcases y with y | z
    · exact absurd u.1 (by simp)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext fun r => ih r (u.2.2 r))
theorem host_serve (sh : Shape U) (x : Threshold.Move (onBytes T K G)) (s : U.σ) (t : τ) :
    ((toRing U).host x s).serve (joint h U) t = (U.host x s).serve (Hop.under U.V h) t := by
  by_cases o : x.isOracle
  swap
  · exact (congrArg (·.serve (joint h U) t) (host_msg x s o)).trans (spread_serve h _ t)
  obtain ⟨z, rfl⟩ : ∃ z, x = .oracle z := by cases x <;> first | exact ⟨_, rfl⟩ | cases o
  by_cases e : ∃ key y, z = pairAt key y
  · obtain ⟨key, y, rfl⟩ := e
    rw [host_pair, sh.pair]; rfl
  · have ne : ∀ key y, z ≠ pairAt key y := fun key y q => e ⟨key, y, q⟩
    obtain ⟨f, pl, q⟩ := sh.other z s ne
    refine (congrArg (·.serve (joint h U) t) (host_other z s ne)).trans (Eq.trans ?_ (congrArg (·.serve (Hop.under U.V h) t) q).symm)
    refine Eq.trans ?_ (Law.serve_bind (h := Hop.under U.V h) f (fun a => .ret (a, s)) t).symm
    rw [plain_serve h pl, ← routine_other q]
    rfl
theorem side_law (Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool)
    (p : (Party G → Bytes) → Prog (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool) :
    (side U).law ((plus Γ _).run p ()) = lazy (laws U.ν Γ.ν) (play (second (raise (Γ.first ()))) (joint (fun x s => raise (Γ.host x s)) U)
      (fun a t => second (raise (Γ.last a t))) p) fun _ => none := by
  rw [side, (Quantum.Lift.lift.1.2.2 _ _ _ _ _ (Env.random U.ν) (Side.answer U) () Sum.isRight (fun _ => true) 2).1, law_random, answer_eq,
    serve_unit, ← beside_none]
  refine (lazy_aside U.ν Γ.ν (routine U) _ _ _).trans (congrArg (lazy _ · _) ?_)
  refine (via_play (Adaptive.OnBytes.Superposed.Lifting.both (routine U)) ((plus Γ _).first ()) (plus Γ _).host (plus Γ _).last p).trans ?_
  congr 1
  · exact via_via ..
  · funext y s
    rcases y with x | y
    · exact via_via ..
    · rfl
  · funext a s; exact via_via ..
theorem chance_under (sh : Shape U) (Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool) (A : Threshold.Adversary (onBytes T K G) α)
    {p : (Party G → Bytes) → Prog (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool} (same : ∀ i, Quantum.Same ((toRing U).run A i) (p i)) :
    Quantum.Textbook.pr ((side U).law ((plus Γ _).run p ())) (· = true) = Γ.chance (U.run A) := by
  have e : Γ.chance (U.run A) = (Game.on Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s)).chance (U.run A) := by
    rw [chance_eq, chance_on]; rfl
  rw [pr_true, side_law, ← lazy_same _ same, play_nest _ _ (Hop.under U.V fun x s => raise (Γ.host x s)) _ (toRing U) U.first U.host U.last (fun _ => spread_serve _ _) (host_serve _ sh)
    (fun _ _ => spread_serve _ _), e, comp_on, chance_on]
  rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
