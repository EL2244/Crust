import Glaze.Game.Quantum.Proof.Tosses.Plan
import Glaze.Game.Quantum.Proof.Sessions.HopsSeeds
/-! # Secrets of late commitments: steps that only read the oracle, and the hosts on both sides of the box -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Secret
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (Lock fixed_via)
open scoped ENNReal
variable {P : Plan} {Z τ β γ δ : Type} {V : Z → Type}

/-! ## Steps as programs on the answers of the oracle -/
abbrev OnG (P : Plan) := Prog (Hash P) (Hash.Ans P)
def written (z : State P) : (x : Hash P) → Option x.Ans
  | .commit s j r => z.com (s, j, r) | .toss s m => z.toss (s, m) | .crs m => z.crs m
/-- The written value, or the answer of ρ. -/
def told (ρ : (x : Hash P) → Prog Z V x.Ans) (z : State P) (x : Hash P) : Prog Z V x.Ans := (written z x).elim (ρ x) pure
theorem answer_via (ρ : (x : Hash P) → Prog Z V x.Ans) (z : State P) : answer ((direct P).via ρ) z = told ρ z := by
  funext x; cases x <;> simp only [answer, told, written, Source.via, direct, via_call]
theorem answer_direct (z : State P) : answer (direct P) z = told call z := by funext x; cases x <;> rfl
def look (d : Option (P.κ × P.V × P.U)) (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) : OnG P (Option (P.V × P.U)) := do
  match ← total (direct P) (.init P) s k r ((P.who s).sort (· ≤ ·)) 0, d with
  | none, _ => pure none
  | some m, some (k', v) => if k' = k then pure (some v) else some <$> expand (direct P) (.init P) s m
  | some m, none => some <$> expand (direct P) (.init P) s m
def vowing (s : P.S) (j : P.Id) : OnG P ((P.Fp × P.W) × P.Rnd) := do
  let x ← sample (Common.unif P.M); let r ← sample (Common.unif P.Rnd)
  (fun y : P.Fp × P.W => ((y.1, y.2 + P.enc x), r)) <$> call (R := Hash.Ans P) (.commit s j r)
section
variable (σ : Source P V) (z : State P)
theorem init_commit (s j r) : Prog.via (α := P.Fp × P.W) (answer σ z) (answer (direct P) (.init P) (.commit s j r)) = answer σ z (.commit s j r) :=
  via_call (answer σ z) (.commit s j r)
theorem init_toss (s m) : Prog.via (α := P.V) (answer σ z) (answer (direct P) (.init P) (.toss s m)) = answer σ z (.toss s m) :=
  via_call (answer σ z) (.toss s m)
theorem init_crs (m) : Prog.via (α := P.U) (answer σ z) (answer (direct P) (.init P) (.crs m)) = answer σ z (.crs m) :=
  via_call (answer σ z) (.crs m)
theorem init_total (s k r) : ∀ l m, (total (direct P) (.init P) s k r l m).via (answer σ z) = total σ z s k r l m
  | [], _ => rfl
  | j :: l, m => by simp only [total, Common.via_bind, init_commit, via_if, Common.via_pure, init_total s k r l]
theorem init_expand (s m) : (expand (direct P) (.init P) s m).via (answer σ z) = expand σ z s m := by
  simp only [expand, Common.via_bind, init_toss, via_if, Common.via_map, init_crs, Common.via_pure]
theorem host_read (b s k r) : host σ b (.read s k r) z = (·, z) <$> (look (z.done s) s k r).via (answer σ z) := by
  simp only [host]
  refine congrArg (fun p : Prog Z V (Option (P.V × P.U)) => (·, z) <$> p) ?_
  rw [look, Common.via_bind, init_total]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | m
  · rfl
  rcases z.done s with _ | ⟨k', v⟩
  · dsimp only; rw [Common.via_map, init_expand]
  · dsimp only; split_ifs; exacts [rfl, by rw [Common.via_map, init_expand]]
theorem host_G (b x) : host σ b (.G x) z = (·, z) <$> (call x : OnG P x.Ans).via (answer σ z) := by rw [via_call]; rfl
/-- The state after a commitment. -/
def bound (a : P.S × P.Id) (c : P.Fp × P.W) (o : Option P.Rnd) : State P := { z with vowed := update z.vowed a (some (c, o)) }
theorem vow_eq (s j) : vow σ s j z = (fun y => (y.1, bound z (s, j) y.1 (some y.2))) <$> (vowing s j).via (answer σ z) := by
  refine congrArg (Prog.draw _) (funext fun x => congrArg (Prog.draw _) (funext fun r => ?_))
  show _ = _ <$> Prog.via _ (_ <$> _)
  rw [Common.via_map, via_call, Functor.map_map]
  exact bind_pure_comp ..
end
theorem calls_total (s k r) : ∀ l m, Law.Calls (fun _ => true) (total (direct P) (.init P) s k r l m) l.length
  | [], _ => trivial
  | j :: l, _ => calls_le (calls_one (Hash.commit s j (r j))) (fun _ => calls_ite (calls_total s k r l _) trivial) (by simp [Nat.add_comm])
theorem calls_expand (s m) : Law.Calls (fun _ => true) (expand (direct P) (.init P) s m) 2 :=
  calls_le (calls_one (Hash.toss s m)) (fun _ => calls_ite (Law.calls_map.2 (calls_one (Hash.crs m))) trivial) le_rfl
theorem calls_look (d s k r) : Law.Calls (fun _ => true) (look (P := P) d s k r) (P.N + 2) := by
  refine calls_le (calls_total ..) (m := 2) (fun y => ?_) (by rw [length_sort]; have := P.few s; omega)
  rcases y with _ | m
  · trivial
  rcases d with _ | ⟨k', v⟩
  exacts [Law.calls_map.2 (calls_expand ..), calls_ite trivial (Law.calls_map.2 (calls_expand ..))]
theorem calls_vowing (s j) : Law.Calls (fun _ => true) (vowing (P := P) s j) 1 := fun _ _ _ _ => Law.calls_map.2 (calls_one _)

/-! ## Laws of such steps -/
theorem lawWith_told {H : (y : Z) → τ → PMF (V y × τ)} {T : τ} {ρ : (x : Hash P) → Prog Z V x.Ans} {f : (x : Hash P) → x.Ans}
    (e : ∀ x, lawWith H (ρ x) T = .pure (f x, T)) (p : OnG P β) : lawWith H (p.via ρ) T = (fixed f p).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (lawWith_seq H (ρ x) _ T).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem under_told {σ Q : Type} {R : Q → Type} {H : (y : Z) → τ → PMF (V y × τ)} {T : τ} {ρ : (x : Hash P) → Prog Z V x.Ans} {f : (x : Hash P) → x.Ans}
    (e : ∀ x, lawWith H (ρ x) T = .pure (f x, T)) {h : (x : Q) → σ → Prog Z V (R x × σ)} {x s} {p : OnG P β} {o : β → R x} {n : β → σ}
    (e' : h x s = (fun y => (o y, n y)) <$> p.via ρ) : Common.under H h x (s, T) = (fixed f p).map fun y => (o y, n y, T) := by
  rw [Common.under, e', lawWith_map, lawWith_told e, PMF.map_comp, PMF.map_comp]; rfl
theorem fixed_told {g : (y : Z) → V y} {ρ : (x : Hash P) → Prog Z V x.Ans} {f : (x : Hash P) → x.Ans}
    (e : ∀ x, fixed g (ρ x) = .pure (f x)) (p : OnG P β) (F : β → γ) : fixed g (F <$> p.via ρ) = (fixed f p).map F := by
  rw [fixed_map, fixed_via e]
theorem told_law {H : (y : Z) → τ → PMF (V y × τ)} {T : τ} {ρ : (x : Hash P) → Prog Z V x.Ans} {f : (x : Hash P) → x.Ans}
    (e : ∀ x, lawWith H (ρ x) T = .pure (f x, T)) (z : State P) (x) : lawWith H (told ρ z x) T = .pure ((written z x).getD (f x), T) := by
  unfold told; cases written z x; exacts [e x, rfl]
theorem told_fixed {g : (y : Z) → V y} {ρ : (x : Hash P) → Prog Z V x.Ans} {f : (x : Hash P) → x.Ans}
    (e : ∀ x, fixed g (ρ x) = .pure (f x)) (z : State P) (x) : fixed g (told ρ z x) = .pure ((written z x).getD (f x)) := by
  unfold told; cases written z x; exacts [e x, rfl]

/-! ## The hosts -/
/-- The oracle, the cell of a late commitment and its secret. -/
inductive Cel (P : Plan) | hash (x : Hash P) | own (a : P.S × P.Id) | name (a : P.S × P.Id)
abbrev Cel.Ans : Cel P → Type | .hash x => x.Ans | .own _ => P.Fp × P.W | .name _ => P.Rnd
def Cel.law : (x : Cel P) → PMF x.Ans | .hash x => hashLaw P x | .own _ => Common.unif _ | .name _ => Common.unif _
instance [Countable P.V] [Countable P.U] (x : Cel P) : Countable x.Ans := by cases x <;> infer_instance
def up (x : Hash P) : Prog (Cel P) Cel.Ans x.Ans := call (R := Cel.Ans) (.hash x)
/-- A late holder commits by the cell of its site, and asks for its secret at the opening. -/
def keyed : (x : Call P) → State P → Prog (Cel P) Cel.Ans (x.Ans × State P)
  | .commit s j, z => match z.vowed (s, j) with
    | some c => pure (c.1, z)
    | none => if j ∈ P.late s then .draw (Common.unif P.M) fun x => .ask (.own (s, j)) fun y =>
        .ret ((y.1, y.2 + P.enc x), bound z (s, j) (y.1, y.2 + P.enc x) none) else vow ((direct P).via up) s j z
  | .reveal s j _, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => .ask (.name (s, j)) fun r => .ret (r, bound z (s, j) c (some r))
    | none => pure (default, z)
  | x, z => host ((direct P).via up) false x z
/-- The oracle, and fingerprints and pads of late commitments. -/
abbrev Halves (P : Plan) : Hash P ⊕ (P.S × P.Id) ⊕ (P.S × P.Id) → Type := Two (Hash.Ans P) (Two (fun _ => P.Fp) fun _ => P.W)
abbrev Halves.law (P : Plan) : (z : Hash P ⊕ (P.S × P.Id) ⊕ (P.S × P.Id)) → PMF (Halves P z) :=
  laws (hashLaw P) (laws (fun _ => Common.unif P.Fp) fun _ => Common.unif P.W)
def left (x : Hash P) : Prog _ (Halves P) x.Ans := call (R := Halves P) (.inl x)
/-- `veiled`, with the fingerprint and the pad of a late commitment in cells. -/
def split : (x : Call P) → State P → Prog _ (Halves P) (x.Ans × State P)
  | .commit s j, z => match z.vowed (s, j) with
    | some c => pure (c.1, z)
    | none => if j ∈ P.late s then .ask (.inr (.inl (s, j))) fun fp => .draw (Common.unif P.W) fun w =>
        .ret ((fp, w), bound z (s, j) (fp, w) none) else vow ((direct P).via left) s j z
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => .draw (Common.unif P.Rnd) fun r => .ask (.inr (.inr (s, j))) fun pad => .ret (r, shown z s j k c r pad)
    | none => pure (default, z)
  | x, z => host ((direct P).via left) false x z
end Glaze.Game.Quantum.Tossing.Secret
