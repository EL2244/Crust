import Common.Hops.Proof.LawVal
import Graupel.Proof.Games.Base.Mean
import Graupel.Proof.Gauss.Core.Sis
import Graupel.Statement.Reductions.SignAttempts
open Common Common.Hop Graupel.Lock
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common
open Common (Game)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Lock (Stage)
open scoped ENNReal
variable {Q Q' Z I X α α' β γ δ ρ σ κ : Type} {R : Q → Type} {V : Z → Type}

def Ready (C : Caps) (x : Open) (t : Tries β) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
def staged (h : Option Held) : Stage (Vec 5 Fq) := h.elim .over fun h => .ready h.1 h.2.1 h.2.2
def Tries.shut (t : Tries β) (x : Open) : Tries β :=
  { t with used := (x.no, x.k) :: t.used, stage := update t.stage x.τ .over }
def Tries.opened (t : Tries β) (x : Open) (mu : Bytes) (h : Option Held) : Tries β :=
  { t with used := (x.no, x.k) :: t.used, stage := update t.stage x.τ (staged h), mus := mu :: t.mus }
def Tries.closed (t : Tries β) (x : Close) : Tries β := { t with stage := update t.stage x.τ .over }
def Tries.grown (t : Tries β) (s : σ) : Option (ρ × List β × σ) → Option ρ × Tries β × σ
  | some r => (some r.1, { t with blocks := t.blocks ++ r.2.1 }, r.2.2)
  | none => (none, t, s)
section
variable (c : Code R V β γ ρ σ) (C : Caps) (pk : PK) {t : Tries β} (s : σ) {x : Open} {b : β} {y : Close}
theorem serve_ora (z : Z) (s : Tries β × σ) : c.serve C pk (.ora z) s = (·, s) <$> c.ora s.2 z := rfl
theorem serve_more (x : γ) : c.serve C pk (.more x) (t, s) = t.grown s <$> c.more x t.blocks.length s :=
  congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
theorem serve_refused (h : ∀ b, ¬ Ready C x t b) : c.serve C pk (.use (.moment x)) (t, s) = pure (none, t, s) := by
  rw [Code.serve]; split
  · next b e e' => exact if_neg fun u => h b ⟨e, e', u⟩
  · rfl
theorem serve_split (h : Ready C x t b) (m : x.m = none) :
    c.serve C pk (.use (.moment x)) (t, s) = (fun w => (some (w, none), t.shut x, s)) <$> c.split x b := by
  rw [Code.serve, h.1, h.2.1]; refine (if_pos h.2.2).trans ?_; rw [m]; rfl
theorem serve_opens (h : Ready C x t b) {m : Bytes} (e : x.m = some m) :
    c.serve C pk (.use (.moment x)) (t, s) = digest (c.hash s) pk m >>= fun mu => c.opens x mu b s >>= fun r =>
      pure (some (r.1, r.2.1.map (·.2.1.v)), t.opened x mu r.2.1, r.2.2) := by
  rw [Code.serve, h.1, h.2.1]; refine (if_pos h.2.2).trans ?_; rw [e]; rfl
theorem serve_lock {n a z} (h : t.stage y.τ = .ready n a z) :
    c.serve C pk (.use (.lock y)) (t, s) = (fun v => (some v, t.closed y, s)) <$> c.closes y (n, a, z) := by
  rw [Code.serve, h]; rfl
theorem serve_locked (h : ∀ n a z, t.stage y.τ ≠ .ready n a z) : c.serve C pk (.use (.lock y)) (t, s) = pure (none, t, s) := by
  rw [Code.serve]; split
  · next n a z e => exact (h n a z e).elim
  · rfl
end

def Yields (ev : Prog Q R δ → X) (p : Prog Q R α) (a : α) : Prop := ∀ k, ev (p >>= k) = ev (k a)
section
variable {ev : Prog Q R δ → X} {p : Prog Q R α} {a : α} {hash : Bytes → Prog Q R Out} {v : Bytes → Out}
theorem Yields.pure (a : α) : Yields ev (Pure.pure a) a := fun _ => rfl
theorem Yields.bind {f : α → Prog Q R α'} {b} (h : Yields ev p a) (h' : Yields ev (f a) b) : Yields ev (p >>= f) b :=
  fun k => by rw [LawfulMonad.bind_assoc, h, h']
theorem Yields.map (f : α → α') (h : Yields ev p a) : Yields ev (f <$> p) (f a) := h.bind (.pure _)
theorem Yields.each {n : ℕ} {f : Fin n → Prog Q R α} {w : Fin n → α} (h : ∀ i, Yields ev (f i) (w i)) :
    Yields ev (Common.each n f) w := by
  induction n with
  | zero => exact fun k => congrArg (fun w => ev (k w)) (Subsingleton.elim _ _)
  | succ n ih => exact Fin.cons_self_tail w ▸ (h 0).bind ((ih fun i => h i.succ).bind (.pure _))
theorem Yields.of_fixed {g : (z : Z) → V z} {p : Prog Z V α} (h : Common.fixed g p = .pure a) :
    Yields (Common.fixed g : Prog Z V δ → _) p a := fun k => by rw [fixed_bind, h, PMF.pure_bind]
theorem Yields.fixed {g : (z : Z) → V z} {p : Prog Z V α} (h : Yields (Common.fixed g : Prog Z V α → _) p a) :
    Common.fixed g p = .pure a := (congrArg _ (bind_pure p).symm).trans (h Pure.pure)
theorem Yields.call (g : (z : Z) → V z) (z : Z) : Yields (Common.fixed g : Prog Z V δ → _) (Common.call z) (g z) := fun _ => rfl
def ballsOf (v : Bytes → Out) (o : Fin 16 → Out) (j : Fin 16) : Challenge := sampleInBall (v (take 48 (o j)))
def armOf (E : Engine) (v : Bytes → Out) (b : E.Block) (k : Fin 7) (s : Pair) (γ : Gamma) (o : Fin 16 → Out) : Option Picked :=
  (firstGood (ballsOf v o)).map fun j => let r := E.gate b k (ballsOf v o j) s γ; ⟨j, r.1, r.2⟩
def keepOf (v : Bytes → Out) (s y : Pair) (o : Fin 16 → Out) (a : Option Picked) : Option Held :=
  a.map fun a => (short (o a.pick), a, modq (y.1 + scale (ballsOf v o a.pick) s.1))
def Valid (v : Bytes → Out) (pk : PK) (f : Bytes × Sig) : Prop := size (centred f.2.z) < 524288 - 196 ∧
  f.2.ct = take 48 (v (muOf v pk f.1 ++ w1Encode (highOf v pk f.2)))
def forgesOf (v : Bytes → Out) (pk : PK) (o : Output) (mus : List Bytes) : Bool :=
  o.elim false fun f => decide (Valid v pk f ∧ muOf v pk f.1 ∉ mus)
variable (h : ∀ y, Yields ev (hash y) (v y))
include h
theorem yields_digest (pk m) : Yields ev (digest hash pk m) (muOf v pk m) := (h _).bind ((h _).bind (.pure _))
theorem yields_balls (o) : Yields ev (balls hash o) (ballsOf v o) := .each fun _ => (h _).map _
theorem yields_arm (E b k s γ o) : Yields ev (arm E hash b k s γ o) (armOf E v b k s γ o) := (yields_balls h o).map _
theorem yields_keep (s y o a) : Yields ev (keep hash s y o a) (keepOf v s y o a) := by
  cases a; exacts [.pure _, (h _).map _]
theorem yields_recompute (pk m y) : Yields ev (recompute hash pk m y) (muOf v pk m, highOf v pk y, sampleInBall (v y.ct)) :=
  (yields_digest h pk m).bind ((h _).bind (.pure _))
theorem yields_verify (pk m y) : Yields ev (verify hash pk m y) (Valid v pk (m, y)) :=
  (yields_recompute h pk m y).bind ((h _).bind (.pure _))
end
theorem yields_forges {ev : Prog Q R δ → X} (c : Code R V β γ ρ σ) (pk o) (s : Tries β × σ) {v : Bytes → Out}
    (h : ∀ y, Yields ev (c.hash s.2 y) (v y)) : Yields ev (c.forges pk o s) (forgesOf v pk o s.1.mus) := by
  cases o; exacts [.pure _, (yields_verify h _ _ _).bind ((yields_digest h _ _).bind (.pure _))]
def seen (g : (z : Inner) → z.Ans) (set : Cover) (y : Bytes) : Out := (set y).getD (g (.inl (.h y)))
theorem yields_read {ev : Prog Q R δ → X} {up : (z : Inner) → Prog Q R z.Ans} {g : (z : Inner) → z.Ans}
    (h : ∀ z, Yields ev (up z) (g z)) (set y) : Yields ev (read up set y) (seen g set y) := by
  unfold read seen; cases set y; exacts [h _, .pure _]
theorem pick_ok {c : Fin 16 → Challenge} {j} (h : firstGood c = some j) : GoodChallenge (c j) := by
  simpa using List.find?_some (p := fun j => decide (GoodChallenge (c j))) h
instance : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance

theorem serve_hosting (C : Caps) (code : κ → Code R V β γ ρ σ) (key : κ → PK) (k : κ)
    (p : Prog (Call Z γ) (Call.Reply V ρ) α) (s : Tries β × σ) :
    p.serve (hosting C code key) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve ((code k).serve C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q R) ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
def run (c : Code R V β γ ρ σ) (C : Caps) (pk : PK) (last : α → Tries β × σ → Prog Q R δ)
    (p : Prog (Call Z γ) (Call.Reply V ρ) α) (s : Tries β × σ) : Prog Q R δ := p.serve (c.serve C pk) s >>= fun r => last r.1 r.2
theorem chance_mean (ν : (z : Q) → PMF (R z)) (C : Caps) (code : κ → Code R V β γ ρ σ) (key : κ → PK) (law : PMF κ)
    (i : κ → I) (s : Tries β × σ) (last : α → κ × Tries β × σ → Prog Q R Bool) (B) :
    (Game.on ν ((fun k => (i k, k, s)) <$> sample law) (hosting C code key) last).chance B = (avg law fun k =>
      lazy ν (run (code k) C (key k) (fun o s => last o (k, s)) (B (i k)) s) (fun _ => none) true).toReal := by
  rw [chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => congrArg (lazy ν · _ true) ?_)))
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
end Graupel.Proof.Sign
