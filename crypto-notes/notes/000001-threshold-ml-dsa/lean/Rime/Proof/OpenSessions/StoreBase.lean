import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Rime.Proof.OpenSessions.Base
open Common.Hop
noncomputable section
namespace Rime.Sess.Store
open Classical Finset Function Common Rime.Open
open Shared.Games Shared.GamesRime
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z Z' α β γ δ : Type} {V : Z → Type} {V' : Z' → Type}

def Under (p : PMF α) (p' : PMF β) (Rel : α → β → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F a ≤ F' b) → avg p F ≤ avg p' F'
theorem Under.pure {a : α} {b : β} {Rel : α → β → Prop} (h : Rel a b) : Under (.pure a) (.pure b) Rel :=
  fun F F' l => by rw [avg_pure, avg_pure]; exact l a b h
theorem Under.bind {p : PMF α} {p' : PMF β} {f : α → PMF γ} {f' : β → PMF δ} {Rel : α → β → Prop} {Rel' : γ → δ → Prop}
    (h : Under p p' Rel) (h' : ∀ a b, Rel a b → Under (f a) (f' b) Rel') : Under (p.bind f) (p'.bind f') Rel' :=
  fun F F' l => by rw [avg_bind, avg_bind]; exact h _ _ fun a b r => h' a b r F F' l
theorem Under.same (p : PMF α) : Under p p Eq := fun _ _ l => avg_le_avg fun a _ => l a a rfl
theorem fx_pure (g : (z : Z) → V z) (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fx_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  show fixed g (p.bind f) = _
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask z k ih => exact ih _
theorem fx_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) :
    fixed g (f <$> p) = (fixed g p).bind fun a => .pure (f a) := fx_bind g p _
theorem fx_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fx_via (g : (z : Z) → V z) {r : (z : Z') → Prog Z V (V' z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (fx_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
theorem fx_each (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, fx_bind, h, PMF.pure_bind, ih (f := fun i => f i.succ) fun i => h i.succ, fx_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fx_loop (g : (z : Z) → V z) {n : ℕ} {f : Fin n → M ℓ W V α} {v : Fin n → α} (I : ℕ → Kept ℓ W → Prop)
    (h : ∀ (i : Fin n) K, I i K → ∃ K', fixed g (f i K) = .pure (v i, K') ∧ I (i + 1) K') {K : Kept ℓ W} (k : I 0 K) :
    ∃ K', fixed g (each (M := M ℓ W V) n f K) = .pure (v, K') ∧ I n K' := by
  induction n generalizing I K with
  | zero => exact ⟨K, congrArg (fun x => PMF.pure (x, K)) (funext fun i => i.elim0), k⟩
  | succ n ih =>
    obtain ⟨K₁, e₁, k₁⟩ := h 0 K k
    obtain ⟨K₂, e₂, k₂⟩ := ih (f := fun i => f i.succ) (v := fun i => v i.succ) (fun j => I (j + 1)) (fun i K => h i.succ K) k₁
    refine ⟨K₂, ?_, k₂⟩
    simp only [each_succ, run_bind, run_pure, fx_bind, e₁, e₂, PMF.pure_bind, fx_pure]
    exact congrArg (fun x => PMF.pure (x, K₂)) (Fin.cons_self_tail v)
theorem fx_mapM (g : (z : Z) → V z) {ι : Type} (l : List ι) {f : ι → M ℓ W V α} {v : ι → α} {K : Kept ℓ W}
    (h : ∀ i, fixed g (f i K) = .pure (v i, K)) : fixed g (l.mapM f K) = .pure (l.map v, K) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, run_bind, run_pure, fx_bind, h, ih, PMF.pure_bind, fx_pure, List.map_cons]

abbrev Tab' (ℓ : Line) (W : World ℓ.n) := (z : Dealt.Ora (Sig ℓ W)) → z.Ans
variable (g : Tab' ℓ W) (gid : Dig) (i : Parties ℓ)
def hv (x : Pt ℓ W) : x.Ans := g (.s x)
def ov (u : Use) : u.Ans := g (.own i u)
def seedsV (f : Seed) : Index ℓ → Seed × Seed := fun k => ov g i (.seeds (hv g (.offer gid i f))) (.ofNat _ k)
def cellV (s : Index ℓ → Seed × Seed) : Index ℓ → (Dig × Key × Dig) × Dig × B 8 :=
  fun k => (hv g (.ns gid i k (s k).1), hv g (.cs gid i k (s k).2))
def handleV (f : Seed) : Dig := hv g (.handle (digests (cellV g gid i (seedsV g gid i f))))
def valuesV (k : Open.Token ℓ W) : Values ℓ :=
  let tau : Dig := hv g (.tau gid i k.u k.salt k.S); let sd : Seed := ov g i (.sd tau); let cell := cellV g gid i (seedsV g gid i k.f)
  ⟨tau, seedsV g gid i k.f, cell,
    fun j => nonceOf (W := W) (placeOf ℓ i k.S.1) (xorPair (cell j).1.2 (hv g (.nonce tau j))),
    gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (ov g i (.dither tau)), sd, (hv g (.cm gid i k.S sd)).1, (hv g (.cm gid i k.S sd)).2⟩
def asks (k : Parties ℓ → Key) : (x : Ask (setting ℓ W) (Pt ℓ W)) → x.Reply Open.Point.Ans :=
  fun x => Hop.eval g (Dealt.serves (T := Sig ℓ W) i k x)
theorem fx_serves (k : Parties ℓ → Key) (p : Open.Z ℓ W α) : fixed g (p.via (Dealt.serves (T := Sig ℓ W) i k)) = fixed (asks g i k) p :=
  fx_via g (fun
    | .h _ | .f _ | .own _ => noDraw_call _
    | .pair .. => by simp only [Dealt.serves]; split <;> [exact noDraw_call _; trivial]) p
variable (k : Parties ℓ → Key) (G : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem fxH_offer (d j f) : fixed (α := Dig) (asks g i k) (Open.H (.offer d j f)) = .pure (hv g (.offer d j f)) := rfl
theorem fxH_ns (d j n x) : fixed (α := Dig × Key × Dig) (asks g i k) (Open.H (.ns d j n x)) = .pure (hv g (.ns d j n x)) := rfl
theorem fxH_cs (d j n x) : fixed (α := Dig × B 8) (asks g i k) (Open.H (.cs d j n x)) = .pure (hv g (.cs d j n x)) := rfl
theorem fxH_handle (l) : fixed (α := Dig) (asks g i k) (Open.H (.handle l)) = .pure (hv g (.handle l)) := rfl
theorem fxH_tau (d j u s S) : fixed (α := Dig) (asks g i k) (Open.H (.tau d j u s S)) = .pure (hv g (.tau d j u s S)) := rfl
theorem fxH_cm (d j S x) : fixed (α := Dig × Wraps ℓ) (asks g i k) (Open.H (.cm d j S x)) = .pure (hv g (.cm d j S x)) := rfl
theorem fxH_ct (d mu S p c s) : fixed (α := Dig) (asks g i k) (Open.H (.ct d mu S p c s)) = .pure (hv g (.ct d mu S p c s)) := rfl
theorem fxH_floor (c j n) : fixed (α := B 8) (asks g i k) (Open.H (.floor c j n)) = .pure (hv g (.floor c j n)) := rfl
theorem fxO_seeds (l) : fixed (α := Fin 160 → Seed × Seed) (asks g i k) (Open.own (.seeds l)) = .pure (ov g i (.seeds l)) := rfl
theorem fxO_dither (l) : fixed (α := Strings) (asks g i k) (Open.own (.dither l)) = .pure (ov g i (.dither l)) := rfl
theorem fxO_sd (l) : fixed (α := Seed) (asks g i k) (Open.own (.sd l)) = .pure (ov g i (.sd l)) := rfl
theorem fxO_rnd (l) : fixed (α := Key) (asks g i k) (Open.own (.rnd l)) = .pure (ov g i (.rnd l)) := rfl
theorem fxO_coins (l) : fixed (α := Fin 160 → B 8) (asks g i k) (Open.own (.coins l)) = .pure (ov g i (.coins l)) := rfl
theorem fx_seeds (f : Seed) : fixed (asks g a.i k) (Open.seeds G a f) = .pure (seedsV g G.gid a.i f) := by
  simp only [Open.seeds, fx_bind, fxH_offer, fxO_seeds, PMF.pure_bind]; rfl
theorem fx_opened (s) : fixed (asks g a.i k) (Open.opened G a s) = .pure (cellV g G.gid a.i s) :=
  fx_each _ fun _ => by simp only [fx_bind, fxH_ns, fxH_cs, PMF.pure_bind]; rfl
theorem fx_offer : fixed (asks g a.i k) (Open.offer G a) = (unif Seed).bind fun f => .pure (f, handleV g G.gid a.i f) := by
  simp only [Open.offer, fx_bind, fx_sample, fx_seeds, fx_opened, fxH_handle, PMF.pure_bind, fx_pure, handleV]
theorem fx_values (t : Open.Token ℓ W) : fixed (asks g a.i k) (Open.values G a t) = .pure (valuesV g G.gid a.i t) := by
  have e (tau : Dig) : fixed (asks g a.i k) (each _ fun j : Index ℓ => Open.H (.nonce tau j)) = .pure fun j => hv g (.nonce tau j) :=
    fx_each _ fun _ => rfl
  simp only [Open.values, fx_bind, fx_seeds, fx_opened, fxH_tau, fxH_cm, fxO_dither, fxO_sd, e, PMF.pure_bind]; rfl
def picksV (φ : Bytes → Out) (c : Open.Content ℓ) (pad : Wraps ℓ) : Fin ℓ.K → Option Pick :=
  Hop.eval (V := fun _ : Bytes => Out) φ (picks G call c pad)
theorem fx_picks {γ : (z : Z) → V z} {hash : Bytes → Prog Z V Out} {φ : Bytes → Out} (h : ∀ y, fixed γ (hash y) = .pure (φ y))
    (c : Open.Content ℓ) (pad : Wraps ℓ) : fixed γ (picks G hash c pad) = .pure (picksV G φ c pad) := by
  refine fx_each _ fun m => ?_
  have e₁ (w : Fin 8 → Bytes) : fixed γ (each 8 fun j => take 48 <$> hash (w j)) = .pure fun j => take 48 (φ (w j)) :=
    fx_each _ fun _ => by rw [fx_map, h, PMF.pure_bind]
  have e₂ (w : Fin 8 → Bytes) : fixed γ (each 8 fun j => sampleInBall <$> hash (w j)) = .pure fun j => sampleInBall (φ (w j)) :=
    fx_each _ fun _ => by rw [fx_map, h, PMF.pure_bind]
  simp only [steer, fx_bind, e₁, e₂, PMF.pure_bind, fx_pure, picksV, picks, eval_each, eval_bind, eval_map, eval_call, eval_pure]
end Rime.Sess.Store
