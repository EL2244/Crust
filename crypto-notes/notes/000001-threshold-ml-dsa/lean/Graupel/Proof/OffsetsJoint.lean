import Common.Hops.Proof.LawVia
import Graupel.Statement.Reductions.StoredShares
open Common Common.Hop
noncomputable section
namespace Graupel.Proof.Offsets
universe u v
open Classical Finset Function Common
open Common (Game Layer Nothing)
variable {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {n : ℕ} {m : Type → Type u} [Monad m] {m' : Type → Type v} [Monad m'] {I Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type}

structure Keeps (F : (α : Type) → m α → m' α) : Prop where
  pure : ∀ {α : Type} (a : α), F _ (pure a) = pure a
  bind : ∀ {α β : Type} (p : m α) (f : α → m β), F _ (p >>= f) = F _ p >>= fun a => F _ (f a)
theorem keeps_fixed (g : (z : Z) → V z) : Keeps (m := Prog Z V) (m' := PMF) fun _ => fixed g := ⟨fun _ => rfl, fixed_bind g⟩
theorem keeps_via {Q' : Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) :
    Keeps (m := Prog Q R) (m' := Prog Q' R') fun _ => Prog.via h := ⟨fun _ => rfl, via_bind h⟩
variable {F : (α : Type) → m α → m' α}
theorem Keeps.each (h : Keeps F) {k : ℕ} (f : Fin k → m α) : F _ (Common.each k f) = Common.each k fun i => F _ (f i) := by
  induction k with
  | zero => exact h.pure _
  | succ k ih => simp only [Common.each, h.bind, ih, h.pure]
omit [AddCommGroup M] [AddCommGroup N] in
theorem Keeps.streams (h : Keeps F) (read : Cell n → m (M × N)) (cell hidden known) :
    F _ (Offsets.streams read cell hidden known) = Offsets.streams (fun z => F _ (read z)) cell hidden known := by
  simp only [Offsets.streams, h.each, apply_ite (F _), h.pure]
theorem Keeps.answer (h : Keeps F) (G : Setting K N n) (c : Cut) (read : Cell n → m (M × N)) (flood : Rid n → Fin n → m N)
    (q : Call K M N n) (s) : F _ (G.answer c read flood q s) = G.answer c (fun z => F _ (read z)) (fun ρ j => F _ (flood ρ j)) q s := by
  cases q <;> simp only [Setting.answer, h.pure]
  all_goals split <;> simp only [apply_ite (F _), h.bind, h.pure, h.streams]
omit [AddCommGroup M] [AddCommGroup N] in
theorem streams_pure (g : Cell n → M × N) (cell : Fin n → Cell n) (hidden known) :
    streams (m := PMF) (fun z => PMF.pure (g z)) cell hidden known = PMF.pure fun k => if hidden k then g (cell k) else known k := by
  have each_pure {α : Type} : ∀ (k : ℕ) (a : Fin k → α), each (M := PMF) k (fun i => PMF.pure (a i)) = PMF.pure a := by
    intro k
    induction k with
    | zero => exact fun a => congrArg PMF.pure (Subsingleton.elim _ _)
    | succ k ih =>
      intro a
      show (PMF.pure (a 0)).bind _ = _
      rw [PMF.pure_bind, ih]
      exact (PMF.pure_bind ..).trans (congrArg PMF.pure (Fin.cons_self_tail a))
  rw [← each_pure, streams]
  exact congrArg _ (funext fun k => (apply_ite PMF.pure ..).symm)

namespace Setting
variable (G : Setting K N n) (x : M)
def plus : (q : Call K M N n) → q.Reply → q.Reply
  | .opens .., v => v.map (· + x)
  | .peek r _ i, v => v.map (· + G.ell r i • x)
  | _, v => v
def joint (draw : Rid n → Weights K M N → m N) (h : (q : Call K M N n) → σ → m (q.Reply × σ)) :
    (q : Call K M N n) → (Rid n → Option N) × σ → m (q.Reply × (Rid n → Option N) × σ)
  | .list p w, t => h (.list p w) t.2 >>= fun r => match r.1 with
    | some (ρ, i, v) => (t.1 ρ).elim (draw ρ w) pure >>= fun z =>
        pure (some (ρ, i, v + G.ell ρ.task.target i • (z - w.const)), update t.1 ρ (some z), r.2)
    | none => pure (none, t.1, r.2)
  | q, t => h q t.2 >>= fun r => pure (G.plus x q r.1, t.1, r.2)
theorem joint_keeps (hF : Keeps F) (draw : Rid n → Weights K M N → m N) (h : (q : Call K M N n) → σ → m (q.Reply × σ)) (q t) :
    F _ (G.joint x draw h q t) = G.joint x (fun ρ w => F _ (draw ρ w)) (fun q s => F _ (h q s)) q t := by
  cases q <;> simp only [joint, hF.bind, hF.pure]
  refine congrArg _ (funext fun r => ?_)
  split
  · rw [hF.bind]; simp only [hF.pure]; cases t.1 _ <;> simp only [Option.elim, hF.pure]
  · exact hF.pure _
theorem nest_adds (Y : Weights K M N → PMF N) (h : (q : Call K M N n) → σ → Prog Z V (q.Reply × σ)) :
    Law.nest (G.adds x Y) h = G.joint x (fun _ w => sample (Y w)) h := by
  funext q t
  cases q
  case list p w =>
    refine (Law.bind_assoc ..).trans (congrArg _ (funext fun r => ?_))
    rcases r with ⟨_ | ⟨ρ, i, v⟩, s⟩
    · rfl
    · show Prog.bind (Prog.serve h (Prog.bind ((t.1 ρ).elim _ _) _) s) _ = Prog.bind ((t.1 ρ).elim _ _) _
      cases t.1 ρ <;> rfl
  all_goals exact Law.bind_assoc ..
end Setting

def verdict (f : PMF (I × σ)) (h : (q : Q) → σ → PMF (R q × σ)) (A : I → Prog Q R Bool) : PMF Bool :=
  f.bind fun y => (lawWith h (A y.1) y.2).map Prod.fst
theorem fixed_serve (g : (z : Z) → V z) (h : (q : Q) → σ → Prog Z V (R q × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun q t => fixed g (h q t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask q k ih => exact (fixed_bind g (h q s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_play (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (q : Q) → σ → Prog Z V (R q × σ)) (A : I → Prog Q R Bool) :
    fixed g (play f h (fun a _ => pure a) A) = verdict (fixed g f) (fun q s => fixed g (h q s)) A := by
  simp only [play, fixed_bind, fixed_serve]; rfl
theorem via_play {Z' : Type} {V' : Z' → Type} (e : (z : Z) → Prog Z' V' (V z)) (f : Prog Z V (I × σ))
    (h : (q : Q) → σ → Prog Z V (R q × σ)) (A : I → Prog Q R Bool) :
    (play f h (fun a _ => pure a) A).via e = play (f.via e) (fun q s => (h q s).via e) (fun a _ => pure a) A := by
  simp only [play, via_bind, via_serve]; rfl
theorem lawWith_follow {h : (q : Q) → σ → PMF (R q × σ)} {h' : (q : Q) → τ → PMF (R q × τ)} (L : τ → σ) (Inv : τ → Prop)
    (step : ∀ q t, Inv t → h q (L t) = (h' q t).map fun r => (r.1, L r.2))
    (keep : ∀ q t, Inv t → ∀ r ∈ (h' q t).support, Inv r.2) (p : Prog Q R α) {t : τ} (ht : Inv t) :
    (lawWith h p (L t)).map Prod.fst = (lawWith h' p t).map Prod.fst := by
  induction p generalizing t with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw p k ih => simp only [lawWith, PMF.map_bind, ih _ ht]
  | ask q k ih =>
    simp only [lawWith, PMF.map_bind, step q t ht, PMF.bind_map]
    exact bind_congr_on fun r hr => ih r.1 (keep q t ht r hr)

theorem aside_under (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Q R α) :
    aside ν (p.via fun q => call (Sum.inl q) : Prog (Q ⊕ Empty) (Two R Nothing) α) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask q k ih => exact congrArg _ (funext ih)
theorem Setting.outer_run (G : Setting K N n) (x : M) (Y : Weights K M N → PMF N)
    (A : (Fin n → M) → Prog (Call K M N n) Call.Reply Bool) (i) :
    (G.outer x Y).run A i = Prod.fst <$> (A i).serve (G.adds x Y) fun _ => none := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_under (fun e => e.elim) _)
  rw [via_map, via_serve]; rfl
theorem play_nest {h : (q : Q) → τ → Prog Q R (R q × τ)} (t : τ) (f : Prog Z V (I × σ)) (h' : (q : Q) → σ → Prog Z V (R q × σ))
    (A : I → Prog Q R Bool) : play f h' (fun a _ => pure a) (fun i => Prod.fst <$> (A i).serve h t) =
      play ((fun y => (y.1, t, y.2)) <$> f) (Law.nest h h') (fun a _ => pure a) A := by
  refine Eq.trans (congrArg (Prog.bind f) (funext fun y => ?_)) (Law.map_bind ..).symm
  refine Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_serve (A y.1) t y.2)).symm
  refine Eq.trans ?_ (Law.map_bind ..).symm
  exact (congrArg (Prog.bind · _) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
end Graupel.Proof.Offsets
