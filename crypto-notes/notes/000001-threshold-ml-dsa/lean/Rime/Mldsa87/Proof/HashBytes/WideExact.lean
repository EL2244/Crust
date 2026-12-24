import Common.Hops.Proof.On
import Common.OracleGames.Proof.Move
import Rime.Mldsa87.Proof.HashBytes.WideSwap
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide.Swap
open Classical Function Shared.Games Common
variable {I Q α Z Z' S β σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {VS : S → Type}
theorem lazyT_law (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) (T : Tab V) :
    lazyT ν p T = lawWith (fun z T => lazyT ν (.ask z .ret) T) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
  | ask z k ih => exact (lazyT_bind (.ask z .ret) k T).trans (congrArg (PMF.bind _) (funext fun r => ih r.1 r.2))
theorem lazy_same (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V β} (h : Quantum.Same p p') (T : Tab V) : lazy ν p T = lazy ν p' T := by
  rw [lazy_eq_map, lazy_eq_map, lazyT_law, lazyT_law, h]
theorem lazy_aside (u : (z : S) → PMF (VS z)) (ν : (z : Z) → PMF (V z)) (p : Prog (S ⊕ Z) (Two VS V) β) :
    lazy u (aside ν p) (fun _ => none) = lazy (laws u ν) p fun _ => none := by
  refine (moved _ _ _ _ _ u ν p _ _).trans ?_
  congr 1 <;> funext c <;> cases c <;> rfl
theorem beneath_call (p : Prog (S ⊕ Z) (Two VS V) β) : p.via (beneath fun z => .ask z .ret) = p :=
  (congrArg p.via (funext fun y => by cases y <;> rfl)).trans (via_call p)
theorem beside_law {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {r : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ (β : Type) (p : Prog Z V β), lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none) (u : (z : S) → PMF (VS z))
    (p : Prog (S ⊕ Z) (Two VS V) β) : lazy (laws u ν') (p.via (beneath r)) (fun _ => none) = lazy (laws u ν) p fun _ => none := by
  have e : Even ν' r ν fun z => .ask z .ret := fun β p => (h β p).trans (congrArg (lazy ν · _) (via_call p).symm)
  rw [← lazy_aside, ← lazy_aside, lazy_same u (e.same p), beneath_call]
theorem serve_sim {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} (φ : σ → τ) (Inv : σ → Prop)
    (e : ∀ x s, Inv s → h' x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    {l : α → σ → Prog Z V β} {l' : α → τ → Prog Z V β} (el : ∀ a s, Inv s → l' a (φ s) = l a s) (p : Prog Q R α) (s : σ) (hs : Inv s) :
    (p.serve h' (φ s) >>= fun r => l' r.1 r.2) = p.serve h s >>= fun r => l r.1 r.2 := by
  induction p generalizing s with
  | ret a => exact el a s hs
  | draw p k ih => exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    refine (LawfulMonad.bind_assoc (h' x (φ s)) _ _).trans (Eq.trans ?_ (LawfulMonad.bind_assoc (h x s) _ _).symm)
    rw [e x s hs, map_eq_bind, LawfulMonad.bind_assoc]
    have := keep x s hs
    generalize h x s = t at this
    induction t with
    | ret r => exact ih r.1 r.2 this
    | draw q c ih' => exact congrArg (Prog.draw q) (funext fun b => ih' b (this b))
    | ask z c ih' => exact congrArg (Prog.ask z) (funext fun b => ih' b (this b))
theorem play_sim {f : Prog Z V (I × σ)} {f' : Prog Z V (I × τ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    (φ : σ → τ) (Inv : σ → Prop) (ef : f' = (fun r => (r.1, φ r.2)) <$> f) (kf : Leaves (fun r => Inv r.2) f)
    (e : ∀ x s, Inv s → h' x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    {l : α → σ → Prog Z V β} {l' : α → τ → Prog Z V β} (el : ∀ a s, Inv s → l' a (φ s) = l a s) (A : I → Prog Q R α) :
    play f' h' l' A = play f h l A := by
  subst ef; unfold play; rw [map_eq_bind, LawfulMonad.bind_assoc]
  induction f with
  | ret y => exact serve_sim φ Inv e keep el (A y.1) y.2 kf
  | draw q c ih => exact congrArg (Prog.draw q) (funext fun b => ih b (kf b))
  | ask z c ih => exact congrArg (Prog.ask z) (funext fun b => ih b (kf b))

theorem leaves_all (p : Prog Z V β) : Leaves (fun _ => True) p := leaves_true p
def up (y : Key ⊕ Z) : Prog (Spot ⊕ Key ⊕ Z) (Seen' V) (Apart V y) := .ask (.inr y) .ret
def skip : Spot ⊕ Z → Spot ⊕ Key ⊕ Z | .inl p => .inl p | .inr z => .inr (.inr z)
def skipped : (z : Spot ⊕ Z) → Three V (skip z) → Kept V z | .inl _, v => v | .inr _, v => v
def full : (z : Spot ⊕ Z) → Prog (Spot ⊕ Z) (Kept V) (With V z) := fun | .inl p => .ask (.inl p) fun u => .ret u.1 | .inr z => .ask (.inr z) .ret
theorem skip_law (T : Tools) (ν : (z : Z) → PMF (V z)) (p : Prog (Spot ⊕ Z) (Kept V) β) :
    lazy (laws (fun _ : Spot => unif Full) ν) p (fun _ => none) = lazy (laws (fun _ : Spot => unif Full) (laws (fun _ : Key => unif Mat) ν))
      (p.via fun z => skipped z <$> call (skip z)) fun _ => none :=
  (T.tables.1 _ _ _ _ _ _ _ skip skipped p (by rintro (a | a) (b | b) h <;> simp_all [skip]) (by rintro (a | a) <;> exact PMF.map_id _)).symm
theorem streams_part (σ' : (z : Z) → Prog (Key ⊕ Z) (Apart V) (V z)) (p : Prog Z V β) {g} (hg : ∀ z, g z = full z) :
    ((p.via fun z => (σ' z).via expands).via g).via (fun z => skipped z <$> call (skip z)) =
      ((p.via σ').via up).via (byStreams fun _ => False) := by
  obtain rfl : g = full := funext hg
  rw [← via_via, via_via expands, via_via, via_via up]
  congr 1; funext y; rcases y with rho | z
  · show ((expandA shake rho).via full).via _ = (byStreams (fun _ => False) (.inr (.inl rho))).bind .ret
    rw [via_expand, via_expand, byStreams, if_neg id]; exact (bind_pure _).symm
  · rfl
theorem matrix_part (P) (σ' : (z : Z) → Prog (Key ⊕ Z) (Apart V) (V z)) (p : Prog Z V β) :
    (second (V₀ := fun _ : Spot => Full) p).via (beneath σ') = ((p.via σ').via up).via (byMatrix P) := by
  rw [second, via_via, via_via, via_via]
  congr 1; funext z
  rw [Common.via_call]; rfl
theorem part_bind (P) (σ' : (z : Z) → Prog (Key ⊕ Z) (Apart V) (V z)) (p : Prog Z V β) (k : β → Prog (Spot ⊕ Z) (Kept V) α)
    {γ : Type} (g : α → γ) : (g <$> (second p >>= k)).via (beneath σ') =
      ((p.via σ').via up).via (byMatrix P) >>= fun a => (g <$> k a).via (beneath σ') := by
  rw [map_eq_bind, LawfulMonad.bind_assoc, Common.via_bind, matrix_part]; rfl
variable (Γ : Game I R α) {ok : Q → Prop} (σ' : (z : Γ.Z) → Prog (Key ⊕ Γ.Z) (Apart Γ.V) (Γ.V z))
def opened (A : I → Prog (Ask ok) (Ask.Reply R) α) : Prog (Spot ⊕ Key ⊕ Γ.Z) (Seen' Γ.V) Bool :=
  play (((raise (Γ.first ())).via σ').via up)
    (fun | .x p, s => .ask (.inl p) fun u => .ret (u, s) | .send c _, s => ((raise (Γ.host c s)).via σ').via up)
    (fun a s => ((raise (Γ.last a s)).via σ').via up) A
theorem full_eq (T : Tools) {τ'} (t : ∀ z, τ' z = (σ' z).via expands) (A : I → Prog (Ask ok) (Ask.Reply R) α) :
    (widenFull Γ ok τ').chance A = (lazy (laws (fun _ : Spot => unif Full) (laws (fun _ : Key => unif Mat) Γ.ν))
      ((opened Γ σ' A).via (byStreams fun _ => False)) (fun _ => none) true).toReal := by
  obtain rfl : τ' = fun z => (σ' z).via expands := funext t
  refine (chance_on ..).trans ?_
  rw [skip_law T, via_play, opened, via_play]
  congr 4
  · exact (congrArg (fun p => Prog.via _ (Prog.via _ p)) (raise_lower _)).trans (streams_part _ _ fun z => by cases z <;> rfl)
  · funext x s
    refine (congrArg (fun p => Prog.via _ (Prog.via _ p)) (raise_lower _)).trans ?_
    cases x with
    | x p => rfl
    | send c h => exact streams_part _ _ fun z => by cases z <;> rfl
  · funext a s; exact (congrArg (fun p => Prog.via _ (Prog.via _ p)) (raise_lower _)).trans (streams_part _ _ fun z => by cases z <;> rfl)
theorem exact (T : Tools) : Exact := fun I Q α R Γ o ok τ' ask read σ' w A s => by
  beta_reduce
  rw [full_eq Γ σ' T s.through, swaps T]
  have e (B) : Γ.chance B = (Game.on Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s)).chance B := by
    rw [chance_on, chance_eq]; rfl
  rw [e, comp_on, chance_on, ← beside_law s.law, via_play, opened, via_play]
  congr 3
  refine (play_sim (fun t => ((), t)) (fun _ => True) ?_ (leaves_all _) (fun x t _ => ?_) (fun _ _ _ => leaves_all _) (fun a t _ => ?_) A).symm
  · exact (Common.via_bind ..).trans (congrArg (· >>= _) (matrix_part ..))
  · cases x with
    | x p =>
      obtain ⟨back, hb, hr⟩ := s.asks p.1 t
      refine (part_bind (fun _ => False) σ' (raise (Γ.host (ask p.1) t)) _ _).trans ?_
      rw [hb]
      show _ = _ <$> (byMatrix _ (.inl p) >>= _)
      rw [byMatrix, if_neg id]
      refine congrArg (Prog.ask _) (funext fun A => congrArg (Prog.ask _) (funext fun u => ?_))
      show Prog.ret (fill (ntt (read _ (back A) _ _)) _, _) = _
      rw [hr]; rfl
    | send c h => exact part_bind (fun _ => False) σ' (raise (Γ.host c t)) _ _
  · exact matrix_part ..
end Rime.Mldsa87.Wide.Swap
