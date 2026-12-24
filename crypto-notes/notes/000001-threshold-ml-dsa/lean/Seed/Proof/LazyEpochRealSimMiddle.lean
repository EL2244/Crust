import Seed.Proof.LazyEpochRealSession
import Seed.Proof.LazyEpochRealSimPhase
import Seed.Proof.LazyPhaseDigests
/-! # The layer between the outer one and the simulated phase, with digests kept -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.ER.Sim
open Classical Common Function Finset Seed.Phase Seed.Phase.Real Seed.Lz.Ph
section Keeper
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} {Hs : Type} [Fintype Hs] [Nonempty Hs]
  (c : Code w.toCore Hs) (s : Ph.Kept w Hs) (A B : ℕ)
theorem pays_pass {v : KCall w.toCore → ℕ} (u : KCall w.toCore) {β : Type} (g : u.Reply Sd Cn → β) {n : ℕ}
    (h : v u ≤ n) : Pays (hashCells w Hs) v n fun e =>
      (fun r => (r.1, keep (patch s e).1 r.2)) <$> (fun a => (g a, s.1)) <$> askK Sd Cn u := by
  simp only [Functor.map_map, fun e => keep_same s e (Classical.arbitrary _)]
  exact (pays_call h).map _
def roundD {w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (u : DCall w Hs) : Bool :=
  u matches .act (.round ..)
theorem pays_keeper (u : DCall w.toCore Hs) : Pays (hashCells w Hs) (cost Ph.isRound A B)
    (cost roundD (40 * (Ph.wide F * Ph.wide F) + A) (2 + B) u)
    (keeper (Sd := Sd) (Cn := Cn) c · u s) := by
  let e₀ : Hashes w.toCore Hs := Classical.arbitrary _
  have l : B ≤ 2 + B := by omega
  rcases u with (j | j | ⟨j, y⟩ | t) | a | a | ⟨δ, b, i, j, v⟩ | ⟨δ, b, i, v⟩
  · exact pays_pass s _ id l
  · exact pays_pass s _ id l
  · have := wide_sq (F := F)
    have up : Knows (hashCells w Hs) (1 + 1) fun e => upX (patch s e).1 c s.1 j y :=
      ((c_patch s (.part none)).pair (c_patch s (.slice none))).of_fixes fun e e' q =>
        upX_same c (patch_agree s e e') (congrArg Prod.fst q) (congrArg Prod.snd q) j y
    simp only [keeper, handle, Functor.map_map]
    refine Pays.mono (up.spend
      (b := A + (20 * (Ph.wide F * Ph.wide F) + (11 * (Ph.wide F * Ph.wide F) + 4 * Ph.wide F)))
      (f := fun x e => (fun o : Option (Option (Post F w.τ)) => (o.map (·.map fun u => (dgCtx (patch s e).1 c u.1,
        dgB (patch s e).1 c u.2.1, u.2.2)),
        keep (patch s e).1 (s.1 ∪ (o.join.map (Real.shown (patch s e).1 c y)).getD ∅))) <$>
          askK Sd Cn (.act (.round j x))) fun x => Pays.mapKnows (pays_call le_rfl) fun o => Knows.pair ?_ ?_)
      (by simp only [cost, roundD, if_true]; omega)
    · exact k_opt o fun o => k_opt o fun u => (((k_dgCtx c (c_patch s) u.1).pair (k_dgB c (c_patch s) u.2.1)).map
        fun r => (r.1, r.2, u.2.2)).mono (by omega)
    · rcases o.join with _ | u
      · exact (k_keep s ∅).mono (by simp)
      · refine ((k_shown c (c_patch s) y u).bind (b := 4 * Ph.wide F) (f := fun A e => if #A ≤ 4 * Ph.wide F then
          some (keep (patch s e).1 (s.1 ∪ A)) else none) fun A => ?_).of_fixes fun e e' q => ?_
        · by_cases l : #A ≤ 4 * Ph.wide F
          · simpa only [l, if_true] using ((k_keep s A).map some).mono l
          · simpa only [l, if_false] using knows_const none
        · simpa only [shown_card, if_true, Option.some.injEq, Option.map_some, Option.getD_some] using q
  · exact pays_pass s _ id l
  · exact pays_pass s _ id l
  · have := ((c_patch s a).pair (k_keep s {a})).map fun r => r
    simp only [keeper, handle, map_pure, insert_eq, union_comm {a}]
    exact this.pays.mono (Nat.le_add_right 2 B)
  · simp only [keeper, handle, fun e => pick_same (t := In.run) (patch_agree s e e₀)]
    rcases pick (patch s e₀).1 s.1 .run δ with _ | r
    · simp only [map_pure, fun e => keep_same s e e₀]
      exact ((((((((knows_one (Point F w.τ)).row v).row j).row i).row b).row δ).fst.snd.map (·, _)).mono
        (show 1 ≤ 2 + B by omega)).pays
    · exact pays_pass s _ id l
  · simp only [keeper, handle, fun e => upWeigh_same c (patch_agree s e e₀)]
    rcases upWeigh (patch s e₀).1 c s.1 δ v with _ | r
    · simp only [map_pure, fun e => keep_same s e e₀]
      exact (((((((knows_one G).row v).row i).row b).row δ).snd.snd.map (·, _)).mono (show 1 ≤ 2 + B by omega)).pays
    · exact pays_pass s _ id l
end Keeper

open Seed.Keys Seed.KeysSim Seed.EpochReal Seed.EpochReal.World
variable {w : EpochReal.World} {Q T β : Type} {P : Q → Type}
abbrev Plain (w : EpochReal.World) := w.keys.State w.Lb
def up (x : w.Fixed) (σ : Plain w) : (sim x).State w.Lb := ⟨σ.named, σ.keys.to _, σ.held⟩
def dn {x : w.Fixed} (σ : (sim x).State w.Lb) : Plain w := ⟨σ.named, σ.keys.to _, σ.held⟩
abbrev Asks (w : EpochReal.World) := Prog w.SeedCall (Session.Real.XCall.Reply w.Y w.Ss)
def askX (y : w.SeedCall) : Asks w (y.Reply w.Y w.Ss) := call y
def tailVia (r : w.Run) (u v : w.R) : Asks w (Fin 205 → Zp) :=
  (fun a : Option (Option (w.p.Tail (w.row v))) => (a.join.map (Setup.tail205 w.p)).getD 0) <$>
    if v = u then askX (onGame (.testTail r (w.row v))) else askX (onGame (.tail r (w.row v)))
def tailsVia (r : w.Run) (u : w.R) : Asks w (List (w.R × (Fin 205 → Zp))) :=
  (univ : Finset w.R).toList.mapM fun v => (v, ·) <$> tailVia r u v
def pointVia (r : w.Run) (T : Tails w.R) : w.KeysCall → Asks w (Tails w.R)
  | .act (.corrupt j) => (fun a : Option (Option _) => (a.join.map fun t => Function.update T j (tails t)).getD T) <$>
      askX (onGame (.tailPoint r j))
  | _ => pure T
abbrev Digests (w : EpochReal.World) := Ph.Kept (KeysOpen.base w.keys) w.Dg
abbrev Mid (w : EpochReal.World) (T : Type) := (Option (w.Run × Tails w.R) × Digests w) × T × Plain w
variable (c : Code w.keys.keys w.Dg) (ψ : w.Pr → w.Ss)
/-- The layer middle over a host A for the session and hosts for the start, the sender and calls on objects. -/
def mid (e : Hashes w.keys.keys w.Dg) (A : (y : w.SeedCall) → T → Prog Q P (y.Reply w.Y w.Ss × T))
    (Bg : Finset Zp → Finset Zp → w.R → Plain w → Prog Q P (Unit × Plain w))
    (Sl : (y : Timelock.Call w.Lb w.C) → Plain w → Prog Q P (y.Reply × Plain w))
    (Kh : Tails w.R → (y : KCall w.keys.keys) → Plain w → Prog Q P (y.Reply w.Sd w.Cn × Plain w)) :
    (u : w.Inner) → Mid w T → Prog Q P (u.Reply × Mid w T)
  | .seed y, s => (fun a => (a.1, s.1, a.2, s.2.2)) <$> A y s.2.1
  | .begin r u a, s => (tailsVia r u).serve A s.2.1 >>= fun l =>
      let T : Tails w.R := fun j q => if j = 0 then ((l.1.find? (·.1 = q.1)).map (·.2 q.2)).getD 0 else 0
      (fun o => ((), (s.1.1 <|> some (r, T), s.1.2), l.2, o.2)) <$>
        Bg (parties r \ Session.dom (p := w.p) r.1 r.2) a u s.2.2
  | .keys y, ((some (r, T), L), t, σ) => (pointVia r T y).serve A t >>= fun a =>
      if y matches .peek .secret then pure (none, (some (r, a.1), L), a.2, σ) else
        (fun b => (some b.1.1, (some (r, a.1), b.1.2), a.2, b.2)) <$>
          (keeper (w := KeysOpen.base w.keys) c e y L).serve (Kh a.1) σ
  | .keys _, s => pure (none, s)
  | .seal y, s => (fun a => (a.1, s.1, s.2.1, a.2)) <$> Sl y s.2.2
  | .sign π m g, s => pure (w.key.sign (w.key.keygen (ψ π)).2 m g, s)
  | .secret π, s => pure (ψ π, s)

section Same
variable (x : w.Fixed) (A : (y : w.SeedCall) → T → Prog Q P (y.Reply w.Y w.Ss × T))
  (B : (y : (sim x).Call w.Lb) → (sim x).State w.Lb → Prog Q P (y.Reply × (sim x).State w.Lb))
def joint : (u : w.SeedCall ⊕ (sim x).Call w.Lb) → T × (sim x).State w.Lb →
    Prog Q P (Two (Session.Real.XCall.Reply w.Y w.Ss) Frame.Call.Reply u × T × (sim x).State w.Lb)
  | .inl y, s => (fun a => (a.1, a.2, s.2)) <$> A y s.1
  | .inr y, s => (fun a => (a.1, s.1, a.2)) <$> B y s.2
theorem seed_serve (p : Asks w β) (t σ) :
    (p.via (askSeed x)).serve (joint x A B) (t, σ) = (fun r => (r.1, r.2, σ)) <$> p.serve A t := by
  rw [serve_via]
  exact (serve_abs (·, σ) (fun y t => (serve_call (h := joint x A B) (.inl y) (t, σ)).symm) p t).symm
theorem sim_serve (q : (sim x).Adversary w.Lb β) (t σ) :
    (onSim x q).serve (joint x A B) (t, σ) = (fun r => (r.1, t, r.2)) <$> q.serve B σ := by
  rw [onSim, serve_via]
  exact (serve_abs (t, ·) (fun y σ => (serve_call (h := joint x A B) (.inr y) (t, σ)).symm) q σ).symm
theorem tails_via (r : w.Run) (u : w.R) :
    ((univ : Finset w.R).toList.mapM fun v => (v, ·) <$> tailAt r x u v) = (tailsVia r u).via (askSeed x) := by
  unfold tailsVia
  induction (univ : Finset w.R).toList with
  | nil => rfl
  | cons v l ih =>
    simp only [List.mapM_cons, via_bind, via_map, via_pure, ih]
    congr 2
    unfold tailAt tailVia
    split <;> rfl
theorem point_via (r : w.Run) (T : Tails w.R) (y) : pointAt r x T y = (pointVia r T y).via (askSeed x) := by
  rcases y with (_ | _ | _ | _) | _ | _ | _ | _ <;> rfl
def cast {y : (sim x).Call w.Lb} (q : Prog Q P (y.Reply × (sim x).State w.Lb)) := (fun r => (r.1, dn r.2)) <$> q
def lowered (T : Tails w.R) (y : KCall w.keys.keys) (σ : Plain w) : Prog Q P (y.Reply w.Sd w.Cn × Plain w) :=
  (fun r => (r.1, dn r.2)) <$> (KeysOpen.lowerAt w.Lb w.kem x.1 T y).serve B (up x σ)
/-- The host that mid makes of A and B. -/
def midOf := mid c ψ x.2 A (fun a b u σ => cast x (B (.begin a b u) (up x σ)))
  (fun y σ => cast x (B (.seal y) (up x σ))) (lowered x B)
theorem both_serve (𝒜 : w.Adversary) (t : T) :
    (fun r => (r.1, r.2.1)) <$> (World.both c x ψ 𝒜).serve (joint x A B) (t, {}) =
    (fun r => (r.1, r.2.2.1)) <$> (World.inner 𝒜).serve (midOf c ψ x A B)
      ((none, keep (w := KeysOpen.base w.keys) x.2.1 {.part none, .slice none}), t, {}) := by
  let abs (s : (Option (w.Run × Tails w.R) × Finset (In w.keys.keys w.Dg)) × T × (sim x).State w.Lb) : Mid w T :=
    ((s.1.1, keep (w := KeysOpen.base w.keys) x.2.1 s.1.2), s.2.1, dn s.2.2)
  rw [World.both, serve_map, serve_serve_pair]
  refine Eq.trans ?_ (congrArg _ (serve_abs abs (h := fun u s => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (middle c x ψ u s.1).serve (joint x A B) s.2) (fun u s => ?_) (World.inner 𝒜)
      ((none, {.part none, .slice none}), t, {})))
  · simp only [Functor.map_map]
    rfl
  obtain ⟨⟨n, L⟩, t, σ⟩ := s
  cases u with
  | seed y => simp only [middle, serve_map, askSeed, serve_call, joint, Functor.map_map]; rfl
  | begin r v a =>
    simp only [middle, tails_via, serve_seq, seed_serve, sim_serve, serve_call, bind_map_left, map_bind, midOf, mid,
      cast, Functor.map_map, bind_pure_comp, serve_map]
    rfl
  | keys y =>
    rcases n with _ | ⟨r, T⟩
    · rfl
    simp only [middle, point_via, serve_seq, seed_serve, serve_map, sim_serve, bind_map_left, map_bind,
      Functor.map_map, midOf, mid, abs]
    refine congrArg _ (funext fun a => ?_)
    unfold KeysOpen.downAt
    by_cases hy : y = .peek .secret
    · subst hy
      rfl
    · refine (congrArg (fun q => _ <$> Prog.serve B q σ) (if_neg ?_)).trans (Eq.trans ?_ (if_neg ?_).symm)
      rotate_left
      rotate_left
      iterate 2 rcases y with _ | (_ | _ | _ | _ | _) | _ | _ | _ <;>
        first | exact Bool.false_ne_true | exact absurd rfl hy
      rw [serve_map, serve_via, keeper, patch_keep, serve_map, ← serve_abs dn (h' := lowered x B a.1) (fun _ _ => rfl)]
      simp only [Functor.map_map]
      rfl
  | «seal» y => simp only [middle, serve_map, sim_serve, serve_call, Functor.map_map, midOf, mid, cast]; rfl
  | _ => rfl
end Same

attribute [local irreducible] Ph.wide
/-- The weights of inner calls: a for the session's, a₀ for own ones, b and s for the start and the sender. -/
def midWeight (a : w.SeedCall → ℕ) (a₀ b s A B : ℕ) : w.Inner → ℕ
  | .seed y => a y | .begin .. => Fintype.card w.R * a₀ + b | .seal _ => s | .sign .. => 0 | .secret _ => 0
  | .keys y => (if y matches .act (.corrupt _) then a₀ else 0) +
      cost roundD (40 * (Ph.wide Zp * Ph.wide Zp) + A) (2 + B) y
theorem pays_mid {D : Type} {cells : Cells D} {v : Q → ℕ} {e : D → Hashes w.keys.keys w.Dg}
    (he : ∀ z, Knows cells 1 fun d => w.digestCells.get (e d) z) {a : w.SeedCall → ℕ} {a₀ b s A B : ℕ}
    (ha : ∀ y, Own y → a y ≤ a₀) {Ah : D → (y : w.SeedCall) → T → Prog Q P (y.Reply w.Y w.Ss × T)}
    {Bg : D → Finset Zp → Finset Zp → w.R → Plain w → Prog Q P (Unit × Plain w)}
    {Sl : D → (y : Timelock.Call w.Lb w.C) → Plain w → Prog Q P (y.Reply × Plain w)}
    {Kh : D → Tails w.R → (y : KCall w.keys.keys) → Plain w → Prog Q P (y.Reply w.Sd w.Cn × Plain w)}
    (hA : ∀ y t, Pays cells v (a y) (Ah · y t)) (hB : ∀ x y u σ, Pays cells v b (Bg · x y u σ))
    (hS : ∀ y σ, Pays cells v s (Sl · y σ))
    (hK : ∀ T y σ, Pays cells v (cost (Ph.isRound (w := KeysOpen.base w.keys)) A B y) (Kh · T y σ))
    (u : w.Inner) (st : Mid w T) :
    Pays cells v (midWeight a a₀ b s A B u) fun d => mid c ψ (e d) (Ah d) (Bg d) (Sl d) (Kh d) u st := by
  cases u with
  | seed y => exact (hA y _).map _
  | begin r u x =>
    have h0 : ∀ v, NoDraw (tailVia r u v) ∧ Costs a (tailVia r u v) a₀ := fun v => by
      unfold tailVia
      split <;> exact ⟨noDraw_map (noDraw_call _) _, (costs_call (ha _ (by trivial))).map⟩
    have h1 : NoDraw (tailsVia r u) := noDraw_mapM (fun v => noDraw_map (h0 v).1 _) _
    have h2 : Costs a (tailsVia r u) (Fintype.card w.R * a₀) :=
      (costs_mapM (k := a₀) _ fun v => (h0 v).2.map).mono (by simp)
    exact ((pays_const h1 h2).serve hA _).bind fun l => (hB _ _ _ _).map _
  | keys y =>
    obtain ⟨⟨_ | ⟨r, T⟩, L⟩, t, σ⟩ := st
    · exact pays_pure _
    refine Pays.bind ((pays_const (v := a) ?_ ?_).serve hA t) fun o => pays_ite _ (pays_pure _)
      ((((pays_keeper (w := KeysOpen.base w.keys) c L A B y).lift he).serve (hK o.1) σ).map _)
    · rcases y with (_ | _ | _ | _) | _ | _ | _ | _ <;> first | trivial | exact noDraw_map (noDraw_call _) _
    · rcases y with (_ | _ | _ | _) | _ | _ | _ | _ <;> first | trivial | exact (costs_call (ha _ (by trivial))).map
  | «seal» y => exact (hS y _).map _
  | _ => exact pays_pure _
end Seed.Lz.ER.Sim
