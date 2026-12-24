import ExactSeeds.SlotSpecified.Proof.KeyedCode
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
/-! One key is an environment of the engine as specified, on random functions. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call hiddenKeys)
open SeedEngine.Specified (opened realStage)
open SeedEngine.Keyed (answering)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Keys.Ends (lazily mean_lazily)
open Joined.Proof.Whole (Forged kidOf)
open scoped ENNReal

namespace Keyed
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} (H : Bytes → Out) (C : Finset G.H) {rho : Rho} (s : Pair)

theorem lodge_parted {Q : Type} {R : Q → Type}
    (k : (c : (Z.Y (mat (kidOf S rho s))).Raw ⊕ Z.Label (mat (kidOf S rho s))) → Prog Q R (Two (Z.Y _).Ans (Z.Short _) c))
    (c : Handed Z (S.K.expandA rho)) (w : Lobby S (S.K.expandA rho)) (e) (o) :
    (lodge C H s c w).serve (parted (kid := kidOf S rho s) k) (e, o) =
      (fun r => ((r.1, r.2.1, r.2.2.2, pointed w.1 w.2.2 c.2.1 c.2.2), r.2.2.1, noted (kid := kidOf S rho s) c.1 w.1 o c.2.2)) <$>
        tenant Z H C (kidOf S rho s) (fun z => k (.inl z)) (byKey k o)
          (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s (pointed w.1 w.2.2 c.2.1 c.2.2)) c.2.2 (w.1, e, w.2.1) := by
  obtain ⟨told, y, x⟩ := c
  cases x with
  | hash z => simp only [lodge, tenant, serve_map, serve_call, parted, opened, via_map, via_call, Functor.map_map]; rfl
  | oracle z => simp only [lodge, tenant, serve_map, serve_fetch, Functor.map_map]; rfl
  | draw i z =>
    have := asking_parted (H := H) (C := C) (kid := kidOf S rho s) k (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s w.2.2) told (some z) (.draw i)
      (w.1, e, w.2.1) o
    refine (serve_map ..).trans ((congrArg _ this).trans ?_)
    simp only [tenant, Functor.map_map]
    rfl
  | ask x =>
    have := asking_parted (H := H) (C := C) (kid := kidOf S rho s) k (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s (pointed w.1 w.2.2 y (.ask (Z := Z) x)))
      told none x (w.1, e, w.2.1) o
    refine (serve_map ..).trans ((congrArg _ this).trans ?_)
    simp only [tenant, Functor.map_map]
  | clock i b u =>
    simp only [lodge, tenant]
    cases (w.1.party i).books[b]? with
    | none => rfl
    | some K =>
      have := parted_stream (kid := kidOf S rho s) k ((kidOf S rho s).J.holder i) (.inl u) o
      simp only [Option.elim_some, serve_map, serve_call, parted, opened, via_map, clocked_via, Functor.map_map, ← this]
      rfl

/-- A world that has started, with the named points. -/
def eager (c : Handed Z (S.K.expandA rho)) (u : Cell Z (kidOf S rho s) × (G.H → G.Wires)) :
    PMF (c.Ans × Cell Z (kidOf S rho s) × (G.H → G.Wires)) :=
  let y := pointed u.1.1.1.1 u.2 c.2.1 c.2.2
  (LowerBounds.Exact.law (Cell.answer H C (kidOf S rho s) c.1 (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y) c.2.2 u.1)).map fun r => (r.1, r.2, y)

theorem law_keeps {Z' α : Type} {V : Z' → Type} (ν : (z : Z') → PMF (V z)) (p : Prog Z' V α) (T) :
    LowerBounds.Exact.law ((p.via fun z => call (R := Two (fun _ : Empty => Unit) V) (.inr z)).serve (keeps ν) T) = lawWith (ro ν) p T := by
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, Joined.Proof.Keys.Ends.lawWith_keeps, PMF.map_comp]
  exact PMF.map_id _

variable (r : (Z.low (S.K.expandA rho)).short.Streams) (g : (Z.low (S.K.expandA rho)).short.Streams)
/-- The state of the world, from that of the environment, the engine and the oracle. -/
def see (u : Lobby S (S.K.expandA rho) × ((S.J (S.K.expandA rho)).E.Real × Option (Z.low (S.K.expandA rho)).short.Named) ×
    Tab (Z.Y (S.K.expandA rho)).Ans) : Cell Z (kidOf S rho s) × (G.H → G.Wires) :=
  ((((u.1.1, u.2.1.1, u.1.2.1), u.2.2), r, u.2.1.2), u.1.2.2)
theorem step_see (hg : ∀ l, (Z.low _).short.keyOf l ∈ hiddenKeys {(S.J (S.K.expandA rho)).E.plus} → g l = r l) (c u) :
    (under (under (ro (Z.Y _).law) (parted (kid := kidOf S rho s) (answering g))) (lodge C H s) c u).map
      (fun y => (y.1, see s r y.2)) = eager H C s c (see s r u) := by
  obtain ⟨w, ⟨e, o⟩, T⟩ := u
  let up (z : (Z.Y (S.K.expandA rho)).Raw) := call (R := Two (fun _ : Empty => Unit) (Z.Y (S.K.expandA rho)).Ans) (.inr z)
  let k (c) := (answering g c).via up
  have a : ((lodge C H s c w).serve (parted (kid := kidOf S rho s) (answering g)) (e, o)).via up =
      (lodge C H s c w).serve (parted (kid := kidOf S rho s) k) (e, o) := by
    rw [via_serve]
    exact congrArg (Prog.serve · _ _) (funext fun c => funext fun v => via_via ..)
  have b := law_keeps (Z.Y _).law ((lodge C H s c w).serve (parted (kid := kidOf S rho s) (answering g)) (e, o)) T
  rw [a, lodge_parted] at b
  have key : byKey (kid := kidOf S rho s) k o = fun _ l => Prog.via (fun c => call (R := Two (fun _ : Empty => Unit) (Z.Y (S.K.expandA rho)).Ans) (.inl c))
      (pure (if (Z.low _).short.keyOf l ∈ hiddenKeys {(S.J (S.K.expandA rho)).E.plus} then r l
        else (o.getD (Classical.arbitrary _)).at (Classical.arbitrary _) l)) := by
    funext j l
    unfold byKey
    by_cases h : (Z.low _).short.keyOf l ∈ hiddenKeys {(S.J (S.K.expandA rho)).E.plus}
    · rw [if_pos h, if_pos h, ← hg l h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  rw [key] at b
  refine ext_mean fun φ => ?_
  refine (mean_map _ _ _).trans ((mean_map _ _ _).trans ?_)
  refine (mean_lawWith_serve (ro (Z.Y _).law) (parted (kid := kidOf S rho s) (answering g)) (lodge C H s c w) (e, o) T
    fun y => φ (y.1.1.1, see s r (y.1.1.2, y.1.2, y.2))).symm.trans ?_
  rw [← b]
  simp only [eager, Cell.answer, onStore, serve_map, Joined.Proof.Whole.Store.law_map, mean_map]
  obtain ⟨told, y, x⟩ := c
  cases x with
  | ask x => cases x <;> rfl
  | _ => rfl
end Keyed
open Keyed

theorem toKeyed : ToKeyed := by
  intro Γ G S Z H C cap strong rho s D J
  let φ (m : Bytes × Sig) (v : (kidOf S rho s).J.State × (G.H → G.Wires)) : ℝ≥0∞ :=
    ind (Forged H C cap strong (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s v.2) v.1 m.1 m.2)
  let first := (Cell.start Z (kidOf S rho s)).map (·, (0 : G.H → G.Wires))
  have a := lawWith_abs (h := lazily (eager H C s) first) (h' := (cell Z C rho H cap strong s).hand)
    (fun u => (u.map Prod.fst, u.elim 0 Prod.snd)) (fun c u => by
      cases u with
      | none =>
        simp only [lazily, first, Option.elim_none, PMF.bind_map, PMF.map_bind, PMF.map_comp]
        exact congrArg _ (funext fun w => PMF.map_comp _ _ _)
      | some v =>
        simp only [lazily, cell, Option.elim_some, Option.map_some, pure, PMF.pure_bind, eager, PMF.map_comp]
        rfl) D none
  have b := mean_lazily (eager H C s) first (fun v => (v.1.1.1.1, v.2)) (.start _, 0) (fun v hv => by
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    rfl) D φ
  refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (b.symm.trans ?_)))
  · obtain ⟨m, _ | v⟩ := r <;> rfl
  simp only [first, Cell.start, mean_map, SeedEngine.Specified.keyed, ← mean_ind_true, mean_bind]
  refine (mean_const _ _).symm.trans (congrArg _ (funext fun k => congrArg _ (funext fun r => ?_)))
  have c := lawWith_abs (see s r) (step_see H C s r (fun l => if (Z.low _).short.keyOf l ∈ hiddenKeys {J.E.plus} then r l
    else (Classical.arbitrary (Z.low _).short.Fn) (k ((Z.low _).short.keyOf l)) l) fun l h => if_pos h) D
    ((.start _, fun _ => none, 0), (.first (Classical.arbitrary _), none), fun _ => none)
  refine (congrArg (mean · _) c.symm).trans ((mean_map _ _ _).trans (Eq.symm ?_))
  rw [Env.mean_law, SeedEngine.Specified.exposed, env, via_map, via_serve]
  refine (mean_pure _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  exact (mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)
end ExactSeeds.SlotBatch.Joined.Specified.Proof
