import Refine.Nunatak.Proof.Whole.Honest
import Refine.Nunatak.Proof.Whole.Top
import Nunatak.Engine.Proof.Wire.Top
import Nunatak.Engine.Proof.Bound.All
/-! # A loss is rare -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

theorem bind_congr_leaves {Q α β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P p)
    (e : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
/-- A forger whose signature has no hash wins only by a slip. -/
theorem rand_eq [EarlyRule] (c : Corruption) (F) (B : Nunatak.Engine.Forger gfField etaMac world)
    (h : ∀ x, Leaves (fun r => r.2.ct = []) (B.rest x)) : randGame world c F false false B = badGame world c F false B := by
  unfold badGame randGame
  refine congrArg _ (bind_congr fun a => bind_congr fun s => bind_congr fun ⟨named, keys, x⟩ =>
    bind_congr_leaves (Code.leaves_serve (h x) _ _) ?_)
  rintro ⟨⟨m, σ⟩, z, st⟩ e
  refine congrArg Prog.ret (or_iff_right fun y => ?_).eq
  have l (o : Out) : (take 48 o).length = 48 := by rw [take, List.length_take, List.length_ofFn]; rfl
  exact absurd ((congrArg List.length (e.symm.trans y.1.1.2)).trans (l _)) (by decide)
theorem rare : Rare := by
  intro h C c β A m d o M
  letI := EarlyRule.specified
  obtain ⟨-, n, w⟩ := counts c C.O.mac (silent A) m d o fun x => ⟨(M x).1.map, (M x).2.1.map, (M x).2.2.map⟩
  have p := fun o m hv hs hx => Nunatak.Engine.Wire.passes _ _ _ _ (crateCode h) C.Fw c (toWire c C.O.mac (silent A)) o m hv hs hx
  have bad := Nunatak.Engine.Bound.badBound _ _ _ _ (Nunatak.Engine.Wire.seeds C.Fw) false c
    (Nunatak.Engine.Wire.toLink c (crateCode h) C.Fw (toWire c C.O.mac (silent A))) (budget m d o) fun y =>
    ⟨p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.2.2) y⟩
  have link := Nunatak.Engine.Wire.realizes world _ _ _ (crateCode h) C.Fw false c (toWire c C.O.mac (silent A)) _ _ n
  rw [rand_eq c _ _ fun y => Delivery.leaves_map.2 (Code.leaves_serve (P := fun r : Bytes × Sig => r.2.ct = [])
    (Delivery.leaves_map.2 (Code.leaves_serve (P := fun r : Bytes × Sig => r.2.ct = []) (Delivery.leaves_map.2
      (Code.leaves_serve (P := fun r : Code.Output => (Code.sigOf (bytes r.sig.val)).ct = [])
        (Delivery.leaves_map.2 (Delivery.leaves_mono (Code.leaves_true _) fun _ _ => by rw [Code.sigOf, Fips204.sigDecode_form]; rfl)) _ _)) _ _)) _ _)] at link
  have mean := above_le (fun T => world.Pr ((·.2.2) <$> tableRun C T c h A)) (won false <$> full C c h lifts hashes (silent A))
    (pure False) fun T => by
      have e : full C c h lifts hashes (silent A) =
          (fun r => (r.1, (⟨.new U8, .new U8⟩, r.2.1.2), r.2.2)) <$> full C c h lifts hashes A := by
        simp only [full, silent, serve_map, _root_.map_bind, map_pure, bind_map_left]
      rw [via_map, e, via_map, Functor.map_map, ← onTables, onTables_eq, tableRun, wireRun_eq, Functor.map_map]
      exact (Env.pr_mono_map _ _ fun _ _ x => .inr x).trans (le_add_of_nonneg_right (Env.pr_nonneg _ _))
  rw [← body_eq] at mean
  have zero : world.Pr (aside (ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν (pure False : Prog Calls Replies Prop))) = 0 :=
    Code.pr_zero (p := pure ()) (E := fun _ => False) id
  unfold lossBound
  rw [zero, add_zero] at mean
  exact (mean.trans link).trans (by linarith)
theorem above_mono {f g : Tables → ℝ} (h : ∀ T, f T ≤ g T) (one : ∀ T, g T ≤ 1) : above f ≤ above g := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf₂_le_of_le (fun _ => 1) measurable_const
    (iInf_le_of_le (fun T => ENNReal.ofReal_le_one.2 (one T)) (by simp [uniform])))) ?_
  exact iInf₂_mono fun u _ => iInf_mono' fun x => ⟨fun T => (ENNReal.ofReal_le_ofReal (h T)).trans (x T), le_rfl⟩
variable {Y : Scene} {plan : nunatak.engine.Plan} {m : Plan}
abbrev Ending := (Keys × (Party → PairKey) × (Party → PairKey)) × ((Prop × Bool) × Books) × U
/-- The notes of both signers hold the batch. -/
def Noted' (plan : nunatak.engine.Plan) (m : Plan) (a : Bool) (B : Books) : Prop :=
  a = true ∧ ∀ i, Full' plan (B.notes.party (m.roles (roleOf i)))
theorem kept_of {n s B u} {K : Keys} {a : Prop × Bool} (idle : Y.c.active = false) (J : Joint Y n s B u) (h : Noted' plan m a.2 B) :
    Kept plan m.roles (K, a, s) := by
  refine ⟨h.1, fun i => ?_⟩
  have P := (J.signing.holds (m.roles (roleOf i)) fun x => by rw [idle] at x; cases x.1).party
  obtain ⟨b, c, d, e, -⟩ := h.2 i
  split at P
  · rw [P.2.1] at b; cases b
  · rename_i x hx
    obtain ⟨k, -, w⟩ := P.2.1.marks
    simp only [marks, Prod.mk.injEq] at k
    rw [← k.1, List.length_map] at b
    rw [← k.2.1, List.length_map] at c
    rw [← k.2.2, List.length_map] at d
    exact ⟨x, hx, b, c, d, Option.map_eq_none_iff.1 (w.trans e)⟩
variable (h : Coded) (C : Outside) (T : Tables) (p : Party) (named : Party → ModPair) (keys : Party → PairKey)
theorem short_inTurn : (network named keys (inTurn plan m.roles)).Short := short_of (net := inTurn plan m.roles)
  (inTurn_calls (a := 1) (b := 1) (by simp [Move.calls]) (by simp [Move.calls]) (by simp [Move.calls])) (by norm_num)
theorem leaves_inTurn (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = []) :
    Leaves (fun r => (r.2.1.1.1 → Noted' plan m r.2.1.1.2 r.2.1.2) ∧ ¬ r.2.1.2.notes.forged = true)
      (onTables C T ⟨p, false⟩ h (network named keys (inTurn plan m.roles))) := by
  rw [onTables_eq]
  simp only [full, network, Delivery.leaves_bind, via_pure, pure_bind, serve_map, Delivery.leaves_map]
  intro k rho s
  let Y := scene C T ⟨p, false⟩ h (Code.keysOf ⟨p, false⟩ (pairOf ⟨p, false⟩ k keys)
    (rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))) s named, k, keys)
  suffices H : Goes Y (inTurn plan m.roles) noBooks firstU fun a B _ => (Code.Alive Y.K → Noted' plan m a B) ∧
    ¬ B.notes.forged = true from H
  by_cases alive : Code.Alive Y.K
  · exact Delivery.leaves_mono (goes_inTurn (Y := Y) alive rfl hp ok old) fun _ ⟨a, rq, e, o⟩ =>
      ⟨fun _ => ⟨a, e ▸ o.full⟩, by simp [o.calm]⟩
  · exact Delivery.leaves_mono (goes_dead (Y := Y) alive) fun _ x => ⟨fun y => absurd y alive, by simp [x.2]⟩
theorem completes_of (M : Moves) : Completes := by
  intro W h C T p plan m named keys hp ok old A
  have L := leaves_inTurn h C T p named keys hp ok old
  have e : tableRun C T ⟨p, false⟩ h A = (fun r : Ending => (r.2.1.1, r.2.1.2.notes.forged = true, Bad r.2.2.1.1 ∨ r.2.2.2)) <$>
      onTables C T ⟨p, false⟩ h A := by rw [onTables_eq]; exact wireRun_eq C _ h _ _ A
  refine (split_le (F := fun r : Ending => (r.2.1.1.1 ∧ ¬ Noted' plan m r.2.1.1.2 r.2.1.2) ∨ Off r.2.2) (G := fun r => r.2.1.2.notes.forged = true)
    (sim_run C T ⟨p, false⟩ h M W (short_inTurn named keys)) (fun a b ⟨_, _, e, n, J⟩ x => .inl ⟨e ▸ x.1, fun y => x.2
      (kept_of rfl J (e ▸ y))⟩) fun b x => x.elim .inr fun y => .inl (.inr y)).trans ?_
  rw [Code.pr_zero (Delivery.leaves_mono L fun _ x => x.2), add_zero, e, Functor.map_map]
  refine Env.pr_mono_map _ _ fun a ha x => ?_
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact x.elim (fun y => absurd ((lawWith_leaves L _ r hr).1 y.1) y.2) id
theorem seldom_of (M : Moves) (S : Simulates) : Seldom := by
  intro W h C p plan m named keys hp ok old
  refine ⟨(above_mono (fun T => completes_of M W h C T p plan m named keys hp ok old) fun _ => Env.pr_le_one _ _).trans
    (rare h C _ _ _ 2 48 0 fun _ => ⟨?_, ?_, ?_⟩), fun bend hb => (above_mono (fun T => refuses_of S W h C T p plan m named keys bend
      hp ok old hb) fun _ => Env.pr_le_one _ _).trans (rare h C _ _ _ 2 7 0 fun _ => ⟨?_, ?_, ?_⟩)⟩
  · exact (inTurn_calls (a := 1) (b := 0) (by simp [Move.starts]) (by simp [Move.starts]) (by simp [Move.starts])).map
  · exact (inTurn_calls (a := 1) (b := 1) (by simp [Move.batch]) (by simp [Move.batch]) (by simp [Move.batch])).map
  · exact (inTurn_calls (a := 0) (b := 0) (by simp [Move.calls]) (by simp [Move.calls]) (by simp [Move.calls])).map
  · exact (bending_calls (a := 1) (b := 0) (by simp [Move.starts]) (by simp [Move.starts]) (by simp [Move.starts])).map
  · exact (bending_calls (a := 1) (b := 1) (by simp [Move.batch]) (by simp [Move.batch]) (by simp [Move.batch])).map
  · exact (bending_calls (a := 0) (b := 0) (by simp [Move.calls]) (by simp [Move.calls]) (by simp [Move.calls])).map

end Refine.Nunatak.Whole
