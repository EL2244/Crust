import MoulinUnaided.Proof.Whole.Channels.AfterCarry
import MoulinUnaided.Proof.Whole.Channels.PadLaw
import MoulinUnaided.Whole.Commit.CheckKeys
open Common.Hop MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.CheckLayer (Reading Reply Low Log Notes padded Only)
open MoulinUnaided.Whole.PadLayer (upon upon_bind upon_map upon_pure upon_sample Tb setCoins)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α γ τ ι Q : Type} {R : Q → Type} {K : ℕ → ComKeys (eng G)}

theorem naming_cases (h : Rings G ι → (x : Ask G) → τ → Prog Q R (CheckLayer.Reply x × τ)) (keep) (x : Ask G × Option ι) (l) :
    (∃ c, ∀ w, naming h keep x (l, w) = pure (c, l, w)) ∨
    ∃ φ : CheckLayer.Reply x.1 → Rings G ι, ∀ w, naming h keep x (l, w) = (fun r => (r.1, φ r.1, r.2)) <$> h l x.1 w := by
  rcases x with ⟨_ | _ | ⟨rid, a, u, out⟩, _ | i⟩
  iterate 4 exact .inr ⟨fun _ => l, fun _ => rfl⟩
  · exact .inl ⟨_, fun _ => rfl⟩
  · exact .inr ⟨fun r => if r.1.isSome then l ++ [(a.t.old, keep a.t.old i)] else l, fun _ => rfl⟩
theorem serve_bare (p : Prog (Low G) Low.Reply γ) (n : Notes G) (z : PadLayer.State G) (v T) (F : γ → Notes G → W G → _ → Tb → ℝ≥0∞) :
    upon (p.serve (commits K true CheckLayer.padded) (n, z)) T (fun r T => F r.1 r.2.1 r.2.2.w r.2.2.pads T) =
      upon (p.serve (commits K true CheckLayer.padded) (n, { z with bare := v })) T fun r T => F r.1 r.2.1 r.2.2.w r.2.2.pads T := by
  induction p generalizing n z v T with
  | ret a => refine (upon_pure ..).trans (Eq.trans ?_ (upon_pure ..).symm); rfl
  | draw q k ih =>
    refine (upon_bind T (sample q) _ _).trans (Eq.trans ?_ (upon_bind T (sample q) _ _).symm)
    rw [upon_sample, upon_sample]; exact congrArg _ (funext fun b => ih b n z v T)
  | ask x k ih =>
    refine (upon_bind ..).trans (Eq.trans ?_ (upon_bind ..).symm)
    let Φ (a : x.Reply) (n : Notes G) (w f T) := upon ((k a).serve (commits K true CheckLayer.padded) (n, ⟨w, f, 0⟩)) T
      fun r T => F r.1 r.2.1 r.2.2.w r.2.2.pads T
    have e (p : X (x.Reply × Notes G × PadLayer.State G)) : upon p T (fun r T => upon ((k r.1).serve (commits K true CheckLayer.padded) r.2) T
        fun r T => F r.1 r.2.1 r.2.2.w r.2.2.pads T) = upon p T fun r T => Φ r.1 r.2.1 r.2.2.w r.2.2.pads T :=
      congrArg _ (funext₂ fun r T => ih r.1 r.2.1 r.2.2 0 T)
    rw [e, e]
    cases x with
    | pass y =>
      refine (upon_map ..).trans (Eq.trans ?_ (upon_map ..).symm)
      exact answer_bare y z v T fun a w f T => Φ a n w f T
    | commit r j => simp only [commits, upon_bind, upon_pure]; rfl
    | _ => refine (upon_pure ..).trans (Eq.trans ?_ (upon_pure ..).symm); rfl
theorem alike (last : α → Box.State G → X Bool) (B) :
    (tops (bound true last)).chance B = (tops (bound false last)).chance B := by
  rw [tops, tops, chance_on, chance_on, play, play, lazy_bind, lazy_bind,
    bind_true, bind_true]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun y => (lazy_run Ora.law (bound true last).around
    (bound true last).last ..).trans (Eq.trans ?_ (lazy_run Ora.law (bound false last).around
      (bound false last).last ..).symm)))
  let S := Post G
  let bare (z : S) : S := (z.1, z.2.1, z.2.2.1, { z.2.2.2 with bare := 0 })
  refine val_eq_rel (fun z t : S × Tb => bare z.1 = bare t.1 ∧ z.2 = t.2) (fun a z t h => ?_)
    (fun x z t F F' h hF => ?_) _ _ _ ⟨rfl, rfl⟩
  · show lazy _ (last a (bare z.1).2.2.2.w.1) z.2 true = lazy _ (last a (bare t.1).2.2.2.w.1) t.2 true
    rw [h.1, h.2]
  obtain ⟨⟨K, log, n, w, f, v⟩, T⟩ := z
  obtain ⟨⟨_, _, _, _, _, v'⟩, _⟩ := t
  obtain ⟨⟨⟩, rfl⟩ : bare _ = bare _ ∧ T = _ := h
  have l (r z T) : F (r, z, T) = F' (r, bare z, T) := hF _ _ _ ⟨rfl, rfl⟩
  have l' (r z T) : F' (r, z, T) = F' (r, bare z, T) := (hF r (z, T) _ ⟨rfl, rfl⟩).symm.trans (l ..)
  refine (avg_kern' (bound true last).around ..).trans (Eq.trans ?_ (avg_kern' (bound false last).around ..).symm)
  refine (congrArg _ (funext₂ fun (r : _ × S) T => l r.1 r.2 T)).trans
    (Eq.trans ?_ (congrArg _ (funext₂ fun (r : _ × S) T => l' r.1 r.2 T)).symm)
  cases x with
  | base y =>
    rcases naming_cases (fun l => host 0 (l.keys id) true CheckLayer.padded) only y K with ⟨c, e⟩ | ⟨φ, e⟩
    · refine (congrArg (upon · T _) (e _)).trans (Eq.trans ?_ (congrArg (upon · T _) (e _)).symm)
      refine (upon_pure ..).trans (Eq.trans ?_ (upon_pure ..).symm); rfl
    refine (congrArg (upon · T _) (e _)).trans (Eq.trans ?_ (congrArg (upon · T _) (e _)).symm)
    refine (upon_map ..).trans ((upon_map ..).trans (Eq.trans ?_ ((upon_map ..).trans (upon_map ..)).symm))
    exact serve_bare (layer 0 (K.keys id) y.1 log) n ⟨w, f, v⟩ v' T fun r n w f T => F' (r.1, (φ r.1, r.2, n, ⟨w, f, 0⟩), T)
  | enter rid e =>
    refine (upon_map ..).trans (Eq.trans ?_ (upon_map ..).symm)
    exact enter_same rid.1 e ⟨w, f, v⟩ ⟨w, f, v'⟩ rfl T fun r w f T =>
      F' (r, (if r.isSome then K ++ [(e.t.old, only e.t.old rid.2)] else K, log, n, ⟨w, f, 0⟩), T)
  | draw e q => exact (upon_map ..).trans (Eq.symm ((upon_map T (·, ((K, log, n, ⟨w, f, v'⟩) : S)) (sample (q.pmf e)) _).trans rfl))
theorem serve_coins (p : Prog (Low G) Low.Reply γ) (hp : Only (fun | .pass x => ∃ y, x = .up y | _ => True) p) (n : Notes G)
    (z : PadLayer.State G) (c) : p.serve (commits K true CheckLayer.padded) (n, setCoins z c) =
      (fun o => (o.1, o.2.1, setCoins o.2.2 c)) <$> p.serve (commits K true CheckLayer.padded) (n, z) := by
  induction p generalizing n z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b) n z)
  | ask x k ih =>
    have e : commits K true CheckLayer.padded x (n, setCoins z c) = (fun o => (o.1, o.2.1, setCoins o.2.2 c)) <$> commits K true CheckLayer.padded x (n, z) := by
      cases x with
      | pass y =>
        obtain ⟨y, rfl⟩ := hp.1
        show _ <$> PadLayer.answer (.up y) (setCoins z c) = _ <$> _ <$> PadLayer.answer (.up y) z
        rw [answer_coins, Functor.map_map, Functor.map_map]
      | _ => rfl
    show commits K true CheckLayer.padded x _ >>= _ = _ <$> (commits K true CheckLayer.padded x _ >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    exact bind_congr fun o => ih o.1 (hp.2 _) o.2.1 o.2.2
theorem only_layer (β : ℕ → Reading G) (x) (log : Log G) :
    Only (fun | .pass x => ∃ y, x = .up y | _ => True) (layer β K (.up x) log) := by
  obtain ⟨x, h⟩ := x
  cases x with
  | net r j y => exact CheckLayer.only_layer (K := K r) (β r) ⟨.net r j y, h⟩ log
  | toss | keygen | batch | reshare => exact h.elim
  | _ => exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
end MoulinUnaided.Whole.CheckKeys
