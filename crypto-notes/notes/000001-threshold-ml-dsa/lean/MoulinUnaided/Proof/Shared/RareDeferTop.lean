import MoulinUnaided.Proof.Shared.RareDefer
import MoulinUnaided.Proof.Shared.RareWorld
open Common MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_const avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKey Pledge Bits Value Reply)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (Ring)
open MoulinUnaided.Whole.KeyStore.Chain (look_none)
open MoulinUnaided.Whole.CrsLayer.Land (Values meanW meanW_avg meanW_congr)
open MoulinUnaided.Whole.CrsLayer.Chain (Tame Level Began)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {τ τ' α : Type} {D : Finset (Fin 256)} {ρ : Moulin.Engine.Rules G} {k : Supply D G} {x : Fin 256}
  {u : Book G (Slot G)} {p : Land.Waits} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {h : (x : Call F D) → τ → PMF (x.Reply × τ)}
  {h' : (x : Call F D) → τ' → PMF (x.Reply × τ')} {world : τ → Moulin.Engine.World G} {up : ℕ → τ → τ'} {z : τ} {n : ℕ}

namespace Late
variable (H : Anew ρ (keyAt k x) h h' world up)
include H
attribute [local irreducible] each in
theorem Anew.begin (j t) {Φ : Moulin.Engine.Seen G × List ℕ → Book G (Slot G) → τ → ℝ≥0∞} {Ψ : Moulin.Engine.Seen G × List ℕ → Book G (Slot G) → τ' → ℝ≥0∞}
    (E : Even ρ (keyAt k x) world up Φ Ψ) (i : Pend ρ (keyAt k x) u (world z) p) :
    meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) (layer D name gate nb (loosely k x) (.move (.start j t)) (put u l)) z) =
      meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) (layer D name gate nb (loosely k x) (.move (.start j t)) (put u l)) (up n z) := by
  have none := E (none, []) u p n z i
  have e1 (l) : (put u l).notes.made = u.notes.made := rfl
  have e2 (l) : (put u l).leads = u.leads := rfl
  have e3 (l) : (put u l).source D gate t = u.source D gate t := rfl
  have e4 (l) : (put u l).moments = u.moments := rfl
  simp only [layer, e1, e2, e3, e4]
  split
  · simpa only [val_pure] using none
  split
  swap
  · simpa only [val_pure] using none
  next src hs =>
  simp only [val_bind, H.val_seen, H.val_seen']
  refine H.call (.start ..) fun a ha => ?_
  obtain e | ⟨hy, tame, b⟩ := H.start _ _ _ _ i.tame a ha
  · simp only [e.1, val_pure]
    exact E _ _ _ _ _ (e.2 ▸ i)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
  simp only [show a.1 = some y from hy, val_bind]
  refine H.call (.ring src) fun a₂ h2 => H.call (.ring _) fun a₃ h3 => ?_
  have s2 := H.level (.ring _) _ nofun nofun tame _ h2
  have s3 := H.level (.ring _) _ nofun nofun s2.1 _ h3
  let c := (world z).runs.length
  let r : KeyStore.Ring G (Slot G) := ⟨src, a₂.1.1, a₂.1.2, a₃.1.1⟩
  let m (o : Fin 4 → Pledge) := own t j ((List.ofFn o).flatMap (·.2.1.list))
  let leads := (Moulin.Engine.honest t.old).head? = some j ∧ t.to.isSome
  let v (u' : Book G (Slot G)) (o : Fin 4 → Pledge) := begun u' c ((c, m o) :: u.notes.made) o r (if leads then u.leads + 1 else u.leads)
  have pend (o q) (hq) (hp) : Pend ρ (keyAt k x) (v u o) (world a₃.2) (q ++ p) :=
    (i.begun tame b (r := r) hq hp).level ⟨s3.1, s2.2.trans s3.2⟩
  have out (l : Values) (hl : l.map (·.1) = p.map (·.1)) (e) : l.lookup (c, e) = .none := look_none fun q => by
    obtain ⟨x, m, e⟩ := List.mem_map.1 (hl ▸ q)
    exact lt_irrefl c (by have := i.keys x m; rwa [e] at this)
  simp only [val_sample, val_pure, show (Chain.seenOf (world z)).length = c from List.length_map _]
  change meanW p (fun l => avg _ fun o => Φ (some y, m o) (v (put u l) o) a₃.2) =
    meanW p fun l => avg _ fun o => Ψ (some y, m o) (v (put u l) o) (up n a₃.2)
  rw [meanW_avg, meanW_avg]
  by_cases hk : a₃.1.1 j = keyAt k x
  swap
  · refine congrArg _ (funext fun o => ?_)
    have same {σ : Type} (Θ : Moulin.Engine.Seen G × List ℕ → Book G (Slot G) → σ → ℝ≥0∞) (s) : meanW p (fun l => Θ (some y, m o) (v (put u l) o) s) =
        meanW p fun l => Θ (some y, m o) (put (v u o) l) s := meanW_congr fun l q => congrArg (Θ _ · _) (begun_put (out l q))
    rw [same, same]
    exact E _ _ _ _ _ (pend o [] nofun fun q => absurd q hk)
  let P (e : Fin 4) := if e = 3 then oneLoose (keyAt k x) else oneReal (a₂.1.1 j)
  have same {σ : Type} (Θ : Moulin.Engine.Seen G × List ℕ → Book G (Slot G) → σ → ℝ≥0∞) (s) :
      avg (loosely k x ((Moulin.Engine.honest t.old).head? = some j) t.to.isSome src u.moments.length (a₂.1.1 j) (a₃.1.1 j))
        (fun o => meanW p fun l => Θ (some y, m o) (v (put u l) o) s) =
      avg (unif Value) fun w => avg (each 4 P) fun o => meanW (((c, 3), Moulin.Engine.Maj.Com.late (keyAt k x) w) :: p)
        fun l => Θ (some y, m (Function.update o 3 (0, w, 0))) (put (v u (Function.update o 3 (0, w, 0))) l) s := by
    rw [loosely, if_pos hk, hk]
    refine (Moulin.Engine.Base.mean_each_update P 3 _).trans ?_
    change avg (oneLoose (keyAt k x)) _ = _
    rw [oneLoose, avg_bind']
    refine congrArg _ (funext fun w => (avg_map ..).trans ((avg_comm ..).trans (congrArg _ (funext fun o => congrArg _ (funext fun y' => ?_)))))
    have em : m (Function.update o 3 (y'.1, w, y'.2)) = m (Function.update o 3 (0, w, 0)) := by
      simp only [m, List.ofFn_succ, List.flatMap_cons]; rfl
    refine meanW_congr fun l q => ?_
    simp only [v, em]
    exact congrArg (Θ _ · _) (begun_late (out l q) (i.fresh c le_rfl))
  rw [same, same]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => E _ _ _ _ _ (pend _ [_] (fun y hy => ?_) fun _ => ?_)))
  · rw [List.mem_singleton.1 hy]
  · exact List.lookup_cons_self
theorem Anew.step (a : Moulin.Engine.Act (upper F)) {Φ : Reply a → Book G (Slot G) → τ → ℝ≥0∞} {Ψ : Reply a → Book G (Slot G) → τ' → ℝ≥0∞}
    (E : Even ρ (keyAt k x) world up Φ Ψ) (i : Pend ρ (keyAt k x) u (world z) p) :
    meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) (layer D name gate nb (loosely k x) a (put u l)) z) =
      meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) (layer D name gate nb (loosely k x) a (put u l)) (up n z) := by
  rcases a with ((y | b) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | y
  · simp only [layer, val_map]
    exact H.call (.move (.base (y, none))) fun r hr => E _ _ _ _ _ (H.kept i hr)
  · simp only [layer, val_map]
    exact H.call (.block b) fun r hr => E _ _ _ _ _ (H.kept i hr)
  · exact H.begin j t E i
  · simp only [layer, val_map]
    exact H.call (.move (.audit c)) fun r hr => E _ _ _ _ _ (H.kept i hr)
  · simp only [layer, val_pure]
    exact E _ _ _ _ _ i
  · have e1 (l) : (put u l).rings = u.rings := rfl
    simp only [layer, val_bind, H.val_seen, H.val_seen', e1]
    split
    swap
    · simpa only [val_pure] using E _ _ _ _ _ i
    next j d e hs =>
    split
    swap
    · simpa only [val_pure] using E _ _ _ _ _ i
    simp only [val_bind, val_pure]
    refine H.call (.move (.pass c _)) fun a ha => ?_
    have i' := H.kept i ha
    split
    · exact E _ { u with gates := u.gates ++ [d.1.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)] }
        _ _ _ (i'.keep rfl rfl rfl)
    · exact E _ _ _ _ _ i'
  · have go {u : Book G (Slot G)} {z n} (i : Pend ρ (keyAt k x) u (world z) p) :
        meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) (tell (Tell.move (.reply c r held off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> Fourth.opens c (put u l)) z) =
        meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) (tell (Tell.move (.reply c r held off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> Fourth.opens c (put u l)) (up n z) := by
      simp only [val_bind, val_map]
      exact H.call (.move (.reply c r held off)) fun a ha => H.opens E c (a.1, ·) (H.kept i ha)
    have drop : meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) ((fun _ => ((none, []), put u l)) <$>
          tell (Tell.move (.audit c))) z) =
        meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) ((fun _ => ((none, []), put u l)) <$>
          tell (Tell.move (.audit c))) (up n z) := by
      simp only [val_map]
      exact H.call (.move (.audit c)) fun r hr => E _ _ _ _ _ (H.kept i hr)
    have e1 (l) : (put u l).rings = u.rings := rfl
    have e2 (l) : (put u l).notes.made = u.notes.made := rfl
    have e3 (l K j e d) : (put u l).notes.Passes K j e d r = u.notes.Passes K j e d r := rfl
    refine (meanW_congr fun l _ => (val_bind _ _ seen _ _).trans (H.val_seen _)).trans
      (Eq.trans ?_ (meanW_congr fun l _ => (val_bind _ _ seen _ _).trans (H.val_seen' _)).symm)
    simp only [e1, e2, e3]
    split
    swap
    · exact go i
    next j d e hs =>
    split
    · exact drop
    split
    swap
    · exact go i
    split
    swap
    · exact drop
    next e _ s hx =>
    by_cases hp : u.notes.Passes (if e = .four then s.four else s.two) j e d r
    swap
    · simp only [if_neg hp]; exact drop
    simp only [if_pos hp]
    split
    swap
    · exact go i
    simp only [val_bind, val_map] at go ⊢
    refine H.call (.ask _) fun a ha => H.call (.fix e d a.1) fun b hb => ?_
    have i' := H.kept (H.kept i ha) hb
    split
    · exact go (u := { u with totals := (c, ∑ i ∈ e.pieces d.1, piece (r.aux i)) :: u.totals }) (i'.keep rfl rfl rfl)
    · exact go i'
  · simp only [layer, val_map, H.val_seen, H.val_seen']
    exact E _ _ _ _ _ i
  · simp only [layer, val_map]
    exact H.call (.ask y) fun r hr => E _ _ _ _ _ (H.kept i hr)
omit H
variable (ρ name k x) (K : Taking F α) (π : Moulin.Engine.Trapdoor (naming D G).N)
def raise (n : ℕ) (z : Base K × Coins G) : Base K × (ℕ × Coins G) × Coins G := (z.1, (n, fun _ => none), z.2)
theorem anew_boxer : Anew ρ (keyAt k x) (host name K ρ k π timely) (host name K ρ k π (boxer name k x false)) (·.1.1.1) (raise K) where
  look z := host_look z
  level y z h1 h2 hz r hr := by
    by_cases hy : ∀ a, y ≠ .move a
    · rw [host_still (fun a e => hy a (Sum.inl.inj e)) (fun j t s e => h1 j t s (Sum.inl.inj e)) hr]; exact ⟨hz, .refl _⟩
    obtain ⟨a, rfl⟩ : ∃ a, y = .move a := by simpa only [not_forall, not_not] using hy
    exact step_level (fun j t e => h2 j t (e ▸ rfl)) hz (host_move hr).1
  start j t s z hz r hr := step_start hz (host_start hr).1
  same y n z g := by
    rcases y with y | _ | p | _ | _ | s | s | m
    iterate 2 simp only [host, raise, avg_map]
    · simp only [host, raise, timely, boxer, Option.elim_none]
      cases z.1.2.2 p <;> simp only [Option.elim_none, Option.elim_some, avg_map, avg_pure]
    all_goals simp only [host, raise, avg_map, avg_bind', avg_pure]
  held o z := by simp only [host, timely, PMF.pure_map]
  other o n z h := by simp only [host, boxer, raise, if_neg h, PMF.pure_map]
  anew j d v s n z := by
    by_cases hc : (⟨j, d, keyAt k x, v, 0, s⟩ : Opening G).Closes x ∧ n < G.R
    · refine ⟨n + 1, fun y g => ?_⟩
      have hc' : (⟨j, d, keyAt k x, v, y, s⟩ : Opening G).Closes x ∧ n < G.R := hc
      simp only [host, boxer, raise, if_true, if_pos hc', avg_map, avg_bind', Bool.false_eq_true, if_false, avg_const]
    · refine ⟨n, fun y g => ?_⟩
      have hc' : ¬ ((⟨j, d, keyAt k x, v, y, s⟩ : Opening G).Closes x ∧ n < G.R) := hc
      simp only [host, boxer, raise, if_true, if_neg hc', avg_map, avg_bind', avg_pure]
end Late
open MoulinUnaided.Whole.CrsLayer.Fourth.Late (put anew_boxer) in
theorem defers : Defers := fun G F α D name gate K ρ k π A bad x _ hρ => by
  let L := layer (F := F) D name gate ρ.nb (loosely k x)
  let f {τ : Type} (r : α × Book G (Slot G)) (z : Base K × τ) : ℝ≥0∞ := if HitAt ρ bad x r.2 (strs k) z.1.1.1 then 1 else 0
  have all (B : Prog (Moulin.Engine.Act (upper F)) Reply α) : Late.Even ρ (keyAt k x) (·.1.1.1) (Late.raise K)
      (fun (_ : Unit) u => val (host name K ρ k π timely) f (B.serve L u))
      fun _ u => val (host name K ρ k π (boxer name k x false)) f (B.serve L u) := by
    intro _ u p n z i
    induction B generalizing u p n z with
    | ret a => exact meanW_congr fun l _ => (val_ret ..).trans (Eq.symm ((val_ret ..).trans rfl))
    | draw q g ih =>
      refine (meanW_congr fun l _ => val_draw _ _ q _ z).trans (Eq.trans ?_ (meanW_congr fun l _ => val_draw _ _ q _ _).symm)
      exact (meanW_avg ..).trans ((congrArg _ (funext fun b => ih b u p n z i)).trans (meanW_avg ..).symm)
    | ask y g ih =>
      refine (meanW_congr fun l _ => val_bind' _ _ (L y (Late.put u l)) _ z).trans
        (Eq.trans ?_ (meanW_congr fun l _ => val_bind' _ _ (L y (Late.put u l)) _ _).symm)
      exact (anew_boxer ρ k x name K π).step y (Φ := fun y u => val (host name K ρ k π timely) f ((g y).serve L u))
        (Ψ := fun y u => val (host name K ρ k π (boxer name k x false)) f ((g y).serve L u)) (fun y => ih y) i
  unfold played
  refine le_of_eq (congrArg (start K) (funext fun i => funext fun w => funext fun T => ?_))
  exact all (A i) () .empty [] 0 (Fourth.first K k w T, fun _ => none)
    ⟨Chain.tame_empty hρ, fun _ _ _ => rfl, nofun, fun _ _ _ _ h => nomatch h⟩
end MoulinUnaided.Whole.CrsLayer.Fourth
