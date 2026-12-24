import MoulinUnaided.Proof.Whole.Crs.ChainDefer
import MoulinUnaided.Proof.Whole.Crs.ChainLaw
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_const avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (meanL meanL_avg)
open MoulinUnaided.Whole.KeyStore.Chain (Values meanL_congr)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {ι X τ α : Type} {D : Finset (Fin 256)} {ρ : Moulin.Engine.Rules G} {n : ℕ} {k : Supply D G} {u : Book G ι}
  {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {h h' : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {world : τ → Moulin.Engine.World G}
  {wr : τ → Written} {z : τ} {p : Chain.Waits} {s : Values}

theorem Pend.keep {v : Book G ι} {w T} (i : Pend ρ n k u w T p s) (h : Inv ρ n k v w T) (e1 : v.moments = u.moments)
    (e2 : v.notes = u.notes) (e3 : v.rings = u.rings) (e4 : v.drawn = u.drawn) : Pend ρ n k v w T p s :=
  ⟨h, e1 ▸ i.before, i.keys, e2 ▸ e3 ▸ e4 ▸ i.held⟩
variable (H : Anew ρ n k h h' world wr) (hk : Keyed n k) (hG : G.Ok)
include H hk
theorem Anew.start (j t) {Φ Ψ : Moulin.Engine.Seen G × List ℕ → Book G ι → τ → ℝ≥0∞} (E : Even ρ n k world wr Φ Ψ)
    (i : Pend ρ n k u (world z) (wr z) p s) :
    meanL p (fun l => val h (fun r z => Φ r.1 r.2 z) (layer D name gate nb (loosely n) (.move (.start j t)) (put u s l)) z) =
      meanL p fun l => val h' (fun r z => Ψ r.1 r.2 z) (layer D name gate nb (loosely n) (.move (.start j t)) (put u s l)) z := by
  have none := E.before (none, []) u p s z i
  have e1 (l) : (put u s l).notes.made = u.notes.made := rfl
  have e2 (l) : (put u s l).leads = u.leads := rfl
  have e3 (l) : (put u s l).source D gate t = u.source D gate t := rfl
  have e4 (l) : (put u s l).moments = u.moments := rfl
  simp only [layer, e1, e2, e3, e4]
  split
  · simpa only [val_pure] using none
  next h0 =>
  split
  swap
  · simpa only [val_pure] using none
  next src hs =>
  simp only [val_bind, H.val_look, H.val_look']
  refine H.call (.start j _ src) nofun fun a ha => ?_
  have e5 := H.hosts.wr_eq ha
  obtain e | ⟨hy, tame, b⟩ := i.inv.tame.start (H.hosts.start _ _ _ _ a ha)
  · simp only [show a.1 = .none from (Prod.mk.inj e).1, val_pure]
    refine E.before _ _ _ _ _ ?_
    rw [show world a.2 = _ from (Prod.mk.inj e).2, e5]; exact i
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
  simp only [show a.1 = some y from hy, val_bind]
  refine H.call (.ring src) nofun fun a₂ h2 => H.call (.ring _) nofun fun a₃ h3 => ?_
  have s2 := H.hosts.calm h2 tame
  have s3 := H.hosts.calm h3 s2.1
  have e6 : wr a₃.2 = wr z := (H.hosts.wr_eq h3).trans ((H.hosts.wr_eq h2).trans e5)
  have src' := i.inv.source hk hs (at_ok b.task.1)
  let c := (world z).runs.length
  let r : KeyStore.Ring G ι := ⟨src, a₂.1.1, a₂.1.2, a₃.1.1⟩
  let m (o : Fin 4 → Pledge) := LatticeCommit.own t j ((List.ofFn o).flatMap (·.2.1.list))
  let leads := (Moulin.Engine.honest t.old).head? = some j ∧ t.to.isSome
  let v (u' : Book G ι) (o : Fin 4 → Pledge) := started u' c ((c, m o) :: u.notes.made) o r (if leads then u.leads + 1 else u.leads)
  have pend (o p') (hp) : Pend ρ n k (v u o) (world a₃.2) (wr a₃.2) p' s := e6 ▸ (i.start b (i.inv.start (r := r) tame b (by rw [at_old, at_to])
    (fun q => h0 (.inr (.inr q))) src'.1 (fun f l => at_old t _ ▸ H.hosts.ring src _ _ (e5 ▸ src'.2 f l) a₂ h2) o _) hp).level s3.1
    (s2.2.trans s3.2)
  have lead : Leader (world a.2) c ↔ leads := ⟨fun ⟨j', t', q, e⟩ => by
    obtain ⟨rfl, rfl⟩ := q.unique ((b.head ..).2 (.inr ⟨rfl, rfl, rfl⟩)); rwa [at_old, at_to] at e,
    fun e => ⟨j, _, (b.head ..).2 (.inr ⟨rfl, rfl, rfl⟩), by rwa [at_old, at_to]⟩⟩
  have out (l) (hl : l.map (·.1) = p.map (·.1)) (e) : (l ++ s).lookup (c, e) = .none :=
    i.none hl fun ⟨_, _, _, q, _⟩ => lt_irrefl _ q.lt
  simp only [val_sample, val_pure, show (seenOf (world z)).length = c from List.length_map _]
  change meanL p (fun l => avg _ fun o => Φ (some y, m o) (v (put u s l) o) a₃.2) =
    meanL p fun l => avg _ fun o => Ψ (some y, m o) (v (put u s l) o) a₃.2
  rw [meanL_avg, meanL_avg]
  by_cases hl : leads
  swap
  · refine congrArg _ (funext fun o => ?_)
    have same (Θ : Moulin.Engine.Seen G × List ℕ → Book G ι → τ → ℝ≥0∞) : meanL p (fun l => Θ (some y, m o) (v (put u s l) o) a₃.2) =
        meanL p fun l => Θ (some y, m o) (put (v u o) s l) a₃.2 := meanL_congr fun l q => congrArg (Θ _ · _) (started_put (out l q))
    rw [same, same]
    exact E.before _ _ _ _ _ (pend o p (.inr ⟨rfl, mt lead.1 hl⟩))
  have fresh := i.inv.fresh c le_rfl
  have same (Θ : Moulin.Engine.Seen G × List ℕ → Book G ι → τ → ℝ≥0∞) : avg (loosely n ((Moulin.Engine.honest t.old).head? = some j) t.to.isSome src
      u.moments.length (a₂.1.1 j) (a₃.1.1 j)) (fun o => meanL p fun l => Θ (some y, m o) (v (put u s l) o) a₃.2) =
      avg (unif Value) fun x => avg (pledges True True src 0 (a₂.1.1 j) (a₃.1.1 j)) fun o => meanL (((c, 0), a₂.1.1 j, x) :: p)
        fun l => Θ (some y, m (Function.update o 1 (0, x, 0))) (put (v u (Function.update o 1 (0, x, 0))) s l) a₃.2 := by
    rw [loosely, if_pos (And.intro hl i.before)]
    simp only [oneLoose, avg_bind', avg_map]
    refine congrArg _ (funext fun x => (avg_comm ..).trans (congrArg _ (funext fun o => congrArg _ (funext fun y' => ?_))))
    have e : m (Function.update o 1 (y'.1, x, y'.2)) = m (Function.update o 1 (0, x, 0)) := by simp [m, List.ofFn_succ]
    simp only [v, e]
    exact meanL_congr fun l q => congrArg (Θ _ · _) (started_late (out l q) fresh.2.2.1 fresh.2.1)
  rw [same, same]
  exact congrArg _ (funext fun x => congrArg _ (funext fun b => E.before _ _ _ _ _ (pend _ _ (.inl ⟨by simp [r, c], lead.2 hl⟩))))
include hG
theorem Anew.step (x : Moulin.Engine.Act (upper F)) {Φ Ψ : Reply x → Book G ι → τ → ℝ≥0∞} (E : Even ρ n k world wr Φ Ψ)
    (i : Pend ρ n k u (world z) (wr z) p s) :
    meanL p (fun l => val h (fun r z => Φ r.1 r.2 z) (layer D name gate nb (loosely n) x (put u s l)) z) =
      meanL p fun l => val h' (fun r z => Ψ r.1 r.2 z) (layer D name gate nb (loosely n) x (put u s l)) z := by
  rcases x with ((y | b) | ⟨j, t⟩ | c | d | ⟨c, v⟩ | ⟨c, r, q, off⟩ | _) | y
  · simp only [layer, val_map]
    exact H.call (.move (.base (y, none))) nofun fun r hr => E.before _ _ _ _ _ (H.moved i hr)
  · simp only [layer, val_map]
    exact H.call (.block b) nofun fun r hr => E.before _ _ _ _ _ (H.kept i hr)
  · exact H.start hk j t E i
  · simp only [layer, val_map]
    exact H.call (.move (.audit c)) nofun fun r hr => E.before _ _ _ _ _ (H.moved i hr)
  · simp only [layer, val_pure]
    exact E.before _ _ _ _ _ i
  · have e1 (l) : (put u s l).rings = u.rings := rfl
    simp only [layer, val_bind, H.val_look, H.val_look', e1]
    split
    swap
    · simpa only [val_pure] using E.before _ _ _ _ _ i
    next j d e hs =>
    split
    swap
    · simpa only [val_pure] using E.before _ _ _ _ _ i
    simp only [val_bind, val_pure]
    refine H.call (.move (.pass c _)) nofun fun a ha => ?_
    split
    · exact E.before _ _ _ _ _ (H.moved (i.keep (i.inv.passed hs (moves_gate (H.hosts.move _ _ a ha) ‹_› hs))
        rfl rfl rfl rfl) ha)
    · exact E.before _ _ _ _ _ (H.moved i ha)
  · have go {u : Book G ι} {z} (i : Pend ρ n k u (world z) (wr z) p s) :
        meanL p (fun l => val h (fun r z => Φ r.1 r.2 z) (Common.call (Tell.move (.reply c r q off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c (put u s l)) z) =
        meanL p fun l => val h' (fun r z => Ψ r.1 r.2 z) (Common.call (Tell.move (.reply c r q off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c (put u s l)) z := by
      simp only [val_bind, val_map]
      exact H.call (.move (.reply c r q off)) nofun fun a ha => H.opens E hk hG c (a.1, ·) (H.moved i ha)
    have drop : meanL p (fun l => val h (fun r z => Φ r.1 r.2 z) ((fun _ => ((none, []), put u s l)) <$>
          Common.call (Tell.move (.audit c))) z) =
        meanL p fun l => val h' (fun r z => Ψ r.1 r.2 z) ((fun _ => ((none, []), put u s l)) <$>
          Common.call (Tell.move (.audit c))) z := by
      simp only [val_map]
      exact H.call (.move (.audit c)) nofun fun r hr => E.before _ _ _ _ _ (H.moved i hr)
    have e1 (l) : (put u s l).rings = u.rings := rfl
    have e2 (l) : (put u s l).notes.made = u.notes.made := rfl
    have e3 (l K j e d) : (put u s l).notes.Passes K j e d r = u.notes.Passes K j e d r := rfl
    refine (meanL_congr fun l _ => (val_bind _ _ CrsLayer.look _ _).trans (H.val_look _)).trans
      (Eq.trans ?_ (meanL_congr fun l _ => (val_bind _ _ CrsLayer.look _ _).trans (H.val_look' _)).symm)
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
    next e _ x hx =>
    by_cases hp : u.notes.Passes (if e = .four then x.four else x.two) j e d r
    swap
    · simp only [if_neg hp]; exact drop
    simp only [if_pos hp]
    split
    swap
    · exact go i
    next uses =>
    simp only [val_bind, val_map] at go ⊢
    split
    · next h2 =>
      subst h2
      exact H.call (.ask _) nofun fun a ha => H.call (.fix _ d a.1) nofun fun b hb =>
        go (u := { u with totals := (c, ∑ i ∈ d.1.old, piece (r.aux i)) :: u.totals }) (H.kept (H.kept
          (i.keep (i.inv.total hk hs hx (by simpa using hp) (uses.resolve_left nofun)) rfl rfl rfl rfl) ha) hb)
    · exact H.call (.ask _) nofun fun a ha => H.call (.fix _ d a.1) nofun fun b hb => go (H.kept (H.kept i ha) hb)
  · simp only [layer, val_map, H.val_look, H.val_look']
    exact E.before _ _ _ _ _ i
  · simp only [layer, val_map]
    exact H.call (.ask y) nofun fun r hr => E.before _ _ _ _ _ (H.kept i hr)
omit H hk hG
theorem anew_keeper (K : Taking F α) {N : ℕ} (hn : n ≤ N) :
    Anew ρ n k (host K ρ (keeper (fun _ => False) N k)) (host K ρ (keeper (· = n) N k)) (·.1.1) (·.2.1) where
  hosts := hosting G F α D K ρ _ n N k hn
  look z := by
    rw [host, moved, show answer ρ (fun _ => noStr) (real ρ) .look z.1.1 = pure (seenOf z.1.1, z.1.1) from rfl, Moulin.Engine.lawU_pure, PMF.pure_map,
      PMF.pure_map]
  same x hx := by
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | m
    iterate 9 rfl
    exact funext fun z => by simp only [host, if_neg (hx m rfl)]
  idle m z q := if_neg q
  low m hm := funext fun z => by simp only [host, keeper, if_false, hm.ne]
  anew m z g q hm := by
    have q' (y) : Lead.Keys { m with y := y } := q
    simp only [host, keeper, if_false, if_pos hm, if_pos q, if_pos (q' _), avg_map, avg_bind', avg_pure]
theorem defers : Defers := fun G F α D name gate K ρ A n N k hG hρ hk h1 h2 => by
  have all (B : Prog (Moulin.Engine.Act (upper F)) Reply α) : Even ρ n k (·.1.1) (·.2.1)
      (fun (_ : Unit) => worth D name gate K ρ (keeper (fun _ => False) N k) (loosely n) B)
      fun _ => worth D name gate K ρ (keeper (· = n) N k) (loosely n) B := by
    refine ⟨fun _ u p s z i => ?_, fun _ u u' z a l => after name gate K ρ k _ B a l h2 z⟩
    induction B generalizing u p s z with
    | ret a => exact meanL_congr fun l _ => (val_ret ..).trans (val_ret (host K ρ (keeper (· = n) N k))
        (fun (r : α × Book G (ComKeys G)) z => ending K (keeper (· = n) N k) r.1 z) (a, put u s l) z).symm
    | draw q f ih =>
      refine (meanL_congr fun l _ => val_draw _ _ q _ z).trans (Eq.trans ?_ (meanL_congr fun l _ => val_draw _ _ q _ z).symm)
      exact (meanL_avg ..).trans ((congrArg _ (funext fun b => ih b u p s z i)).trans (meanL_avg ..).symm)
    | ask x f ih =>
      refine (meanL_congr fun l _ => val_bind' _ _ (layer D name gate ρ.nb (loosely n) x (put u s l)) _ z).trans
        (Eq.trans ?_ (meanL_congr fun l _ => val_bind' _ _ (layer D name gate ρ.nb (loosely n) x (put u s l)) _ z).symm)
      exact (anew_keeper K h1).step hk hG x
        (Φ := fun y => worth D name gate K ρ (keeper (fun _ => False) N k) (loosely n) (f y))
        (Ψ := fun y => worth D name gate K ρ (keeper (· = n) N k) (loosely n) (f y))
        ⟨fun y => ih y, fun y u u' z a l => after name gate K ρ k _ (f y) a l h2 z⟩ i
  unfold kept played
  refine congrArg (start K) (funext fun i => funext fun w => funext fun T => ?_)
  exact (all (A i)).before () .empty [] [] _ ⟨inv_empty hρ, Nat.zero_le _, fun _ h => (nomatch h), fun _ _ h => nomatch h⟩
end MoulinUnaided.Whole.CrsLayer.Chain
