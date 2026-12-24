import Moulin.Proof.Majority.Roster.LoneKey
import MoulinUnaided.Proof.Shared.RunBase
import MoulinUnaided.Proof.Whole.Crs.CoinDefer
open Common MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_const avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Pledge Bits Value Reply com)
open Moulin.Engine.Maj.Com (val_call oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (Ring Source Store)
open MoulinUnaided.Whole.KeyStore.Chain (look_none look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (Tame Level Began Head head_seen)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {ι X τ τ' α : Type} {D : Finset (Fin 256)} {ρ : Moulin.Engine.Rules G} {u : Book G ι} {p : Waits}
  {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {h : (x : Tell F ι X) → τ → PMF (x.Reply × τ)}
  {h' : (x : Tell F ι X) → τ' → PMF (x.Reply × τ')} {world : τ → Moulin.Engine.World G} {up : ℕ → τ → τ'} {z : τ} {n : ℕ}
  {S S' : Values → Place → Option Moulin.Engine.Piece}

def vow (K : ComKey) (real : Prop) [Decidable real] : PMF (Value × PMF (Moulin.Engine.Piece × Bits)) :=
  if real then (unif (Moulin.Engine.Piece × Bits)).map fun y => (com K (digits y.1.val) y.2, .pure y)
  else (unif Value).map fun v => (v, Moulin.Engine.Maj.Com.late K v)
attribute [local irreducible] each in
theorem avg_vows (K : Fin 4 → ComKey) (real : Fin 4 → Prop) [DecidablePred real] (g : (Fin 4 → Pledge) → ℝ≥0∞) :
    avg (each 4 fun e => if real e then oneReal (K e) else oneLoose (K e)) g = avg (each 4 fun e => vow (K e) (real e))
      fun v => avg (each 4 fun e => (v e).2) fun y => g fun e => ((y e).1, (v e).1, (y e).2) := by
  have e (e) : (if real e then oneReal (K e) else oneLoose (K e)) =
      (vow (K e) (real e)).bind fun v => v.2.map fun y => (y.1, v.1, y.2) := by
    unfold vow
    split_ifs
    · rw [PMF.bind_map, oneReal, PMF.map]; exact congrArg _ (funext fun y => by simp only [Function.comp_apply, PMF.pure_map])
    · rw [PMF.bind_map]; rfl
  simp only [e, Moulin.Engine.Base.each_bind, avg_bind']
  exact congrArg _ (funext fun v => (congrArg (avg · g) (Moulin.Engine.Base.each_map (m := PMF)
    (fun (e : Fin 4) (y : Moulin.Engine.Piece × Bits) => (y.1, (v e).1, y.2)) fun e => (v e).2)).trans (avg_map ..))
variable (H : Anew ρ h h' world up)
include H
theorem Anew.begin (j t) {Φ : Moulin.Engine.Seen G × List ℕ → Book G ι → τ → ℝ≥0∞} {Ψ : Moulin.Engine.Seen G × List ℕ → Book G ι → τ' → ℝ≥0∞}
    (E : Even ρ world up Φ Ψ) (i : Ready ρ u (world z) p S S') :
    meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) (layer D name gate nb (loose (G := G)) (.move (.start j t)) (put u l (S l))) z) =
      meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) (layer D name gate nb (loose (G := G)) (.move (.start j t)) (put u l (S' l)))
        (up n z) := by
  have none := E.at (n := n) (none, []) i
  have e1 (l s) : (put u l s).notes.made = u.notes.made := rfl
  have e2 (l s) : (put u l s).leads = u.leads := rfl
  have e3 (l s) : (put u l s).source D gate t = u.source D gate t := rfl
  have e4 (l s) : (put u l s).moments = u.moments := rfl
  simp only [layer, e1, e2, e3, e4]
  split
  · simpa only [val_pure] using none
  split
  swap
  · simpa only [val_pure] using none
  next src hs =>
  simp only [val_bind, H.val_look, H.val_look']
  refine H.call (.start ..) nofun fun a ha => ?_
  obtain e | ⟨hy, tame, b⟩ := H.start _ _ _ _ i.1.tame a ha
  · simp only [e.1, val_pure]
    exact E.at _ (e.2 ▸ i)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
  simp only [show a.1 = some y from hy, val_bind]
  refine H.call (.ring src) nofun fun a₂ h2 => H.call (.ring _) nofun fun a₃ h3 => ?_
  have s2 := H.level (.ring _) _ nofun nofun tame _ h2
  have s3 := H.level (.ring _) _ nofun nofun s2.1 _ h3
  have old {k} : (t.at k).old = t.old := by obtain ⟨_ | _ | _⟩ := t <;> rfl
  let c := (world z).runs.length
  let r : KeyStore.Ring G ι := ⟨src, a₂.1.1, a₂.1.2, a₃.1.1⟩
  let m (o : Fin 4 → Pledge) := own t j ((List.ofFn o).flatMap (·.2.1.list))
  let leads := (Moulin.Engine.honest t.old).head? = some j ∧ t.to.isSome
  let v (u' : Book G ι) (o : Fin 4 → Pledge) := begun u' c ((c, m o) :: u.notes.made) o r (if leads then u.leads + 1 else u.leads)
  have lv : Tame ρ (world a₃.2) ∧ Level (world a.2) (world a₃.2) := ⟨s3.1, s2.2.trans s3.2⟩
  have len := b.length
  have more {T} (hT : Only (world z) T) : Only (world a.2) T := fun l x q =>
    ⟨by have := (hT l x q).1; omega, (hT l x q).2.imp_left fun ⟨j, t, k, e⟩ => ⟨j, t, (b.head ..).2 (.inl k), e⟩⟩
  have free {T} (hT : Only (world z) T) (l e) : T l (c, e) = .none :=
    Option.not_isSome_iff_eq_none.1 fun q => lt_irrefl _ (hT l _ q).1
  have out (l : Values) (hl : l.map (·.1) = p.map (·.1)) (e) : l.lookup (c, e) = .none := look_none fun q => by
    obtain ⟨x, m, e⟩ := List.mem_map.1 (hl ▸ q)
    exact lt_irrefl c (by have := i.1.keys x m; rwa [e] at this)
  simp only [val_sample, val_pure, show (seenOf (world z)).length = c from List.length_map _]
  change meanW p (fun l => avg _ fun o => Φ (some y, m o) (v (put u l (S l)) o) a₃.2) =
    meanW p fun l => avg _ fun o => Ψ (some y, m o) (v (put u l (S' l)) o) (up n a₃.2)
  rw [meanW_avg, meanW_avg]
  by_cases hl : (Moulin.Engine.honest t.old).head? = some j ∧ Good G src
  swap
  · refine congrArg _ (funext fun o => ?_)
    have same {σ : Type} (Θ : Moulin.Engine.Seen G × List ℕ → Book G ι → σ → ℝ≥0∞) (s) {T} (hT : Only (world z) T) :
        meanW p (fun l => Θ (some y, m o) (v (put u l (T l)) o) s) = meanW p fun l => Θ (some y, m o) (put (v u o) l (T l)) s :=
      meanW_congr fun l q => congrArg (Θ _ · _) (begun_put (out l q) (free hT l))
    rw [same _ _ i.2.1, same _ _ i.2.2]
    exact E.at _ (Ready.level ⟨i.1.begun (q := []) (r := r) tame b nofun fun k g => absurd ⟨old ▸ k, g⟩ hl, more i.2.1, more i.2.2⟩ lv)
  let K (e : Fin 4) := if e = 3 then a₃.1.1 j else a₂.1.1 j
  let atop (T : Values → Place → Option Moulin.Engine.Piece) (l : Values) (x : Place) := if x.1 = c then (l.lookup x).map (·.1) else T (l.drop 4) x
  have same {σ : Type} (Θ : Moulin.Engine.Seen G × List ℕ → Book G ι → σ → ℝ≥0∞) (s) (T : Values → Place → Option Moulin.Engine.Piece) :
      avg (loose (G := G) ((Moulin.Engine.honest t.old).head? = some j) t.to.isSome src u.moments.length (a₂.1.1 j) (a₃.1.1 j))
        (fun o => meanW p fun l => Θ (some y, m o) (v (put u l (T l)) o) s) =
      avg (each 4 fun e => vow (K e) (e = 3)) fun w => meanW (.ofFn (fun e => ((c, e), (w e).2)) ++ p)
        fun l => Θ (some y, m fun e => (0, (w e).1, 0)) (put (v u fun e => (0, (w e).1, 0)) l (atop T l)) s := by
    rw [loose, if_pos hl, show (fun e : Fin 4 => if e = 3 then oneReal (a₃.1.1 j) else oneLoose (a₂.1.1 j)) =
      fun e => if e = 3 then oneReal (K e) else oneLoose (K e) from funext fun e => by simp only [K]; split_ifs <;> rfl, avg_vows K (· = 3)]
    refine congrArg _ (funext fun w => Eq.trans ?_ (meanW_append ..).symm)
    refine congrArg _ (funext fun y' => congrArg _ (funext fun l => ?_))
    have em : m (fun e => ((y' e).1, (w e).1, (y' e).2)) = m fun e => (0, (w e).1, 0) := by simp only [m, List.ofFn_succ, List.flatMap_cons]; rfl
    rw [← em]
    refine congrArg (Θ _ · _) ((begun_late (i.1.fresh c le_rfl).1 (i.1.fresh c le_rfl).2).trans ?_)
    refine congrArg₂ (put · _ ·) (by simp only [v, em]) (funext fun x => ?_)
    obtain ⟨x₁, x₂⟩ := x
    simp only [atop, List.drop_left' (List.length_ofFn ..)]
    split_ifs with q
    · subst q; fin_cases x₂ <;> simp [List.ofFn_succ, look_cons]
    · rfl
  rw [same, same]
  have only {T} (hT : Only (world z) T) : Only (world a.2) (atop T) := fun l x q => by
    by_cases e : x.1 = c
    · exact ⟨by omega, .inl ⟨j, _, (b.head ..).2 (.inr ⟨e, rfl, rfl⟩), old ▸ hl.1⟩⟩
    · exact more hT _ x (by simpa only [atop, if_neg e] using q)
  refine Moulin.Base.mean_congr _ fun w hw => E.at _ (Ready.level ⟨i.1.begun (r := r) tame b (fun x hx => ?_) fun _ _ e he => ?_,
    only i.2.1, only i.2.2⟩ lv)
  · obtain ⟨e, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    rfl
  · have q := each_mem hw e
    simp only [vow, K, if_neg he, PMF.mem_support_map_iff] at q
    obtain ⟨x, -, q⟩ := q
    have : (List.ofFn fun e : Fin 4 => ((c, e), (w e).2)).lookup (c, e) = some (w e).2 := by fin_cases e <;> simp [List.ofFn_succ, look_cons]
    rw [this, ← q]
theorem Anew.step (a : Moulin.Engine.Act (upper F)) {Φ : Reply a → Book G ι → τ → ℝ≥0∞} {Ψ : Reply a → Book G ι → τ' → ℝ≥0∞}
    (E : Even ρ world up Φ Ψ) (i : Ready ρ u (world z) p S S') :
    meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) (layer D name gate nb (loose (G := G)) a (put u l (S l))) z) =
      meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) (layer D name gate nb (loose (G := G)) a (put u l (S' l))) (up n z) := by
  rcases a with ((y | b) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | y
  · simp only [layer, val_map]
    exact H.call (.move (.base (y, none))) nofun fun r hr => E.at _ (H.kept i hr)
  · simp only [layer, val_map]
    exact H.call (.block b) nofun fun r hr => E.at _ (H.kept i hr)
  · exact H.begin j t E i
  · simp only [layer, val_map]
    exact H.call (.move (.audit c)) nofun fun r hr => E.at _ (H.kept i hr)
  · simp only [layer, val_pure]
    exact E.at _ i
  · have e1 (l s) : (put u l s).rings = u.rings := rfl
    simp only [layer, val_bind, H.val_look, H.val_look', e1]
    split
    swap
    · simpa only [val_pure] using E.at _ i
    next j d e hs =>
    split
    swap
    · simpa only [val_pure] using E.at _ i
    simp only [val_bind, val_pure]
    refine H.call (.move (.pass c _)) nofun fun a ha => ?_
    have i' := H.kept i ha
    split
    · exact E.at (u := { u with gates := u.gates ++ [d.1.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)] })
        _ ⟨i'.1.keep rfl rfl rfl, i'.2⟩
    · exact E.at _ i'
  · have go {u : Book G ι} {z n} (i : Ready ρ u (world z) p S S') :
        meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) (Common.call (Tell.move (.reply c r held off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c (put u l (S l))) z) =
        meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) (Common.call (Tell.move (.reply c r held off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c (put u l (S' l))) (up n z) := by
      simp only [val_bind, val_map]
      exact H.call (.move (.reply c r held off)) nofun fun a ha => H.opens E c (a.1, ·) (H.kept i ha)
    have drop : meanW p (fun l => val h (fun r z => Φ r.1 r.2 z) ((fun _ => ((none, []), put u l (S l))) <$>
          Common.call (Tell.move (.audit c))) z) =
        meanW p fun l => val h' (fun r z => Ψ r.1 r.2 z) ((fun _ => ((none, []), put u l (S' l))) <$>
          Common.call (Tell.move (.audit c))) (up n z) := by
      simp only [val_map]
      exact H.call (.move (.audit c)) nofun fun r hr => E.at _ (H.kept i hr)
    have e1 (l s) : (put u l s).rings = u.rings := rfl
    have e2 (l s) : (put u l s).notes.made = u.notes.made := rfl
    have e3 (l s K j e d) : (put u l s).notes.Passes K j e d r = u.notes.Passes K j e d r := rfl
    refine (meanW_congr fun l _ => (val_bind _ _ CrsLayer.look _ _).trans (H.val_look _)).trans
      (Eq.trans ?_ (meanW_congr fun l _ => (val_bind _ _ CrsLayer.look _ _).trans (H.val_look' _)).symm)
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
    refine H.call (.ask _) nofun fun a ha => H.call (.fix e d a.1) nofun fun b hb => ?_
    have i' := H.kept (H.kept i ha) hb
    split
    · exact go (u := { u with totals := (c, ∑ i ∈ e.pieces d.1, piece (r.aux i)) :: u.totals }) ⟨i'.1.keep rfl rfl rfl, i'.2⟩
    · exact go i'
  · simp only [layer, val_map, H.val_look, H.val_look']
    exact E.at _ i
  · simp only [layer, val_map]
    exact H.call (.ask y) nofun fun r hr => E.at _ (H.kept i hr)
theorem Anew.run {fin : α → τ → ℝ≥0∞} {fin' : α → τ' → ℝ≥0∞} (hf : ∀ a n z, fin a z = fin' a (up n z))
    (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (hz : Tame ρ (world z)) :
    val h (fun r => fin r.1) (B.serve (layer D name gate nb (loose (G := G))) .empty) z =
      val h' (fun r => fin' r.1) (B.serve (layer D name gate nb (loose (G := G))) .empty) (up n z) := by
  let L := layer (F := F) (ι := ι) (X := X) D name gate nb (loose (G := G))
  have all : Even ρ world up (fun (_ : Unit) u => val h (fun r => fin r.1) (B.serve L u)) fun _ u => val h' (fun r => fin' r.1) (B.serve L u) := by
    intro _ u p n z S S' i1 i2 i3
    induction B generalizing u p n z S S' with
    | ret a => exact meanW_congr fun l _ => (val_ret ..).trans ((hf a n z).trans (Eq.symm (val_ret ..)))
    | draw q f ih =>
      refine (meanW_congr fun l _ => val_draw _ _ q _ z).trans (Eq.trans ?_ (meanW_congr fun l _ => val_draw _ _ q _ _).symm)
      exact (meanW_avg ..).trans ((congrArg _ (funext fun b => ih b u p n z S S' i1 i2 i3)).trans (meanW_avg ..).symm)
    | ask y f ih =>
      refine (meanW_congr fun l _ => val_bind' _ _ (L y (put u l (S l))) _ z).trans
        (Eq.trans ?_ (meanW_congr fun l _ => val_bind' _ _ (L y (put u l (S' l))) _ _).symm)
      exact H.step y (Φ := fun y u => val h (fun r => fin r.1) ((f y).serve L u))
        (Ψ := fun y u => val h' (fun r => fin' r.1) ((f y).serve L u)) (fun y => ih y) ⟨i1, i2, i3⟩
  exact all () .empty [] n z (fun _ _ => none) (fun _ _ => none)
    ⟨hz, fun _ _ => ⟨fun _ => rfl, rfl⟩, nofun, fun _ _ _ _ _ _ _ h => nomatch h⟩ nofun nofun
omit H

variable (name ρ) (K : Taking F α) (k : Supply D G)
theorem run_did {y z r} (hr : r ∈ (run K ρ k y z).support) : Chain.Did ρ y z.1 (r.1, r.2.1) := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨_, _, _, _, a.2, ha⟩
theorem step_level {y z} (hy : ∀ j t, y ≠ .start j t) (hz : Tame ρ z.1) {r} (hr : r ∈ (step K ρ k y z).support) :
    Tame ρ r.2.1 ∧ Level z.1 r.2.1 := by
  cases y with
  | start j t => exact absurd rfl (hy j t)
  | pass c v =>
    rw [step] at hr
    split at hr
    · refine Chain.Tame.moves hz ?_ (run_did ρ K k hr); nofun
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hz, .refl _⟩
  | _ => refine Chain.Tame.moves hz ?_ (run_did ρ K k hr); nofun
theorem step_start {j t z} (hz : Tame ρ z.1) {r} (hr : r ∈ (step K ρ k (.start j t) z).support) :
    r.1 = none ∧ r.2.1 = z.1 ∨ r.1.isSome ∧ Tame ρ r.2.1 ∧ Began z.1 r.2.1 j t :=
  (hz.start (run_did ρ K k hr)).imp_left Prod.mk.inj
theorem step_look (z) : step K ρ k .look z = .pure (seenOf z.1, z) := by
  rw [step, run, Engine.Shared.answer_look, Moulin.Engine.answer, Moulin.Engine.lawU_pure, PMF.pure_map]; rfl
def raise (n : ℕ) (z : (Ground K k × Blocks) × Coins G) : (Ground K k × Blocks) × (ℕ × Coins G) × Coins G := (z.1, (n, fun _ => none), z.2)
theorem anew_real : Anew ρ (realH K ρ k timely) (realH K ρ k (boxer name ρ k false)) (·.1.1.1) (raise K k) where
  look z := by rw [realH, step_look, PMF.pure_map]
  level x z h1 h2 hz r hr := by
    rcases x with y | _ | p | ⟨e, d, v⟩ | _ | s | s | m
    · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact step_level ρ K k (fun j t e => h2 j t (e ▸ rfl)) hz h
    · exact absurd rfl (h1 _ _ _)
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨hz, .refl _⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact hz.fix e d v
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hz, .refl _⟩
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨hz, .refl _⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hz, .refl _⟩
    · obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨hz, .refl _⟩
  start j t s z hz r hr := by
    obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact step_start ρ K k hz h
  same x hx n z g := by
    rcases x with y | _ | p | _ | _ | s | s | m
    rotate_right
    · exact absurd rfl (hx m)
    all_goals simp only [realH, raise, timely, boxer, asked, Option.elim_none, avg_map, avg_pure]
  other m n z g h := by simp only [realH, raise, timely, boxer, if_neg h, avg_map, avg_bind', avg_pure]
  anew m n z h := by
    refine ⟨if n < 3 * ρ.nb then n + 1 else n, fun y g => ?_⟩
    split_ifs with q <;>
      simp only [realH, raise, timely, boxer, if_pos h, q, if_true, if_false, avg_map, avg_bind', avg_pure, Bool.false_eq_true, avg_const]
theorem anew_ideal : Anew ρ (idealH name K ρ k false) (idealH name K ρ k true) (·.1.1.1) fun _ z => z where
  look z := by rw [idealH, step_look, PMF.pure_map]
  level x z h1 h2 hz r hr := by
    rcases x with y | _ | p | ⟨e, d, v⟩ | _ | s | s | m
    · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact step_level ρ K k (fun j t e => h2 j t (e ▸ rfl)) hz h
    · exact absurd rfl (h1 _ _ _)
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨hz, .refl _⟩
    · rw [idealH] at hr
      split at hr
      · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine Chain.Tame.moves hz ?_ (run_did ρ K k h); nofun
      · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hz, .refl _⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hz, .refl _⟩
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨hz, .refl _⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hz, .refl _⟩
    · obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨_, h, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine step_level ρ K k ?_ hz h; nofun
  start j t s z hz r hr := by
    obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact step_start ρ K k hz h
  same x hx n z g := by
    rcases x with y | _ | p | _ | _ | s | s | m
    rotate_right
    · exact absurd rfl (hx m)
    all_goals rfl
  other m n z g h := by simp only [idealH, h, and_false]
  anew m n z h := ⟨0, fun y g => by
    simp only [idealH, h, and_self, and_true, if_true, Bool.false_eq_true, if_false, avg_bind', avg_pure, point]⟩
theorem defers : Defers := fun G F α D name K ρ k gate A _ hρ _ _ =>
  ⟨le_of_eq (congrArg (start K) (funext fun _ => funext fun _ => funext fun _ => (anew_real ρ name K k).run (n := 0)
      (fin := fun a z => Moulin.Engine.Toss.pay (after K k) a z.1.1.2) (fin' := fun a z => Moulin.Engine.Toss.pay (after K k) a z.1.1.2)
      (fun _ _ _ => rfl) _ (Chain.tame_empty hρ))),
    ge_of_eq (congrArg (start K) (funext fun _ => funext fun _ => funext fun _ => (anew_ideal ρ name K k).run (n := 0)
      (fin := fun a z => Moulin.Engine.Toss.pay (after K k) a z.1.1.2) (fin' := fun a z => Moulin.Engine.Toss.pay (after K k) a z.1.1.2)
      (fun _ _ _ => rfl) _ (Chain.tame_empty hρ)))⟩
end MoulinUnaided.Whole.CrsLayer.Land
