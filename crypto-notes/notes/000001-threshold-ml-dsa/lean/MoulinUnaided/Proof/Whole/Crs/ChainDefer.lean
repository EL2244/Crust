import MoulinUnaided.Proof.Whole.Crs.ChainBook
import MoulinUnaided.Proof.Whole.Crs.ChainPut
open Common Moulin.Base MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_const avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (meanL meanL_avg meanL_take meanL_filter val_call)
open MoulinUnaided.Whole.KeyStore.Chain (Values meanL_congr)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {ι X τ β γ : Type} {D : Finset (Fin 256)} {ρ : Moulin.Engine.Rules G} {n : ℕ} {k : Supply D G} {u : Book G ι}
  {h h' : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {world : τ → Moulin.Engine.World G}
  {wr : τ → Written} {z : τ} {p : KeyStore.Chain.Waits} {s : Values}

section
variable {c j d e y} {seen : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)} (hl : ∀ g, val h g look z = g seen z)
  (Θ : List ℕ × Book G ι → τ → ℝ≥0∞)
include hl
theorem opens_none (hs : ∀ j d e, seen[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
    (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (c, number e) = none) :
    val h Θ (opens c u) z = Θ ([], u) z := by
  rw [opens, val_bind, hl]
  split
  swap
  · exact val_pure ..
  next j d e q =>
  dsimp only
  split
  · exact val_pure ..
  next q' => rw [(hs j d e q).resolve_left q']; exact val_pure ..
variable (hs : seen[c]? = some (j, d, some e)) (hj : ¬ (j ∉ e.pieces (d.under e).1 ∨ (u.notes.opened.lookup (j, e, d.under e)).isSome))
  (hy : u.notes.kept.lookup (c, number e) = some y)
include hs hj hy
theorem opens_other (hi : ∀ m g, ¬ m.Keys → val h g (call (Tell.lead m)) z = g m.y z)
    (now : ¬ (e = .two ∧ (Moulin.Engine.honest d.1.old).head? = some j ∧ d.1.to.isSome)) : val h Θ (opens c u) z =
    let v := opened u c j e (d.under e) y u.moments
    val h (fun _ => Θ (opening y, v)) (if e = .four ∧ ∀ i ∈ (d.under e).1.new \ G.C, (v.notes.opened.lookup (i, e, d.under e)).isSome
      then call (Tell.last (d.under e) v.notes.opened) else pure ()) z := by
  have q : ¬ ((e ≠ .four ∧ (Moulin.Engine.honest (d.under e).1.old).head? = some j) ∧ e = .two ∧ (d.under e).1.to.isSome) := fun q => by
    obtain ⟨⟨-, a⟩, rfl, b⟩ := q
    rw [under_two] at a b
    exact now ⟨rfl, a, b⟩
  rw [opens, val_bind, hl]
  simp only [hs, if_neg hj, hy, if_neg q]
  split
  · split
    · next a => exact (val_bind ..).trans ((hi ⟨_, e, d.under e, _, _, _, _, _⟩ _ fun b => q ⟨a, b⟩).trans (val_map ..))
    · exact (val_bind ..).trans ((val_pure ..).trans (val_map ..))
  · exact (val_bind ..).trans ((val_pure ..).trans (val_map ..))
theorem opens_now (he : e = .two) (now : (Moulin.Engine.honest d.1.old).head? = some j) (ht : d.1.to.isSome) {r x} (hr : u.rings.lookup c = some r)
    (hx : u.drawn.lookup c = some x) : val h Θ (opens c u) z =
    avg (h (.lead ⟨u.moments.length, .two, d, u.rest seen .two d j, r.source, r.two j, (x 1).2, y⟩) z) fun a =>
      Θ (opening a.1, opened u c j .two d a.1 (u.moments ++ [c])) a.2 := by
  subst he
  rw [opens, val_bind, hl]
  simp only [hs, if_neg hj, hy, hr, hx]
  simp only [under_two, now, ht, and_self, if_true, reduceCtorEq, false_and, if_false, val_bind, val_map, val_pure, ne_eq,
    not_false_eq_true]
  rw [under_two]
  exact val_call h (.lead _) _ z
end
variable (ρ n k h h' world wr) in
structure Anew : Prop where
  hosts : Hosts ρ n k h world wr
  look : ∀ z, h (.move .look) z = .pure (seenOf (world z), z)
  same : ∀ x, Plain x → h' x = h x
  idle : ∀ m z, ¬ m.Keys → h (.lead m) z = .pure (m.y, z)
  low : ∀ m, m.n < n → h' (.lead m) = h (.lead m)
  anew : ∀ m z g, m.Keys → m.n = n → avg (h' (.lead m) z) g = avg (Moulin.Engine.Maj.Com.late m.K m.made) fun y => avg (h (.lead { m with y := y }) z) g
variable (H : Anew ρ n k h h' world wr)
include H
theorem Anew.call (x : Tell F ι X) (hx : Plain x) {f f' : Values → x.Reply → τ → ℝ≥0∞}
    (e : ∀ r ∈ (h x z).support, meanL p (f · r.1 r.2) = meanL p (f' · r.1 r.2)) :
    meanL p (fun l => val h (f l) (Common.call x) z) = meanL p fun l => val h' (f' l) (Common.call x) z := by
  simp only [val_call, H.same x hx]
  rw [meanL_avg, meanL_avg]
  exact Moulin.Base.mean_congr _ e
theorem Anew.val_look (g) : val h g CrsLayer.look z = g (seenOf (world z)) z :=
  (val_call h (.move .look) g z).trans (by rw [H.look]; exact avg_pure ..)
theorem Anew.val_look' (g) : val h' g CrsLayer.look z = g (seenOf (world z)) z :=
  (val_call h' (.move .look) g z).trans (by rw [H.same (.move .look) nofun, H.look]; exact avg_pure ..)
theorem Anew.val_idle (m g) (q : ¬ m.Keys) : val h g (Common.call (Tell.lead m)) z = g m.y z :=
  (val_call h (.lead m) g z).trans (by rw [H.idle m z q]; exact avg_pure ..)
theorem Anew.val_idle' (m g) (q : ¬ m.Keys) : val h' g (Common.call (Tell.lead m)) z = g m.y z :=
  (val_call h' (.lead m) g z).trans (by rw [H.same (.lead m) (fun _ e => by cases e; exact q), H.idle m z q]; exact avg_pure ..)
theorem Anew.moved {x : Moulin.Engine.Move (lower F ι X)} (i : Pend ρ n k u (world z) (wr z) p s) {r}
    (hr : r ∈ (h (.move x) z).support) (hx : ∀ j t, x ≠ .start j t := by nofun) : Pend ρ n k u (world r.2) (wr r.2) p s := by
  have := i.inv.tame.moves hx (H.hosts.move x z r hr)
  rw [H.hosts.wr_eq hr]
  exact i.level this.1 this.2
theorem Anew.kept {x : Tell F ι X} (i : Pend ρ n k u (world z) (wr z) p s) {r} (hr : r ∈ (h x z).support)
    (hx : ∀ y, x ≠ .move y := by nofun) (hm : Plain x := by nofun) (hs : ∀ j a s, x ≠ .start j a s := by nofun) :
    Pend ρ n k u (world r.2) (wr r.2) p s := by
  have := H.hosts.calm hr i.inv.tame hx hs
  rw [H.hosts.wr_eq hr hm]
  exact i.level this.1 this.2
omit H in
variable (ρ n k world wr) in
structure Even (Φ Ψ : γ → Book G ι → τ → ℝ≥0∞) : Prop where
  before : ∀ y u p s z, Pend ρ n k u (world z) (wr z) p s → meanL p (fun l => Φ y (put u s l) z) = meanL p fun l => Ψ y (put u s l) z
  after : ∀ y u u' z, Alike u u' → n < u.moments.length → Φ y u z = Ψ y u' z
variable {Φ Ψ : γ → Book G ι → τ → ℝ≥0∞} (E : Even ρ n k world wr Φ Ψ) (hk : Keyed n k) (hG : G.Ok)
include E hk hG
theorem Anew.opens (c : ℕ) (f : List ℕ → γ) (i : Pend ρ n k u (world z) (wr z) p s) :
    meanL p (fun l => val h (fun r z => Φ (f r.1) r.2 z) (CrsLayer.opens c (put u s l)) z) =
      meanL p fun l => val h' (fun r z => Ψ (f r.1) r.2 z) (CrsLayer.opens c (put u s l)) z := by
  by_cases hs : ∀ j d e, (seenOf (world z))[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
      (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (c, number e) = none
  · have q (l) (j d e) (a) : _ ∨ (put u s l).notes.kept.lookup (c, number e) = none :=
      (hs j d e a).imp_right fun b => by rw [put_kept, b]; rfl
    simp only [fun l Θ => opens_none (u := put u s l) H.val_look Θ (q l), fun l Θ => opens_none (u := put u s l) H.val_look' Θ (q l)]
    exact E.before (f []) u p s z i
  simp only [not_forall] at hs
  obtain ⟨j, d, e, hs, hj⟩ := hs
  obtain ⟨hj, hy⟩ := not_or.1 hj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
  have hy' (l) : (put u s l).notes.kept.lookup (c, number e) = some ((l.lookup (key (c, number e))).getD y) := by rw [put_kept, hy]; rfl
  by_cases now : e = .two ∧ (Moulin.Engine.honest d.1.old).head? = some j ∧ d.1.to.isSome
  swap
  · have out : ¬ ((key (c, number e)).2 = 0 ∧ Leader (world z) (key (c, number e)).1) := fun q => by
      cases e with
      | two =>
        obtain ⟨j', t', a, b⟩ := q.2
        obtain ⟨rfl, rfl⟩ := a.unique (head_seen hs)
        exact now ⟨rfl, b⟩
      | _ => cases q.1
    have i' := i.opened (i.inv.opened hs hy (not_not.1 (not_or.1 hj).1) now fun _ => rfl)
    have same {g : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} (hl : ∀ a, val g a CrsLayer.look z = a (seenOf (world z)) z)
        (hi : ∀ m a, ¬ m.Keys → val g a (Common.call (Tell.lead m)) z = a m.y z) (Θ : γ → Book G ι → τ → ℝ≥0∞) (l) (q : l.map (·.1) = p.map (·.1)) :
        val g (fun r z => Θ (f r.1) r.2 z) (CrsLayer.opens c (put u s l)) z =
        let v := opened u c j e (d.under e) y u.moments
        val g (fun _ z => Θ (f (opening y)) (put v s l) z)
          (if e = .four ∧ ∀ i ∈ (d.under e).1.new \ G.C, (v.notes.opened.lookup (i, e, d.under e)).isSome
            then Common.call (Tell.last (d.under e) v.notes.opened) else pure ()) z := by
      rw [opens_other (u := put u s l) hl _ hs hj (hy' l) hi now, i.none' q out, opened_other]; rfl
    refine (meanL_congr (same H.val_look H.val_idle Φ)).trans (Eq.trans ?_ (meanL_congr (same H.val_look' H.val_idle' Ψ)).symm)
    dsimp only
    split
    · exact H.call (.last ..) nofun fun r hr => E.before _ _ _ _ _ (H.kept i' hr)
    · simpa only [val_pure] using E.before _ _ _ _ _ i'
  obtain ⟨rfl, hj', ht⟩ := now
  have lead := leader hs hj' ht
  obtain ⟨j', t', r, x, a, hr, hx, hp⟩ := i.held c lead (Option.isSome_iff_exists.2 ⟨y, hy⟩)
  obtain ⟨rfl, rfl⟩ := a.unique (head_seen hs)
  let m (b : Moulin.Engine.Piece × Bits) : Lead G := ⟨u.moments.length, .two, d, others u d j', r.source, r.two j', (x 1).2, b⟩
  let v (u' : Book G ι) (b : Moulin.Engine.Piece × Bits) := opened u' c j' .two d b (u.moments ++ [c])
  let V (Θ : γ → Book G ι → τ → ℝ≥0∞) (b) (l : Values) := avg (h (.lead (m b)) z) fun r =>
    Θ (f (opening r.1)) (put (v u r.1) (((c, 0), b) :: s) l) r.2
  have same {g : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} (hl : ∀ a, val g a CrsLayer.look z = a (seenOf (world z)) z)
      (Θ : γ → Book G ι → τ → ℝ≥0∞) (l) (q : l.map (·.1) = p.map (·.1)) :
      ∃ b, l.lookup (c, 0) = some b ∧ val g (fun r z => Θ (f r.1) r.2 z) (CrsLayer.opens c (put u s l)) z =
      avg (g (.lead (m b)) z) fun r => Θ (f (opening r.1)) (v (put u s l) r.1) r.2 := by
    obtain ⟨b, hb⟩ : ∃ b, l.lookup (c, 0) = some b := by
      refine Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ?_)
      obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 (Option.isSome_iff_exists.2 ⟨_, hp⟩)
      obtain ⟨y', hy', e'⟩ := List.mem_map.1 (q ▸ List.mem_map_of_mem hy : y.1 ∈ l.map (·.1))
      exact ⟨y', hy', e' ▸ e⟩
    refine ⟨b, hb, ?_⟩
    rw [opens_now (u := put u s l) hl _ hs hj (hy' l) rfl hj' ht hr (by rw [put_drawn, hx]; rfl), i.rest q hs hj',
      show key (c, number .two) = (c, 0) from rfl, hb]
    rfl
  have take (Θ) : meanL p (fun l => avg ((l.lookup (c, 0)).elim (.pure y) .pure) fun b => V Θ b (l.filter (·.1 ≠ (c, 0)))) =
      avg (Moulin.Engine.Maj.Com.late (r.two j') (x 1).2) fun b => meanL (p.filter (·.1 ≠ (c, 0))) (V Θ b) := by rw [meanL_take, hp]; rfl
  have real (Θ) (l) (hl : l.map (·.1) = p.map (·.1)) := (same H.val_look Θ l hl).elim fun b e => e.2.trans <|
    show _ = avg ((l.lookup (c, 0)).elim (.pure y) .pure) fun b => V Θ b (l.filter (·.1 ≠ (c, 0))) by
      rw [e.1, Option.elim_some, avg_pure]
      exact congrArg _ (funext fun r => congrArg (Θ _ · _) (opened_take e.1))
  refine (meanL_congr (real Φ)).trans ((take Φ).trans ?_)
  rcases i.before.lt_or_eq with lt | eq
  · refine Eq.trans ?_ ((meanL_congr fun l hl => Eq.trans ?_ (real Ψ l hl)).trans (take Ψ)).symm
    · refine congrArg _ (funext fun b => (meanL_avg ..).trans (Eq.trans (Moulin.Base.mean_congr _ fun r hr' => ?_) (meanL_avg ..).symm))
      have w := H.hosts.calm hr' i.inv.tame
      have g := H.hosts.grows _ _ r hr'
      exact E.before _ _ _ _ _ ((i.lead (i.inv.lead (x := (x 1).2) (y' := r.1) hG hk hs hy hj' ht hr g.1 g.2
        fun l => H.hosts.writes (m b) _ ⟨rfl, ht⟩ l r hr') lt lead).level w.1 w.2)
    · obtain ⟨b, e, e'⟩ := same H.val_look' Ψ l hl
      obtain ⟨b', f, f'⟩ := same H.val_look Ψ l hl
      cases e.symm.trans f
      rw [f', ← H.low (m b) lt]
      exact e'
  · refine Eq.trans ?_ (meanL_congr fun l hl => (same H.val_look' Ψ l hl).elim fun b e => e.2.trans <| (H.anew (m b) z _ ⟨rfl, ht⟩ eq).trans <|
      show _ = avg (Moulin.Engine.Maj.Com.late (r.two j') (x 1).2) fun b => V Φ b (l.filter (·.1 ≠ (c, 0))) from congrArg _ (funext fun b =>
        congrArg _ (funext fun r => (E.after _ _ _ _ opened_alike (by simp [put, opened, eq])).symm))).symm
    rw [meanL_avg]
    exact congrArg _ (funext fun b => (meanL_filter ..).symm)
end MoulinUnaided.Whole.CrsLayer.Chain
