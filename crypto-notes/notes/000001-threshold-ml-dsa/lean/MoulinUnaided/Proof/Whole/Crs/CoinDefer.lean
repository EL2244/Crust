import MoulinUnaided.Proof.Whole.Crs.CoinDeferBase
open Common Moulin.Base MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_const avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Pledge Bits Value Reply)
open Moulin.Engine.Maj.Com (val_call oneReal oneLoose)
open MoulinUnaided.Whole.KeyStore (Ring Source)
open MoulinUnaided.Whole.CrsLayer.Chain (Tame Level Began Head head_seen)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {ι X τ τ' γ α : Type} {ρ : Moulin.Engine.Rules G} {u : Book G ι} {p : Waits} {c : ℕ} {j : Moulin.Engine.Party G} {d : Moulin.Engine.Digest G}
  {e : Moulin.Engine.Echo} {h : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {h' : (x : Tell F ι X) → τ' → PMF (x.Reply × τ')} {world : τ → Moulin.Engine.World G}
  {up : ℕ → τ → τ'} {z : τ} {n : ℕ} {S S' : Values → Place → Option Moulin.Engine.Piece}

def first (u : Book G ι) (L : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) (y : Moulin.Engine.Piece × Bits) :
    Telling F ι X (Moulin.Engine.Piece × Bits) :=
  match u.rings.lookup c, u.drawn.lookup c with
  | some r, some x => if e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j then call (Tell.lead
      ⟨u.moments.length, e, d, u.rest L e d j, r.source, r.two j, (x (number e)).2, y⟩) else pure y
  | _, _ => pure y
def next (u : Book G ι) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) : List ℕ :=
  if (e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j) ∧ e = .two ∧ d.1.to.isSome then u.moments ++ [c] else u.moments
def tail (u : Book G ι) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) (m : List ℕ) (y : Moulin.Engine.Piece × Bits) : Telling F ι X (List ℕ × Book G ι) :=
  (fun _ => (opening y, shown u c j e d y m)) <$>
    if e = .four ∧ ∀ i ∈ d.1.new \ G.C, ((shown u c j e d y m).notes.opened.lookup (i, e, d)).isSome then
      call (Tell.last d (shown u c j e d y m).notes.opened) else pure ()
section
variable {L} (hl : ∀ φ, val h φ look z = φ L z) (Θ : List ℕ × Book G ι → τ → ℝ≥0∞)
include hl
theorem opens_none (hs : ∀ j d e, L[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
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
theorem opens_some {y} (hs : L[c]? = some (j, d, some e))
    (hj : ¬ (j ∉ e.pieces (d.under e).1 ∨ (u.notes.opened.lookup (j, e, d.under e)).isSome))
    (hy : u.notes.kept.lookup (c, number e) = some y) : val h Θ (opens c u) z =
      val h (fun b s => val h Θ (tail u c j e (d.under e) (next u c j e (d.under e)) b) s) (first u L c j e (d.under e) y) z := by
  rw [opens, val_bind, hl, ← val_bind]
  simp only [hs, if_neg hj, hy, first, next]
  rcases u.rings.lookup c with _ | _ <;> rcases u.drawn.lookup c with _ | _
  any_goals rfl
  dsimp only
  split <;> rfl
end

variable (ρ h h' world up) in
structure Anew : Prop where
  look : ∀ z, h (.move .look) z = .pure (seenOf (world z), z)
  level : ∀ x z, (∀ j t s, x ≠ .start j t s) → (∀ j t, x ≠ .move (.start j t)) → Tame ρ (world z) → ∀ r ∈ (h x z).support,
    Tame ρ (world r.2) ∧ Level (world z) (world r.2)
  start : ∀ j t s z, Tame ρ (world z) → ∀ r ∈ (h (.start j t s) z).support,
    r.1 = none ∧ world r.2 = world z ∨ r.1.isSome ∧ Tame ρ (world r.2) ∧ Began (world z) (world r.2) j t
  same : ∀ x, (∀ m, x ≠ .lead m) → ∀ n z g, avg (h' x (up n z)) g = avg (h x z) fun r => g (r.1, up n r.2)
  other : ∀ (m : Lead G) n z g, ¬ Good G m.source → avg (h' (.lead m) (up n z)) g = avg (h (.lead m) z) fun r => g (r.1, up n r.2)
  anew : ∀ (m : Lead G) n z, Good G m.source → ∃ n', ∀ y g, avg (h' (.lead { m with y := y }) (up n z)) g =
    avg (Moulin.Engine.Maj.Com.late m.K m.made) fun b => avg (h (.lead { m with y := b }) z) fun r => g (r.1, up n' r.2)
variable (ρ world up) in
def Even (Φ : γ → Book G ι → τ → ℝ≥0∞) (Ψ : γ → Book G ι → τ' → ℝ≥0∞) : Prop := ∀ y u p n z S S', Pend ρ u (world z) p →
  Only (world z) S → Only (world z) S' → meanW p (fun l => Φ y (put u l (S l)) z) = meanW p fun l => Ψ y (put u l (S' l)) (up n z)
def Ready (ρ : Moulin.Engine.Rules G) (u : Book G ι) (w : Moulin.Engine.World G) (p : Waits) (S S' : Values → Place → Option Moulin.Engine.Piece) : Prop :=
  Pend ρ u w p ∧ Only w S ∧ Only w S'
theorem Ready.level {w w'} (i : Ready ρ u w p S S') (e : Tame ρ w' ∧ Level w w') : Ready ρ u w' p S S' :=
  ⟨i.1.level e, i.2.1.level e.2, i.2.2.level e.2⟩
theorem Even.at {Φ : γ → Book G ι → τ → ℝ≥0∞} {Ψ : γ → Book G ι → τ' → ℝ≥0∞} (E : Even ρ world up Φ Ψ) (y)
    (i : Ready ρ u (world z) p S S') : meanW p (fun l => Φ y (put u l (S l)) z) = meanW p fun l => Ψ y (put u l (S' l)) (up n z) :=
  E y u p n z S S' i.1 i.2.1 i.2.2
variable (H : Anew ρ h h' world up)
include H
theorem Anew.call (x : Tell F ι X) (hx : ∀ m, x ≠ .lead m) {f : Values → x.Reply → τ → ℝ≥0∞} {f' : Values → x.Reply → τ' → ℝ≥0∞}
    (e : ∀ r ∈ (h x z).support, meanW p (f · r.1 r.2) = meanW p (f' · r.1 (up n r.2))) :
    meanW p (fun l => val h (f l) (Common.call x) z) = meanW p fun l => val h' (f' l) (Common.call x) (up n z) := by
  simp only [val_call, H.same x hx]
  rw [meanW_avg, meanW_avg]
  exact Moulin.Base.mean_congr _ e
theorem Anew.val_look (g) : val h g CrsLayer.look z = g (seenOf (world z)) z :=
  (val_call h (.move .look) g z).trans (by rw [H.look]; exact avg_pure ..)
theorem Anew.val_look' (g) : val h' g CrsLayer.look (up n z) = g (seenOf (world z)) (up n z) :=
  (val_call h' (.move .look) g _).trans (by rw [H.same (.move .look) nofun, H.look]; exact avg_pure ..)
theorem Anew.kept {x : Tell F ι X} (i : Ready ρ u (world z) p S S') {r} (hr : r ∈ (h x z).support)
    (h1 : ∀ j t s, x ≠ .start j t s := by nofun) (h2 : ∀ j t, x ≠ .move (.start j t) := by nofun) : Ready ρ u (world r.2) p S S' :=
  i.level (H.level x z h1 h2 i.1.tame r hr)
variable {Φ : γ → Book G ι → τ → ℝ≥0∞} {Ψ : γ → Book G ι → τ' → ℝ≥0∞} (E : Even ρ world up Φ Ψ)
include E
theorem Anew.tail (f : List ℕ → γ) {m y} {A B : Values → Values} (i : Ready ρ (shown u c j e d y m) (world z) p S S')
    (hA : ∀ l x, x ≠ (c, number e) → (A l).lookup x = l.lookup x) (hB : ∀ l x, x ≠ (c, number e) → (B l).lookup x = l.lookup x) :
    meanW p (fun l => val h (fun r z => Φ (f r.1) r.2 z) (Land.tail (put u (A l) (S l)) c j e d m y) z) =
      meanW p fun l => val h' (fun r z => Ψ (f r.1) r.2 z) (Land.tail (put u (B l) (S' l)) c j e d m y) (up n z) := by
  have o (l l' s) (q : ∀ x, x ≠ (c, number e) → l'.lookup x = l.lookup x) : Land.tail (F := F) (X := X) (put u l' s) c j e d m y =
      (fun _ => (opening y, put (shown u c j e d y m) l s)) <$>
      if e = .four ∧ ∀ i ∈ d.1.new \ G.C, ((shown u c j e d y m).notes.opened.lookup (i, e, d)).isSome then
        Common.call (Tell.last d (shown u c j e d y m).notes.opened) else pure () := by rw [← shown_put q]; rfl
  simp only [fun l s => o l (A l) s (hA l), fun l s => o l (B l) s (hB l), val_map]
  split
  · exact H.call (.last ..) nofun fun r hr => E.at _ (H.kept i hr)
  · simpa only [val_pure] using E.at _ i
theorem Anew.opens (c : ℕ) (f : List ℕ → γ) (i : Ready ρ u (world z) p S S') :
    meanW p (fun l => val h (fun r z => Φ (f r.1) r.2 z) (CrsLayer.opens c (put u l (S l))) z) =
      meanW p fun l => val h' (fun r z => Ψ (f r.1) r.2 z) (CrsLayer.opens c (put u l (S' l))) (up n z) := by
  by_cases hs : ∀ j d e, (seenOf (world z))[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
      (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (c, number e) = none
  · have q (l s) (j d e) (a) : _ ∨ (put u l s).notes.kept.lookup (c, number e) = none :=
      (hs j d e a).imp_right fun b => by rw [put_kept, b]; rfl
    simp only [fun l s Θ => opens_none (u := put u l s) H.val_look Θ (q l s),
      fun l s Θ => opens_none (u := put u l s) (H.val_look' (n := n)) Θ (q l s)]
    exact E.at _ i
  simp only [not_forall] at hs
  obtain ⟨j, d, e, hs, hj⟩ := hs
  obtain ⟨hj, hy⟩ := not_or.1 hj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
  have hy' (l s) : (put u l s).notes.kept.lookup (c, number e) = some ((l.lookup (c, number e)).getD y) := by
    rw [put_kept, hy]; rfl
  simp only [fun l s Θ => opens_some (u := put u l s) H.val_look Θ hs hj (hy' l s),
    fun l s Θ => opens_some (u := put u l s) (H.val_look' (n := n)) Θ hs hj (hy' l s)]
  have e2 (l s) : next (put u l s) c j e (d.under e) = next u c j e (d.under e) := rfl
  simp only [e2]
  generalize next u c j e (d.under e) = m
  have head : Head (world z) c j (d.under e).1 := (Moulin.Engine.Digest.under_fst d e).symm ▸ head_seen hs
  generalize d.under e = d at head ⊢
  obtain ⟨q, ins, t1, t2, t3, t4, t5⟩ := take p (c, number e) y
  have ready {z'} (e' : Tame ρ (world z') ∧ Level (world z) (world z')) (b b₁ b₂) :
      Ready ρ (shown u c j e d b m) (world z') q (fun l => S (ins b₁ l)) fun l => S' (ins b₂ l) :=
    Ready.level ⟨i.1.shown t4 t5, fun l => i.2.1 _, fun l => i.2.2 _⟩ e'
  have here := And.intro i.1.tame (Level.refl (world z))
  rw [t1, t1]
  by_cases now : ∃ r x, u.rings.lookup c = some r ∧ u.drawn.lookup c = some x ∧ e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j
  swap
  · have o (l s b) : first (F := F) (X := X) (put u l s) (seenOf (world z)) c j e d b = pure b := by
      rw [first, put_drawn, show (put u l s).rings = u.rings from rfl]
      rcases hr : u.rings.lookup c with _ | r <;> rcases hx : u.drawn.lookup c with _ | x
      any_goals rfl
      exact if_neg fun a => now ⟨r, x, hr, hx, a⟩
    simp only [o, val_pure]
    refine Moulin.Base.mean_congr _ fun b hb => (meanW_congr fun l hl => by rw [t2 b hb l hl]).trans
      (Eq.trans ?_ (meanW_congr fun l hl => by rw [t2 b hb l hl]).symm)
    exact H.tail E f (ready here b b b) (t3 b) (t3 b)
  obtain ⟨r, x, hr, hx, he, hh⟩ := now
  let M (b : Moulin.Engine.Piece × Bits) : Lead G := ⟨u.moments.length, e, d, u.rest (seenOf (world z)) e d j, r.source, r.two j, (x (number e)).2, b⟩
  have o {T} (hT : Only (world z) T) (l l' b) : first (F := F) (X := X) (put u l (T l')) (seenOf (world z)) c j e d b =
      Common.call (Tell.lead (M b)) := by
    rw [first, put_drawn, show (put u l (T l')).rings = u.rings from rfl, hr, hx]
    exact (if_pos ⟨he, hh⟩).trans (by rw [hT.rest he hh]; rfl)
  simp only [o i.2.1, o i.2.2, fun {σ : Type} (g : (x : Tell F ι X) → σ → PMF (x.Reply × σ)) m φ s => val_call g (.lead m) φ s]
  by_cases good : Good G r.source
  swap
  · refine Moulin.Base.mean_congr _ fun b hb => (meanW_congr fun l hl => by rw [t2 b hb l hl]).trans
      (Eq.trans ?_ (meanW_congr fun l hl => by rw [t2 b hb l hl, H.other (M b) n z _ good]).symm)
    rw [meanW_avg, meanW_avg]
    exact Moulin.Base.mean_congr _ fun a ha => H.tail E f (ready (H.level (.lead _) z nofun nofun i.1.tame a ha) a.1 b b) (t3 b) (t3 b)
  have law := i.1.held c j d.1 head hh (number e) (by cases e <;> first | exact absurd rfl he | nofun) (by rw [hy]; rfl) r x hr hx good
  obtain ⟨n', hn⟩ := H.anew (M y) n z good
  refine Eq.trans ?_ (congrArg _ (funext fun b' => meanW_congr fun l _ => hn _ _)).symm
  simp only [meanW_avg]
  rw [avg_comm, law, Option.getD_some]
  refine Moulin.Base.mean_congr _ fun b hb => (meanW_congr fun l hl => by rw [t2 b (by rwa [law]) l hl]).trans ?_
  rw [meanW_avg, avg_comm]
  refine Moulin.Base.mean_congr _ fun a ha => (avg_const _ _).symm.trans (congrArg _ (funext fun b' => ?_))
  exact H.tail E f (ready (H.level (.lead _) z nofun nofun i.1.tame a ha) a.1 b b') (t3 b) (t3 b')
end MoulinUnaided.Whole.CrsLayer.Land
