import MoulinUnaided.Proof.Shared.RarePlan
import MoulinUnaided.Proof.Whole.Crs.CoinDefer
open Common Moulin.Base MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Late
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_const avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKey Pledge Bits Value)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.KeyStore (Ring)
open MoulinUnaided.Whole.KeyStore.Chain (look_cons look_filter look_map look_none)
open MoulinUnaided.Whole.CrsLayer.Land (Values meanW meanW_avg meanW_congr)
open MoulinUnaided.Whole.CrsLayer.Chain (Tame Level Began Head head_seen seenOf)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {τ τ' γ : Type} {D : Finset (Fin 256)} {ρ : Moulin.Engine.Rules G} {key : ComKey} {u : Book G (Slot G)}
  {w w' : Moulin.Engine.World G} {p : Land.Waits} {l l' : Values} {c : ℕ} {j : Moulin.Engine.Party G} {t : Moulin.Engine.Task G} {d : Moulin.Engine.Digest G} {e : Moulin.Engine.Echo}

def put (u : Book G (Slot G)) (l : Values) : Book G (Slot G) :=
  { u with notes := { u.notes with kept := u.notes.kept.map fun y => (y.1, (l.lookup y.1).getD y.2) } }
theorem put_kept (x) : (put u l).notes.kept.lookup x = (u.notes.kept.lookup x).map fun y => (l.lookup x).getD y :=
  look_map _ (fun x y => (l.lookup x).getD y) x
theorem shown_put {y m} (h : ∀ x, x ≠ (c, number e) → l.lookup x = l'.lookup x) :
    Land.shown (put u l) c j e d y m = put (Land.shown u c j e d y m) l' := by
  simp only [Land.shown, put, List.filter_map]
  congr 2
  exact List.map_congr_left fun x hx => by rw [h x.1 (by simpa using (List.mem_filter.1 hx).2)]
def begun (u : Book G (Slot G)) (c : ℕ) (made : List (ℕ × List ℕ)) (o : Fin 4 → Pledge) (r : KeyStore.Ring G (Slot G)) (leads : ℕ) :
    Book G (Slot G) := { u with
  notes := { u.notes with made := made, kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
  rings := (c, r) :: u.rings, drawn := (c, fun e => (if e = 3 then 0 else (o e).1, (o e).2.1)) :: u.drawn, leads := leads }
theorem begun_put {made o r m} (h : ∀ e, l.lookup (c, e) = none) : begun (put u l) c made o r m = put (begun u c made o r m) l := by
  simp [begun, put, h]
theorem begun_late {made r m v y} {o : Fin 4 → Pledge} (h : ∀ e, l.lookup (c, e) = none) (h1 : ∀ e, u.notes.kept.lookup (c, e) = none) :
    begun (put u l) c made (Function.update o 3 (y.1, v, y.2)) r m =
      put (begun u c made (Function.update o 3 (0, v, 0)) r m) (((c, 3), y) :: l) := by
  have e1 : ∀ x ∈ u.notes.kept, x.1 ≠ (c, 3) := fun x hx e => by simpa [e] using List.lookup_eq_none_iff.1 (h1 3) x hx
  have e2 : u.notes.kept.map (fun x => (x.1, (l.lookup x.1).getD x.2)) =
      u.notes.kept.map fun x => (x.1, ((((c, 3), y) :: l).lookup x.1).getD x.2) :=
    List.map_congr_left fun x hx => by rw [look_cons, if_neg (e1 x hx)]
  have e3 : (fun e : Fin 4 => ((if e = 3 then 0 else (Function.update o 3 (y.1, v, y.2) e).1 : Moulin.Engine.Piece), (Function.update o 3 (y.1, v, y.2) e).2.1)) =
      fun e => (if e = 3 then 0 else (Function.update o 3 (0, v, 0) e).1, (Function.update o 3 (0, v, 0) e).2.1) := funext fun e => by
    by_cases q : e = 3
    · subst q; simp
    · simp [q]
  simp only [begun, put, List.map_append, List.map_ofFn, Function.comp_def, e2, e3]
  congr 3
  refine congrArg _ (funext fun e => ?_)
  by_cases q : e = 3
  · subst q; simp
  · simp [q, h, look_cons]
variable (ρ key) in
structure Pend (u : Book G (Slot G)) (w : Moulin.Engine.World G) (p : Land.Waits) : Prop where
  tame : Tame ρ w
  fresh : ∀ c, w.runs.length ≤ c → ∀ e, u.notes.kept.lookup (c, e) = none
  keys : ∀ x ∈ p, x.1.1 < w.runs.length
  held : ∀ c j t, Head w c j t → (u.notes.kept.lookup (c, 3)).isSome → ∀ r x, u.rings.lookup c = some r →
    u.drawn.lookup c = some x → r.four j = key → p.lookup (c, 3) = some (Moulin.Engine.Maj.Com.late key (x 3).2)
theorem Pend.level (h : Pend ρ key u w p) (hw : Tame ρ w' ∧ Level w w') : Pend ρ key u w' p :=
  ⟨hw.1, hw.2.length ▸ h.fresh, hw.2.length ▸ h.keys, by simpa only [hw.2.head] using h.held⟩
theorem Pend.keep {v : Book G (Slot G)} (h : Pend ρ key u w p) (e1 : v.notes.kept = u.notes.kept) (e2 : v.rings = u.rings)
    (e3 : v.drawn = u.drawn) : Pend ρ key v w p := ⟨h.tame, e1 ▸ h.fresh, h.keys, e1 ▸ e2 ▸ e3 ▸ h.held⟩
theorem Pend.shown (h : Pend ρ key u w p) {y m q} (h1 : ∀ x, x ≠ (c, number e) → q.lookup x = p.lookup x) (h2 : q ⊆ p) :
    Pend ρ key (Land.shown u c j e d y m) w q := by
  have kept {x z} (a : (Land.shown u c j e d y m).notes.kept.lookup x = some z) : x ≠ (c, number e) ∧ u.notes.kept.lookup x = some z := by
    simp only [Land.shown, look_filter] at a
    split_ifs at a with b
    exact ⟨b, a⟩
  refine ⟨h.tame, fun n hn x => Option.eq_none_iff_forall_ne_some.2 fun z a => ?_, fun x m => h.keys x (h2 m),
    fun n i s a q' r z e1 e2 g => ?_⟩
  · cases (h.fresh n hn x).symm.trans (kept a).2
  · obtain ⟨z', q'⟩ := Option.isSome_iff_exists.1 q'
    rw [h1 _ (kept q').1]
    exact h.held n i s a (by rw [(kept q').2]; rfl) r z e1 e2 g
theorem Pend.begun (h : Pend ρ key u w p) (hw : Tame ρ w') (b : Began w w' j t) {made o r m} {q : Land.Waits}
    (hq : ∀ x ∈ q, x.1.1 = w.runs.length) (hp : r.four j = key → q.lookup (w.runs.length, 3) = some (Moulin.Engine.Maj.Com.late key (o 3).2.1)) :
    Pend ρ key (Late.begun u w.runs.length made o r m) w' (q ++ p) := by
  have len := b.length
  have kept (n e) (ne : n ≠ w.runs.length) : (Late.begun u w.runs.length made o r m).notes.kept.lookup (n, e) = u.notes.kept.lookup (n, e) := by
    simp [Late.begun, List.ofFn_succ, look_cons, ne]
  refine ⟨hw, fun n hn x => ?_, fun x hx => ?_, fun n i s a k r' z e1 e2 g => ?_⟩
  · rw [kept n x (by omega)]; exact h.fresh n (by omega) x
  · rcases List.mem_append.1 hx with m | m
    exacts [by rw [hq x m]; omega, by have := h.keys x m; omega]
  rw [List.lookup_append]
  rcases (b.head ..).1 a with a | ⟨rfl, rfl, rfl⟩
  · have ne : n ≠ w.runs.length := a.lt.ne
    rw [look_none fun m => by obtain ⟨y, m, e⟩ := List.mem_map.1 m; exact ne (by rw [← hq y m, e]), Option.none_or]
    exact h.held n i s a (kept n 3 ne ▸ k) r' z (((look_cons ..).trans (if_neg ne)).symm.trans e1)
      (((look_cons ..).trans (if_neg ne)).symm.trans e2) g
  · cases List.lookup_cons_self.symm.trans e1
    cases List.lookup_cons_self.symm.trans e2
    rw [hp g]; rfl

def first (u : Book G (Slot G)) (L : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G)
    (y : Moulin.Engine.Piece × Bits) : Asking F D (Moulin.Engine.Piece × Bits) :=
  match u.rings.lookup c, u.drawn.lookup c with
  | some r, some x => if e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j then
      tell (Tell.lead ⟨u.moments.length, e, d, u.rest L e d j, r.source, r.two j, (x (number e)).2, y⟩)
      else if e = .four then call (R := Call.Reply) (Sum.inr ⟨j, d, r.four j, (x 3).2, y, u.notes.opened⟩) else pure y
  | _, _ => pure y
def tail (u : Book G (Slot G)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) (m : List ℕ) (y : Moulin.Engine.Piece × Bits) :
    Asking F D (List ℕ × Book G (Slot G)) :=
  (fun _ => (opening y, Land.shown u c j e d y m)) <$>
    if e = .four ∧ ∀ i ∈ d.1.new \ G.C, ((Land.shown u c j e d y m).notes.opened.lookup (i, e, d)).isSome then
      tell (Tell.last d (Land.shown u c j e d y m).notes.opened) else pure ()
variable {h : (x : Call F D) → τ → PMF (x.Reply × τ)} {h' : (x : Call F D) → τ' → PMF (x.Reply × τ')} {world : τ → Moulin.Engine.World G}
  {up : ℕ → τ → τ'} {z : τ} {n : ℕ}
section
variable {L} (hl : ∀ φ, val h φ seen z = φ L z) (Θ : List ℕ × Book G (Slot G) → τ → ℝ≥0∞)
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
      val h (fun b s => val h Θ (tail u c j e (d.under e) (Land.next u c j e (d.under e)) b) s) (first u L c j e (d.under e) y) z := by
  rw [opens, val_bind, hl, ← val_bind]
  simp only [hs, if_neg hj, hy, first, Land.next]
  rcases u.rings.lookup c with _ | _ <;> rcases u.drawn.lookup c with _ | _
  any_goals rfl
  dsimp only
  split
  · rfl
  · split <;> rfl
end
theorem val_tell (h : (x : Call F D) → τ → PMF (x.Reply × τ)) (x : Land.Call F D) (g : x.Reply → τ → ℝ≥0∞) (z) :
    val h g (tell x) z = avg (h (.inl x) z) fun r => g r.1 r.2 := val_call (R := Call.Reply) h (.inl x) g z

variable (ρ key h h' world up) in
structure Anew : Prop where
  look : ∀ z, h (.inl (.move .look)) z = .pure (seenOf (world z), z)
  level : ∀ x z, (∀ j t s, x ≠ .start j t s) → (∀ j t, x ≠ .move (.start j t)) → Tame ρ (world z) → ∀ r ∈ (h (.inl x) z).support,
    Tame ρ (world r.2) ∧ Level (world z) (world r.2)
  start : ∀ j t s z, Tame ρ (world z) → ∀ r ∈ (h (.inl (.start j t s)) z).support,
    r.1 = none ∧ world r.2 = world z ∨ r.1.isSome ∧ Tame ρ (world r.2) ∧ Began (world z) (world r.2) j t
  same : ∀ x n z g, avg (h' (.inl x) (up n z)) g = avg (h (.inl x) z) fun r => g (r.1, up n r.2)
  held : ∀ o z, h (.inr o) z = .pure (o.y, z)
  other : ∀ o n z, o.K ≠ key → h' (.inr o) (up n z) = .pure (o.y, up n z)
  anew : ∀ j d v s n z, ∃ n', ∀ y g, avg (h' (.inr ⟨j, d, key, v, y, s⟩) (up n z)) g = avg (Moulin.Engine.Maj.Com.late key v) fun b => g (b, up n' z)
variable (ρ key world up) in
def Even (Φ : γ → Book G (Slot G) → τ → ℝ≥0∞) (Ψ : γ → Book G (Slot G) → τ' → ℝ≥0∞) : Prop := ∀ y u p n z,
  Pend ρ key u (world z) p → meanW p (fun l => Φ y (put u l) z) = meanW p fun l => Ψ y (put u l) (up n z)
variable (H : Anew ρ key h h' world up)
include H
theorem Anew.call (x : Land.Call F D) {f : Values → x.Reply → τ → ℝ≥0∞} {f' : Values → x.Reply → τ' → ℝ≥0∞}
    (e : ∀ r ∈ (h (.inl x) z).support, meanW p (f · r.1 r.2) = meanW p (f' · r.1 (up n r.2))) :
    meanW p (fun l => val h (f l) (tell x) z) = meanW p fun l => val h' (f' l) (tell x) (up n z) := by
  simp only [val_tell, H.same]
  rw [meanW_avg, meanW_avg]
  exact Moulin.Base.mean_congr _ e
theorem Anew.val_seen (g) : val h g seen z = g (seenOf (world z)) z :=
  (val_tell h (.move .look) g z).trans (by rw [H.look]; exact avg_pure ..)
theorem Anew.val_seen' (g) : val h' g seen (up n z) = g (seenOf (world z)) (up n z) :=
  (val_tell h' (.move .look) g _).trans (by rw [H.same, H.look]; exact avg_pure ..)
theorem Anew.kept {x : Land.Call F D} (i : Pend ρ key u (world z) p) {r} (hr : r ∈ (h (.inl x) z).support)
    (h1 : ∀ j t s, x ≠ .start j t s := by nofun) (h2 : ∀ j t, x ≠ .move (.start j t) := by nofun) : Pend ρ key u (world r.2) p :=
  i.level (H.level x z h1 h2 i.tame r hr)
variable {Φ : γ → Book G (Slot G) → τ → ℝ≥0∞} {Ψ : γ → Book G (Slot G) → τ' → ℝ≥0∞} (E : Even ρ key world up Φ Ψ)
include E
theorem Anew.tail (f : List ℕ → γ) {m y} {A B : Values → Values} (i : Pend ρ key (Land.shown u c j e d y m) (world z) p)
    (hA : ∀ l x, x ≠ (c, number e) → (A l).lookup x = l.lookup x) (hB : ∀ l x, x ≠ (c, number e) → (B l).lookup x = l.lookup x) :
    meanW p (fun l => val h (fun r z => Φ (f r.1) r.2 z) (Late.tail (put u (A l)) c j e d m y) z) =
      meanW p fun l => val h' (fun r z => Ψ (f r.1) r.2 z) (Late.tail (put u (B l)) c j e d m y) (up n z) := by
  have o (l l') (q : ∀ x, x ≠ (c, number e) → l'.lookup x = l.lookup x) : Late.tail (F := F) (D := D) (put u l') c j e d m y =
      (fun _ => (opening y, put (Land.shown u c j e d y m) l)) <$>
      if e = .four ∧ ∀ i ∈ d.1.new \ G.C, ((Land.shown u c j e d y m).notes.opened.lookup (i, e, d)).isSome then
        tell (Tell.last d (Land.shown u c j e d y m).notes.opened) else pure () := by rw [← shown_put q]; rfl
  simp only [fun l => o l (A l) (hA l), fun l => o l (B l) (hB l), val_map]
  split
  · exact H.call (.last ..) fun r hr => E _ _ _ _ _ (H.kept i hr)
  · simpa only [val_pure] using E _ _ _ _ _ i
theorem Anew.opens (c : ℕ) (f : List ℕ → γ) (i : Pend ρ key u (world z) p) :
    meanW p (fun l => val h (fun r z => Φ (f r.1) r.2 z) (Fourth.opens c (put u l)) z) =
      meanW p fun l => val h' (fun r z => Ψ (f r.1) r.2 z) (Fourth.opens c (put u l)) (up n z) := by
  by_cases hs : ∀ j d e, (seenOf (world z))[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
      (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (c, number e) = none
  · have q (l) (j d e) (a) : _ ∨ (put u l).notes.kept.lookup (c, number e) = none :=
      (hs j d e a).imp_right fun b => by rw [put_kept, b]; rfl
    simp only [fun l Θ => opens_none (u := put u l) H.val_seen Θ (q l), fun l Θ => opens_none (u := put u l) (H.val_seen' (n := n)) Θ (q l)]
    exact E (f []) u p n z i
  simp only [not_forall] at hs
  obtain ⟨j, d, e, hs, hj⟩ := hs
  obtain ⟨hj, hy⟩ := not_or.1 hj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
  have hy' (l) : (put u l).notes.kept.lookup (c, number e) = some ((l.lookup (c, number e)).getD y) := by rw [put_kept, hy]; rfl
  simp only [fun l Θ => opens_some (u := put u l) H.val_seen Θ hs hj (hy' l),
    fun l Θ => opens_some (u := put u l) (H.val_seen' (n := n)) Θ hs hj (hy' l)]
  have e1 (l L b) : first (F := F) (D := D) (put u l) L c j e (d.under e) b = first u L c j e (d.under e) b := rfl
  have e2 (l) : Land.next (put u l) c j e (d.under e) = Land.next u c j e (d.under e) := rfl
  simp only [e1, e2]
  generalize Land.next u c j e (d.under e) = m
  have head : Head (world z) c j (d.under e).1 := (Moulin.Engine.Digest.under_fst d e).symm ▸ head_seen hs
  generalize d.under e = d at head ⊢
  obtain ⟨q, ins, t1, t2, t3, t4, t5⟩ := Land.take p (c, number e) y
  have here (b) : Pend ρ key (Land.shown u c j e d b m) (world z) q := i.shown t4 t5
  have ask {σ : Type} (g : (x : Call F D) → σ → PMF (x.Reply × σ)) (o : Opening G) (φ : Moulin.Engine.Piece × Bits → σ → ℝ≥0∞) (s) :
      val (α := Moulin.Engine.Piece × Bits) g φ (Common.call (R := Call.Reply) (Sum.inr o)) s = avg (g (.inr o) s) fun r => φ r.1 r.2 :=
    val_call (R := Call.Reply) g (.inr o) φ s
  rw [t1, t1]
  by_cases now : ∃ r x, u.rings.lookup c = some r ∧ u.drawn.lookup c = some x ∧ e = .four ∧ r.four j = key
  swap
  · refine Moulin.Base.mean_congr _ fun b hb => (meanW_congr fun l hl => by rw [t2 b hb l hl]).trans
      (Eq.trans ?_ (meanW_congr fun l hl => by rw [t2 b hb l hl]).symm)
    have plain := H.tail (n := n) E f (here b) (t3 b) (t3 b)
    unfold first
    rcases hr : u.rings.lookup c with _ | r <;> rcases hx : u.drawn.lookup c with _ | x
    iterate 3 simpa only [val_pure] using plain
    dsimp only
    split
    · exact H.call (.lead _) fun a ha => H.tail E f (H.kept (here a.1) ha) (t3 b) (t3 b)
    split
    · next h4 =>
      simp only [ask, H.held, H.other ⟨j, d, r.four j, (x 3).2, b, u.notes.opened⟩ n z fun k => now ⟨r, x, hr, hx, h4, k⟩, avg_pure]
      exact plain
    · simpa only [val_pure] using plain
  obtain ⟨r, x, hr, hx, rfl, hk⟩ := now
  have law := i.held c j d.1 head (by rw [show (3 : Fin 4) = number .four from rfl, hy]; rfl) r x hr hx hk
  subst hk
  obtain ⟨n', hn⟩ := H.anew j d (x 3).2 u.notes.opened n z
  simp only [first, hr, hx, ne_eq, not_true_eq_false, false_and, if_false, if_true, ask, H.held, avg_pure]
  refine Eq.trans ?_ (congrArg _ (funext fun b' => meanW_congr fun l _ => hn _ _)).symm
  simp only [meanW_avg]
  rw [avg_comm, show number .four = 3 from rfl, law, Option.getD_some]
  refine Moulin.Base.mean_congr _ fun b hb => (meanW_congr fun l hl => by
    rw [show (ins b l).lookup (c, 3) = (ins b l).lookup (c, number .four) from rfl, t2 b (by
      rwa [show number .four = 3 from rfl, law]) l hl]).trans ?_
  refine (avg_const _ _).symm.trans (congrArg _ (funext fun b' => ?_))
  exact H.tail E f (here b) (t3 b) (t3 b')
end MoulinUnaided.Whole.CrsLayer.Fourth.Late
