import Graupel.Turns.Keys.Strong.Proof.Tokens.AgreesSpot
import Graupel.Turns.Whole.Proof.Pass.AgreesClose
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # After key generation, the strong forms with tokens: the steps on secrets above the layer guard -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens.Agrees
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Up (hashOf val_call yields_side Seeds Ls position)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide.Tokens (Ground World Memory Late Op At Content Input exactOp imitating op names)
open Graupel.Proof.Two.Whole.Wide.Tokens.Ground (Summed Right)
open Graupel.Proof.Two.Up.Tokens.Held (Ask)
open Graupel.LastMessage (Does sideOk onLeft)
open Graupel.Release.Above (Over)
open Graupel.Turns.Whole.Pass (Mirror)
open Graupel.Turns.Whole.Pass.Above (exact asks_move Mild Plain Lasts lasts_note does_plain filled told_below note_some)
open scoped ENNReal
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {α : Type} (G : Ground C S)

abbrev Watched (S : Two.Up.Setup E) : Type := (Proof.Up.Keys E × Seen S) × Summed S
/-- The host of the sums, below the layer guard. -/
def watching (x : Ask S) (s : Watched S) : PMF (x.Reply × Watched S) :=
  (G.PR (.inl x) s.2).map fun r => (r.1, (s.1.1, s.1.2.next G.top G.R s.1.1 x r.1), r.2)
abbrev PG := Up.beside G.own (watching G)
abbrev Imitated (C : Sign.Caps) (S : Two.Up.Setup E) : Type := (Up.Table E × Late C S) × Watched S
/-- The host of the steps on secrets, above the layer guard. -/
def HG : (y : Op C S ⊕ Empty) → Imitated C S → PMF (Two Whole.Wide.Tokens.Op.Reply Nothing y × Imitated C S)
  | .inl x, t => (lawWith (PG G) (imitating G.R G.N t.1.1 x t.1.2) t.2).map fun r => (r.1.1, (t.1.1, r.1.2), r.2)
  | .inr e, _ => e.elim
def strip (t : Imitated C S) : Right C S := (t.1, t.2.2)
theorem over_op {x : Op C S} {P : x.Reply → Imitated C S → Prop} {t : Imitated C S}
    (u : Over G.PR (PG G) Prod.snd (fun q s => P q.1 ((t.1.1, q.2), s)) (imitating G.R G.N t.1.1 x t.1.2) t.2) :
    Over G.HR (HG G) strip P (op x) t := fun _ F' e =>
  (G.right_any ..).trans_le ((u _ (fun q s => F' q.1 ((t.1.1, q.2), s)) fun _ _ v => e _ _ v).trans_eq
    ((val_call (HG G) (Sum.inl x) ..).trans (Hyb.avg_map ..)).symm)
/-- The layer guard and the host below hold the keys of G, and the state of guard follows the sums. -/
structure Follows (s : Watched S) : Prop where
  (key : s.1.1 = G.κ) (keys : s.2.1.1 = G.κ) (mirror : Mirror G.top G.κ s.1.2.plain s.2.1.2.1)
variable {G} in
theorem over_ask (x : Ask S) {s} (m : Follows G s) : Over G.PR (PG G) Prod.snd (fun r s' => exact G x r ∧ Follows G s' ∧
    s'.1.2 = s.1.2.next G.top G.R G.κ x r) (call (R := Two Two.Up.Tokens.Held.Ask.Reply _) (Sum.inl x)) s := fun F F' e => by
  refine (val_call G.PR (Sum.inl x) ..).trans_le (le_of_le_of_eq ?_ ((val_call (PG G) (Sum.inl x) ..).trans (Hyb.avg_map ..)).symm)
  refine avg_le_avg fun r hr => ?_
  obtain ⟨a, b, c⟩ := asks_move G x _ r hr
  rw [m.keys] at b
  exact e r.1 ((s.1.1, _), r.2) ⟨c, ⟨m.key, a.trans m.keys, m.key ▸ mirror_next m.mirror b⟩, by rw [m.key]⟩
def Same (s s' : Watched S) : Prop :=
  Follows G s' ∧ (s'.1.2.live = s.1.2.live ∧ s'.1.2.point = s.1.2.point) ∧ s'.1.2.freed = s.1.2.freed
variable {G} in
theorem mild {P : α → Prop} {p : Whole.Wide.Tokens.Lower C S α} (u : Does (sideOk (exact G)) (onLeft Mild) P p) {s₀ s}
    (m : Same G s₀ s) : Over G.PR (PG G) Prod.snd (fun a s => P a ∧ Same G s₀ s) p s := by
  refine Over.does (fun y s c i => ?_) u s m
  rcases y with x | z
  swap; · exact fun F F' e => ((val_call ..).trans (avg_pure ..)).trans_le ((e _ _ ⟨trivial, i⟩).trans_eq
      ((val_call ..).trans (avg_pure ..)).symm)
  refine (over_ask x i.1).mono fun r s' ⟨a, b, d⟩ => ⟨a, b, ?_⟩
  rw [d, ← i.2.1.1, ← i.2.1.2, ← i.2.2]
  rcases x with _ | ⟨_ | _ | _ | _ | _ | _ | _, _, _⟩ | _ | _ | _ <;>
    first | exact c.elim | exact ⟨⟨rfl, rfl⟩, rfl⟩ | (cases r <;> exact ⟨⟨rfl, rfl⟩, rfl⟩)

/-- The list of locks, the state of the layer toHanded and the state of guard agree, and the points that guard holds meet P. -/
structure Ties (L : Book S) (P : Content S → Fin 56 → Bytes → Prop) (l : Late C S) (n : Watched S) : Prop where
  follows : Follows G n
  signed : ∀ W r ls i ct c k, (l.sent (.lock W r ls i ct c) k).isSome → ∃ d ∈ L.1, d.a.party = k ∧
    d.lock G.T = .lock W r ls i ct c ∧ d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l'
  named : ∀ τ h, n.1.2.live τ = some h → ∃ (W : Content S) (z : Bytes), W.rid G.N = τ.1 ∧ (W.hon G.R).Nonempty ∧
    (∀ k ∈ W.hon G.R, l.content W.toFixed τ.2 k = some W) ∧ h.mu = W.mu ∧ n.1.2.point τ = some z ∧ P W τ.2 z
  freed : n.1.2.freed ⊆ freed G.R G.N G.κ G.T L
variable {G} {L : Book S} {P P' : Content S → Fin 56 → Bytes → Prop} {t : Imitated C S}
theorem Ties.weaken {l : Late C S} {n} (h : Ties G L P l n) (ns)
    (u : ∀ W i k z, l.content W.toFixed i k = some W → P W i z → P' W i z) : Ties G (L.1, ns ++ L.2) P' l n :=
  ⟨h.follows, h.signed, fun τ y v => let ⟨W, z, a, ⟨k, b⟩, c, d, e, f⟩ := h.named τ y v; ⟨W, z, a, ⟨k, b⟩, c, d, e, u _ _ _ _ (c k b) f⟩,
    fun _ v => freed_mono (L := L) (L' := (L.1, ns ++ L.2)) (List.Subset.refl _) (List.subset_append_right ..) (h.freed v)⟩
theorem Ties.lasts {l l' : Late C S} {n} (h : Ties G L P l n) (u : Lasts l l') (W r ls i ct c k)
    (v : (l'.sent (.lock W r ls i ct c) k).isSome) : ∃ d ∈ L.1, d.a.party = k ∧ d.lock G.T = .lock W r ls i ct c ∧
      d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l' := h.signed W r ls i ct c k (u (.lock W r ls i ct c) rfl ▸ v)
theorem Ties.plain (h : Ties G L P t.1.2 t.2) {Q : α → Prop} {p : Whole.Wide.Tokens.Above C S α}
    (u : Does (sideOk (exactOp (hashOf G.top) G.κ.table.pk)) (onLeft Plain) Q p) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G L P t'.1.2 t'.2) p t := by
  refine (Over.does (I := fun t' => t'.1.1 = t.1.1 ∧ Ties G L P t'.1.2 t'.2) (fun y s c i => ?_) u t ⟨rfl, h⟩).mono fun _ _ v => v.2
  rcases y with x | e
  swap; · exact e.elim
  exact over_op G ((mild (does_plain G s.1.1 x s.1.2 c) ⟨i.2.follows, ⟨rfl, rfl⟩, rfl⟩).mono fun q s' ⟨⟨a, b, d⟩, e, f, g⟩ =>
    ⟨a, i.1, e, i.2.lasts d, b ▸ f.1 ▸ f.2 ▸ i.2.named, g ▸ i.2.freed⟩)
theorem next_moment {g R κ} (γ : Seen S) (x r n y) : let γ' := γ.next g R κ (.sum (.moment x) r n) y
    γ'.freed = γ.freed ∧ ∀ τ h, γ'.live τ = some h → γ.live τ = some h ∧ γ'.point τ = γ.point τ ∨ τ = x.τ ∧
      (∃ m, x.m = some m ∧ h.mu = muOf (hashOf g) κ.table.pk m) ∧
      ∃ z, γ'.point τ = some z ∧ spotAt g κ.table x (y.getD 0) = some z := by
  rcases y with _ | y
  · exact ⟨rfl, fun _ _ u => .inl ⟨u, rfl⟩⟩
  simp only [Seen.next]
  cases γ.blocks[x.no]? <;> cases u : x.m <;> try exact ⟨rfl, fun _ _ u => .inl ⟨u, rfl⟩⟩
  refine ⟨rfl, fun τ h v => ?_⟩
  by_cases e : τ = x.τ
  swap; · exact .inl ⟨by simpa only [Option.elim, update_of_ne e] using v, update_of_ne e ..⟩
  simp only [Option.elim, e, update_self] at v ⊢
  obtain ⟨o, p, rfl⟩ := Option.map_eq_some_iff.1 v
  rw [Up.Tokens.Moment.pick, u] at p
  obtain ⟨j, q, -⟩ := Option.map_eq_some_iff.1 p
  obtain ⟨z, this⟩ : ∃ z, spotAt g κ.table x y = some z := ⟨_, by rw [spotAt, u]; exact congrArg (Option.map _) q⟩
  exact .inr ⟨trivial, ⟨_, rfl, rfl⟩, _, this, this⟩
theorem yields_looks {σ δ : Type} (H : (x : Ask S) → σ → PMF (x.Reply × σ)) (l : Late C S) (Q st c) (fin : δ → σ → ℝ≥0∞) (s) :
    Sign.Yields (Hop.val (Up.beside G.own H) fin · s) (l.looks Q st c)
      fun k => if k ∈ Q then G.look l.lots (st k) ((c k).getD 0) else 0 := .each fun k => by
  split_ifs
  · unfold Late.look Ground.look; split_ifs; exacts [.pure _, yields_side G.own _ _ fin s]
  · exact .pure _
variable {s : Memory S} {w : World C S} {a : At S} {W : Content S} {ρ : Seeds} {o : Up.Pick} {ls : Ls} {l' : Fin P4} {n : ℕ} {i : Fin 56}
theorem Ties.opens (z : G.Inv s w) {γ m} (h : Ties G L P w.toLate (γ, (G.right w).2)) (T : s.tries n i = .marked a W m) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧
      Ties G L (fun W i y => P W i y ∨ (Clean G w.lots W i → Spots G t'.1.2.lots W i y)) t'.1.2 t'.2)
      (op (.opens a W m)) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  obtain ⟨rfl, rfl, hold, ⟨c, own, -, k, u, e, -⟩, mu, -⟩ := show G.Trying s w n i (.marked ..) from T ▸ z.ran.tries n i
  have hon : a.party ∈ W.hon G.R := (z.ran.coined hold).1.1
  have early : (s.tries a.run a.i).rank < 3 := by rw [T]; exact (by decide : 2 < 3)
  have unset : w.content W.toFixed a.i a.party = none := by
    rcases o : w.content W.toFixed a.i a.party with _ | W'
    · rfl
    · simpa [z.unsent (x := .w W.toFixed a.i) hold early] using (z.padded.content _ _ _ _ o).1
  refine over_op G ?_
  rw [imitating, u]
  have old {W' : Content S} {j k} (u : w.content W'.toFixed j k = some W') : filled w.toLate a W W'.toFixed j k = some W' := by
    by_cases e1 : W'.toFixed = W.toFixed <;> by_cases e2 : j = a.i <;> by_cases e3 : k = a.party <;> simp_all [filled]
  let x := Input.w W.toFixed a.i
  let M := G.moment w a W m (w.body k).2
  refine Over.bind (Over.mono (P := fun v s' => Follows G s' ∧ s'.1.2.freed = γ.2.freed ∧ ∀ τ y, s'.1.2.live τ = some y →
    γ.2.live τ = some y ∧ s'.1.2.point τ = γ.2.point τ ∨ τ = (W.rid G.N, a.i) ∧
      (∃ m, M.m = some m ∧ y.mu = muOf (hashOf G.top) G.κ.table.pk m) ∧
      ∃ r p, v = (r, 0) + w.rest G.R x a.party ∧ s'.1.2.point τ = some p ∧ spotAt G.top G.κ.table M r = some p) ?_
    fun v s' ⟨m', b, d⟩ => ?_)
  · unfold Late.moment; dsimp only
    by_cases u : w.Last G.R x a.party
    swap; · rw [if_neg u]; exact .sample _ fun _ => ⟨h.follows, rfl, fun _ _ v => .inl ⟨v, rfl⟩⟩
    rw [if_pos u]
    refine fun F F' le => (yields_looks _ _ _ _ _ F _ _).trans_le (le_of_le_of_eq ?_ (yields_looks _ _ _ _ _ F' _ _).symm)
    refine Over.bind ((over_ask (.sum (.moment M) W.task.target fun _ => W.task.name) h.follows).mono
      fun r s₂ k₂ => Over.pure ?_) F F' le
    have := k₂.2.2 ▸ next_moment (g := G.top) (R := G.R) (κ := G.κ) γ.2 M W.task.target (fun _ => W.task.name) r
    exact ⟨k₂.2.1, this.1, fun τ y v => (this.2 τ y v).imp_right fun ⟨p, q, _, f⟩ => ⟨p, q, _, _, rfl, f⟩⟩
  rw [Late.opening]
  erw [opens_sealed e]
  refine .map (.map (.sample _ fun seed => ⟨rfl, m', h.lasts (lasts_note w.toLate (x := x) a v (by decide : 3 ≠ 6)), fun τ y q => ?_,
    b ▸ h.freed⟩))
  rcases d τ y q with ⟨q, q'⟩ | ⟨rfl, ⟨m₀, named, same⟩, r, p, rfl, q, spot⟩
  · exact let ⟨W', p, v1, v2, v3, v4, v5, v6⟩ := h.named τ y q; ⟨W', p, v1, v2, fun j u => old (v3 j u), v4, q'.trans v5, .inl v6⟩
  · obtain ⟨one, same'⟩ := Option.ite_none_right_eq_some.1 named
    refine ⟨W, p, rfl, ⟨_, hon⟩, fun j u => ?_, by rw [same, mu, Option.some.inj same']; rfl, q,
      .inr fun clean => moment_spots z e own hon clean mu one spot⟩
    by_cases c : j = a.party
    exacts [by simp [c], old (one j (mem_erase.2 ⟨c, u⟩))]
theorem freed_cons {R N κ T} {L : Book S} (c) : freed R N κ T L ⊆ freed R N κ T (c :: L.1, L.2) :=
  freed_mono (L' := (c :: L.1, L.2)) (List.subset_cons_self ..) (List.Subset.refl _)
theorem Ties.close (z : G.Inv s w) {γ} (t : Ties G L (Spots G w.lots) w.toLate (γ, (G.right w).2))
    (T : s.tries n i = .told a W ρ o) (hl : ls i = some l') {p} (noted : (W, ρ, i, p) ∈ L.2) (spot : Spots G w.lots W i p) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧
      Ties G (⟨a, W, ρ, o, ls, l'⟩ :: L.1, L.2) (Spots G w.lots) t'.1.2 t'.2)
      (op (.close a W ρ o ls l')) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  obtain ⟨rfl, rfl, sh, st, -⟩ := show G.Trying s w n i (.told ..) from T ▸ z.ran.tries n i
  have hon : a.party ∈ W.hon G.R := (z.ran.coined (z.holds sh)).1.1
  set c : Closing S := ⟨a, W, ρ, o, ls, l'⟩
  have signed (u) (W' r ls' i ct d k) (v : ((w.note (c.lock G.T) a u).sent (.lock W' r ls' i ct d) k).isSome) :
      ∃ e ∈ c :: L.1, e.a.party = k ∧ e.lock G.T = .lock W' r ls' i ct d ∧ e.W.block e.a.i = some e.a.b ∧ e.ls e.a.i = some e.l' := by
    rcases note_some.1 v with v | ⟨e, rfl⟩
    · exact let ⟨d, m, p⟩ := t.signed _ _ _ _ _ _ _ v; ⟨d, .tail _ m, p⟩
    · exact ⟨c, .head _, rfl, e.symm, sh.1, hl⟩
  refine over_op G ?_
  rw [imitating, show w.e = G.e from z.stored.1]
  refine .map ?_
  by_cases last : w.Last G.R (a.onLock G.T W ρ o ls l') a.party
  swap
  · rw [if_neg last]
    exact .sample _ fun _ => ⟨rfl, t.follows, signed _, t.named, fun _ v => freed_cons c (t.freed v)⟩
  rw [if_pos last]
  obtain ⟨full, h, told, m⟩ := told_below z T last
  have seen : γ.2.live (W.rid G.N, a.i) = some (Whole.Pass.bare G.top G.κ h) := t.follows.mirror.live _ h (.inr told)
  have err : γ.2.e = G.e := t.follows.mirror.e
  refine .map ((over_ask (.sum (.close (W.rid G.N, a.i) l') _ _) t.follows).mono ?_)
  rintro y s' ⟨-, f, e⟩
  rcases y with _ | y
  · exact ⟨rfl, f, signed _, e ▸ t.named, e ▸ fun _ v => freed_cons c (t.freed v)⟩
  simp only [Seen.next, seen, Option.elim] at e
  split_ifs at e with frees
  swap; · exact ⟨rfl, f, signed _, e ▸ t.named, e ▸ fun _ v => freed_cons c (t.freed v)⟩
  refine ⟨rfl, f, signed _, e ▸ t.named, e ▸ fun mu v => ?_⟩
  rcases List.mem_cons.1 v with rfl | v
  swap; · exact freed_cons c (t.freed v)
  obtain ⟨W', p', v1, v2, v3, v4, v5, v6⟩ := t.named _ _ seen
  obtain rfl := z.full names v3 full v2 ⟨_, hon⟩ v1
  rw [Seen.Frees, err] at frees
  have holds (k) (u : k ∈ W'.hon G.R) : Release.Holds S G.κ G.T k (S.eval G.T h.α) (position a.i) h.c l' :=
    m.2.2.1 ▸ frees k (by rw [Whole.Pass.bare, m.1, m.2.2.2.2.2.2.2.1]; exact u)
  have block : a.b = S.eval G.T h.α := Option.some.inj (sh.1.symm.trans m.2.2.2.1)
  obtain rfl : o = (h.name, h.c) := Option.some.inj (st.same m.2.2.2.2.1)
  have mine : c.Holds G.κ G.T := by rw [Whole.Pass.Closing.Holds, show c.a.b = _ from block]; exact holds _ hon
  refine mem_freed.2 ⟨c, .head _, p, noted, fun k u => ?_, mine, Prod.ext v4.symm (Prod.ext rfl ?_)⟩
  swap; · exact (Option.some.inj (spot.2.symm.trans v6.2)).trans (congrArg (·.getD []) v5).symm
  by_cases e : k = a.party
  · exact ⟨c, .head _, e.symm, rfl, mine⟩
  obtain ⟨⟨⟨r, k, i', b, f⟩, W₁, ρ₁, o₁, ls₁, l₁⟩, md, rfl, eq, blk, val⟩ := t.signed _ _ _ _ _ _ _ (last k (mem_erase.2 ⟨e, u⟩))
  obtain ⟨rfl, rfl, rfl, rfl, ct, -⟩ := Input.lock.inj eq
  obtain rfl : l₁ = l' := Option.some.inj (val.symm.trans hl)
  obtain rfl : b = S.eval G.T h.α := Option.some.inj (blk.symm.trans m.2.2.2.1)
  exact ⟨_, .tail _ md, rfl, eq, (congrArg (fun y => Release.nearest P4 (S.coef (S.phase G.κ y) 0)) ct).trans mine.1, (holds k u).2⟩
end Graupel.Turns.Keys.Strong.Tokens.Agrees
