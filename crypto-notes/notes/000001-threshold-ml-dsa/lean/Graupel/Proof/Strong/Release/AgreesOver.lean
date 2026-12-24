import Graupel.Proof.Release.AgreesOver
import Graupel.Proof.Strong.Release.AgreesSpot
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Up
/-! # Graupel: the steps on secrets above the layer guard, apart from the last message -/
noncomputable section
namespace Graupel.Release.Marks.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Summed Right Mild Plain filled does_any does_less)
open Graupel.Proof.Up.Held (added)
open Graupel.LastMessage (Does sideOk onLeft exactOp exactAsk does_looks does_read does_lot)
open Graupel.Release.Above (Over asks_move Lasts lasts_note does_plain)
open scoped ENNReal

variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {α : Type} (G : Ground C S)
abbrev Watched (S : Two.Up.Setup E) : Type := (Proof.Up.Keys E × Seen S) × Summed S
/-- The host of the sums, below the layer guard. -/
def watching (x : Held.Ask S) (s : Watched S) : PMF (x.Reply × Watched S) :=
  (s.1.2.send G.R s.1.1 (fun x => G.PR (.inl x)) x s.2).map fun r => (r.1, (s.1.1, s.1.2.next G.top G.R s.1.1 x r.1), r.2)
abbrev PG := Up.beside G.own (watching G)
abbrev Kept (C : Sign.Caps) (S : Two.Up.Setup E) : Type := (Up.Table E × Late C S) × Watched S
/-- The host of the steps on secrets, above the layer guard. -/
def HG : (y : Op C S ⊕ Empty) → Kept C S → PMF (Two Op.Reply Nothing y × Kept C S)
  | .inl x, t => (lawWith (PG G) (imitating G.R G.N t.1.1 x t.1.2) t.2).map fun r => (r.1.1, (t.1.1, r.1.2), r.2)
  | .inr e, _ => e.elim
def strip (t : Kept C S) : Right C S := (t.1, t.2.2)
theorem over_op {x : Op C S} {P : x.Reply → Kept C S → Prop} {t : Kept C S}
    (u : Over G.PR (PG G) Prod.snd (fun q s => P q.1 ((t.1.1, q.2), s)) (imitating G.R G.N t.1.1 x t.1.2) t.2) :
    Over G.HR (HG G) strip P (op x) t := fun _ F' e =>
  (G.right_any ..).trans_le ((u _ (fun q s => F' q.1 ((t.1.1, q.2), s)) fun _ _ v => e _ _ v).trans_eq
    ((val_call (HG G) (Sum.inl x) ..).trans (Hyb.avg_map ..)).symm)
/-- The layer guard and the host below hold the keys of G, and the state of guard follows the sums. -/
structure Follows (s : Watched S) : Prop where (key : s.1.1 = G.κ) (keys : s.2.1.1 = G.κ) (mirror : Mirror s.1.2 s.2.1.2.1)
variable {G} in
theorem over_ask {x : Held.Ask S} (c : ∀ τ l r n, x ≠ .sum (.close τ l) r n) {s} (m : Follows G s) :
    Over G.PR (PG G) Prod.snd (fun r s' => exactAsk (hashOf G.top) G.κ.table.pk x r ∧ Follows G s' ∧
      s'.1.2 = s.1.2.next G.top G.R G.κ x r) (call (R := Two Held.Ask.Reply _) (Sum.inl x)) s := fun F F' e => by
  have same : s.1.2.send G.R s.1.1 (fun x => G.PR (.inl x)) x = G.PR (.inl x) := by
    rcases x with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ | _ <;> first | rfl | exact (c _ _ _ _ rfl).elim
  refine (val_call G.PR (Sum.inl x) ..).trans_le (le_of_le_of_eq ?_ ((val_call (PG G) (Sum.inl x) ..).trans (Hyb.avg_map ..)).symm)
  rw [same]
  refine avg_le_avg fun r hr => e r.1 ((s.1.1, _), r.2) ⟨?_, ⟨m.key, (asks_move G x _ r hr).1.trans m.keys, ?_⟩, by rw [m.key]⟩
  · rcases x with _ | ⟨z | _ | _ | _ | _, k, n⟩ | _ | _ <;> try trivial
    rw [show r.1 = G.top z from (G.ask_moves _ _ r hr).2.1]
    rcases z with (((y | _) | _) | _) | _ <;> try trivial
    exact fun _ => rfl
  · have := (asks_move G x _ r hr).2
    rw [m.keys, ← m.key] at this
    exact m.mirror.next this
def Same (s s' : Watched S) : Prop :=
  Follows G s' ∧ (s'.1.2.live = s.1.2.live ∧ s'.1.2.point = s.1.2.point) ∧ s'.1.2.freed = s.1.2.freed
variable {G} in
theorem mild {P : α → Prop} {p : Whole.Wide.Lower C S α} (u : Does G.exactly (onLeft Mild) P p) {s₀ s} (m : Same G s₀ s) :
    Over G.PR (PG G) Prod.snd (fun a s => P a ∧ Same G s₀ s) p s := by
  refine Over.does (fun y s c i => ?_) u s m
  rcases y with x | z
  swap; · exact fun F F' e => ((val_call ..).trans (avg_pure ..)).trans_le ((e _ _ ⟨trivial, i⟩).trans_eq
      ((val_call ..).trans (avg_pure ..)).symm)
  refine (over_ask (by rintro _ _ _ _ rfl; exact c) i.1).mono fun r s' ⟨a, b, d⟩ => ⟨a, b, ?_⟩
  rw [d, ← i.2.1.1, ← i.2.1.2, ← i.2.2]
  rcases x with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ | _ <;>
    first | exact c.elim | exact ⟨⟨rfl, rfl⟩, rfl⟩ | (cases r <;> exact ⟨⟨rfl, rfl⟩, rfl⟩)

/-- The list of last messages, the state of the layer toHanded and the state of guard agree, and the points that guard
holds meet P. -/
structure Ties (L : Book S) (P : Content S → Fin 56 → Bytes → Prop) (l : Late C S) (n : Watched S) : Prop where
  follows : Follows G n
  signed : ∀ W r ls i ct k, (l.sent (.z W r ls i ct) k).isSome → ∃ d ∈ L.1, d.a.party = k ∧ d.z G.T = .z W r ls i ct ∧
    (l.sent (d.lock G.T) k).isSome ∧ d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l'
  named : ∀ τ h, n.1.2.live τ = some h → ∃ (W : Content S) (k : Party), ∃ z, W.rid G.N = τ.1 ∧ k ∈ W.hon G.R ∧
    l.content W.toFixed τ.2 k = some W ∧ muOf (hashOf G.top) G.κ.table.pk (h.2.x.m.getD []) = W.mu ∧
    n.1.2.point τ = some z ∧ P W τ.2 z
  freed : n.1.2.freed ⊆ freed G.R G.N G.κ G.T L
variable {G} {L : Book S} {P P' : Content S → Fin 56 → Bytes → Prop} {t : Kept C S}
theorem Ties.weaken {l : Late C S} {n} (h : Ties G L P l n) (ns) (u : ∀ W i k z, l.content W.toFixed i k = some W → P W i z → P' W i z) :
    Ties G (L.1, ns ++ L.2) P' l n :=
  ⟨h.follows, h.signed, fun τ y v => let ⟨W, k, z, a, b, c, d, e, f⟩ := h.named τ y v; ⟨W, k, z, a, b, c, d, e, u _ _ _ _ c f⟩,
    fun _ v => freed_mono (L := L) (L' := (L.1, ns ++ L.2)) (List.Subset.refl _) (List.subset_append_right ..) (h.freed v)⟩
theorem Ties.lasts {l l' : Late C S} {n} (h : Ties G L P l n) (u : Lasts l l') (W r ls i ct k) (v : (l'.sent (.z W r ls i ct) k).isSome) :
    ∃ d ∈ L.1, d.a.party = k ∧ d.z G.T = .z W r ls i ct ∧ (l'.sent (d.lock G.T) k).isSome ∧ d.W.block d.a.i = some d.a.b ∧
      d.ls d.a.i = some d.l' :=
  let ⟨d, m, a, b, c, e⟩ := h.signed W r ls i ct k (u (.z W r ls i ct) rfl ▸ v); ⟨d, m, a, b, (u (d.lock G.T) rfl).symm ▸ c, e⟩
theorem Ties.plain (h : Ties G L P t.1.2 t.2) {Q : α → Prop} {p : Above C S α}
    (u : Does (sideOk (exactOp (hashOf G.top) G.κ.table.pk)) (onLeft Plain) Q p) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G L P t'.1.2 t'.2) p t := by
  refine (Over.does (I := fun t' => t'.1.1 = t.1.1 ∧ Ties G L P t'.1.2 t'.2) (fun y s c i => ?_) u t ⟨rfl, h⟩).mono fun _ _ v => v.2
  rcases y with x | e
  swap; · exact e.elim
  exact over_op G ((mild (does_plain G s.1.1 x s.1.2 c) ⟨i.2.follows, ⟨rfl, rfl⟩, rfl⟩).mono fun q s' ⟨⟨a, b, d⟩, e, f, g⟩ =>
    ⟨a, i.1, e, i.2.lasts d, b ▸ f.1 ▸ f.2 ▸ i.2.named, g ▸ i.2.freed⟩)
theorem next_moment {g R κ} (γ : Seen S) (x r n y) : let γ' := γ.next g R κ (.sum (.moment x) r n) y
    γ'.freed = γ.freed ∧ ∀ τ h, γ'.live τ = some h → γ.live τ = some h ∧ γ'.point τ = γ.point τ ∨ τ = x.τ ∧ h.2.x = x ∧
      (∃ m, x.m = some m) ∧ ∃ z, γ'.point τ = some z ∧ spotAt g κ.table x (y.getD 0) = some z := by
  rcases y with _ | y
  · exact ⟨rfl, fun _ _ u => .inl ⟨u, rfl⟩⟩
  simp only [Seen.next]
  cases γ.blocks[x.no]? <;> cases u : x.m <;> try exact ⟨rfl, fun _ _ u => .inl ⟨u, rfl⟩⟩
  refine ⟨rfl, fun τ h v => ?_⟩
  by_cases e : τ = x.τ
  swap; · exact .inl ⟨by simpa only [Option.elim, update_of_ne e] using v, update_of_ne e ..⟩
  simp only [Option.elim, e, update_self] at v ⊢
  obtain ⟨o, p, rfl⟩ := Option.map_eq_some_iff.1 v
  rw [Up.Moment.pick, u] at p
  obtain ⟨j, q, -⟩ := Option.map_eq_some_iff.1 p
  obtain ⟨z, this⟩ : ∃ z, spotAt g κ.table x y = some z := ⟨_, by rw [spotAt, u]; exact congrArg (Option.map _) q⟩
  exact .inr ⟨trivial, rfl, ⟨_, rfl⟩, _, this, this⟩
theorem yields_looks {σ δ : Type} (H : (x : Held.Ask S) → σ → PMF (x.Reply × σ)) (l : Late C S) (Q st c) (fin : δ → σ → ℝ≥0∞) (s) :
    Sign.Yields (Hop.val (Up.beside G.own H) fin · s) (l.looks Q st c)
      fun k => if k ∈ Q then G.look l.lots (st k) ((c k).getD 0) else 0 := .each fun k => by
  split_ifs
  · unfold Late.look Ground.look; split_ifs; exacts [.pure _, yields_side G.own _ _ fin s]
  · exact .pure _
theorem Ties.opens {s : Memory S} {w : World C S} (z : G.Inv s w) {γ n i a W m} (h : Ties G L P w.toLate (γ, (G.right w).2))
    (T : s.tries n i = .marked a W m) : Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧
      Ties G L (fun W i y => P W i y ∨ (Clean G w.lots W i → Spots G t'.1.2.lots W i y)) t'.1.2 t'.2)
      (op (.opens a W m)) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  obtain ⟨hon, fresh⟩ := z.opening n i a W m T
  obtain ⟨-, rfl, -, ⟨c, own, -, k, u, e, -⟩, mu, -⟩ := show G.Trying s w n i (.marked ..) from T ▸ z.ran.tries n i
  refine over_op G ?_
  rw [imitating, u]
  have old {W' : Content S} {j k} (u : w.content W'.toFixed j k = some W') : filled w.toLate a W W'.toFixed j k = some W' := by
    by_cases e1 : W'.toFixed = W.toFixed <;> by_cases e2 : j = a.i <;> by_cases e3 : k = a.party <;> simp_all [filled]
  let x := Whole.Wide.Input.w W.toFixed a.i
  let M := G.moment w a W m (w.body k).2
  refine Over.bind (Over.mono (P := fun v s' => Follows G s' ∧ s'.1.2.freed = γ.2.freed ∧ ∀ τ y, s'.1.2.live τ = some y →
    γ.2.live τ = some y ∧ s'.1.2.point τ = γ.2.point τ ∨ τ = (W.rid G.N, a.i) ∧ y.2.x = M ∧ (∃ m, M.m = some m) ∧
      ∃ r p, v = (r, 0) + w.rest G.R x a.party ∧ s'.1.2.point τ = some p ∧ spotAt G.top G.κ.table M r = some p) ?_
    fun v s' ⟨m', b, d⟩ => ?_)
  · unfold Late.moment; dsimp only
    by_cases u : w.Last G.R x a.party
    swap; · rw [if_neg u]; exact .sample _ fun _ => ⟨h.follows, rfl, fun _ _ v => .inl ⟨v, rfl⟩⟩
    rw [if_pos u]
    refine fun F F' le => (yields_looks _ _ _ _ _ F _ _).trans_le (le_of_le_of_eq ?_ (yields_looks _ _ _ _ _ F' _ _).symm)
    refine Over.bind ((over_ask (x := .sum (.moment M) W.task.target fun _ => W.task.name) nofun h.follows).mono
      fun r s₂ k₂ => Over.pure ?_) F F' le
    have := k₂.2.2 ▸ next_moment (g := G.top) (R := G.R) (κ := G.κ) γ.2 M W.task.target (fun _ => W.task.name) r
    exact ⟨k₂.2.1, this.1, fun τ y v => (this.2 τ y v).imp_right fun ⟨p, q, o, _, f⟩ => ⟨p, q, o, _, _, rfl, f⟩⟩
  rw [Late.opening]
  erw [opens_sealed e]
  refine .map (.map (.sample _ fun seed => ⟨rfl, m', h.lasts (lasts_note w.toLate (x := x) a v (by decide : 3 ≠ 6)), fun τ y q => ?_,
    b ▸ h.freed⟩))
  rcases d τ y q with ⟨q, q'⟩ | ⟨rfl, same, ⟨m₀, some⟩, r, p, rfl, q, spot⟩
  · exact let ⟨W', j, p, v1, v2, v3, v4, v5, v6⟩ := h.named τ y q; ⟨W', j, p, v1, v2, old v3, v4, q'.trans v5, .inl v6⟩
  · obtain ⟨one, -⟩ := Option.ite_none_right_eq_some.1 some
    exact ⟨W, a.party, p, rfl, hon, by simp, by rw [same, show M.m = _ from if_pos one, mu]; rfl, q,
      .inr fun clean => moment_spots z e own hon clean mu one spot⟩
end Graupel.Release.Marks.Above
