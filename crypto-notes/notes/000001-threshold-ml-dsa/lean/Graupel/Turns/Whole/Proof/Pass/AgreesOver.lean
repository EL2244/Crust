import Graupel.Proof.Release.AgreesOver
import Graupel.Turns.Whole.Proof.JoinTop
import Graupel.Turns.Whole.Proof.Pass.Guard
import Graupel.Turns.Whole.Proof.QuietHanded
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel with tokens: the steps on secrets above the layer guard, apart from the lock -/
noncomputable section
namespace Graupel.Turns.Whole.Pass.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Up (hashOf val_call seals handle)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Whole.Wide.Tokens (Ground Late Op At Content exactOp exactAsk does_looks does_read does_lot imitating summed op)
open Graupel.Proof.Two.Whole.Wide.Tokens.Ground (Summed Right)
open Graupel.Proof.Two.Whole.Wide.Ground (does_any)
open Graupel.Proof.Two.Up.Tokens.Held (Ask Both handing)
open Graupel.Proof.Up.Held (added)
open Graupel.LastMessage (Does sideOk onLeft)
open Graupel.Release.Above (Over)
open scoped ENNReal
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {α : Type} (G : Ground C S)

abbrev Watched (S : Two.Up.Setup E) : Type := (Proof.Up.Keys E × Seen S) × Summed S
/-- The host of the sums, below the layer guard. -/
def watching (x : Ask S) (s : Watched S) : PMF (x.Reply × Watched S) :=
  (G.PR (.inl x) s.2).map fun r => (r.1, (s.1.1, s.1.2.next G.top G.R s.1.1 x r.1), r.2)
abbrev PG := Up.beside G.own (watching G)
abbrev Kept (C : Sign.Caps) (S : Two.Up.Setup E) : Type := (Up.Table E × Late C S) × Watched S
/-- The host of the steps on secrets, above the layer guard. -/
def HG : (y : Op C S ⊕ Empty) → Kept C S → PMF (Two Wide.Tokens.Op.Reply Nothing y × Kept C S)
  | .inl x, t => (lawWith (PG G) (imitating G.R G.N t.1.1 x t.1.2) t.2).map fun r => (r.1.1, (t.1.1, r.1.2), r.2)
  | .inr e, _ => e.elim
def strip (t : Kept C S) : Right C S := (t.1, t.2.2)
theorem over_op {x : Op C S} {P : x.Reply → Kept C S → Prop} {t : Kept C S}
    (u : Over G.PR (PG G) Prod.snd (fun q s => P q.1 ((t.1.1, q.2), s)) (imitating G.R G.N t.1.1 x t.1.2) t.2) :
    Over G.HR (HG G) strip P (op x) t := fun _ F' e =>
  (G.right_any ..).trans_le ((u _ (fun q s => F' q.1 ((t.1.1, q.2), s)) fun _ _ v => e _ _ v).trans_eq
    ((val_call (HG G) (Sum.inl x) ..).trans (Hyb.avg_map ..)).symm)
def exactBox : (y : Up.Tokens.Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) → Two Up.Tokens.Draws.Ans (Both S) y → Prop
  | .inr (.inl z), o => o = G.top z
  | _, _ => True
abbrev exact := exactAsk (S := S) (hashOf G.top) G.κ.table.pk
theorem asks_move (x : Ask S) (t : Summed S) : ∀ r ∈ (G.PR (.inl x) t).support,
    r.2.1.1 = t.1.1 ∧ Moved G.top G.R t.1.1.table t.1.2.1 r.2.1.2.1 x r.1 ∧ exact G x r.1 := by
  intro r m
  obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  replace mu : u ∈ (lawWith G.PH ((fun r => (r.1, t.1.1, r.2)) <$> handing G.R C (modq t.1.1.k.s.1) t.1.1.table Wide.Tokens.Ground.up
    (fun c => call (Sum.inr (Sum.inr c))) Wide.Tokens.Ground.pull x t.1.2) t.2).support := mu
  rw [Lock.with_map] at mu
  obtain ⟨v, mv, rfl⟩ := (PMF.mem_support_map_iff ..).1 mu
  refine ⟨rfl, Does.support (h := G.PH) (ok := exactBox G) (c := fun _ => True)
    (P := fun y => Moved G.top G.R t.1.1.table t.1.2.1 y.2.1 x y.1 ∧ exact G x y.1) ?_ ?_ t.2 v mv⟩
  · rintro (c | z | c) l r m <;> try trivial
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl
  obtain ⟨⟨κ, s, d⟩, l⟩ := t
  rcases x with e | ⟨x, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩
  · exact ⟨rfl, trivial⟩
  · have up (δ : Type) (P : δ → Prop) (z) : Sign.Yields (Does (exactBox G) (fun _ => True) P) (Wide.Tokens.Ground.up (S := S) z) (G.top z) :=
      fun k => propext ⟨fun u => u.2 _ rfl, fun u => ⟨trivial, fun _ e => e ▸ u⟩⟩
    have k := sum_moves (R := G.R) (c := fun r f => Two.Up.Tokens.real (G.R.at r) (added κ.table s.e) (modq κ.k.s.1) f Wide.Tokens.Ground.up
      Wide.Tokens.Ground.pull) C κ.table s.e (fun _ _ => up) s x r (Two.Up.Held.stored d r n) n
    cases x
    case ora z =>
      refine (up _ _ z _).mpr ⟨⟨rfl, rfl, rfl⟩, ?_⟩
      rcases z with (((y | _) | _) | _) | _ <;> try trivial
      exact fun _ => rfl
    case moment =>
      simp only [handing, Two.Up.Tokens.Held.guarded]; split_ifs
      exacts [k.map fun _ u => ⟨u, trivial⟩, ⟨⟨rfl, rfl, rfl⟩, trivial⟩]
    all_goals exact k.map fun _ u => ⟨u, trivial⟩
  · simp only [handing]; split_ifs
    exacts [⟨⟨rfl, rfl, rfl⟩, trivial⟩, .over (does_any _) fun _ => ⟨⟨rfl, rfl, rfl⟩, trivial⟩]
  · simp only [handing]; split_ifs
    exacts [.over (does_any _) fun _ => ⟨⟨rfl, rfl, rfl⟩, trivial⟩, ⟨⟨rfl, rfl, rfl⟩, trivial⟩]
  · exact .over (does_any _) fun _ => ⟨⟨rfl, rfl, rfl⟩, trivial⟩
/-- The layer guard and the host below hold the keys of G, and the state of guard follows the sums. -/
structure Follows (s : Watched S) : Prop where
  (key : s.1.1 = G.κ) (keys : s.2.1.1 = G.κ) (mirror : Mirror G.top G.κ s.1.2 s.2.1.2.1)
variable {G} in
theorem over_ask (x : Ask S) {s} (m : Follows G s) : Over G.PR (PG G) Prod.snd (fun r s' => exact G x r ∧ Follows G s' ∧
    s'.1.2 = s.1.2.next G.top G.R G.κ x r) (call (R := Two Two.Up.Tokens.Held.Ask.Reply _) (Sum.inl x)) s := fun F F' e => by
  refine (val_call G.PR (Sum.inl x) ..).trans_le (le_of_le_of_eq ?_ ((val_call (PG G) (Sum.inl x) ..).trans (Hyb.avg_map ..)).symm)
  refine avg_le_avg fun r hr => ?_
  obtain ⟨a, b, c⟩ := asks_move G x _ r hr
  rw [m.keys] at b
  exact e r.1 ((s.1.1, _), r.2) ⟨c, ⟨m.key, a.trans m.keys, m.key ▸ m.mirror.next b⟩, by rw [m.key]⟩
def Mild : Ask S → Prop | .sum (.moment _) .. | .sum (.close ..) .. => False | _ => True
def Plain : Op C S → Prop | .opens .. | .close .. => False | _ => True
def Same (s s' : Watched S) : Prop := Follows G s' ∧ s'.1.2.live = s.1.2.live ∧ s'.1.2.freed = s.1.2.freed
variable {G} in
theorem mild {P : α → Prop} {p : Wide.Tokens.Lower C S α} (u : Does (sideOk (exact G)) (onLeft Mild) P p) {s₀ s} (m : Same G s₀ s) :
    Over G.PR (PG G) Prod.snd (fun a s => P a ∧ Same G s₀ s) p s := by
  refine Over.does (fun y s c i => ?_) u s m
  rcases y with x | z
  swap; · exact fun F F' e => ((val_call ..).trans (avg_pure ..)).trans_le ((e _ _ ⟨trivial, i⟩).trans_eq
      ((val_call ..).trans (avg_pure ..)).symm)
  refine (over_ask x i.1).mono fun r s' ⟨a, b, d⟩ => ⟨a, b, ?_⟩
  rw [d, ← i.2.1, ← i.2.2]
  rcases x with _ | ⟨_ | _ | _ | _ | _ | _ | _, _, _⟩ | _ | _ | _ <;>
    first | exact c.elim | exact ⟨rfl, rfl⟩ | (cases r <;> exact ⟨rfl, rfl⟩)
/-- The locks are those of l. -/
def Lasts (l l' : Late C S) : Prop := ∀ x : Wide.Tokens.Input S, x.rank = 6 → l'.sent x = l.sent x
theorem lasts_note (l : Late C S) {x : Wide.Tokens.Input S} (a u) (n : x.rank ≠ 6) : Lasts l (l.note x a u) :=
  fun y e => by simp only [Wide.Tokens.Late.note, update_of_ne (show y ≠ x from fun u => n (u ▸ e))]
theorem does_plain (T) (x : Op C S) (l : Late C S) (c : Plain x) : Does (sideOk (exact G)) (onLeft Mild) (fun r =>
    exactOp (hashOf G.top) G.κ.table.pk x r.1 ∧ r.2.content = l.content ∧ Lasts l r.2) (imitating G.R G.N T x l) := by
  have h' : l.content = l.content ∧ Lasts l l := ⟨rfl, fun _ _ => rfl⟩
  cases x with
  | ora z =>
    cases z
    · exact .map (.call (x := Sum.inl (Ask.sum (.ora _) 0 0)) trivial) fun _ u => ⟨u, h'⟩
    · exact .over (does_read ..) fun _ => ⟨trivial, h'⟩
  | pass y =>
    refine .over (.ask (x := Sum.inl y.ask) (by cases y <;> trivial)) fun r => ⟨trivial, ?_⟩
    rcases y with e | q | ⟨p, ρ⟩
    · cases r <;> exact h'
    · cases q <;> first | exact h' | rcases r with _ | _ | _ <;> exact h'
    · cases r <;> exact h'
  | coin r j U =>
    simp only [imitating]
    cases (handle none r).filter _
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | reveal r j U L =>
    simp only [imitating]
    cases handle none r
    · exact ⟨trivial, h'⟩
    refine .bind (P := fun y => y.2.sent = l.sent ∧ y.2.content = l.content) ?_ fun y e => .over ?_ fun r =>
      ⟨trivial, e.2, fun x _ => congrFun e.1 x⟩
    · unfold Wide.Tokens.Late.piece; dsimp only; split_ifs
      · exact (does_looks ..).then fun _ => (Does.ask (x := Sum.inl (Ask.sum (.more _) _ _)) trivial).then fun _ _ => ⟨rfl, rfl⟩
      · exact fun _ => ⟨rfl, rfl⟩
    · unfold Commit.State.opens; split; exacts [fun _ => trivial, trivial]
  | test st d seed =>
    refine .over ?_ fun _ => ⟨trivial, h'⟩
    unfold Commit.State.test; split_ifs; exacts [trivial, .over (does_read ..) fun _ => trivial]
  | fix a B =>
    simp only [imitating]
    cases a.handle
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | tell a W r o =>
    refine .over ?_ fun u => ⟨trivial, rfl, lasts_note l a u (by decide : 5 ≠ 6)⟩
    split_ifs
    exacts [.over (.ask (x := Sum.inl (Ask.sum (.tell _) _ _)) trivial) fun _ => trivial, .sample _]
  | respond a W r o ls y =>
    refine Does.then (.ite (fun _ => .ask (x := Sum.inl (Ask.sum (.verdict ..) _ _)) trivial) fun _ =>
      .over (.ask (x := Sum.inl (Ask.token ..)) trivial) fun _ => trivial) fun ok => .ite (fun _ => ?_) fun _ => ⟨trivial, h'⟩
    refine .over ?_ fun u => ⟨trivial, rfl, lasts_note l a u (Wide.Tokens.Ground.onZ_rank ▸ (by decide : 7 ≠ 6))⟩
    exact .ite (fun _ => .over (.ask (x := Sum.inl (Ask.sum (.respond _) _ _)) trivial) fun _ => trivial) fun _ => .sample _
  | opens => exact c.elim
  | close => exact c.elim

/-- The list of locks, the state of the layer toHanded and the state of guard agree. -/
structure Ties (L : List (Closing S)) (l : Late C S) (n : Watched S) : Prop where
  follows : Follows G n
  signed : ∀ W r ls i ct c k, (l.sent (.lock W r ls i ct c) k).isSome → ∃ d ∈ L, d.a.party = k ∧
    d.lock G.T = .lock W r ls i ct c ∧ d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l'
  named : ∀ τ h, n.1.2.live τ = some h → ∃ W : Content S, W.rid G.N = τ.1 ∧ (W.hon G.R).Nonempty ∧
    (∀ k ∈ W.hon G.R, l.content W.toFixed τ.2 k = some W) ∧ h.mu = W.mu
  freed : n.1.2.freed ⊆ freed G.R G.κ G.T L
variable {G} {L : List (Closing S)} {t : Kept C S}
theorem Ties.lasts {l l' : Late C S} {n} (h : Ties G L l n) (u : Lasts l l') (W r ls i ct c k)
    (v : (l'.sent (.lock W r ls i ct c) k).isSome) : ∃ d ∈ L, d.a.party = k ∧ d.lock G.T = .lock W r ls i ct c ∧
      d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l' := h.signed W r ls i ct c k (u (.lock W r ls i ct c) rfl ▸ v)
theorem Ties.plain (h : Ties G L t.1.2 t.2) {P : α → Prop} {p : Wide.Tokens.Above C S α}
    (u : Does (sideOk (exactOp (hashOf G.top) G.κ.table.pk)) (onLeft Plain) P p) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G L t'.1.2 t'.2) p t := by
  refine (Over.does (I := fun t' => t'.1.1 = t.1.1 ∧ Ties G L t'.1.2 t'.2) (fun y s c i => ?_) u t ⟨rfl, h⟩).mono fun _ _ v => v.2
  rcases y with x | e
  swap; · exact e.elim
  exact over_op G ((mild (does_plain G s.1.1 x s.1.2 c) ⟨i.2.follows, rfl, rfl⟩).mono fun q s' ⟨⟨a, b, d⟩, e, f, g⟩ =>
    ⟨a, i.1, e, i.2.lasts d, b ▸ f ▸ i.2.named, g ▸ i.2.freed⟩)
theorem next_moment {g R κ} (γ : Seen S) (x r n y) : (γ.next g R κ (.sum (.moment x) r n) y).freed = γ.freed ∧ ∀ τ h,
    (γ.next g R κ (.sum (.moment x) r n) y).live τ = some h →
      γ.live τ = some h ∨ τ = x.τ ∧ ∃ m, x.m = some m ∧ h.mu = muOf (hashOf g) κ.table.pk m := by
  rcases y with _ | y
  · exact ⟨rfl, fun _ _ => .inl⟩
  simp only [Seen.next]
  cases γ.blocks[x.no]? <;> cases u : x.m <;> try exact ⟨rfl, fun _ _ => .inl⟩
  refine ⟨rfl, fun τ h v => ?_⟩
  by_cases e : τ = x.τ
  · simp only [Option.elim, e, update_self] at v
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 v
    exact .inr ⟨e, _, rfl, rfl⟩
  · exact .inl (by simpa only [Option.elim, update_of_ne e] using v)
/-- The data of the openings, once the party of a has opened on W. -/
def filled (l : Late C S) (a : At S) (W : Content S) :=
  update l.content W.toFixed (update (l.content W.toFixed) a.i (update (l.content W.toFixed a.i) a.party (some W)))
theorem Ties.opens (h : Ties G L t.1.2 t.2) {a W m} (hon : a.party ∈ W.hon G.R) (fresh : t.1.2.content W.toFixed a.i a.party = none)
    (mu : W.mu = muOf (hashOf G.top) G.κ.table.pk m) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G L t'.1.2 t'.2) (op (.opens a W m)) t := by
  obtain ⟨⟨T, l⟩, s⟩ := t
  refine over_op G ?_
  rw [imitating]
  rcases a.handle (C := C) with _ | k
  · exact .pure ⟨rfl, h⟩
  have old {W' : Content S} {j k} (u : l.content W'.toFixed j k = some W') : filled l a W W'.toFixed j k = some W' := by
    by_cases e1 : W'.toFixed = W.toFixed <;> by_cases e2 : j = a.i <;> by_cases e3 : k = a.party <;> simp_all [filled]
  refine Over.bind (Over.mono (P := fun _ s' => Follows G s' ∧ s'.1.2.freed = s.1.2.freed ∧ ∀ τ y, s'.1.2.live τ = some y →
    s.1.2.live τ = some y ∨ τ = (W.rid G.N, a.i) ∧ y.mu = W.mu ∧
      ∀ k ∈ (W.hon G.R).erase a.party, l.content W.toFixed a.i k = some W) ?_ fun u s' ⟨m', b, d⟩ =>
    (mild (P := fun q : _ × Late C S => q.2.content = filled l a W ∧ Lasts l q.2) (.over ?_ fun _ =>
      ⟨rfl, lasts_note l (x := .w W.toFixed a.i) a u (by decide : 3 ≠ 6)⟩) ⟨m', rfl, rfl⟩).mono fun q s'' ⟨⟨e, f⟩, g, i, j⟩ =>
      ⟨rfl, g, h.lasts f, fun τ y v => ?_, j ▸ b ▸ h.freed⟩)
  · unfold Wide.Tokens.Late.moment; dsimp only
    by_cases u : l.Last G.R (Wide.Tokens.Input.w W.toFixed a.i) a.party
    swap; · rw [if_neg u]; exact .sample _ fun _ => ⟨h.follows, rfl, fun _ _ => .inl⟩
    rw [if_pos u]
    refine .bind ((mild (does_looks ..) ⟨h.follows, rfl, rfl⟩).mono fun y s₁ k₁ => .bind ((over_ask (.sum (.moment _) _ _) k₁.2.1).mono
      fun r s₂ k₂ => Over.pure ⟨k₂.2.1, (k₂.2.2 ▸ (next_moment ..).1 :).trans k₁.2.2.2, fun τ y v =>
        ((next_moment ..).2 τ y (k₂.2.2 ▸ v)).imp (k₁.2.2.1 ▸ id) ?_⟩))
    rintro ⟨p, m', w, q⟩
    obtain ⟨all, w⟩ := Option.ite_none_right_eq_some.1 w
    exact ⟨p, by rw [q, mu, Option.some.inj w], all⟩
  · unfold Commit.State.opens; split; exacts [fun _ => trivial, trivial]
  rw [e]
  rcases d τ y (i ▸ v) with w | ⟨rfl, w, all⟩
  · exact let ⟨W', v1, v2, v3, v4⟩ := h.named τ y w; ⟨W', v1, v2, fun k u => old (v3 k u), v4⟩
  · refine ⟨W, rfl, ⟨_, hon⟩, fun k u => ?_, w⟩
    by_cases c : k = a.party
    exacts [by simp [filled, c], old (all k (mem_erase.2 ⟨c, u⟩))]
end Graupel.Turns.Whole.Pass.Above
