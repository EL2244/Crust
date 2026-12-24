import Graupel.Proof.Release.Guard
import Graupel.Proof.Strong.Join
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Up
/-! # Graupel: the steps on secrets above the layer guard, apart from the last message -/
noncomputable section
namespace Graupel.Release.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Summed Right Mild Plain filled does_any does_less)
open Graupel.Proof.Up.Held (added)
open Graupel.LastMessage (Does sideOk onLeft exactOp exactAsk does_looks does_read does_lot)
open scoped ENNReal

section
variable {Q α β σ σ' : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ' → PMF (R x × σ')) (π : σ' → σ)
/-- A run of p under h' is worth at least the run under h, for values that compare where P holds. -/
def Over (P : α → σ' → Prop) (p : Prog Q R α) (s : σ') : Prop := ∀ F F' : α → _ → ℝ≥0∞,
  (∀ a t, P a t → F a (π t) ≤ F' a t) → Hop.val h F p (π s) ≤ Hop.val h' F' p s
variable {h h' π} {P P' : α → σ' → Prop} {p : Prog Q R α} {s : σ'}
theorem Over.pure {a} (u : P a s) : Over h h' π P (Pure.pure a) s := fun _ _ e => by rw [val_pure, val_pure]; exact e _ _ u
theorem Over.bind {P : β → σ' → Prop} {f : α → Prog Q R β} (u : Over h h' π (fun a s => Over h h' π P (f a) s) p s) :
    Over h h' π P (p >>= f) s := fun F F' e => by rw [val_bind, val_bind]; exact u _ _ fun a t v => v F F' e
theorem Over.mono (u : Over h h' π P p s) (e : ∀ a s, P a s → P' a s) : Over h h' π P' p s :=
  fun F F' v => u F F' fun a t w => v a t (e a t w)
theorem Over.map {P : β → σ' → Prop} {f : α → β} (u : Over h h' π (fun a s => P (f a) s) p s) : Over h h' π P (f <$> p) s :=
  .bind (u.mono fun _ _ v => .pure v)
theorem Over.sample (q : PMF α) (u : ∀ a, P a s) : Over h h' π P (Common.sample q) s := fun _ _ e => by
  rw [val_sample, val_sample]; exact avg_le_avg fun a _ => e _ _ (u a)
theorem Over.does {ok : (x : Q) → R x → Prop} {c : Q → Prop} {P : α → Prop} {I : σ' → Prop}
    (step : ∀ x s, c x → I s → Over h h' π (fun r t => ok x r ∧ I t) (call x) s) (u : Does ok c P p) :
    ∀ s, I s → Over h h' π (fun a s => P a ∧ I s) p s := by
  induction p with
  | ret a => exact fun s i => .pure ⟨u, i⟩
  | draw q k ih => exact fun s i F F' e => by rw [Hyb.val_draw, Hyb.val_draw]; exact avg_le_avg fun b _ => ih b (u b) s i F F' e
  | ask x k ih => exact fun s i => Over.bind (f := k) ((step x s u.1 i).mono fun r t v => ih r (u.2 r v.1) t v.2)
end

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
theorem asks_move (x : Held.Ask S) (t : Summed S) : ∀ r ∈ (G.PR (.inl x) t).support,
    r.2.1.1 = t.1.1 ∧ Moved G.top G.R t.1.1.table t.1.2.1 r.2.1.2.1 x r.1 := by
  intro r m
  obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  replace mu : u ∈ (lawWith G.PH ((fun r => (r.1, t.1.1, r.2)) <$> Held.handing G.R C t.1.1.table Ground.up
    (fun c => call (Sum.inr (Sum.inr c))) Ground.pull x t.1.2) t.2).support := mu
  rw [Lock.with_map] at mu
  obtain ⟨v, mv, rfl⟩ := (PMF.mem_support_map_iff ..).1 mu
  refine ⟨rfl, Does.support (h := G.PH) (ok := G.exactBox) (c := fun _ => True)
    (P := fun y => Moved G.top G.R t.1.1.table t.1.2.1 y.2.1 x y.1) ?_ ?_ t.2 v mv⟩
  · rintro (c | z | c) l r m <;> try trivial
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl
  obtain ⟨⟨κ, s, d⟩, l⟩ := t
  rcases x with e | ⟨x, r, n⟩ | q | ⟨p, ρ⟩
  · exact rfl
  · have k := Does.map (P' := fun y : _ × Store S => Moved G.top G.R κ.table s y.2.1 (.sum x r n) y.1) (f := fun y => (y.1, y.2, d))
      (sum_moves (c := fun r f => Two.Up.real (G.R.at r) (added κ.table s.e) f Ground.up Ground.pull) C κ.table s.e
        (fun _ _ _ P z => G.yields_up P z) s x r (Held.stored d r n) n) fun _ u => u
    cases x <;> try exact k
    simp only [Held.handing, Held.guarded]; split_ifs
    exacts [k, ⟨rfl, rfl⟩]
  · simp only [Held.handing]; split_ifs
    exacts [⟨rfl, rfl⟩, .over (does_any _) fun _ => ⟨rfl, rfl⟩]
  · simp only [Held.handing]; split_ifs
    exacts [.over (does_any _) fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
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
def Same (s s' : Watched S) : Prop := Follows G s' ∧ s'.1.2.live = s.1.2.live ∧ s'.1.2.freed = s.1.2.freed
variable {G} in
theorem mild {P : α → Prop} {p : Whole.Wide.Lower C S α} (u : Does G.exactly (onLeft Mild) P p) {s₀ s} (m : Same G s₀ s) :
    Over G.PR (PG G) Prod.snd (fun a s => P a ∧ Same G s₀ s) p s := by
  refine Over.does (fun y s c i => ?_) u s m
  rcases y with x | z
  swap; · exact fun F F' e => ((val_call ..).trans (avg_pure ..)).trans_le ((e _ _ ⟨trivial, i⟩).trans_eq
      ((val_call ..).trans (avg_pure ..)).symm)
  refine (over_ask (by rintro _ _ _ _ rfl; exact c) i.1).mono fun r s' ⟨a, b, d⟩ => ⟨a, b, ?_⟩
  rw [d, ← i.2.1, ← i.2.2]
  rcases x with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ | _ <;> first | exact c.elim | exact ⟨rfl, rfl⟩ | (cases r <;> exact ⟨rfl, rfl⟩)
/-- The last messages are those of l. -/
def Lasts (l l' : Late C S) : Prop := ∀ x : Whole.Wide.Input S, x.rank = 6 → l'.sent x = l.sent x
theorem lasts_note (l : Late C S) {x : Whole.Wide.Input S} (a u) (n : x.rank ≠ 6) : Lasts l (l.note x a u) :=
  fun y e => by simp only [Late.note, update_of_ne (show y ≠ x from fun u => n (u ▸ e))]
theorem does_plain (T) (x : Op C S) (l : Late C S) (c : Plain x) : Does G.exactly (onLeft Mild) (fun r =>
    exactOp (hashOf G.top) G.κ.table.pk x r.1 ∧ r.2.content = l.content ∧ Lasts l r.2) (imitating G.R G.N T x l) := by
  have h' : l.content = l.content ∧ Lasts l l := ⟨rfl, fun _ _ => rfl⟩
  cases x with
  | ora z =>
    cases z
    · exact .map (.call (x := Sum.inl (Held.Ask.sum (.ora _) 0 0)) trivial) fun _ u => ⟨u, h'⟩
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
    · unfold Late.piece; dsimp only; split_ifs
      · exact (does_looks ..).then fun _ => (Does.ask (x := Sum.inl (Held.Ask.sum (.more _) _ _)) trivial).then fun _ _ => ⟨rfl, rfl⟩
      · exact fun _ => ⟨rfl, rfl⟩
    · unfold State.opens; split; exacts [fun _ => trivial, trivial]
  | test st d seed =>
    refine .over ?_ fun _ => ⟨trivial, h'⟩
    unfold State.test; split_ifs; exacts [trivial, .over (does_read ..) fun _ => trivial]
  | fix a B =>
    simp only [imitating]
    cases a.handle
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | tell a W r o =>
    refine .over ?_ fun u => ⟨trivial, rfl, lasts_note l a u (by decide : 5 ≠ 6)⟩
    split_ifs
    exacts [.over (.ask (x := Sum.inl (Held.Ask.sum (.tell _) _ _)) trivial) fun _ => trivial, .sample _]
  | opens => exact c.elim
  | close => exact c.elim

/-- The list of last messages, the state of the layer toHanded and the state of guard agree. -/
structure Ties (L : List (Closing S)) (l : Late C S) (n : Watched S) : Prop where
  follows : Follows G n
  signed : ∀ W r ls i ct k, (l.sent (.z W r ls i ct) k).isSome → ∃ d ∈ L, d.a.party = k ∧ d.z G.T = .z W r ls i ct ∧
    (l.sent (d.lock G.T) k).isSome ∧ d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l'
  named : ∀ τ h, n.1.2.live τ = some h → ∃ (W : Content S) (k : Party), W.rid G.N = τ.1 ∧ k ∈ W.hon G.R ∧
    l.content W.toFixed τ.2 k = some W ∧ muOf (hashOf G.top) G.κ.table.pk (h.2.x.m.getD []) = W.mu
  freed : n.1.2.freed ⊆ freed G.R G.κ G.T L
variable {G} {L : List (Closing S)} {t : Kept C S}
theorem Ties.lasts {l l' : Late C S} {n} (h : Ties G L l n) (u : Lasts l l') (W r ls i ct k) (v : (l'.sent (.z W r ls i ct) k).isSome) :
    ∃ d ∈ L, d.a.party = k ∧ d.z G.T = .z W r ls i ct ∧ (l'.sent (d.lock G.T) k).isSome ∧ d.W.block d.a.i = some d.a.b ∧
      d.ls d.a.i = some d.l' :=
  let ⟨d, m, a, b, c, e⟩ := h.signed W r ls i ct k (u (.z W r ls i ct) rfl ▸ v); ⟨d, m, a, b, (u (d.lock G.T) rfl).symm ▸ c, e⟩
theorem Ties.plain (h : Ties G L t.1.2 t.2) {P : α → Prop} {p : Above C S α}
    (u : Does (sideOk (exactOp (hashOf G.top) G.κ.table.pk)) (onLeft Plain) P p) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G L t'.1.2 t'.2) p t := by
  refine (Over.does (I := fun t' => t'.1.1 = t.1.1 ∧ Ties G L t'.1.2 t'.2) (fun y s c i => ?_) u t ⟨rfl, h⟩).mono fun _ _ v => v.2
  rcases y with x | e
  swap; · exact e.elim
  exact over_op G ((mild (does_plain G s.1.1 x s.1.2 c) ⟨i.2.follows, rfl, rfl⟩).mono fun q s' ⟨⟨a, b, d⟩, e, f, g⟩ =>
    ⟨a, i.1, e, i.2.lasts d, b ▸ f ▸ i.2.named, g ▸ i.2.freed⟩)
theorem next_moment {g R κ} (γ : Seen S) (x r n y) : (γ.next g R κ (.sum (.moment x) r n) y).freed = γ.freed ∧ ∀ τ h,
    (γ.next g R κ (.sum (.moment x) r n) y).live τ = some h → γ.live τ = some h ∨ τ = x.τ ∧ h.2.x = x ∧ ∃ m, x.m = some m := by
  rcases y with _ | y
  · exact ⟨rfl, fun _ _ => .inl⟩
  simp only [Seen.next]
  cases γ.blocks[x.no]? <;> cases u : x.m <;> try exact ⟨rfl, fun _ _ => .inl⟩
  refine ⟨rfl, fun τ h v => ?_⟩
  by_cases e : τ = x.τ
  · simp only [Option.elim, e, update_self] at v
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 v
    exact .inr ⟨e, rfl, _, rfl⟩
  · exact .inl (by simpa only [Option.elim, update_of_ne e] using v)
theorem over_moment {s} (m : Follows G s) (U : Whole.Wide.Task) (x : Up.Moment) : Over G.PR (PG G) Prod.snd (fun _ s' => Follows G s' ∧
    s'.1.2.freed = s.1.2.freed ∧ ∀ τ h, s'.1.2.live τ = some h → s.1.2.live τ = some h ∨ τ = x.τ ∧ h.2.x = x ∧ ∃ m, x.m = some m)
    (summed (C := C) U (.moment x)) s :=
  (over_ask (x := .sum (.moment x) U.target fun _ => U.name) nofun m).mono fun _ _ k => ⟨k.2.1, k.2.2 ▸ next_moment ..⟩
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
    s.1.2.live τ = some y ∨ τ = (W.rid G.N, a.i) ∧ y.2.x.m = some m) ?_ fun u s' ⟨m', b, d⟩ =>
    (mild (P := fun q : _ × Late C S => q.2.content = filled l a W ∧ Lasts l q.2) (.over ?_ fun _ =>
      ⟨rfl, lasts_note l (x := .w W.toFixed a.i) a u (by decide : 3 ≠ 6)⟩) ⟨m', rfl, rfl⟩).mono fun q s'' ⟨⟨e, f⟩, g, i, j⟩ =>
      ⟨rfl, g, h.lasts f, fun τ y v => ?_, j ▸ b ▸ h.freed⟩)
  · unfold Late.moment; dsimp only
    by_cases u : l.Last G.R (Input.w W.toFixed a.i) a.party
    swap; · rw [if_neg u]; exact .sample _ fun _ => ⟨h.follows, rfl, fun _ _ => .inl⟩
    rw [if_pos u]
    refine .bind ((mild (does_looks ..) ⟨h.follows, rfl, rfl⟩).mono fun y s₁ k₁ => .bind ((over_moment k₁.2.1 _ _).mono
      fun r s₂ k₂ => Over.pure ⟨k₂.1, k₂.2.1.trans k₁.2.2.2, fun τ y v => (k₂.2.2 τ y v).imp (k₁.2.2.1 ▸ id) ?_⟩))
    rintro ⟨p, q, m', w⟩
    exact ⟨p, (congrArg (·.m) q).trans (w.trans (Option.ite_none_right_eq_some.1 w).2.symm)⟩
  · unfold State.opens; split; exacts [fun _ => trivial, trivial]
  rw [e]
  rcases d τ y (i ▸ v) with w | ⟨rfl, w⟩
  · exact let ⟨W', k, v1, v2, v3, v4⟩ := h.named τ y w; ⟨W', k, v1, v2, old v3, v4⟩
  · exact ⟨W, a.party, rfl, hon, by simp [filled], by rw [w, mu]; rfl⟩
end Graupel.Release.Above
