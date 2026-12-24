import Ml87.Glaze.Joined.Proof.Core.Forges
import Ml87.Glaze.JointTest.Proof.NearTools
-- A copy of `Glaze.Joined.Proof.Core.Near` at the constants of ML-DSA-87.
/-! # The simulator draws from the tilted distribution once for each block -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Function Classical JointTest Core Units
open JointTest.Proof (Within within_serve leaves_all leaves_seq leaves_served map_seq_eq map_ite_eq)
open Finset hiding image
open scoped ENNReal
variable {T : Test} (t : (A : T.Team) → T.Entries → (Fin (T.size A) → Option Chal) → PMF (T.Toss × (Fin (T.size A) → ℤ)))
variable (T) in
/-- The same design with another tilted draw. -/
abbrev retilt : Test := { T with tilted := t }
def Act.over : T.Act → (T.retilt t).Act
  | .draw i tw => .draw i tw | .last i tw msg shift => .last i tw msg shift | .score i c => .score i c | .release π => .release π
def Act.under (F : Type → Type) : (x : T.Act) → F (Option (x.over t).Ans) → F (Option x.Ans) | .draw .., r | .last .., r | .score .., r | .release _, r => r
def Call.over : T.Call → (T.retilt t).Call | .key => .key | .start b A e => .start b A e | .act b n x => .act b n (x.over t)
def Call.under (F : Type → Type) : (x : T.Call) → F (x.over t).Reply → F x.Reply | .key, r => r | .start .., r => r | .act _ _ x, r => x.under t F r
def Shot.over (z : T.Shot) : (T.retilt t).Shot := ⟨z.images, z.closed, z.scored, z.shown⟩
def Head.over (p : T.Head) : (T.retilt t).Head := ⟨p.team, p.entries, p.tossed, p.released⟩
def Slot.over (z : T.Slot) : (T.retilt t).Slot := ⟨z.toShot.over t, z.drawn, z.scores, z.plain⟩
def Plan.over (z : T.Plan) : (T.retilt t).Plan := ⟨z.toShot.over t, z.pick, z.values, z.v, z.sum⟩
/-- Each call goes to the other game. -/
def carry : (x : Bytes ⊕ T.Call) → Prog (Bytes ⊕ (T.retilt t).Call) (Two (fun _ => Out) Call.Reply) (Two (fun _ => Out) Call.Reply x)
  | .inl x => call (R := Two (fun _ => Out) Call.Reply) (.inl x)
  | .inr x => x.under t id <$> call (R := Two (fun _ => Out) Call.Reply) (.inr (x.over t))
def Player.over {α : Type} (A : T.Player α) : (T.retilt t).Player α := fun o => (A o).via (carry t)
theorem calls_over {α : Type} {A : T.Player α} {q m : ℕ} (h : A.Calls q m) : (A.over t).Calls q m := by
  have key (o : Bytes ⊕ T.Call → Bool) (o' : Bytes ⊕ (T.retilt t).Call → Bool) (e1 : ∀ x, o' (.inl x) = o (.inl x))
      (e2 : ∀ x y, o' (.inr x) = o (.inr y)) (p : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) Call.Reply) α) :
      ∀ n, Law.Calls o p n → Law.Calls o' (p.via (carry t)) n := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw l k ih => exact fun n c b hb => ih b n (c b hb)
    | ask x k ih =>
      intro n c
      rcases x with x | x
      · exact ⟨(e1 x).symm ▸ c.1, fun r => ih r _ ((e1 x).symm ▸ c.2 r)⟩
      · exact ⟨(e2 _ x).symm ▸ c.1, fun r => ih _ _ ((e2 _ x).symm ▸ c.2 _)⟩
  exact fun o => ⟨key _ _ (fun _ => rfl) (fun _ _ => rfl) _ _ (h o).1, key _ _ (fun _ => rfl) (fun _ _ => rfl) _ _ (h o).2⟩
theorem allows_over (p : T.Head) (n) (z : T.Shot) (x : T.Act) : (p.over t).Allows n (z.over t) (x.over t) ↔ p.Allows n z x := by cases x <;> exact Iff.rfl
theorem isRelease_over (x : T.Act) : (x.over t).isRelease = x.isRelease := by cases x <;> rfl
variable {σ σ' Q : Type} {R : Q → Type} {F : Type → Type} (N : Counts)
/-- The states of all blocks, carried one by one. -/
def carried (f : σ → σ') (s : T.Desk σ) : (T.retilt t).Desk σ' := ⟨fun b => (s.blocks b).map fun y => (y.1.over t, f ∘ y.2), s.attempts, s.releases⟩
theorem carried_update (f : σ → σ') (s : T.Desk σ) (b : ℕ) (p : T.Head) (z : ℕ → σ) (a r : ℕ) :
    carried t f ⟨update s.blocks b (some (p, z)), a, r⟩ = ⟨update (carried t f s).blocks b (some (p.over t, f ∘ z)), a, r⟩ := by
  refine congrArg (Desk.mk · a r) (funext fun c => ?_)
  by_cases e : c = b
  · simp only [e, update_self, Option.map_some]
  · simp only [update_of_ne e, carried]
/-- What the attempts that have not started may still cost. -/
def owing (δ : ℝ) (s : T.Desk σ) : ℝ := (N.a - s.attempts : ℕ) * δ
/-- One call through the dispatch of both games. -/
theorem route_over (f : σ → σ') {δ : ℝ} {pub : Public} {shot : σ → T.Shot} {shot' : σ' → (T.retilt t).Shot} (hs : ∀ z, shot' (f z) = (shot z).over t) {bare : {α : Type} → α → F α}
    (ho : ∀ x : T.Act, x.under t F (bare none) = bare none) {start : T.Team → T.Entries → Prog Q R (T.Toss × (ℕ → σ))} {start' : T.Team → T.Entries → Prog Q R (T.Toss × (ℕ → σ'))}
    (hb : ∀ A e, Within (T.size A * δ) ((fun r => (r.1, f ∘ r.2)) <$> start A e) (start' A e))
    {run : T.Team → (x : T.Act) → σ → Prog Q R (F (Option x.Ans) × σ)} {run' : T.Team → (x : (T.retilt t).Act) → σ' → Prog Q R (F (Option x.Ans) × σ')}
    (hr : ∀ A x z, (fun r => (r.1, f r.2)) <$> run A x z = (fun r => (x.under t F r.1, r.2)) <$> run' A (x.over t) (f z)) (x : T.Call) (s : T.Desk σ) :
    ∃ d, Within d ((fun r => (r.1, carried t f r.2)) <$> T.route N pub shot bare start run x s)
      ((fun r => (x.under t F r.1, r.2)) <$> (T.retilt t).route N pub shot' bare start' run' (x.over t) (carried t f s)) ∧
      Leaves (fun r => d + owing N δ r.2 ≤ owing N δ s) (T.route N pub shot bare start run x s) := by
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
  · exact ⟨0, .refl _, (zero_add _).le⟩
  · rw [route, show (T.retilt t).route N pub shot' bare start' run' (Call.over t (.start b A e)) (carried t f s) = _ from route.eq_2 ..]
    by_cases c : s.blocks b = none ∧ s.attempts + T.size A ≤ N.a
    · rw [if_pos c, if_pos ⟨by simp only [carried, c.1, Option.map_none], c.2⟩]
      refine ⟨T.size A * δ, ?_, leaves_seq (leaves_all _) fun r _ => le_of_eq ?_⟩
      · have := (hb A e).map fun r => ((bare (some r.1), ⟨update (carried t f s).blocks b (some (⟨A, e, r.1, False⟩, r.2)), s.attempts + T.size A, s.releases⟩) :
          F (Option T.Toss) × (T.retilt t).Desk σ')
        simp only [Functor.map_map, carried_update] at this ⊢
        erw [Functor.map_map]
        exact this
      · rw [owing, owing, ← add_mul, ← Nat.cast_add, show T.size A + (N.a - (s.attempts + T.size A)) = N.a - s.attempts by omega]
    · rw [if_neg c, if_neg fun q => c ⟨Option.map_eq_none_iff.1 q.1, q.2⟩]
      exact ⟨0, .refl _, (zero_add _).le⟩
  rw [route, show (T.retilt t).route N pub shot' bare start' run' (Call.over t (.act b n x)) (carried t f s) = _ from route.eq_3 ..]
  cases e : s.blocks b with
  | none =>
    rw [show (carried t f s).blocks b = none by simp only [carried, e, Option.map_none]]
    exact ⟨0, .of_eq (congrArg (fun r => (Prog.ret (r, carried t f s) : Prog Q R _)) (ho x).symm), (zero_add _).le⟩
  | some y =>
    obtain ⟨p, z⟩ := y
    rw [show (carried t f s).blocks b = some (p.over t, f ∘ z) by simp only [carried, e, Option.map_some]]
    dsimp only
    rw [comp_apply, hs, isRelease_over]
    by_cases c : n < T.size p.team ∧ p.Allows n (shot (z n)) x ∧ (x.isRelease → s.releases < N.s)
    · rw [if_pos c, if_pos ⟨c.1, (allows_over t _ _ _ _).2 c.2.1, c.2.2⟩]
      refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun r _ => (zero_add _).le⟩
      have := congrArg ((fun r => ((r.1, ⟨update (carried t f s).blocks b (some (Head.over t { p with released := p.released ∨ x.isRelease }, update (f ∘ z) n r.2)), s.attempts,
        s.releases + x.isRelease.toNat⟩) : F (Option x.Ans) × (T.retilt t).Desk σ')) <$> ·) (hr p.team x (z n))
      simp only [Functor.map_map, carried_update, comp_update] at this ⊢
      erw [Functor.map_map]
      exact this
    · rw [if_neg c, if_neg fun q => c ⟨q.1, (allows_over t _ _ _ _).1 q.2.1, q.2.2⟩]
      exact ⟨0, .of_eq (congrArg (fun r => (Prog.ret (r, carried t f s) : Prog Q R _)) (ho x).symm), (zero_add _).le⟩
attribute [local irreducible] challenges Rules.pick
theorem act_over (κ : T.Known) (k : Key) (A) (x : T.Act) (z : T.Slot) : (fun r => (r.1, r.2.over t)) <$> T.act κ k A x z =
    (fun r => (x.under t id r.1, r.2)) <$> (T.retilt t).act κ k A (x.over t) (z.over t) := by
  cases x with
  | last i tw msg shift =>
    simp only [act, Act.over]
    refine map_seq_eq _ fun r => ?_
    rcases r with _ | ⟨o, d⟩
    · rfl
    · exact map_seq_eq _ fun _ => rfl
  | score i c =>
    rcases e : z.drawn i with _ | d
    · simp only [act, Act.over, Slot.over, e]; rfl
    · simp only [act, Act.over, Slot.over, e]
      exact map_seq_eq _ fun n => map_ite_eq .rfl rfl rfl
  | _ => rfl
theorem forgery_over (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) : T.forgery N deal A ≤ (T.retilt t).forgery N deal (A.over t) := by
  have run (κ : T.Known) (k : Key) (C : Caps) := within_serve (H := hostAll (T.signer κ (T.seen κ) N (pure k)) C k)
    (H' := fun x s => (carry t x).serve (hostAll ((T.retilt t).signer κ (T.seen κ) N (pure k)) C k) s)
    (fun s => (carried t (Slot.over t) s.1, s.2)) (fun _ => True) (fun s => owing N 0 s.1) (fun s => by simp [owing]) (fun x s _ => by
      rcases x with x | x
      · refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => ⟨trivial, (zero_add _).le⟩⟩
        rw [carry, serve_call]; rfl
      · obtain ⟨d, w, l⟩ := route_over (F := id) t N (Slot.over t) (δ := 0) (pub := k.pub) (shot := (·.toShot)) (shot' := (·.toShot)) (fun _ => rfl) (bare := id) (fun x => by cases x <;> rfl)
          (start := fun A _ => (·, fun _ => {}) <$> sample (T.toss A)) (start' := fun A _ => (·, fun _ => {}) <$> sample (T.toss A))
          (fun A e => (Within.refl _).mono (mul_zero _).ge) (act_over t κ k) x s.1
        refine ⟨d, ?_, leaves_seq (leaves_served l _ _) fun r h => ⟨trivial, h⟩⟩
        have := (w.serve (answerAll C k.pub.pk) s.2).map fun r => (r.1.1, r.1.2, r.2)
        rw [carry, serve_map, serve_call]
        simp only [serve_map, hostAll, Functor.map_map] at this ⊢
        exact this) (A (T.seen κ)) ({}, []) trivial
  unfold forgery
  refine (Within.pr (δ := 0) ?_).1.trans (add_zero _).le
  simp only [play, bind_assoc, pure_bind]
  refine .draw _ fun a => .draw _ fun d => ?_
  have := (run d.1 (a, d.2) ⟨N.a, 1024, 0⟩).before fun r => do
    pure ((← accepts (call : Bytes → P Out) 75 (Key.pub (a, d.2)).pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.2)
  rw [bind_map_left, ← serve_via] at this
  show Within 0 (Prog.bind (Prog.bind (Prog.serve _ _ _) _) _) (Prog.bind (Prog.bind (Prog.serve _ _ _) _) _)
  rw [Law.bind_assoc, Law.bind_assoc]
  exact this.mono (mul_zero _).le
theorem fake_over (o : T.Open) (L : ℕ) (k : Public) (A) (x : T.Act) (z : T.Plan) : (fun r => (r.1, r.2.over t)) <$> T.fake o L k A x z =
    (fun r => (x.under t Shows r.1, r.2)) <$> (T.retilt t).fake o L k A (x.over t) (z.over t) := by
  cases x with
  | last i tw msg shift =>
    simp only [fake, Act.over]
    exact map_seq_eq _ fun _ => map_seq_eq _ fun _ => rfl
  | score i c =>
    simp only [fake, Act.over, map_pure]
    by_cases q : T.Others A i (z.scored · ≠ none)
    · rw [if_pos q, if_pos (by exact q)]; rfl
    · rw [if_neg q, if_neg (by exact q)]; rfl
  | _ => rfl
theorem leaves_each {α : Type} {P : α → Prop} {m : ℕ} {f : Fin m → Prog Q R α} (h : ∀ i, Leaves P (f i)) : Leaves (fun v => ∀ i, P (v i)) (each m f) := by
  induction m with
  | zero => exact fun i => i.elim0
  | succ m ih => exact leaves_seq (h 0) fun a ha => leaves_seq (ih fun i => h i.succ) fun v hv i => Fin.cases ha hv i
theorem picking_fit (A : T.Team) (k : Public) : Leaves (fun r => ∀ p ∈ r.1, Fit p.2) (T.picking A k) := by
  unfold Test.picking
  refine leaves_seq (leaves_all _) fun x _ => leaves_seq (leaves_all _) fun y _ => leaves_seq (leaves_all _) fun c _ p hp => ?_
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact pick_fit _ _ hj
variable {t} {s : ℝ} (s0 : 0 ≤ s) (near : ∀ B e c, (∀ a, ∀ x ∈ c a, Fit x) → statDist (t B e c) (T.tilted B e c) ≤ T.size B * s)
include near in
theorem planning_over (k : Public) (A e) : Within (T.size A * s) ((fun r => (r.1, Plan.over t ∘ r.2)) <$> T.planning k A e) ((T.retilt t).planning k A e) := by
  rw [planning, planning, _root_.map_bind]
  refine Within.after (leaves_each fun _ => picking_fit A k) fun p hp => ?_
  rw [_root_.map_bind]
  refine ((Within.sample ((statDist_comm _ _).trans_le (near A e _ fun a x hx => ?_))).before _).trans (Within.draw (δ := 0) _ fun r => .of_eq ?_) |>.mono (add_zero _).le
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hp a y hy
  · refine congrArg (fun f => Prog.ret (r.1, f)) (funext fun n => ?_)
    simp only [comp]; split_ifs <;> rfl
include s0 near in
theorem forger_over (A : T.Player (Bytes × Sig)) (o : T.Open) (k : Public) : Within (N.a * s) (T.forger N A o k) ((T.retilt t).forger N (A.over t) o k) := by
  have run := within_serve (H := simHost (T.bare o N) k) (H' := fun x u => (carry t x).serve (simHost ((T.retilt t).bare o N) k) u)
    (fun u => (carried t (Plan.over t) u.1, u.2)) (fun _ => True) (fun u => owing N s u.1) (fun u => mul_nonneg (Nat.cast_nonneg _) s0) (fun x u _ => by
      rcases x with x | x
      · refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => ⟨trivial, (zero_add _).le⟩⟩
        rw [carry, serve_call]
        simp only [simHost, Functor.map_map]
      · obtain ⟨d, w, l⟩ := route_over (F := Shows) t N (Plan.over t) (pub := k) (shot := (·.toShot)) (shot' := (·.toShot)) (fun _ => rfl) (bare := fun r => (r, []))
          (fun x => by cases x <;> rfl) (planning_over near k) (fake_over t o N.L k) x u.1
        refine ⟨d, ?_, leaves_seq (leaves_via l _) fun r h => leaves_seq (leaves_all _) fun _ _ => ⟨trivial, h⟩⟩
        have := (w.via fun ct => (call (List.ofFn ct) : P Out)).before fun r => do pure (r.1.1, r.2, ← record k.pk r.1.2 u.2)
        rw [carry, serve_map, serve_call]
        simp only [via_map, bind_map_left, simHost, _root_.map_bind, map_pure] at this ⊢
        obtain _ | _ | ⟨b, n, x⟩ := x
        · exact this
        · exact this
        · cases x <;> exact this) (A o) ({}, [], fun _ => none) trivial
  have := run.map Prod.fst
  rw [Functor.map_map, ← serve_via] at this
  exact this.mono (by simp only [owing, Nat.sub_zero, mul_zero, le_refl])
theorem forges : Forges := by
  intro T t s good n N deal pass R A q m meets s0 near hL small hR calls
  refine (forgery_over t N _ A).trans ((forges_exact (T.retilt t) good n N deal pass R (A.over t) q m meets hL small hR (calls_over t calls)).trans ?_)
  have le : keyOnly (deal.map fun d => (T.seen d.1, d.2)) ((T.retilt t).forger N (A.over t)) ≤
      keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + N.a * s :=
    (Within.pr (.draw _ fun a => .draw _ fun d => (forger_over N s0 near A _ _).before _)).2
  have x0 : 0 ≤ keyOnly (deal.map fun d => (T.seen d.1, d.2)) ((T.retilt t).forger N (A.over t)) := ENNReal.toReal_nonneg
  obtain ⟨hk, hZ, hα, hM, -⟩ := meets.ranges
  have hf := one_le_loopFactor meets hL
  have R0 : 0 ≤ R := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 c).le
    linarith
  have : 0 ≤ 1 - 1 / n.α := sub_nonneg.2 ((div_le_one (by linarith)).2 hα.le)
  gcongr
end Glaze.Game.Joined.Test
