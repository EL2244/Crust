import Refine.SeedEngineFirm.Proof.HonestSearch.Frozen
import Refine.SeedEngineFirm.Proof.HonestSearch.Same
/-! # The claims in work are those that the memory gives -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Slots (Lined Twins)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys}
variable {m m' : Mem} {t : Test} {g g' : List Bytes} {c l : ℕ} {σ : Spread}

/-- The claims after l levels. -/
def chain (P : Plan) (t : Test) (m : Mem) (g : List Bytes) (c : ℕ) : ℕ → Option Spread
  | 0 => Spread.first P t m (coinsOf g[t.weighed.val]! c t.ring)
  | l + 1 => (chain P t m g c l).bind fun σ => (σ.fold P t m l (coinsOf g[t.weighed.val + (l + 1)]! c t.ring)).map (·.getD σ)
def OnLines (P : Plan) (t : Test) : Spread → Prop
  | .k σ | .f σ | .p σ | .l _ σ => Lined P t σ
theorem first_lined {τ} (e : Spread.first P t m τ = some σ) : OnLines P t σ := by
  have key {R T : Type} [CommRing R] {C : Field R T} {f : Slots.Claims R → Spread} (e : (Slots.first C P t m false τ 0).map (f ·.1) = some σ) :
      ∃ y, σ = f y ∧ Lined P t y := by
    obtain ⟨a, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 e1
    exact ⟨_, rfl, Slots.lined_first _ _ _⟩
  unfold Spread.first at e
  split at e <;> obtain ⟨y, rfl, h⟩ := key e <;> exact h
theorem fold_lined {τ b} (h : OnLines P t σ) (e : σ.fold P t m l τ = some b) : OnLines P t (b.getD σ) := by
  have key {R T : Type} [CommRing R] (C : Field R T) {y} (f : Slots.Claims R → Spread)
      (e : (Slots.fold C P t y m l τ 0).map (·.1.map f) = some b) (h : Lined P t y) : ∃ z, b.getD (f y) = f z ∧ Lined P t z := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 e1
    dsimp only; split
    exacts [⟨_, rfl, h⟩, ⟨_, rfl, h.next _ _ _ _⟩]
  rcases σ with y | y | y | ⟨n, y⟩ <;> simp only [Spread.fold] at e
  · obtain ⟨z, e, h⟩ := key fieldK .k e h; rw [e]; exact h
  · obtain ⟨z, e, h⟩ := key fieldF .f e h; rw [e]; exact h
  · obtain ⟨z, e, h⟩ := key fieldP .p e h; rw [e]; exact h
  · obtain ⟨z, e, h⟩ := key (fieldL _ n) (.l n) e h; rw [e]; exact h
theorem chain_lined (e : chain P t m g c l = some σ) : OnLines P t σ := by
  induction l generalizing σ with
  | zero => exact first_lined e
  | succ l ih =>
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact fold_lined (ih e1) e2
theorem first_same (s : Twins P t m m') (τ) : Spread.first P t m τ = Spread.first P t m' τ := by
  have key {R T : Type} [CommRing R] (C : Field R T) : Slots.first C P t m false τ 0 = Slots.first C P t m' false τ 0 := by
    simp only [Slots.first, show ∀ w, Slots.claim C P t m w false = Slots.claim C P t m' w false from
      fun w => funext₂ fun _ _ => Slots.same_claim s (fun _ _ _ _ => rfl) _ _ _]
  simp only [Spread.first, key]
theorem fold_same (s : Twins P t m m') (o : OnLines P t σ) (h : Check.keptAt P m (nats t.levels.val)[l]! = Check.keptAt P m' (nats t.levels.val)[l]!)
    (τ) : σ.fold P t m l τ = σ.fold P t m' l τ := by
  have key {R T : Type} [CommRing R] (C : Field R T) {y} (o : Lined P t y) : Slots.fold C P t y m l τ 0 = Slots.fold C P t y m' l τ 0 := by
    simp only [Slots.fold, h, Slots.same_next o s]
  rcases σ with y | y | y | ⟨n, y⟩ <;> simp only [Spread.fold] <;> rw [key _ o]
theorem chain_same (s : Twins P t m m') (l : ℕ) (h : ∀ j < l, Check.keptAt P m (nats t.levels.val)[j]! = Check.keptAt P m' (nats t.levels.val)[j]!)
    (v : ∀ r ≤ t.weighed.val + l, g[r]! = g'[r]!) : chain P t m g c l = chain P t m' g' c l := by
  induction l with
  | zero => rw [chain, chain, v t.weighed.val le_rfl, first_same s]
  | succ l ih =>
    rw [chain, chain, ← ih (fun j hj => h j (by omega)) fun r hr => v r (by omega), v _ le_rfl]
    exact Option.bind_congr fun a e => by rw [fold_same s (chain_lined e) (h l (by omega))]
/-- What a test reads stays once it is weighed. -/
theorem same_of (h : FirmOk P) (b : P.run = false) {z} (r : IsRing P z) {d} (S : Still P c d m m') (w : (testAt P z.1 z.2).weighed.val < c)
    (wd : (testAt P z.1 z.2).weighed.val ≤ d) : Twins P (testAt P z.1 z.2) m m' ∧ ∀ j < (testAt P z.1 z.2).levels.val.length,
      (testAt P z.1 z.2).weighed.val + (j + 1) ≤ d →
      Check.keptAt P m (nats (testAt P z.1 z.2).levels.val)[j]! = Check.keptAt P m' (nats (testAt P z.1 z.2).levels.val)[j]! := by
  have T := r.test h
  have B := batch_of h b
  have ew := congrArg (·.val) (T.weighed.2 b)
  obtain ⟨f1, f2, f3, -⟩ := test_facts T
  refine ⟨⟨fun k hk => ⟨fun a ha => (S.1 a (free_line h (line_mem (f1 k hk)) ha) (.inl ⟨((T.rows k hk).2.1 a ha).trans_lt w,
    fun _ l hl => by have := (B.flow.link l hl).1; omega⟩)).symm, fun u hu => ?_⟩, fun a ha => ?_⟩, fun j hj le => ?_⟩
  · obtain ⟨s, hs, -, e, ro⟩ := (B.flow.lines _ (line_mem (f1 k hk))).2 u hu
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
    rw [← show step P p = _ from bang hp] at e ro
    exact (S.2 p hp (by omega) u e).symm
  · obtain ⟨-, -, -, -, dr, no, -⟩ := T.lasts a ha
    refine (S.1 _ ⟨f3 a ha, fun _ p hp q hq e => absurd ?_ (no _ (step_mem hp)), fun _ => early_mask dr⟩ (.inr (.inl (drawn_of dr)))).symm
    rw [← UScalar.eq_of_val_eq e]
    exact (mem_moves.1 hq).elim (fun t => by simp [t.1]) fun t => List.mem_append_right _ (List.mem_map_of_mem t.2.2)
  · obtain ⟨⟨q, -⟩, ro⟩ := T.levels j (f2 ▸ hj)
    obtain ⟨a, o, ea, eo⟩ := masked_of (h.steps _ q.1) (.inl q.2.1)
    obtain ⟨-, w2, sh, e, -⟩ := (flows h).wires _ q.1 (a, o) (mem_moves.2 (.inl ⟨ea, eo⟩))
    simp only [Check.keptAt, eo, Option.elim_some]
    exact (S.1 _ ⟨w2.1, (flows h).left_shown sh, fun ⟨_, _, d⟩ => by rcases d with d | d <;> simp [sh] at d⟩
      (.inr (.inr ⟨sh, by rw [e]; omega⟩))).symm
def Tracks (x : Member) : Prop := ∀ u ∈ x.works, chain x.plan (testAt x.plan u.check u.ring) x.mem x.views u.check u.level = some u.claims
theorem chain_still (h : FirmOk P) (b : P.run = false) {z} (r : IsRing P z) {d} (S : Still P c d m m') (w : (testAt P z.1 z.2).weighed.val < c)
    (hl : l ≤ (testAt P z.1 z.2).levels.val.length) (wd : (testAt P z.1 z.2).weighed.val + l ≤ d) (v : ∀ r ≤ d, g[r]! = g'[r]!) :
    chain P (testAt P z.1 z.2) m g z.1 l = chain P (testAt P z.1 z.2) m' g' z.1 l :=
  let ⟨s, k⟩ := same_of h b r S w (by omega)
  chain_same s l (fun j hj => k j (by omega) (by omega)) fun r hr => v r (by omega)
theorem Works.bounds {l d In} (h : FirmOk P) (D : Works P l d In) {u} (hu : u ∈ l) (w : (testAt P u.check u.ring).weighed.val ≤ d) :
    u.level ≤ (testAt P u.check u.ring).levels.val.length ∧ (testAt P u.check u.ring).weighed.val + u.level ≤ d := by
  have := D.level u hu
  have := (test_facts ((D.has hu).1.test h)).2.1
  simp only [key, levelAt] at *
  omega
theorem weighs_track {z} (T : Tracks x) (e : ((List.range (tallies x.plan).length).foldlM (init := x) fun u c =>
    (List.range (ringsOf x.plan c).length).foldlM (init := u) fun v i => v.weigh c i) = .ok z) : ∃ l, z = { x with works := l } ∧ Tracks z := by
  refine ok_loop _ _ (fun _ (z : Member) => ∃ l, z = { x with works := l } ∧ Tracks z) x ⟨_, rfl, T⟩ (fun _ c _ _ a b h e => ?_) e
  refine ok_loop _ _ (fun _ (z : Member) => ∃ l, z = { x with works := l } ∧ Tracks z) a h (fun _ i _ _ a b ⟨l, ea, T⟩ e => ?_) e
  subst ea
  unfold Member.weigh at e
  dsimp only at e
  split at e
  · next c =>
    obtain ⟨σ, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    obtain rfl := halts_pure.1 e
    exact ⟨_, rfl, fun u hu => (List.mem_append.1 hu).elim (T u) fun t => by rw [List.mem_singleton.1 t]; simpa only [chain, c] using q⟩
  · obtain rfl := halts_pure.1 e; exact ⟨_, rfl, T⟩
theorem fold_track (T : Tracks x) {r l} (e : x.fold r = .ok (true, l)) : Tracks { x with works := l } := by
  unfold Member.fold at e
  refine ok_loop x.works _ (fun _ (a : Bool × List Work) => a.1 → Tracks { x with works := a.2 }) (true, []) (fun _ => nofun) ?_ e rfl
  intro w u v ew a c I e hc
  have tu := T u (by simp [ew])
  dsimp only at e
  split at e
  swap
  · cases halts_pure.1 e; cases hc
  rename_i g
  obtain ⟨lt, e⟩ := need_bind.1 e
  split at e
  · obtain ⟨⟨lv, -⟩, e⟩ := need_bind.1 e
    obtain ⟨o, q, e⟩ := draws_bind.1 e
    cases halts_pure.1 e
    obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 hc
    refine fun z hz => (List.mem_append.1 hz).elim (I g z) fun t => ?_
    rw [List.mem_singleton.1 t]
    simp only [Option.elim_some, chain, tu, Option.bind_some, show (testAt x.plan u.check u.ring).weighed.val + (u.level + 1) = r by omega, q]
    rfl
  · cases halts_pure.1 e
    exact fun z hz => (List.mem_append.1 hz).elim (I g z) fun t => List.mem_singleton.1 t ▸ tu

/-! ## What the claims hand in -/
/-- The claims u hand in v for place p. -/
def Hands (x : Member) (m : Mem) (u : Work) (p : ℕ) (v : Vec) : Prop := let t := testAt x.plan u.check u.ring; let l := x.done - t.weighed.val
  l < t.levels.val.length ∧ u.level = l ∧ p = (nats t.levels.val)[l]! ∧ v = u.claims.values x.plan t m l x.me ∨ ∃ a ∈ t.lasts.val,
    (step x.plan a.place.val).round.val = x.done + 1 ∧ Sends (step x.plan a.place.val) x.me ∧ p = a.place.val ∧ v = u.claims.left x.plan m a.slot.val
/-- Place p belongs to the test of u. -/
def Owns' (P : Plan) (u : Work) (p : ℕ) : Prop := (step P p).ring = (testAt P u.check u.ring).ring
theorem handIn_hands {u m0} (T : TestIn x.plan (tallies x.plan)[u.check]! (testAt x.plan u.check u.ring)) (nd : ((testAt x.plan u.check u.ring).lasts.val.map (·.slot)).Nodup)
    (same : m.points = m0.points) (e : x.handIn m u = .ok m') :
    (∀ p, ¬ Owns' x.plan u p → m'.handed p = m.handed p) ∧ (∀ p v, Hands x m0 u p v → m'.handed p = v) ∧
      ((x.done - (testAt x.plan u.check u.ring).weighed.val < (testAt x.plan u.check u.ring).levels.val.length →
        u.level = x.done - (testAt x.plan u.check u.ring).weighed.val)) := by
  have cnt := (test_facts T).2.1
  have lf {m : Mem} (s : m.points = m0.points) (a) : u.claims.left x.plan m a = u.claims.left x.plan m0 a := by
    rcases u.claims with y | y | y | ⟨n, y⟩ <;> simp only [Spread.left, Slots.left, s]
  have last {m m' : Mem} (s : m.points = m0.points) (e : (testAt x.plan u.check u.ring).lasts.val.foldlM (init := m) (fun m a =>
      if (step x.plan a.place.val).round.val = x.done + 1 ∧ Sends (step x.plan a.place.val) x.me then do
        need (u.level = (testAt x.plan u.check u.ring).blocks.val.length)
        pure { m with handed := update m.handed a.place.val (u.claims.left x.plan m a.slot.val) }
      else pure m) = .ok m') : (∀ p, (∀ a ∈ (testAt x.plan u.check u.ring).lasts.val, p ≠ a.place.val) → m'.handed p = m.handed p) ∧
      ∀ a ∈ (testAt x.plan u.check u.ring).lasts.val, (step x.plan a.place.val).round.val = x.done + 1 → Sends (step x.plan a.place.val) x.me →
        m'.handed a.place.val = u.claims.left x.plan m0 a.slot.val := by
    refine (ok_loop _ _ (fun w (c : Mem) => c.points = m0.points ∧ (∀ p, (∀ a ∈ w, p ≠ a.place.val) → c.handed p = m.handed p) ∧
      ∀ a ∈ w, (step x.plan a.place.val).round.val = x.done + 1 → Sends (step x.plan a.place.val) x.me →
        c.handed a.place.val = u.claims.left x.plan m0 a.slot.val) m ⟨s, fun _ _ => rfl, nofun⟩ (fun w a v ew c c' ⟨i1, i2, i3⟩ e => ?_) e).2
    have ne : ∀ b ∈ w, b.place.val ≠ a.place.val := fun b hb t => by
      have s1 := (T.lasts a (by simp [ew])).1.2.2.2
      have s2 := (T.lasts b (by simp [ew, hb])).1.2.2.2
      rw [ew, List.map_append, List.nodup_append] at nd
      exact nd.2.2 _ (List.mem_map_of_mem hb) a.slot (by simp) (UScalar.eq_of_val_eq (by rw [← s1, ← s2, t]))
    split at e
    · obtain rfl := halts_pure.1 (need_bind.1 e).2
      refine ⟨i1, fun p n => (update_of_ne (n a (by simp)) ..).trans (i2 p fun b hb => n b (by simp [hb])), fun b hb r s => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      exacts [(update_of_ne (ne b hb) ..).trans (i3 b hb r s), by rw [List.mem_singleton.1 hb]; exact (update_self ..).trans (lf i1 _)]
    · next n =>
      obtain rfl := halts_pure.1 e
      exact ⟨i1, fun p n => i2 p fun b hb => n b (by simp [hb]), fun b hb r s => (List.mem_append.1 hb).elim (i3 b · r s)
        fun hb => absurd ⟨List.mem_singleton.1 hb ▸ r, List.mem_singleton.1 hb ▸ s⟩ n⟩
  have off {p} (n : ¬ Owns' x.plan u p) : ∀ a ∈ (testAt x.plan u.check u.ring).lasts.val, p ≠ a.place.val :=
    fun a ha t => n (t ▸ (T.lasts a ha).1.1.2.2.1)
  unfold Member.handIn at e
  replace e := (need_bind.1 e).2
  dsimp only at e
  split at e
  · next lt =>
    obtain ⟨⟨lv, -⟩, e⟩ := need_bind.1 e
    obtain ⟨_, q, e⟩ := halts_bind.1 e
    cases halts_pure.1 q
    obtain ⟨l1, l2⟩ := last (by exact same) e
    have H := (T.levels _ (cnt ▸ lt)).1.1
    refine ⟨fun p n => (l1 p (off n)).trans (update_of_ne (fun t : p = _ => n (by rw [t]; exact H.2.2.1)) ..), fun p v hv => ?_, fun _ => lv⟩
    rcases hv with ⟨-, -, rfl, rfl⟩ | ⟨a, ha, r, s, rfl, rfl⟩
    · refine (l1 _ fun a ha t => ?_).trans ((update_self ..).trans ?_)
      · have k := H.2.1
        rw [t, (T.lasts a ha).1.1.2.1] at k; cases k
      · rcases u.claims with y | y | y | ⟨n, y⟩ <;> simp only [Spread.values, Slots.values, same]
    · exact l2 a ha r s
  · next n =>
    obtain ⟨_, q, e⟩ := halts_bind.1 e
    cases halts_pure.1 q
    obtain ⟨l1, l2⟩ := last same e
    exact ⟨fun p n => l1 p (off n), fun p v hv => hv.elim (absurd ·.1 n) fun ⟨a, ha, r, s, e1, e2⟩ => e1 ▸ e2 ▸ l2 a ha r s, fun t => absurd t n⟩

end Refine.SeedEngineFirm.Proof.Bridge
