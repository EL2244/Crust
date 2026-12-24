import GyreHelped.Links.Proof.Follow.OpsAsk
/-! # The calls and the shared loops -/
noncomputable section
namespace GyreHelped.Links
namespace OpsProof
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ}

theorem tested (w : St p L κ) (r a z τ) (hw : Wire X w) (hr : ∀ b, w.c.runIn (.inr (z b)) = some r) :
    X.Sim (tested r a z τ) (tested r a z τ) w fun u v w' =>
      u = v ∧ (u → ∀ b, b ∉ p.Ch → .inl b ≠ a → .tag r (party (.inl b)) (party a) (z b) ∈ w.b.made) ∧ Wire X w' ∧ Calm ∅ w w' := by
  refine Ctx.Sim.map ((Ctx.Sim.each (T := ∅) (S := fun b (u v : Prop) => u = v ∧
    (u → b ∉ p.Ch → .inl b ≠ a → .tag r (party (.inl b)) (party a) (z b) ∈ w.b.made)) hw fun b w' hw' k => ?_).mono
    fun v v' w' h => ⟨by rw [funext fun b => (h.1 b).1], fun u b => (h.1 b).2 (u b), h.2⟩)
  refine Ctx.Sim.ite Iff.rfl (fun e => .pure fun _ => ⟨⟨rfl, fun _ _ n => (n e).elim⟩, hw', .refl ..⟩) fun _ => ?_
  refine (test w' r (party a) {party (.inl b)} (fun _ => z b) (τ b) hw' fun _ _ => k.le.runIn (hr b)).mono
    fun u v w'' h => ⟨⟨h.1, fun e hb _ => ?_⟩, h.2.2⟩
  exact (k.made _ (h.2.1 e _ (mem_inter.2 ⟨mem_singleton_self _, (honest_iff X.ok (.inl b)).2 hb⟩))).resolve_right id
theorem right {α β : Type} {c : Code p L κ α} {u : β} {P : α → β → St p L κ → Prop}
    (h : X.Sim c (pure ()) w fun a _ w' => P a u w') : X.Sim c (pure u) w P := h
theorem Calm.up {T w'} (k : Calm T w w') {r a} (h : w.Up r a) : w'.Up r a := by unfold St.Up at *; rw [k.ends]; exact h
theorem stream_slot (r d) (k : Fin 8) (a b : Role p) : stream (X.far (.inr (.slot r d k a b))) = X.ω.streams r d k a b := by
  funext x
  simp only [stream, Table.streams, k.2, true_and]
  split <;> rfl
theorem streams (w : St p L κ) (r rid k a out d) (hw : Wire X w) (up : w.Up r a) (ha : a.isLeft ∨ p.settingA = false)
    (hd : rid = none ∧ d = .inr () ∨ ∃ v t ns, rid = some v ∧ w.c.get v = some (.batch ⟨r, t, ns⟩ []) ∧ d = .inl (t, ns)) :
    X.Sim (streams (fun _ => True) r rid k a out) (streams Role.Bad r rid k a out) w fun f f' w' => f' = mask f ∧
      (∀ b, ¬ b.Bad → (b.isLeft ∨ rid = none ∧ k = 0 ∧ p.settingA = false) →
        f b = if out then X.ω.streams r d k a b else X.ω.streams r d k b a) ∧ Wire X w' ∧ Calm ∅ w w' := by
  unfold Links.streams
  by_cases hk : k < 8
  swap
  · rw [dif_neg hk, dif_neg hk]
    refine .pure fun _ => ⟨by funext b; simp [mask], fun b _ _ => ?_, hw, .refl ..⟩
    cases out <;> funext x <;> simp [Table.streams, hk]
  rw [dif_pos hk, dif_pos hk]
  refine (Ctx.Sim.eachOf (T := ∅) (S := fun b (u v : ℕ → Fq) => v = (if b.Bad then u else 0) ∧
    (¬ b.Bad → (b.isLeft ∨ rid = none ∧ k = 0 ∧ p.settingA = false) →
      u = if out then X.ω.streams r d k a b else X.ω.streams r d k b a)) hw fun b w' hw' c => ?_).mono
    fun v v' w' h => ⟨funext fun b => (h.1 b).1, fun b => (h.1 b).2, h.2⟩
  by_cases sc : b.isLeft ∨ rid = none ∧ k = 0 ∧ p.settingA = false
  swap
  · rw [if_neg fun h => sc h.2, if_neg fun h => sc h.2]
    exact .pure fun _ => ⟨⟨by simp, fun _ h => (sc h).elim⟩, hw', .refl ..⟩
  rw [if_pos ⟨trivial, sc⟩]
  by_cases hb : b.Bad
  · rw [if_pos ⟨hb, sc⟩]
    cases rid <;> exact Ctx.Sim.map ((useBad w' r a b out _ hw' hb).mono fun u v w'' h =>
      ⟨⟨by rw [if_pos hb, h.1], fun n => (n hb).elim⟩, h.2⟩)
  rw [if_neg fun h => hb h.1]
  have rb : role (party b) = b := role_party (sc.imp id fun h => h.2.2)
  have ra : role (party a) = a := role_party ha
  have r1 : role (party (if out then a else b)) = if out then a else b := by cases out <;> assumption
  have r2 : role (party (if out then b else a)) = if out then b else a := by cases out <;> assumption
  have fin : X.ω.streams r d k (if out then a else b) (if out then b else a) =
    if out then X.ω.streams r d k a b else X.ω.streams r d k b a := by cases out <;> rfl
  rcases hd with ⟨rfl, rfl⟩ | ⟨v, t, ns, rfl, hv, rfl⟩
  · refine Ctx.Sim.mapLeft (right ((useGood w' r a b out (.keyDeal r ⟨k, hk⟩) hw' (Calm.up c up) hb rfl).mono fun u _ w'' h =>
      ⟨⟨by rw [if_neg hb], fun _ _ => ?_⟩, h.2⟩))
    rw [h.1 ⟨.slot r (.inr ()) ⟨k, hk⟩ _ _, rfl⟩ (if_pos rfl), r1, r2, ← fin]
    exact stream_slot ..
  · have hv' := c.le.get _ _ hv
    refine Ctx.Sim.mapLeft (right ((useGood w' r a b out (.deal v ⟨k, hk⟩) hw' (Calm.up c up) hb
      (by simp only [Core.runIn, hv']; rfl)).mono fun u _ w'' h => ⟨⟨by rw [if_neg hb], fun _ _ => ?_⟩, h.2⟩))
    rw [h.1 ⟨.slot r (.inl (t, ns)) ⟨k, hk⟩ (role (party (if out then a else b))) (role (party (if out then b else a))), rfl⟩
      (by simp only [Core.value, hv', Option.bind_some, if_true]; rfl), r1, r2, ← fin]
    exact stream_slot ..
theorem getD_snoc {α : Type} (l : List α) (a d : α) {i : ℕ} (h : i < (l ++ [a]).length) :
    (l ++ [a]).getD i d = if i < l.length then l.getD i d else a := by
  split
  · next k => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left k]
  · have : i = l.length := by simp at h; omega
    subst this; simp
theorem prepare {k} (w : St p L κ) (x : Proc p L k) (dealing d) (hw : Wire X w) (up : w.Up x.core.run x.core.party)
    (hb : ¬ x.core.party.Bad) (ha : x.core.party.isLeft ∨ p.settingA = false) (ts : TrueStreams X.ω x d)
    (hd : x.rid = none ∧ d = .inr () ∨ ∃ v t ns, x.rid = some v ∧ w.c.get v = some (.batch ⟨x.core.run, t, ns⟩ []) ∧ d = .inl (t, ns)) :
    X.Sim (prepare (fun _ => True) x dealing) (prepare Role.Bad x.face dealing) w fun y y' w' => y' = y.face ∧
      TrueStreams X.ω y d ∧ (∃ nm key blind, y = (if dealing then
          { x with core := { x.core with dealNamed := x.core.dealNamed ++ [nm] }, key, blind }
        else { x with core := { x.core with takeNamed := x.core.takeNamed ++ [nm] } }) ∧
        (if dealing ∧ x.rid = none ∧ x.core.dealNamed = [] then (∀ i ∈ holderOf x.core.party, key = X.ω.key x.core.run i) ∧
          ∀ a, x.core.party = .inl a → blind = X.ω.blind x.core.run a else key = x.key ∧ blind = x.blind)) ∧
      Wire X w' ∧ Calm ∅ w w' := by
  cases dealing
  · simp only [Links.prepare, Proc.face, List.length_map, Bool.false_eq_true, if_false, false_and]
    refine (streams w _ _ _ _ false d hw up ha hd).bind fun f f' w' ⟨e, h1, h2⟩ => .pure fun _ =>
      ⟨by simp only [e, List.map_append, List.map_cons, List.map_nil], ⟨ts.out, fun i hi b n sc => ?_⟩, ⟨f, x.key, x.blind, rfl, rfl, rfl⟩, h2⟩
    dsimp only at hi ⊢
    rw [getD_snoc _ _ _ hi]
    split
    · next l => exact ts.inn i l b n sc
    · obtain rfl : i = x.core.takeNamed.length := by simp at hi; omega
      exact h1 b n sc
  simp only [Links.prepare, Proc.face, List.length_map, if_true, true_and, and_true, List.map_eq_nil_iff, hb, and_false, if_false]
  refine (streams w _ _ _ _ true d hw up ha hd).bind fun f f' w' ⟨e, h1, hw', c⟩ => ?_
  have ts' (key blind) : TrueStreams X.ω { x with core := { x.core with dealNamed := x.core.dealNamed ++ [f] }, key, blind } d :=
    ⟨fun i hi b n sc => by
      dsimp only at hi ⊢
      rw [getD_snoc _ _ _ hi]
      split
      · next l => exact ts.out i l b n sc
      · obtain rfl : i = x.core.dealNamed.length := by simp at hi; omega
        exact h1 b n sc, ts.inn⟩
  by_cases first : x.rid = none ∧ x.core.dealNamed = []
  swap
  · rw [if_neg first]
    exact .pure fun _ => ⟨by simp only [e, List.map_append, List.map_cons, List.map_nil], ts' .., ⟨f, x.key, x.blind, rfl, by
      rw [if_neg first]; exact ⟨rfl, rfl⟩⟩, hw', c⟩
  rw [if_pos first]
  have ra : role (party x.core.party) = x.core.party := role_party ha
  have join {α β : Type} (c : Prop) [Decidable c] (a b : Code p L κ α) (f : α → Code p L κ β) :
      (if c then a >>= f else b >>= f) = (if c then a else b) >>= f := by split <;> rfl
  simp only [join]
  refine Ctx.Sim.left (P := fun key _ w'' => (∀ i ∈ holderOf x.core.party, key = X.ω.key x.core.run i) ∧ Wire X w'' ∧ Calm ∅ w' w'')
    ?_ fun key w'' ⟨h2, hw'', c'⟩ => Ctx.Sim.left (P := fun blind _ w₃ => (∀ a, x.core.party = .inl a → blind = X.ω.blind x.core.run a) ∧
      Wire X w₃ ∧ Calm ∅ w'' w₃) ?_ fun blind w₃ ⟨h3, hw₃, c''⟩ => .pure fun _ => ?_
  · split
    · refine (useGood w' _ _ _ true (.key x.core.run) hw' (Calm.up c up) hb rfl).mono fun u _ w'' h => ⟨fun i hi => ?_, h.2⟩
      exact h.1 ⟨.key _ i, rfl⟩ (by simp only [Core.value, if_true, and_self, ra, Option.mem_def.1 hi]; rfl)
    · next n => exact .pure fun _ => ⟨fun i hi => (n (by rw [Option.mem_def.1 hi]; rfl)).elim, hw', .refl ..⟩
  · split
    · refine (useGood w'' _ _ _ true (.blind x.core.run) hw'' (Calm.up (c.trans c') up) hb rfl).mono fun u _ w₃ h => ⟨fun a e => ?_, h.2⟩
      exact h.1 ⟨.blind _ a, rfl⟩ (by simp only [Core.value, if_true, and_self, ra]; rw [e]; rfl)
    · next n => exact .pure fun _ => ⟨fun a e => (n (by rw [e]; rfl)).elim, hw'', .refl ..⟩
  · exact ⟨by simp only [e, List.map_append, List.map_cons, List.map_nil], ts' .., ⟨f, key, blind, rfl, by
      rw [if_pos first]; exact ⟨h2, h3⟩⟩, hw₃, (c.trans c').trans c''⟩
end OpsProof

/-- **The calls.** -/
theorem ops {p : Engine.Setup} {L : Layer.LockField} {κ : Common.Channels.Capsule Key} (X : Ctx p L κ) : Ops X :=
  ⟨OpsProof.hash, OpsProof.coin, OpsProof.lock, OpsProof.lockLeft, OpsProof.raw, OpsProof.tag, OpsProof.test, OpsProof.tested,
    OpsProof.useBad, OpsProof.useGood, OpsProof.streams, OpsProof.prepare, OpsProof.told, OpsProof.kid, OpsProof.start,
    OpsProof.nonce, OpsProof.third⟩
end GyreHelped.Links
