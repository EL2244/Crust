import Seed.Proof.LockManyState
import Seed.Proof.LockAdaptiveSim
import Seed.Proof.Timelock
/-! # What the reduction's calls to the lock give, while the guessed row is in reach -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Many
open Classical Common Finset Seed.Keys Seed.Timelock Late
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) {keyed : V → Prop} {g : S × V}
  (d : p.LockDraws K Y Lb C) {γ : p.State K} {t : p.LockState K Lb}

/-- The lock's game state is γ but for shown and tested tails, g is safe and not shown, and no other row is named. -/
def Mirror (g : S × V) (γ : p.State K) (t : p.LockState K Lb) : Prop := ∃ a b, t.game = retail γ a b ∧ γ.tails ⊆ a ∧
  g ∉ a ∧ Safe γ g.1 g.2 true ∧ γ.seedTests = ∅ ∧
  ((t.named = none ∧ b = ∅) ∨ (t.named = some g ∧ b = {g} ∧ γ.deal g.1 ≠ none))
/-- The state t' mirrors γ, holds the challenge of t, and names g if t does. -/
def Kept (g : S × V) (γ : p.State K) (t t' : p.LockState K Lb) : Prop :=
  Mirror g γ t' ∧ t'.held = t.held ∧ (t.named = some g → t'.named = some g)
theorem Kept.refl (h : Mirror g γ t) : Kept g γ t t := ⟨h, rfl, id⟩
theorem Kept.trans {t' t'' : p.LockState K Lb} (h : Kept g γ t t') (h' : Kept g γ t' t'') : Kept g γ t t'' :=
  ⟨h'.1, h'.2.1.trans h.2.1, fun e => h'.2.2 (h.2.2 e)⟩

theorem law_tag (x : Word × Lb × C × Word) (t : p.LockState K Lb) :
    lockHost k keyed d (.seal (.tag x)) t = .pure (d.2.2.2.2.1 x, t) := by
  obtain ⟨_, n, η⟩ := t
  rcases n with _ | ⟨s, v⟩ <;> cases η <;> rfl
theorem law_mask (x : Word × Timelock.Tag) (t : p.LockState K Lb) :
    lockHost k keyed d (.seal (.mask x)) t = .pure (d.2.2.2.2.2.1 x, t) := by
  obtain ⟨_, n, η⟩ := t
  rcases n with _ | ⟨s, v⟩ <;> cases η <;> rfl
theorem law_reject (x : Fin 205 → Zp) (t : p.LockState K Lb) :
    lockHost k keyed d (.seal (.reject x)) t = .pure (d.2.2.2.2.2.2 x, t) := by
  obtain ⟨_, n, η⟩ := t
  rcases n with _ | ⟨s, v⟩ <;> cases η <;> rfl

theorem law_verdict {s : S} {v : V} (hn : t.named = some (s, v)) (l : Lb) (b : Sent C) :
    lockHost k keyed d (.seal (.verdict l b)) t = .pure ((rowKey k d s v).bind fun y => if ∀ c ∈ t.held, (l, b) ≠
      (c.1, sealMsg d.2.2.2.2 (k.encaps y.1 d.2.2.1) c.1 (if d.2.2.2.1 then c.2.2 else c.2.1)) then
        verdict k d.2.2.2.2 y l b else none, t) := by
  obtain ⟨_, n, η⟩ := t
  obtain rfl : n = some (s, v) := hn
  have e : (Timelock.Call.verdict l b).step η = η := by cases η <;> rfl
  rcases Option.eq_none_or_eq_some (secret (d.2.1 s v).1) with hy | ⟨y, hy⟩ <;>
    simp only [lockHost, lockStep, lockReply, answer, rowKey, e, ite_self, hy, Option.map_some, Option.bind_some,
      Option.getD_some, Option.map_none, Option.bind_none]
theorem law_challenge {s : S} {v : V} (hn : t.named = some (s, v)) (l : Lb) (M₀ M₁ : Word) :
    lockHost k keyed d (.seal (.challenge l M₀ M₁)) t = .pure ((rowKey k d s v).bind fun y => if t.held = none then
      some (sealMsg d.2.2.2.2 (k.encaps y.1 d.2.2.1) l (if d.2.2.2.1 then M₁ else M₀)) else none,
      { t with held := (Timelock.Call.challenge (C := C) l M₀ M₁).step t.held }) := by
  obtain ⟨_, n, η⟩ := t
  obtain rfl : n = some (s, v) := hn
  simp only [lockHost, lockStep, lockReply, answer, rowKey, Option.isSome_some, if_true]
  generalize secret (d.2.1 s v).1 = o
  cases o <;> simp

theorem name_guess (hk : keyed g.2) (h : Mirror g γ t) :
    Kept g γ t (lockStep keyed (.name g.1 g.2 : p.LockCall K Lb C) t) ∧
      (γ.deal g.1 ≠ none → (lockStep keyed (.name g.1 g.2 : p.LockCall K Lb C) t).named = some g) := by
  obtain ⟨_, n, η⟩ := t
  have h' := h
  obtain ⟨a, b, rfl, hsub, hg, hs, h0, ⟨rfl, rfl⟩ | ⟨rfl, rfl, hd⟩⟩ := h
  · by_cases hd : γ.deal g.1 = none
    · rw [name_idle hd]
      exact ⟨.refl h', fun e => absurd hd e⟩
    · rw [name_take hk hd hg h0 hs]
      exact ⟨⟨⟨a, {g}, rfl, hsub, hg, hs, h0, .inr ⟨rfl, rfl, hd⟩⟩, rfl, fun _ => rfl⟩, fun _ => rfl⟩
  · rw [name_named rfl]
    exact ⟨.refl h', fun _ => rfl⟩

variable (keyed) in
/-- What a row shows of its key. -/
def shown (γ : p.State K) (s : S) (v : V) : Option Shown :=
  if keyed v then (γ.deal s).map fun D => (fun i => (d.2.1 s v).1 i * (d.2.1 s v).1 i,
    (rowKey k d s v).map fun y => ((d.2.1 s v).2, y.1.2, pack y.2 - tail205 p (point d.1 s D v 0).2)) else none

theorem keys_lock (h : Mirror g γ t) (s : S) (v : V) (hn : (s, v) = g → γ.deal s ≠ none → t.named = some g) :
    ∃ t', lockHost k keyed d (.keys s v) t = .pure (shown k keyed d γ s v, t') ∧ Kept g γ t t' := by
  obtain ⟨_, n, η⟩ := t
  have h' := h
  obtain ⟨a, b, rfl, hsub, hg, hs, h0, hl⟩ := h
  have hb : b = ∅ ∨ b = {g} := hl.imp (·.2) (·.2.1)
  by_cases hk : keyed v
  · by_cases hd : γ.deal s = none
    · have e : lockStep keyed (.keys s v : p.LockCall K Lb C) ⟨retail γ a b, n, η⟩ = ⟨retail γ a b, n, η⟩ := by
        simp only [lockStep, tail_idle (.inl hd), ite_self]
      refine ⟨_, ?_, .refl h'⟩
      rw [lockHost, e]
      simp only [lockReply, shown, retail, hd, Option.map_none, ite_self]
    · by_cases e : (s, v) = g
      · obtain rfl : n = some g := hn e hd
        subst e
        refine ⟨_, ?_, .refl h'⟩
        simp only [lockHost, lockStep, lockReply, shown, hk, or_true, if_true, and_self, retail]
      · have hout : (s, v) ∉ b := by rcases hb with rfl | rfl <;> simp [e]
        have hne : n ≠ some (s, v) := by
          rcases hl with hl | hl
          · obtain rfl : n = none := hl.1
            simp
          · obtain rfl : n = some g := hl.1
            simp [Ne.symm e]
        have e' : lockStep keyed (.keys s v : p.LockCall K Lb C) ⟨retail γ a b, n, η⟩ =
            ⟨retail γ (insert (s, v) a) b, n, η⟩ := by
          simp only [lockStep, hk, hne, not_true, or_self, if_false, tail_take hd hout h0 (tests_safe hs hb)]
        refine ⟨⟨retail γ (insert (s, v) a) b, n, η⟩, ?_, ⟨insert (s, v) a, b, rfl,
          hsub.trans (Finset.subset_insert _ _), by simp [hg, Ne.symm e], hs, h0, hl⟩, rfl, id⟩
        rw [lockHost, e']
        simp only [lockReply, shown, retail, hk, Finset.mem_insert_self, true_or, and_self, if_true]
  · refine ⟨_, ?_, .refl h'⟩
    simp only [lockHost, lockStep, lockReply, shown, hk, not_false_iff, true_or, if_true, false_and, if_false]

theorem tail_lock (h : Mirror g γ t) {s : S} {v : V} (e : (s, v) ≠ g) : ∃ t',
    lockHost k keyed d (.game (.tail s v)) t = .pure ((γ.deal s).map fun D => (point d.1 s D v 0).2, t') ∧
      Kept g γ t t' ∧ (γ.deal s ≠ none → (s, v) ∈ t'.game.tails) := by
  obtain ⟨_, n, η⟩ := t
  have h' := h
  obtain ⟨a, b, rfl, hsub, hg, hs, h0, hl⟩ := h
  have hb : b = ∅ ∨ b = {g} := hl.imp (·.2) (·.2.1)
  by_cases hd : γ.deal s = none
  · refine ⟨_, ?_, .refl h', fun e => absurd hd e⟩
    simp only [lockHost, lockStep, lockReply, tail_idle (.inl hd), reply]
    simp only [retail, hd, Option.bind_none, Option.map_none]
  · have hout : (s, v) ∉ b := by rcases hb with rfl | rfl <;> simp [e]
    refine ⟨⟨retail γ (insert (s, v) a) b, n, η⟩, ?_, ⟨⟨insert (s, v) a, b, rfl,
      hsub.trans (Finset.subset_insert _ _), by simp [hg, Ne.symm e], hs, h0, hl⟩, rfl, id⟩,
      fun _ => mem_insert_self _ _⟩
    simp only [lockHost, lockStep, lockReply, tail_take hd hout h0 (tests_safe hs hb), reply]
    simp only [retail, mem_insert_self, if_true]
    cases γ.deal s <;> rfl

theorem law_askOn (hk : keyed g.2) (h : Mirror g γ t) (s : S) (v : V) (x : p.LockCall K Lb C) : ∃ t',
    lawWith (lockHost k keyed d) (askOn g s v x) t = lockHost k keyed d x t' ∧ Kept g γ t t' ∧
      ((s, v) = g → γ.deal s ≠ none → t'.named = some g) := by
  by_cases e : (s, v) = g
  · subst e
    obtain ⟨h1, h2⟩ := name_guess (C := C) hk h
    refine ⟨_, ?_, h1, fun _ => h2⟩
    simp only [askOn, if_true]
    rw [lawWith_seq, law_ask, lockHost, PMF.pure_bind, law_ask]
  · exact ⟨t, by simp only [askOn, e, if_false, law_ask], .refl h, fun e' => absurd e' e⟩

theorem law_keys (hk : keyed g.2) (h : Mirror g γ t) (s : S) (v : V) : ∃ t',
    lawWith (lockHost k keyed d) (askOn g s v (.keys s v)) t = .pure (shown k keyed d γ s v, t') ∧ Kept g γ t t' := by
  obtain ⟨t₁, e₁, k₁, n₁⟩ := law_askOn k d hk h s v (.keys s v)
  obtain ⟨t₂, e₂, k₂⟩ := keys_lock k (keyed := keyed) d k₁.1 s v n₁
  exact ⟨t₂, e₁.trans e₂, k₁.trans k₂⟩

theorem law_sealOn (hk : keyed g.2) (h : Mirror g γ t) {s : S} {v : V} (hv : keyed v) (hd : γ.deal s ≠ none)
    (m : Word) (l : Lb) (M : Word) : ∃ t', lawWith (lockHost k keyed d) (sealOn k g s v m l M) t =
      .pure ((rowKey k d s v).map fun y => sealMsg d.2.2.2.2 (k.encaps y.1 m) l M, t') ∧ Kept g γ t t' := by
  obtain ⟨t', e, kp⟩ := law_keys k d hk h s v
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hd
  refine ⟨t', ?_, kp⟩
  unfold sealOn
  rw [lawWith_seq, e, PMF.pure_bind]
  simp only [shown, hv, if_true, hD, Option.map_some, Option.bind_some, rowKey]
  cases secret (d.2.1 s v).1 with
  | none => rfl
  | some y =>
    simp only [Option.map_some]
    rw [lawWith_seq, law_ask, law_tag, PMF.pure_bind, lawWith_seq, law_ask, law_mask, PMF.pure_bind]
    rfl

theorem law_judge (h : Mirror g γ t) {s : S} {v : V} (e : (s, v) ≠ g) (hv : keyed v) (hd : γ.deal s ≠ none)
    (z : (Fin 205 → Zp) → Word) (l : Lb) (b : Sent C) : ∃ t', lawWith (lockHost k keyed d) (judge k z s v l b) t =
      .pure ((rowKey k d s v).bind fun y => verdict k (d.2.2.2.2.1, d.2.2.2.2.2.1, z) y l b, t') ∧ Kept g γ t t' := by
  obtain ⟨t₁, e₁, k₁⟩ := keys_lock k (keyed := keyed) d h s v fun e' => absurd e' e
  obtain ⟨t₂, e₂, k₂, -⟩ := tail_lock k (keyed := keyed) d k₁.1 e
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hd
  refine ⟨t₂, ?_, k₁.trans k₂⟩
  unfold judge
  rw [lawWith_seq, law_ask, e₁, PMF.pure_bind, lawWith_seq, law_ask, e₂, PMF.pure_bind]
  simp only [shown, hv, if_true, hD, Option.map_some, Option.bind_some, rowKey]
  cases hy : secret (d.2.1 s v).1 with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_some, Timelock.Kem.keyOf]
    rw [lawWith_seq, law_ask, law_mask, PMF.pure_bind, lawWith_seq, law_ask, law_tag, PMF.pure_bind]
    simp only [sub_add_cancel, unpack_pack (secret_range _ y hy 0)]
    rfl

/-- A call that neither shows nor tests, taken in both games. -/
theorem plain_lock (h : Mirror g γ t) {y : p.Call K} (hy : Plain y) (hs' : Safe (move γ y) g.1 g.2 true) : ∃ t',
    lockHost k keyed d (.game y) t = .pure (reply (move γ y) true d.1 y, t') ∧ Kept g (move γ y) t t' := by
  obtain ⟨_, n, η⟩ := t
  obtain ⟨a, b, rfl, hsub, hg, hs, h0, hl⟩ := h
  have hb : b = ∅ ∨ b = {g} := hl.imp (·.2) (·.2.1)
  have hm := move_plain γ hy
  have e1 : ∀ t : p.LockState K Lb, lockStep keyed (.game y : p.LockCall K Lb C) t =
      { t with game := step t.game Safe y } := fun t => by cases y <;> first | exact hy.elim | rfl
  have e2 : ∀ t : p.LockState K Lb, lockReply k keyed d t (.game y) = reply t.game true d.1 y := fun t => by
    cases y <;> first | exact hy.elim | rfl
  have e3 : step (retail γ a b) Safe y = retail (move γ y) a b := by
    rw [step_take _ _ (by rw [move_retail _ _ _ hy]; exact hm.2.2.trans h0)
      (by rw [move_retail _ _ _ hy]; exact tests_safe hs' hb), move_retail _ _ _ hy]
  refine ⟨⟨retail (move γ y) a b, n, η⟩, ?_, ⟨a, b, rfl, hm.1 ▸ hsub, hg, hs', hm.2.2.trans h0,
    hl.imp id fun e => ⟨e.1, e.2.1, move_deal_ne _ _ e.2.2⟩⟩, rfl, id⟩
  rw [lockHost, e1, e2]
  simp only [e3, reply_retail _ a b d.1 hy]
end Seed.Setup.Many
