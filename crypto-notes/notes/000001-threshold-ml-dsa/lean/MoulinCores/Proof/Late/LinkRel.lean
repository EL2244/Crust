import MoulinCores.Proof.Late.Steps

/-! # The vault and its cells: the relation, and the calls that only read -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {key : Key}

/-- A block of the vault as the value of its cell. -/
def coreVal (c : Core p) : Val p := { core := (c.residue, c.coins) }
/-- The blocks of an attempt in the vault. -/
def kept (s : Pub p) (V : Vault p) (a : Name) : p.Slot → Val p := fun b => coreVal (V.cores ((s.seen.plan a).born b, b))

/-- The table holds the secrets of the vault, and no cell of a name that was not drawn. -/
structure Link (key : Key) (s : Pub p) (V : Vault p) (T : Cells p) : Prop where
  sound : s.Sound
  nonce : ∀ n r, s.seen.covers n = some r → T (.x n) = some { x := (V.nonces n).x } ∧
    V.nonces n = ⟨r, (V.nonces n).x, (fun i => (cross (V.nonces n).x key.2.1 i : Short)) - ∑ U, r.known U - r.reply⟩
  noNonce : ∀ n, s.seen.covers n = none → T (.x n) = none
  kit : ∀ κ kn, s.seen.pools κ = some kn → T (.hid κ) = some { f := (V.kits κ).hidden } ∧
    T (.coin κ) = some { n := (V.kits κ).coin } ∧ (V.kits κ).known = kn
  noKit : ∀ κ, s.seen.pools κ = none → T (.hid κ) = none ∧ T (.coin κ) = none
  core : ∀ b v, s.seen.births b = some v → T (.core b v) = some (coreVal (V.cores b)) ∧ (V.cores b).named = v
  noCore : ∀ b v, s.seen.births b = none → T (.core b v) = none
  plan : ∀ a, s.seen.plans a ≠ none → (V.tries a).plan = s.seen.plan a ∧ (V.tries a).entered = s.seen.entered a ∧
    T (.dit a) = some { w := (V.tries a).dither }
  noPlan : ∀ a, s.seen.plans a = none → T (.dit a) = none
  noNoise : ∀ a, s.seen.plans a = none ∨ s.seen.entered a ≠ (s.seen.plan a).honest → ∀ π u x Ω, T (.noi a π u x Ω) = none
  terms : ∀ a, s.seen.plans a ≠ none → s.seen.entered a ≠ (s.seen.plan a).honest → (V.tries a).terms = s.seen.error a
  noise : ∀ a, s.seen.plans a ≠ none → s.seen.entered a = (s.seen.plan a).honest →
    T (s.noiseCell a (V.nonces (s.seen.plan a).nonce).x (V.tries a).dither (kept s V a)) = some { y := (V.tries a).noise }
  round : ∀ a, s.seen.turn a ≠ none → (V.tries a).point = (fun i => Pub.residue (kept s V a) i + 16 * p.moved (s.grid a).1 i) ∧
    (V.tries a).arc = (V.tries a).dither + s.gap a (kept s V a)

/-- The relation of the simulation. -/
def Linked (key : Key) (u : Seen p × Vault p) (t : Pub p × Cells p) : Prop := u.1 = t.1.seen ∧ Link key t.1 u.2 t.2
/-- What one allowed call must show. -/
def LinkStep (N : Counts) (key : Key) (x : Ask p) (s : Pub p) (V : Vault p) (T : Cells p) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Linked key r.2 r'.2) 1 0 (flat N key x (s.seen, V)) (onCells N key false atBirth atLastEntry x (s, T))

theorem link_start : Link key ({} : Pub p) {} fun _ => none := by
  refine ⟨Pub.sound_start, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem flat_allowed {x : Ask p} {s : Seen p} (V : Vault p) (al : s.Allows N x) :
    flat N key x (s, V) = (flatAnswer key s x V).map fun r => (r.1, s.note x r.1, r.2) := by
  simp only [flat, if_pos al]; rfl

/-- A call that draws nothing and changes no secret. -/
theorem quiet {x : Ask p} {s : Pub p} {V : Vault p} {T : Cells p} (al : s.seen.Allows N x) (r : x.Reply)
    (pre : atBirth x s = pure ()) (post : atLastEntry x (s.note x r) = pure ())
    (body : lawWith (ro (Cell.law key)) (s.body key false x) T = .pure (r, T)) (ans : flatAnswer key s.seen x V = .pure (r, V))
    (h : Link key (s.note x r) V T) : LinkStep N key x s V T := by
  unfold LinkStep
  rw [flat_allowed V al, ans, PMF.pure_map, onCells_allowed N key _ _ _ T al, pre, show lawWith _ (pure ()) T = .pure ((), T) from rfl,
    PMF.pure_bind, body, PMF.pure_bind, post, show lawWith _ (pure ()) T = .pure ((), T) from rfl, PMF.pure_map]
  exact Coupled.pure ⟨rfl, rfl, h⟩

namespace Link
variable {s : Pub p} {V : Vault p} {T : Cells p} (h : Link key s V T)
include h
theorem block {b : Block p} (hb : s.seen.births b ≠ none) :
    T (s.blockCell b) = some (coreVal (V.cores b)) ∧ (V.cores b).named = (s.seen.births b).getD default := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hb
  rw [Pub.blockCell, hv]; exact h.core b v hv
theorem coreCell {a : Name} (ha : s.seen.plans a ≠ none) (b : p.Slot) : T (s.coreCell a b) = some (kept s V a b) :=
  (h.block ((h.sound.planned a ha).2.1 b)).1
theorem cores {a : Name} (ha : s.seen.plans a ≠ none) (S : Finset p.Slot) :
    lawWith (ro (Cell.law key)) (s.cores a S) T = .pure (fun b => if b ∈ S then kept s V a b else {}, T) := by
  rw [Pub.cores, readAll_drawn _ _ _ _ _ fun b _ => by rw [h.coreCell ha]; simp]
  simp only [h.coreCell ha, Option.getD_some]
theorem cores_univ {a : Name} (ha : s.seen.plans a ≠ none) :
    lawWith (ro (Cell.law key)) (s.cores a univ) T = .pure (kept s V a, T) := by
  rw [h.cores ha]; simp only [mem_univ, if_true]
theorem xCell {a : Name} (ha : s.seen.plans a ≠ none) : T (s.xCell a) = some { x := (V.nonces (s.seen.plan a).nonce).x } ∧
    s.nonce key a (V.nonces (s.seen.plan a).nonce).x = V.nonces (s.seen.plan a).nonce := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (h.sound.planned a ha).1
  refine ⟨(h.nonce _ r hr).1, ((h.nonce _ r hr).2.trans ?_).symm⟩
  simp only [Pub.nonce, Seen.cover, hr, Option.getD_some]
theorem kitCells {κ : Name} (hκ : s.seen.pools κ ≠ none) : T (.hid κ) = some { f := (V.kits κ).hidden } ∧
    T (.coin κ) = some { n := (V.kits κ).coin } ∧ (V.kits κ).known = s.known κ := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hκ
  rw [Pub.known, hr]; exact h.kit κ r hr
theorem arc {a : Name} (ha : s.seen.turn a ≠ none) :
    lawWith (ro (Cell.law key)) (s.arc a false) T = .pure ((V.tries a).arc, T) := by
  have pl := h.sound.plan_of_turn ha
  rw [Pub.arc, lawWith_seq, h.cores_univ pl, PMF.pure_bind, lawWith_map, cell_some key (h.plan a pl).2.2, PMF.pure_map,
    (h.round a ha).2]
theorem dither {a : Name} (ha : s.seen.plans a ≠ none) (cs) :
    lawWith (ro (Cell.law key)) (s.dither a cs false) T = .pure ((V.tries a).dither, T) := by
  rw [Pub.dither, lawWith_map, cell_some key (h.plan a ha).2.2, PMF.pure_map]
theorem low {a : Name} (ha : s.seen.turn a ≠ none) (c : Chal) : s.low key a (kept s V a) c = V.low key a c := by
  rw [Pub.low, Vault.low, (h.round a ha).1]
theorem masked {a : Name} (ha : s.seen.plans a ≠ none) {v : View} (hκ : s.seen.pools v.kit ≠ none) :
    lawWith (ro (Cell.law key)) (s.masked key a v) T = .pure (V.masked key a v, T) := by
  rw [Pub.masked, lawWith_seq, cell_some key (h.xCell ha).1, PMF.pure_bind, lawWith_seq, cell_some key (h.kitCells hκ).1,
    PMF.pure_bind, Vault.masked, Kit.mask, (h.kitCells hκ).2.2, (h.plan a ha).1, Pub.stat, (h.xCell ha).2]
  rfl

theorem stepKey (hk : KeyTest key.2.1) : LinkStep N key .key s V T :=
  quiet (x := .key) trivial (some key.pub) rfl rfl rfl (by simp only [flatAnswer, Vault.answer, if_pos hk]; rfl)
    { h with sound := h.sound.note (N := N) (x := .key) trivial (some key.pub) }
theorem stepSpoilBlock {b} (al : s.seen.Allows N (.spoilBlock b)) : LinkStep N key (.spoilBlock b) s V T :=
  quiet al ((V.cores b).residue, (V.cores b).coins) rfl rfl
    (by rw [Pub.body, lawWith_map, cell_some key (h.block al.1).1, PMF.pure_map]; rfl) rfl
    { h with sound := h.sound.note al _ }
theorem stepSpoilDither {a} (al : s.seen.Allows N (.spoilDither a)) : LinkStep N key (.spoilDither a) s V T :=
  quiet al (V.tries a).dither rfl rfl (by rw [Pub.body, lawWith_map, cell_some key (h.plan a al.1).2.2, PMF.pure_map]) rfl
    { h with sound := h.sound.note al _ }
theorem stepTop {a S} (al : s.seen.Allows N (.top a S)) : LinkStep N key (.top a S) s V T :=
  quiet al (onSlots S (V.tries a).arc) rfl rfl (by rw [Pub.body, lawWith_map, h.arc al.1, PMF.pure_map]) rfl
    { h with sound := h.sound.note al _ }
theorem stepSettle {a m} (al : s.seen.Allows N (.settle a m)) : LinkStep N key (.settle a m) s V T :=
  quiet al (V.tries a).arc rfl rfl (by rw [Pub.body, h.arc al.1.1]) rfl { h with sound := h.sound.note al _ }
theorem stepLow {a S c} (al : s.seen.Allows N (.low a S c)) : LinkStep N key (.low a S c) s V T := by
  refine quiet al (onSlots S (V.low key a c)) rfl rfl ?_ rfl { h with sound := h.sound.note al _ }
  rw [Pub.body, lawWith_map, h.cores (h.sound.plan_of_turn al.1.1), PMF.pure_map, ← h.low al.1.1]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
  simp only [onSlots, Pub.low, Pub.residue, Pi.sub_apply]
  split_ifs <;> rfl
theorem stepMask {a v} (al : s.seen.Allows N (.mask a v)) : LinkStep N key (.mask a v) s V T :=
  quiet al (V.masked key a v) rfl rfl (by rw [Pub.body, Pub.newMask, h.masked (h.sound.plan_of_turn al.1.1) al.2.2.1]) rfl
    { h with sound := h.sound.note al _ }
theorem stepCheck {a v} (al : s.seen.Allows N (.check a v)) : LinkStep N key (.check a v) s V T := by
  have t := (h.sound.begun a (h.sound.settled a al.1)).1
  have pl := h.sound.plan_of_turn t
  refine quiet al _ rfl rfl ?_ rfl { h with sound := h.sound.note al (False, none) }
  rw [Pub.body, lawWith_seq, h.arc t, PMF.pure_bind, lawWith_seq, h.cores_univ pl, PMF.pure_bind, lawWith_seq, h.dither pl,
    PMF.pure_bind, h.low t]
  rfl
theorem stepTruth {a v} (al : s.seen.Allows N (.truth a v)) : LinkStep N key (.truth a v) s V T := by
  have t := (h.sound.begun a (h.sound.settled a al.1.1)).1
  have pl := h.sound.plan_of_turn t
  obtain ⟨D, hD⟩ := al.2
  have hκ := h.sound.spent _ (h.sound.masks _ _ _ _ hD).1
  refine quiet al (v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal ∧ v.mask = V.masked key a v) rfl rfl ?_ rfl ?_
  · rw [Pub.body, lawWith_seq, h.arc t, PMF.pure_bind, lawWith_seq, h.cores_univ pl, PMF.pure_bind, lawWith_seq, Pub.trueMask,
      lawWith_map, h.masked pl hκ, PMF.pure_map, PMF.pure_bind, h.low t]
    rfl
  · generalize (v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal ∧ v.mask = V.masked key a v) = r
    have so := h.sound.note al r
    by_cases e : r
    · have e : s.note (.truth a v) r = { s with seen := { s.seen with agreed := update s.seen.agreed a (some v) } } := by
        simp [Pub.note, Seen.note, e]
      rw [e] at so ⊢
      exact { h with sound := so }
    · have e : s.note (.truth a v) r = s := by simp [Pub.note, Seen.note, e]
      rwa [e]
theorem stepVerdict {a v} (al : s.seen.Allows N (.verdict a v)) : LinkStep N key (.verdict a v) s V T := by
  obtain ⟨r, D, hD⟩ := h.sound.agreed a v al.1
  have t := (h.sound.begun a (h.sound.settled a r.1)).1
  have pl := h.sound.plan_of_turn t
  have hκ := h.kitCells (h.sound.spent _ (h.sound.masks _ _ _ _ hD).1)
  refine quiet al _ rfl rfl ?_ rfl { h with sound := h.sound.note al none }
  rw [Pub.body, lawWith_seq, cell_some key (h.xCell pl).1, PMF.pure_bind, lawWith_seq, cell_some key hκ.2.1, PMF.pure_bind,
    lawWith_seq, Pub.hidden, lawWith_map, cell_some key hκ.1, PMF.pure_map, PMF.pure_bind, ← hκ.2.2]
  show lawWith _ (if (V.kits v.kit).Passes p.k v.mask then _ else _) T = _
  split_ifs
  · rw [lawWith_seq, h.cores_univ pl, PMF.pure_bind, lawWith_seq, h.dither pl, PMF.pure_bind, lawWith_seq,
      cell_some key (h.noise a pl (h.sound.rounded a t).1), PMF.pure_bind]
    rfl
  · rfl
end Link

end MoulinCores.Late
