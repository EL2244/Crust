import Freshet.Proof.Views.HideDefs
/-! # Two locks: the step with lock calls is the game's step

When the known and free parts of the dealt views are fixed, answering each lock call as the game would (`toPtA`) turns
`stepL` into `step1`, for every move but a deal (`stepL_via`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The game's calls for the lock calls, with the known and free parts fixed. -/
def toPtA (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) : (c : LC St) → O St c.Reply
  | .pt z => call z
  | .deal .. => pure ()
  | .rowVal v second α i => pure (match φs v with | some φ => lockFun second α (St.x i) φ | none => 0)
  | .keyVal v α => pure (match φs v with | some φ => fstFun α 0 φ | none => 0)
  | .named v α (.tag b j) dig i => call (Point.g (.tag dig b i j (elemAt ψs φs v b α (St.x j) i)))
  | .named v α .check dig i => call (Point.g (.check dig i (elemAt ψs φs v false α 0 i)))
  | .named v α .key dig i => call (Point.g (.key dig i (elemAt ψs φs v true α 0 i)))
  | .named v α .pad dig i => call (Point.g (.pad dig i (elemAt ψs φs v true α 0 i)))
  | .preFull .. => pure ()
  | .adv z => call (Point.g z)

/-- The game's locks, from the known and free parts. -/
def fullLocks (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (v : ℕ) : Option (Fin 4 → St.F → St.F → St.F) :=
  match ψs v, φs v with
  | some ψ, some φ => some (fullP ψ φ)
  | _, _ => none
/-- The game's state, from the step's state and the two parts. -/
def absS (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (s : State St) : State St :=
  { s with locks := fullLocks ψs φs }
/-- The step's state keeps the known part of each dealt view, and the two parts are dealt together. -/
def LocksInv (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (s : State St) : Prop :=
  ∀ v, (s.locks v = none ∧ ψs v = none ∧ φs v = none) ∨
    ∃ ψ φ, s.locks v = some (knownP ψ) ∧ ψs v = some ψ ∧ φs v = some φ

@[simp] theorem absS_keys (ψs φs) (s : State St) : (absS ψs φs s).keys = s.keys := rfl
@[simp] theorem absS_nonces (ψs φs) (s : State St) : (absS ψs φs s).nonces = s.nonces := rfl
@[simp] theorem absS_tabs (ψs φs) (s : State St) : (absS ψs φs s).tabs = s.tabs := rfl
@[simp] theorem absS_v1 (ψs φs) (s : State St) : (absS ψs φs s).v1 = s.v1 := rfl
@[simp] theorem absS_v3 (ψs φs) (s : State St) : (absS ψs φs s).v3 = s.v3 := rfl
@[simp] theorem absS_locks (ψs φs) (s : State St) : (absS ψs φs s).locks = fullLocks ψs φs := rfl
theorem absS_with_keys (ψs φs) (s : State St) (k) : absS ψs φs { s with keys := k } = { absS ψs φs s with keys := k } := rfl
theorem absS_with_nonces (ψs φs) (s : State St) (k) : absS ψs φs { s with nonces := k } = { absS ψs φs s with nonces := k } := rfl
theorem absS_with_tabs (ψs φs) (s : State St) (k) : absS ψs φs { s with tabs := k } = { absS ψs φs s with tabs := k } := rfl
theorem absS_with_v1 (ψs φs) (s : State St) (k) : absS ψs φs { s with v1 := k } = { absS ψs φs s with v1 := k } := rfl
theorem absS_with_v3 (ψs φs) (s : State St) (k) : absS ψs φs { s with v3 := k } = { absS ψs φs s with v3 := k } := rfl

theorem keyPoly_congr {Φ Φ' : St.F → St.F → St.F} (h : ∀ b, Φ 0 b = Φ' 0 b) : keyPoly Φ = keyPoly Φ' := by
  unfold keyPoly; simp only [h]

theorem locks_cases {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)} {s : State St} (hI : LocksInv ψs φs s) (v : ℕ) :
    (s.locks v = none ∧ fullLocks ψs φs v = none) ∨
      ∃ ψ φ, s.locks v = some (knownP ψ) ∧ ψs v = some ψ ∧ φs v = some φ ∧ fullLocks ψs φs v = some (fullP ψ φ) := by
  rcases hI v with ⟨h1, h2, h3⟩ | ⟨ψ, φ, h1, h2, h3⟩
  · exact Or.inl ⟨h1, by simp [fullLocks, h2]⟩
  · exact Or.inr ⟨ψ, φ, h1, h2, h3, by simp [fullLocks, h2, h3]⟩

theorem via_digest_gen {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : Bytes → Prog Q R Out)
    (h : (x : Q) → Prog Q' R' (R x)) (k : PK) (m : Bytes) :
    (digest f k m).via h = digest (fun x => (f x).via h) k m := by simp [digest]
theorem via_challengeOf_gen {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : Bytes → Prog Q R Out)
    (h : (x : Q) → Prog Q' R' (R x)) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf f mu w1).via h = challengeOf (fun x => (f x).via h) mu w1 := by simp [challengeOf]
theorem lH_via (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) :
    (fun x => (lH (St := St) x).via (toPtA ψs φs)) = hashH := by funext x; simp [lH, toPtA, hashH]
theorem keyFrom_eq (ψ : Known St) (φ : Free St) (α : Fin 2 → St.F) :
    keyFrom (knownP ψ) α (fstFun α 0 φ) = keyPoly (firstLock (fullP ψ φ) α) :=
  keyPoly_congr fun b => by rw [firstLock_full]

theorem touchL_via (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig)
    (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (hI : LocksInv ψs φs s) :
    (touchL a s i v M dig).via (toPtA ψs φs) = touch a (absS ψs φs s) i v M dig := by
  rcases locks_cases hI v with ⟨h1, h2⟩ | ⟨ψ, φ, h1, h2, h3, h4⟩
  · simp [touchL, touch, h1, h2]
  · unfold touchL touch
    simp only [h1, absS_locks, h4, absS_keys, absS_tabs]
    rcases hk : s.keys (v / St.L) with _ | k
    · simp
    · rcases ht : (s.tabs i (v / St.L)).bind fun t => entAt t.2 v with _ | ⟨n, w1⟩
      · simp
      · simp only [via_bind, via_call, via_pure, lG, toPtA, h3, hashG, pure_bind, via_digest_gen, via_challengeOf_gen,
          lH_via]
        refine congrArg (fun f => call (Point.g (GIn.mult dig)) >>= f) (funext fun α => ?_)
        rw [keyFrom_eq]

theorem passesL_via (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (ψs : ℕ → Option (Known St))
    (φs : ℕ → Option (Free St)) :
    (passesL s v M dig φ listed chks).via (toPtA ψs φs) = passes (absS ψs φs s) v M dig φ listed chks := by
  simp only [passesL, passes, toPtA, hashG, via_bind, via_each, via_call, via_pure, absS_v1]

/-- **The step with lock calls is the game's step**, for every move but a deal. -/
theorem stepL_via (a : Rho × Mat) (x : Move St) (hx : ∀ v ψ, x ≠ .deal v ψ) (s : State St)
    (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (hI : LocksInv ψs φs s) :
    (fun r => (r.1, absS ψs φs r.2)) <$> (stepL St a x s).via (toPtA ψs φs) = step1 St a x (absS ψs φs s) := by
  cases x with
  | hash y => simp [stepL, step1, step, extra, lH, toPtA, hashH]
  | oracle z => simp [stepL, step1, step, extra, toPtA, hashG]
  | key κ r o =>
    by_cases h : κ < St.U ∧ s.keys κ = none
    · simp only [stepL, step1, step, extra, absS_keys, h, and_self, if_true]
      simp [absS_with_keys]
    · simp only [stepL, step1, step, extra, absS_keys, h, if_false]
      simp
  | table κ g =>
    by_cases h : (s.keys κ).isSome ∧ ∀ n, s.nonces κ n = none
    · simp only [stepL, step1, step, extra, absS_keys, absS_nonces, h, and_self, if_true]
      simp [absS_with_nonces]
    · simp only [stepL, step1, step, extra, absS_keys, absS_nonces, h, if_false]
      simp
  | entry i κ ex w =>
    by_cases h : i ∉ St.C ∧ (s.nonces κ 0).isSome ∧ s.tabs i κ = none ∧ Rising (w κ)
    · simp only [stepL, step1, step, extra, absS_tabs, absS_nonces, h, and_self, if_true]
      simp [lG, toPtA, hashG, absS_with_tabs]
    · simp only [stepL, step1, step, extra, absS_tabs, absS_nonces, h, if_false]
      simp
  | deal v ψ => exact absurd rfl (hx v ψ)
  | notarize i v M =>
    rcases locks_cases hI v with ⟨h1, h2⟩ | ⟨ψ, φ, h1, h2, h3, h4⟩
    · simp [stepL, step1, step, extra, h1, h2]
    · rcases ht : s.tabs i (v / St.L) with _ | ⟨tb, ent⟩
      · simp [stepL, step1, step, extra, h1, h4, ht]
      · by_cases hc : i ∉ St.C ∧ St.view M = v ∧ s.v1 i v = none ∧ (entAt ent v).isSome
        · have hI' : ∀ w, LocksInv ψs φs { s with v1 := w } := fun w => hI
          simp only [stepL, step1, step, extra, h1, h4, ht, absS_locks, absS_tabs, absS_v1, hc, not_false_eq_true,
            and_self, if_true, via_bind, via_call, via_pure, via_each, via_ite, toPtA, lG, h2, h3, ite_self,
            touchL_via _ _ _ _ _ _ _ _ (hI' _), LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
            elemAt_some h2 h3, elemOf, ptOf, lockFun, Bool.false_eq_true, Bool.false_eq_true, if_false, ← firstLock_full, update_self, absS_with_v1]
          simp only [_root_.map_bind, map_pure, apply_ite (fun p => Functor.map _ p), notarizers, absS_keys, absS_nonces,
            absS_v3, hashG]
          congr 1; funext dig; congr 1; funext α
          have eA : ∀ (b : Bool) (a : St.F), elemAt ψs φs v b α a i = elemOf ψ φ b α a i := fun b a => elemAt_some h2 h3 b α a i
          congr 1
          · congr 1; funext j; rw [eA]; rfl
          funext tags
          congr 1
          · rw [eA]; rfl
          funext chk
          split_ifs <;> simp [absS]
        · simp [stepL, step1, step, extra, h1, h4, ht, hc]
  | finalize i v M φc listed chks =>
    rcases locks_cases hI v with ⟨h1, h2⟩ | ⟨ψ, φ, h1, h2, h3, h4⟩
    · simp [stepL, step1, step, extra, h1, h2]
    · rcases hk : s.keys (v / St.L) with _ | k
      · simp [stepL, step1, step, extra, h1, h4, hk]
      · rcases ht : s.tabs i (v / St.L) with _ | ⟨tb, ent⟩
        · simp [stepL, step1, step, extra, h1, h4, hk, ht]
        · rcases he : entAt ent v with _ | ⟨n, w1⟩
          · simp [stepL, step1, step, extra, h1, h4, hk, ht, he]
          · rcases hn : s.nonces (v / St.L) n with _ | ⟨ny, ng, ncoins⟩
            · simp [stepL, step1, step, extra, h1, h4, hk, ht, he, hn]
            · by_cases hc : i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none
              · simp only [stepL, step1, step, extra, h1, h4, hk, ht, he, hn, absS_locks, absS_keys, absS_nonces,
                  absS_tabs, absS_v3, hc, not_false_eq_true, and_self, if_true, via_bind, via_call, via_pure, via_each,
                  via_ite, toPtA, lG, h2, h3, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, passesL_via,
                  via_digest_gen, via_challengeOf_gen, lH_via, elemAt_some h2 h3, elemOf, ptOf, lockFun, Bool.false_eq_true, if_true, ← second_full,
                  _root_.map_bind, hashG]
                congr 1; funext dig; congr 1; funext ok
                have eA : ∀ (b : Bool) (a : St.F), elemAt ψs φs v b 0 a i = elemOf ψ φ b 0 a i :=
                  fun b a => elemAt_some h2 h3 b 0 a i
                split_ifs
                · simp only [_root_.map_bind, map_pure, _root_.bind_pure, absS_v1]
                  congr 1; funext salt; congr 1; funext mu; congr 1; funext cc
                  congr 1
                  · congr 1; funext j; rw [eA]; rfl
                  funext tags
                  congr 1
                  · rw [eA]; rfl
                  funext check
                  congr 1
                  · rw [eA]; rfl
                  all_goals (try (funext pad; simp [absS]))
                · simp [absS]
              · simp [stepL, step1, step, extra, h1, h4, hk, ht, he, hn, hc]
end Freshet.Views
