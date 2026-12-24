import Refine.Rime.Proof.GameSteps
import Refine.Rime.Statement.Gated.Game
/-! # Bound sessions: the model's steps as expressions, with the stores and notes that they leave -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Finset Common
open Rime.Masked (Values Wraps)
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β δ : Type} (O : Oracles φ κ) (a : Held (G φ κ)) (v : δ)

/-- A program of a signer at fixed functions. -/
def acting (z : BoundSessions.Masked.Z ρ (φ.world κ) α) : α := value (oracle O) v (z.via ((holding a).answer (T := T φ κ)))
theorem acting_pure (x : α) : acting O a v (pure x) = x := rfl
theorem acting_bind (z : BoundSessions.Masked.Z ρ (φ.world κ) α) (f : α → BoundSessions.Masked.Z ρ (φ.world κ) β) :
    acting O a v (z >>= f) = acting O a v (f (acting O a v z)) := by simp only [acting, value_via, value_bind]
theorem acting_map (f : α → β) (z : BoundSessions.Masked.Z ρ (φ.world κ) α) : acting O a v (f <$> z) = f (acting O a v z) :=
  acting_bind O a v z _
theorem acting_each (n : ℕ) (f : Fin n → BoundSessions.Masked.Z ρ (φ.world κ) α) :
    acting O a v (each n f) = fun i => acting O a v (f i) := by simp only [acting, value_via, value_each]
theorem acting_ite (p : Prop) [Decidable p] (x y : BoundSessions.Masked.Z ρ (φ.world κ) α) :
    acting O a v (if p then x else y) = if p then acting O a v x else acting O a v y := by split <;> rfl
theorem acting_sample (p : PMF δ) : acting O a v (sample p) = v := dif_pos rfl
theorem acting_H (y) : acting O a v (BoundSessions.Masked.H y) = hs O y := rfl
theorem acting_fips (y) : acting O a v (BoundSessions.Masked.fips y) = fipsAt O y := rfl
variable (g : Group (G φ κ)) (st : Store φ κ)
theorem step_eq (y : Req φ κ) :
    step O g a v y st = acting O a v (BoundSessions.Masked.step g a.toShare BoundSessions.Model.free y st) := rfl

/-! ## Offer and Commit -/
def stampedAt (hd : Dig) (salt : Key) (S : SignerSet (G φ κ)) (hds : Fin ρ.n → Dig) (f : Seed) : Values ρ :=
  valuesOf O g a (hs O (.token g.gid a.i hd (⟨salt, S, (hds ·)⟩, f)))
theorem step_offer (f : Seed) : step O g a f .offer st =
    (some (Tie.hs O (.handle f)), { st with offered := update st.offered (Tie.hs O (.handle f)) true }, [.offer]) := by
  simp only [step_eq, BoundSessions.Masked.step, BoundSessions.Model.free, if_true, BoundSessions.Masked.offer, acting_bind]
  rw [acting_sample]; rfl
theorem step_commit (f : Seed) (hd : Dig) (salt : Key) (S hds) : step O g a f (.commit hd salt S hds) st =
    if st.offered hd ∧ a.i ∈ S.1 ∧ hds a.i = hd then let x := stampedAt O a g hd salt S hds f
      if ∀ k, (x.nonce k).isSome then
        (some (x.commit, paddedAt g x, Tie.hs O (.handle f)),
          ⟨update (update st.offered hd false) (Tie.hs O (.handle f)) true, update st.committed hd (some (x, S, hds)), st.revealed⟩,
          [.offer, .commit])
      else (none, { st with offered := update st.offered hd false }, [.commit])
    else (none, st, []) := by
  have e : acting O a f (BoundSessions.Masked.values g a.toShare hd (⟨salt, S, (hds ·)⟩, f)) = stampedAt O a g hd salt S hds f := by
    simp only [BoundSessions.Masked.values, acting_bind, acting_each, acting_map, acting_pure]; rfl
  simp only [step_eq, BoundSessions.Masked.step, BoundSessions.Model.free, and_true]
  rw [acting_ite, acting_bind, acting_sample, acting_bind, e, acting_ite, acting_bind]; rfl

/-! ## Reveal -/
/-- The tag and the gate under the key shared with j, at the counter c. -/
def passAt (j : Fin ρ.n) (c : ℕ) (lab : Dig) : B 80 := (φ.F (a.pairKeys j) 4 c lab).cut 0 80
def passes (S : SignerSet (G φ κ)) (c : Fin ρ.n → ℕ) (lab : Dig) (j : Fin ρ.n) : B 80 :=
  if j ∈ S.1.erase a.i then passAt a j (c j) lab else 0
theorem acting_tags (S : SignerSet (G φ κ)) (c : Fin ρ.n → ℕ) (lab : Dig) :
    acting O a v (BoundSessions.Masked.tags BoundSessions.Masked.pair a.i S c lab) = passes a S c lab := by
  have use (j u) : acting O a v (BoundSessions.Masked.pair j u) = φ.F.use (a.pairKeys j) u := rfl
  funext j
  simp only [BoundSessions.Masked.tags, BoundSessions.Masked.tag, acting_each, acting_ite, acting_bind, acting_map, acting_pure, use,
    passes, passAt]
  split
  swap; · rfl
  funext i
  have := i.isLt
  by_cases h2 : c j = 2
  · simp only [h2, if_true, BoundSessions.Masked.join, Prf.use, Block.cut]
    split <;> congr 2; omega
  by_cases h3 : c j = 3
  · simp only [h3, if_true, BoundSessions.Masked.join, Prf.use, Block.cut, show ¬ (3 = 2) by decide, if_false]
    split <;> congr 2; omega
  simp only [h2, h3, if_false, Prf.use]
/-- The Reveal value, and the session that a Reveal request names. -/
def valueAt (S : SignerSet (G φ κ)) (sd : Seed) (lab : Dig) : Seed × (Fin ρ.n → B 80) :=
  (BoundSessions.Masked.gated sd (passes a S (number (G := G φ κ)) lab), passes a S (fun _ => number (G := G φ κ) a.i) lab)
def sessionOf (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) (hds : Fin ρ.n → Dig) : Session φ κ :=
  ⟨S, muAt O g ctx msg, hs O (.session g.gid (muAt O g ctx msg) S (cms ·) sum (hds ·)), cms, sum, hds⟩
theorem named_eq (S cms sum ctx msg hds) : named O g S cms sum ctx msg hds = bare (sessionOf O g S cms sum ctx msg hds) := by
  have : value (Tie.oracle O) () (digest hf g.pk (format ctx msg)) = muAt O g ctx msg := congrArg (·.mu) (Tie.named_eq O g S cms sum ctx msg)
  unfold named; rw [this]; rfl
theorem step_reveal (hd S cms sum ctx msg) (hi : a.i ∈ S.1) (hc : List.length ctx < 256) :
    step O g a v (.reveal hd S cms sum ctx msg) st = (st.committed hd).elim (none, st, []) fun x =>
      if x.2.1 = S then let c := sessionOf O g S cms sum ctx msg x.2.2
        if cms a.i = x.1.commit then (some (valueAt a S x.1.sd c.ssid), ⟨st.offered, update st.committed hd none,
          update st.revealed hd (some (x.1, c))⟩, [.bind S c.ssid (format ctx msg)])
        else (none, { st with committed := update st.committed hd none }, [])
      else (none, st, []) := by
  have mu : acting O a v (digest BoundSessions.Masked.fips g.pk (format ctx msg)) = muAt O g ctx msg := by
    simp only [digest, acting_bind, acting_pure, acting_fips]; rfl
  simp only [step_eq, BoundSessions.Masked.step, BoundSessions.Model.free]
  cases st.committed hd with
  | none => rfl
  | some x =>
    obtain ⟨x, S', hds⟩ := x
    simp only [hi, hc, and_self, and_true, if_true, Option.elim_some]
    rw [acting_ite, acting_ite, acting_bind, mu, acting_bind, acting_H, acting_bind, acting_tags, acting_bind, acting_tags]; rfl

/-! ## Sign -/
/-- Each co-signer's tag is the one under the pair key. -/
def Tagged (c : Session φ κ) (t : Fin ρ.n → Key) : Prop :=
  ∀ j ∈ c.S.1.erase a.i, t j = (passAt a j (number (G := G φ κ) j) c.ssid).take 32
def signedAt (c : Session φ κ) (x : Values ρ) (sd : Fin ρ.n → Seed) (t : Fin ρ.n → Key) : Option (Fin ρ.K → Option (Vec 5 Fq)) :=
  if Tagged a c t then signAt O g a (bare c) x sd else none
theorem step_sign (hd sd t) : step O g a v (.sign hd sd t) st = (st.revealed hd).elim (none, st, []) fun x =>
    (signedAt O a g x.2 x.1 sd t, { st with revealed := update st.revealed hd none },
      (signedAt O a g x.2 x.1 sd t).elim [] fun z => [.answer x.2.ssid (answered O g (bare x.2) sd (answerBytes z))]) := by
  cases h : st.revealed hd with
  | none => simp only [step_eq, BoundSessions.Masked.step, h]; rfl
  | some x =>
    obtain ⟨x, c⟩ := x
    have pads : ∑ j, (opensAt O g (bare c) sd j).2 = ∑ j ∈ c.S.1, (Tie.hs O (.commit g.gid j (sd j))).2 := by
      rw [← sum_subset (subset_univ c.S.1) fun j _ hj => by simp [opensAt, bare, hj]]
      exact sum_congr rfl fun j hj => by simp [opensAt, bare, hj]
    have pk (pad) : value (Tie.oracle O) () (Masked.picks g hf (bare c) pad) = picksAt O g (bare c) pad := by
      simp only [Masked.picks, value_each]; rfl
    have st' (mu W) : acting O a v (steer BoundSessions.Masked.fips g.A g.key ρ.hidden mu W) = pickAt O g mu W := by
      simp only [pickAt, steer, acting_bind, acting_each, acting_map, acting_pure, acting_fips, value_bind, value_each, value_map,
        value_pure, value_hf]
    have pk' (pad) : acting O a v (BoundSessions.Masked.picks g BoundSessions.Masked.fips c pad) = picksAt O g (bare c) pad := by
      simp only [BoundSessions.Masked.picks, acting_each, st']; rfl
    have ms (lab) : acting O a v (BoundSessions.Masked.masks a.toShare c.S lab) = masksAt a c.S.1 lab := by
      simp only [BoundSessions.Masked.masks, acting_bind, acting_each, acting_pure, acting_ite, acting_map]; rfl
    have sh (lb k ch) : acting O a v (BoundSessions.Masked.share a.toShare c.S x lb k ch) =
        shareAt O a c.S x.token lb k ch ((x.nonce k).getD 0) := by
      simp only [BoundSessions.Masked.share, acting_bind, acting_pure, acting_ite, ms]; rfl
    have tg : (∀ j ∈ c.S.1.erase a.i, t j = (passes a c.S (number (G := G φ κ)) c.ssid j).take 32) ↔ Tagged a c t :=
      forall₂_congr fun j hj => by rw [passes, if_pos hj]
    have zs (p : Fin ρ.K → Option Pick) : acting O a v (each ρ.K fun m => (p m).elim (pure none) fun y =>
        BoundSessions.Masked.share a.toShare c.S x (labelAt O c.ssid p) m y.c) = answersAt O a (bare c) x p := by
      rw [acting_each]; funext k; unfold answersAt
      cases p k
      · rfl
      · rw [Option.elim_some, sh, Option.bind_some]; rfl
    simp only [step_eq, BoundSessions.Masked.step, h, Option.elim_some]
    rw [acting_bind, acting_each]
    erw [show (fun j => acting O a v (if j ∈ c.S.1 then BoundSessions.Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0))) =
      opensAt O g (bare c) sd from funext fun j => by rw [acting_ite]; rfl]
    rw [acting_ite, acting_bind, acting_tags, acting_ite, acting_bind, pk', acting_ite, acting_bind, acting_bind]
    erw [zs]
    simp only [signedAt, signAt, tg, show (bare c).commits = c.commits from rfl]
    by_cases h1 : ∀ j, (opensAt O g (bare c) sd j).1 = c.commits j
    swap; · rw [if_neg h1, if_neg (fun w : _ ∧ _ => h1 w.1), ite_self]; rfl
    rw [if_pos h1]
    by_cases h2 : Tagged a c t
    swap; · rw [if_neg h2, if_neg h2]; rfl
    rw [if_pos h2, if_pos h2]
    by_cases h3 : ∃ k, (picksAt O g (bare c) (∑ j, (opensAt O g (bare c) sd j).2) k).isSome
    swap; · rw [if_neg h3, if_neg (fun w : _ ∧ _ => h3 w.2)]; rfl
    rw [if_pos h3, if_pos ⟨h1, h3⟩]
    simp only [acting_pure, Option.elim_some, answered, show (bare c).S = c.S from rfl, ← pads, pk, answerBytes, flag_bit]
    generalize answersAt O a (bare c) x _ = z
    generalize picksAt O g (bare c) _ = p
    refine congrArg (fun l => (some z, _, [Note.answer c.ssid l])) (List.filterMap_congr fun k _ => ?_)
    cases z k <;> simp
end Rime.Tie.Gated
