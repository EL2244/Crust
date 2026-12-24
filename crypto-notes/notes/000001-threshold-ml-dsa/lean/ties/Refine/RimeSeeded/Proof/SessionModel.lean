import Refine.RimeSeeded.Proof.Links
/-! # The steps of a session at fixed functions

Each step of the model's session is given as an expression in the values of the hashes and of F. -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Common Finset Function
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values own picks masks share flag rest)
attribute [local irreducible] keyCheck
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} (O : Oracles (ρ := ρ.toRow) φ κ) {δ : Type}
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ)

/-- The first 256 bytes of SHAKE256, as FIPS 204's calls read them. -/
def fipsAt (y : Bytes) : Out := (O.shake256 y).cut 0 256
theorem runAs_H (y : Estimates.Masked.Point ρ (world φ κ)) : runAs O a v (Estimates.Masked.H y) = hs O y := rfl
theorem runAs_own (u : Use) : runAs O a v (own u) = φ.F.estimating.use a.rootKey u := rfl
theorem runAs_fips (y : Bytes) : runAs O a v (Estimates.Masked.fips y) = fipsAt O y := rfl
theorem runAs_pair (j : Fin ρ.n) (u : Use) : runAs O a v (call (Ask.pair j u)) = φ.F.estimating.use (a.pairKeys j) u := rfl
theorem value_hf (y : Bytes) : value (oracle O) v (hf y) = fipsAt O y := rfl

/-! ## Offer and Commit -/
theorem runAs_offer (f : Seed) : runAs O a f Estimates.Masked.offer = hs O (.handle f) := by
  unfold Estimates.Masked.offer; rw [runAs_bind, runAs_sample]; rfl
def nonceAt (tk : Dig) (k : Fin ρ.K) : Option Pair :=
  gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (φ.F.use a.rootKey (.nonce (hs O (.nonce tk k))))
def valuesAt (hd : Dig) (salt : Key) : Values ρ :=
  let tk : Dig := hs O (.token g.gid a.i hd salt); let sd : Seed := φ.F.use a.rootKey (.sd tk)
  ⟨tk, nonceAt O a tk, sd, (hs O (.commit g.gid a.i sd)).1, (hs O (.commit g.gid a.i sd)).2⟩
theorem runAs_values (hd : Dig) (salt : Key) : runAs O a v (Estimates.Masked.values g.toGroup a.toShare hd salt) = valuesAt O g a hd salt := by
  simp only [Estimates.Masked.values, runAs_bind, runAs_each, runAs_map, runAs_pure]; rfl
/-- The padded cells of a commitment. -/
def paddedAt (x : Values ρ) : Wraps ρ := fun k => (Estimates.encodeHigh (Common.image g.A ((x.nonce k).getD 0))).wrap + x.pad k
theorem step_offer (f : Seed) : (step O g a f .offer ⟨none, none⟩).1 = some (hs O (.handle f)) := by
  simp only [step, Estimates.Repair.Masked.step, if_true]; rw [runAs_bind, runAs_offer]; rfl
theorem step_commit (f : Seed) (hd : Dig) (salt : Key) : let x := valuesAt O g a hd salt
    (step O g a f (.commit hd salt) ⟨hd, none⟩).1 =
      if ∀ k, (x.nonce k).isSome then some (x.commit, paddedAt g x, hs O (.handle f)) else none := by
  intro x
  simp only [step, Estimates.Repair.Masked.step, and_self, if_true]
  rw [runAs_bind, runAs_values, runAs_ite, runAs_bind, runAs_offer]
  split <;> rfl

/-! ## Reveal -/
def muAt (ctx msg : Bytes) : Bytes := take 64 (fipsAt O (take 64 (fipsAt O g.pk.encode) ++ format ctx msg))
theorem runAs_digest (ctx msg : Bytes) : runAs O a v (digest Estimates.Masked.fips g.pk (format ctx msg)) = muAt O g ctx msg := by
  simp only [digest, runAs_bind, runAs_pure, runAs_fips]; rfl
def sessionAt (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) : Session ρ (world φ κ) :=
  ⟨S, muAt O g ctx msg, hs O (.session g.gid (muAt O g ctx msg) S (cms ·) sum), cms, sum⟩
theorem step_reveal (hd : Dig) (salt : Key) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes)
    (hi : a.i ∈ S.1) (hc : ctx.length < 256) : let x := valuesAt O g a hd salt
    let r := step O g a v (.reveal hd S cms sum ctx msg) ⟨none, some ((hd, salt), .committed)⟩
    if cms a.i = x.commit then r.1 = some x.sd ∧ r.2.1.other = some ((hd, salt), .revealed (sessionAt O g S cms sum ctx msg))
    else r.1 = none := by
  intro x r
  have hr : step O g a v (.reveal hd S cms sum ctx msg) ⟨none, some ((hd, salt), .committed)⟩ = r := rfl
  clear_value r
  simp only [step, Estimates.Repair.Masked.step, hi, hc, and_self, if_true] at hr
  rw [runAs_bind, runAs_values, runAs_ite, runAs_bind, runAs_digest, runAs_bind, runAs_H, runAs_pure] at hr
  split
  · rename_i c
    rw [if_pos c] at hr; subst hr
    exact ⟨rfl, rfl⟩
  · rename_i c
    rw [if_neg c] at hr; subst hr; rfl

/-! ## Sign -/
/-- The pick of Steer on the opened sum W. -/
def pickAt (mu : Bytes) (W : Vec 6 Fq) : Option Pick := value (oracle O) () (steer hf g.A g.key ρ.hidden mu W)
theorem runAs_steer (mu : Bytes) (W : Vec 6 Fq) :
    runAs O a v (steer Estimates.Masked.fips g.A g.key ρ.hidden mu W) = pickAt O g mu W := by
  simp only [pickAt, steer, runAs_bind, runAs_each, runAs_map, runAs_pure, runAs_fips, value_bind, value_each, value_map,
    value_pure, value_hf]
variable (c : Session ρ (world φ κ))
def opensAt (sd : Fin ρ.n → Seed) (j : Fin ρ.n) : Dig × Wraps ρ :=
  if j ∈ c.S.1 then hs O (.commit g.gid j (sd j)) else (c.commits j, 0)
def picksAt (pad : Wraps ρ) (k : Fin ρ.K) : Option Pick := pickAt O g c.mu (Estimates.dec ρ.t (c.sum k - pad k))
theorem runAs_picks (pad : Wraps ρ) : runAs O a v (picks g.toGroup Estimates.Masked.fips c pad) = picksAt O g c pad := by
  simp only [picks, runAs_each, runAs_steer]; rfl
def maskAt (S : Finset (Fin ρ.n)) (lab : Dig) (j : Fin ρ.n) : Vec 5 Fq :=
  if j ∈ S.erase a.i then maskOf (φ.F.use (a.pairKeys j) (.mask (pairNumber (G := G φ κ) a.i j) lab)) else 0
def masksAt (S : Finset (Fin ρ.n)) (lab : Dig) : Vec 5 Fq := ∑ j, if a.i < j then maskAt a S lab j else -maskAt a S lab j
theorem runAs_masks (S : SignerSet (G φ κ)) (lab : Dig) : runAs O a v (masks a.toShare S lab) = masksAt a S.1 lab := by
  simp only [masks, runAs_bind, runAs_each, runAs_pure, runAs_ite, runAs_map]; rfl
/-- The share less its estimates, which the accept test reads. -/
def restAt (S : SignerSet (G φ κ)) : Pair := rest a.i a.E (noiseAt O g.sid a) S
theorem runAs_noise : runAs O a v (Estimates.noise (.estimate g.sid) id a.i) = noiseAt O g.sid a := by
  simp only [Estimates.noise, runAs_bind, runAs_each, runAs_ite]
  funext j; unfold noiseAt; split <;> rfl
def acceptsAt (R : Pair) (tk lb : Dig) (k : Fin ρ.K) (ch : Challenge) (y : Pair) : Bool :=
  accept ρ.Z ρ.L ρ.lnMZ ch R y fun j => φ.F.use a.rootKey (.coins (hs O (.coin tk lb k))) (.ofNat _ j)
theorem runAs_flag (R : Pair) (x : Values ρ) (lb : Dig) (k : Fin ρ.K) (ch : Challenge) :
    runAs O a v (flag R x lb k ch) = acceptsAt O a R x.token lb k ch ((x.nonce k).getD 0) := by
  simp only [flag, runAs_bind, runAs_pure]; rfl
def responseAt (S : SignerSet (G φ κ)) (lb : Dig) (k : Fin ρ.K) (ch : Challenge) (y : Pair) : Vec 5 Fq :=
  modq y.1 + scale ch ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i S).1) + masksAt a S.1 (hs O (.mask lb k))
theorem runAs_share (S : SignerSet (G φ κ)) (x : Values ρ) (lb : Dig) (k : Fin ρ.K) (ch : Challenge) :
    runAs O a v (share a.toShare S x lb k ch) = responseAt O a S lb k ch ((x.nonce k).getD 0) := by
  simp only [share, runAs_bind, runAs_pure, runAs_masks]; rfl
/-- The label of the challenges. -/
def labelAt (ssid : Dig) (p : Fin ρ.K → Option Pick) : Dig :=
  hs O (.challenges ssid fun k => (p k).elim (List.replicate 48 0) (·.ctilde))
/-- The accept bits on the picks p under the label lb. -/
def flagsBy (S : SignerSet (G φ κ)) (lb : Dig) (x : Values ρ) (p : Fin ρ.K → Option Pick) (k : Fin ρ.K) : Bool :=
  (p k).elim false fun y => acceptsAt O a (restAt O g a S) x.token lb k y.c ((x.nonce k).getD 0)
/-- The challenges of the accepted attempts. -/
def keptBy (p : Fin ρ.K → Option Pick) (f : Fin ρ.K → Bool) (k : Fin ρ.K) : Option Challenge := ((p k).filter fun _ => f k).map (·.c)
/-- The picks of a Sign request whose seeds open, if it has one. -/
def signAt (sd : Fin ρ.n → Seed) : Option (Fin ρ.K → Option Pick) :=
  let p := picksAt O g c (∑ j, (opensAt O g c sd j).2)
  if (∀ j, (opensAt O g c sd j).1 = c.commits j) ∧ ∃ k, (p k).isSome then some p else none
theorem step_sign (u : Dig × Key) (sd : Fin ρ.n → Seed) : let r := step O g a v (.sign u.1 sd) ⟨none, some (u, .revealed c)⟩
    let f p := flagsBy O g a c.S (labelAt O c.ssid p) (valuesAt O g a u.1 u.2) p
    r.1 = (signAt O g c sd).map f ∧ ∀ p ∈ signAt O g c sd, r.2.1.other = some (u, .flagged ⟨c.S, labelAt O c.ssid p, keptBy p (f p)⟩) := by
  intro r f
  have hr : step O g a v (.sign u.1 sd) ⟨none, some (u, .revealed c)⟩ = r := rfl
  clear_value r
  simp only [step, Estimates.Repair.Masked.step, if_true] at hr
  rw [runAs_bind, runAs_each] at hr
  erw [show (fun j => runAs O a v (if j ∈ c.S.1 then Estimates.Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0))) =
    opensAt O g c sd from funext fun j => by rw [runAs_ite]; rfl] at hr
  rw [runAs_ite, runAs_bind, runAs_picks, runAs_ite, runAs_bind, runAs_bind, runAs_values, runAs_bind, runAs_noise, runAs_bind,
    runAs_each] at hr
  rw [← hr, signAt]
  by_cases h1 : ∀ j, (opensAt O g c sd j).1 = c.commits j
  · by_cases h2 : ∃ k, (picksAt O g c (∑ j, (opensAt O g c sd j).2) k).isSome
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      generalize picksAt O g c (∑ j, (opensAt O g c sd j).2) = p
      have e : (fun k => runAs O a v ((p k).elim (pure false) fun x => flag (rest a.i a.E (noiseAt O g.sid a) c.S) (valuesAt O g a u.1 u.2)
          (labelAt O c.ssid p) k x.c)) = f p := funext fun k => by
        unfold f flagsBy
        cases p k
        · rfl
        · rw [Option.elim_some, Option.elim_some, runAs_flag, restAt]
      erw [e]
      refine ⟨rfl, fun p' h => ?_⟩
      obtain rfl : p = p' := Option.some.inj h
      rw [runAs_pure]; rfl
    · rw [if_pos h1, if_neg h2, if_neg fun h => h2 h.2]; exact ⟨rfl, fun _ h => by cases h⟩
  · rw [if_neg h1, if_neg fun h => h1 h.1]; exact ⟨rfl, fun _ h => by cases h⟩
/-- The responses to the wanted attempts among the accepted ones. -/
def answersBy (e : Flagged ρ (world φ κ)) (x : Values ρ) (want : Fin ρ.K → Bool) (k : Fin ρ.K) : Option (Vec 5 Fq) :=
  ((e.c k).filter fun _ => want k).map fun ch => responseAt O a e.S e.X k ch ((x.nonce k).getD 0)
theorem step_answer (u : Dig × Key) (e : Flagged ρ (world φ κ)) (hd : Dig) (want : Fin ρ.K → Bool) :
    (step O g a v (.answer hd want) ⟨none, some (u, .flagged e)⟩).1 =
      if u.1 = hd ∧ #{k | want k} ≤ 4 then some (answersBy O a e (valuesAt O g a hd u.2) want) else none := by
  simp only [step, Estimates.Repair.Masked.step]
  rw [runAs_ite]
  split
  · rw [runAs_bind, runAs_values, runAs_bind, runAs_each]
    refine congrArg some (funext fun k => ?_)
    unfold answersBy
    cases (e.c k).filter fun _ => want k
    · rfl
    · rw [Option.elim_some, runAs_map, runAs_share]; rfl
  · rfl
end Rime.Tie.Seeded.Signing
