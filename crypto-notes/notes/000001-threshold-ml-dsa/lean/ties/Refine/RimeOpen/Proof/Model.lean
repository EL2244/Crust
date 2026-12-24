import Refine.RimeOpen.Proof.Links
/-! # The steps of the open form at fixed functions, and the states of the code -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open Function
attribute [local irreducible] gaussianSample
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) {α β δ : Type}
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ)
/-- What a signer's program reads. -/
def askAt (x : Ask (G φ κ) (Open.Point ℓ (φ.world κ))) : x.Reply Open.Point.Ans := value (oracle O) () (a.answer (T := T φ κ) x)
theorem runAs_eq (z : Z ℓ (φ.world κ) α) : runAs O a v z = value (askAt O a) v z := by
  rw [runAs, value_via]; congr 1; funext x; cases x <;> rfl
theorem at_each {n : ℕ} {f : Fin n → Z ℓ (φ.world κ) α} {r : Fin n → α} (h : ∀ i, value (askAt O a) v (f i) = r i) :
    value (askAt O a) v (each n f) = r := (value_each ..).trans (funext h)
theorem at_H (y : Open.Point ℓ (φ.world κ)) : value (askAt O a) v (Open.H y) = hs O y := rfl
theorem at_own (u : Use) : value (askAt O a) v (own u : Z ℓ (φ.world κ) _) = φ.F.use a.rootKey u := rfl
theorem at_fips (y : Bytes) : value (askAt O a) v (fips y : Z ℓ (φ.world κ) _) = hashAt O y := rfl

def offerSeeds (f : Seed) (k : Index ℓ) : Seed × Seed := φ.F.use a.rootKey (.seeds (hs O (.offer g.gid a.i f))) (.ofNat _ k)
def cellAt (s : Index ℓ → Seed × Seed) (k : Index ℓ) : (Dig × Key × Dig) × Dig × B 8 :=
  (hs O (.ns g.gid a.i k (s k).1), hs O (.cs g.gid a.i k (s k).2))
def handleAt (f : Seed) : Dig := hs O (.handle (digests (cellAt O g a (offerSeeds O g a f))))
def nonceAt (s : Index ℓ → Seed × Seed) (S : SignerSet (G φ κ)) (tau : Dig) (j : Index ℓ) : Option Pair :=
  nonceOf (W := φ.world κ) (placeOf ℓ a.i S.1)
    (xor (cellAt O g a s j).1.2.1 (hs O (.nonce tau j)).1, xor (cellAt O g a s j).1.2.2 (hs O (.nonce tau j)).2)
def valuesAt (k : Token ℓ (φ.world κ)) : Values ℓ :=
  let s := offerSeeds O g a k.f; let tau : Dig := hs O (.tau g.gid a.i k.u k.salt k.S); let sd : Seed := φ.F.use a.rootKey (.sd tau)
  ⟨tau, s, cellAt O g a s, nonceAt O g a s k.S tau, gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (φ.F.use a.rootKey (.dither tau)), sd,
    (hs O (.cm g.gid a.i k.S sd)).1, (hs O (.cm g.gid a.i k.S sd)).2⟩
section
variable (k : Token ℓ (φ.world κ))
theorem val_tau : (valuesAt O g a k).tau = hs O (.tau g.gid a.i k.u k.salt k.S) := rfl
theorem val_seed : (valuesAt O g a k).seed = offerSeeds O g a k.f := rfl
theorem val_cell : (valuesAt O g a k).cell = cellAt O g a (valuesAt O g a k).seed := rfl
theorem val_nonce : (valuesAt O g a k).nonce = nonceAt O g a (valuesAt O g a k).seed k.S (valuesAt O g a k).tau := rfl
theorem val_dv : (valuesAt O g a k).dv = gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (stringsOf φ a.rootKey 9 (valuesAt O g a k).tau) := rfl
theorem val_sd : (valuesAt O g a k).sd = (φ.F a.rootKey 4 2 (valuesAt O g a k).tau).cut 0 48 := rfl
theorem val_cm : (valuesAt O g a k).cm = (hs O (.cm g.gid a.i k.S (valuesAt O g a k).sd)).1 := rfl
theorem val_pad : (valuesAt O g a k).pad = (hs O (.cm g.gid a.i k.S (valuesAt O g a k).sd)).2 := rfl
end
theorem at_seeds (f : Seed) : value (askAt O a) v (seeds g a.toShare f) = offerSeeds O g a f := rfl
theorem at_opened (s) : value (askAt O a) v (opened g a.toShare s) = cellAt O g a s := by rw [opened, value_each]; rfl
theorem at_values (k : Token ℓ (φ.world κ)) : value (askAt O a) v (values g a.toShare k) = valuesAt O g a k := by
  simp only [values, seeds, opened, value_bind, value_each, value_pure]; rfl
theorem at_offer (f : Seed) : value (askAt O a) f (Open.offer g a.toShare) = (f, handleAt O g a f) := by
  rw [Open.offer, value_bind, value_sample, value_bind, at_seeds, value_bind, at_opened]; rfl
theorem step_offer (f : Seed) : step O g a f .offer ⟨none, none⟩ = (some (handleAt O g a f), ⟨some (f, handleAt O g a f), none⟩, [.offer]) := by
  rw [step, runAs_eq]; simp only [Open.step, and_self, if_true, value_bind, at_offer]; rfl
theorem step_commit (f f' : Seed) (u : Dig) (salt : Key) (S : SignerSet (G φ κ)) (h : a.i ∈ S.1) :
    let w := valuesAt O g a ⟨f, u, salt, S⟩; let y := step O g a f' (.commit u salt S) (ofOffer (f, u))
    if (∀ k, (w.nonce k).isSome) ∧ w.dv.isSome then y.1 = some (w.cm, fun k => (w.high g.A k).wrap + w.pad k, digests w.cell, handleAt O g a f') ∧
      y.2.1 = ⟨some (f', handleAt O g a f'), some (⟨f, u, salt, S⟩, none)⟩ else y.1 = none := by
  intro w y
  have hy : step O g a f' (.commit u salt S) (ofOffer (f, u)) = y := rfl
  clear_value y
  rw [step, runAs_eq] at hy
  simp only [Open.step, ofOffer, h, and_self, if_true] at hy
  rw [value_bind, at_values, value_ite, value_bind, at_offer] at hy
  split <;> rename_i c
  · rw [if_pos c] at hy; subst hy; exact ⟨rfl, rfl⟩
  · rw [if_neg c] at hy; subst hy; rfl
def muAt (ctx M : Bytes) : Bytes := take 64 (hashAt O (take 64 (hashAt O g.pk.encode) ++ format ctx M))
def contentAt (S : SignerSet (G φ κ)) (pick : Key) (cms : Fin ℓ.n → Dig) (padded : Fin ℓ.K → Wrap ℓ.t) (ctx M : Bytes) : Content ℓ :=
  ⟨muAt O g ctx M, pick, hs O (.ct g.gid (muAt O g ctx M) S pick (cms ·) padded), cms, padded⟩
theorem step_reveal (k : Token ℓ (φ.world κ)) (pick cms padded) (ctx M : Bytes) (hc : ctx.length < 256) (h : cms a.i = (valuesAt O g a k).cm) :
    let w := valuesAt O g a k; let c := contentAt O g k.S pick cms padded ctx M
    let s := φ.sign a.ks (ascii "rime/open-65/session") (signed g.gid (a.i.val + 1) c.ct) (φ.F.use a.rootKey (.rnd w.tau))
    let y := step O g a v (.reveal k.u pick cms padded ctx M) (ofToken k none)
    y.1 = s.map (fun sig => (w.sd, (audited ℓ.K pick).map fun j => (w.seed j).1, sig)) ∧
      (s.isSome → y.2.1 = ofToken k (some c)) := by
  intro w c s y
  have hy : step O g a v (.reveal k.u pick cms padded ctx M) (ofToken k none) = y := rfl
  clear_value y
  have au : (List.finRange _).filter (· ∈ audited ℓ.K pick) = audited ℓ.K pick :=
    List.filter_congr fun j _ => by simp [audited]
  rw [step, runAs_eq] at hy
  simp only [Open.step, ofToken, hc, and_self, if_true] at hy
  rw [value_bind, at_values, value_ite, if_pos h] at hy
  simp only [digest, value_bind, value_pure, if_true, au] at hy
  have e : y = s.elim (none, ⟨none, none⟩, []) fun sig => (some (w.sd, (audited ℓ.K pick).map fun j => (w.seed j).1, sig),
      ⟨none, some (k, some c)⟩, [.bind k.S c.ct (format ctx M)]) := hy.symm
  rw [e]; cases s <;> exact ⟨rfl, fun h => by first | rfl | cases h⟩
variable (S : SignerSet (G φ κ)) (c : Content ℓ) (sd : Fin ℓ.n → Seed)
def sumAt (m : Fin ℓ.K) : Vec 6 Fq := dec ℓ.t (c.sealed m - (∑ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).2) (live ℓ.K c.pick m))
def pickAt (m : Fin ℓ.K) : Option Pick := steerAt (hashAt O) g.A g.key ℓ.hidden c.mu (sumAt O g S c sd m)
theorem at_picks : value (askAt O a) v (picks g fips c (∑ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).2)) = pickAt O g S c sd := by
  simp only [picks, value_each, value_steer]; rfl
/-- The outcome of attempt m under the pick p, with its residue. -/
def resultAt (w : Values ℓ) (p : Fin ℓ.K → Option Pick) (m : Fin ℓ.K) : Outcome × Vec 6 ℤ := (p m).elim (.idle, 0) fun x =>
  let j := live ℓ.K c.pick m
  outcome g a.toShare S w j x.c (Rime.le (xor (w.cell j).2.2 (hs O (.floor c.ct a.i j)))) (Rime.le (φ.F.use a.rootKey (.coins w.tau) (.ofNat _ j)))
def answerOf : Option Pick → Outcome × Vec 6 ℤ → Option (Challenge × Vec 5 ℤ × Vec 6 ℤ)
  | some x, (.answer z, res) => some (x.c, z, res) | _, _ => none
def answersAt (w : Values ℓ) (p : Fin ℓ.K → Option Pick) (n : ℕ) : List (Challenge × Vec 5 ℤ × Vec 6 ℤ) :=
  ((List.finRange ℓ.K).take n).filterMap fun m => answerOf (p m) (resultAt O g a S c w p m)
def Opens : Prop := ∀ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).1 = c.cms j
def Cosigned (sig : Fin ℓ.n → B 4627) : Prop := ∀ j ∈ S.1.erase a.i, ∃ y ∈ g.vs j,
  φ.verify y (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (sig j) = true

/-! ## The states of the code -/
def AreSeeds (l : List (Array U8 136#usize)) (s : Index ℓ → Seed × Seed) : Prop := l.length = ℓ.K + 4 ∧ ∀ k : Index ℓ,
  bytes ((l[k.val]!).val.take 48) = (s k).1.bytes ∧ bytes (((l[k.val]!).val.drop 48).take 48) = (s k).2.bytes
structure IsOffer (c : open.OpenOffer) (o : Seed × Dig) : Prop where
  (owner : owns c.owner g a) (hd : dig c.hd = o.2) (seeds : AreSeeds c.seeds.val (offerSeeds O g a o.1))
  (list : bytes c.list.val = listBytes (digests (cellAt O g a (offerSeeds O g a o.1))))
/-- The first m nonces, and their high parts. -/
def Drawn (y : Index ℓ → Option Pair) (m : ℕ) (l : List arith.Pair) (hi : List Poly) : Prop := l.length = m ∧ hi.length = 6 * m ∧
  ∀ k : Index ℓ, k.val < m → (∃ x, l[k.val]? = some x ∧ IsPair (2 ^ 21) x ((y k).getD 0)) ∧
    ∀ i : Fin (6 * 256), coef hi (1536 * k + i) = (encodeHigh (Common.image g.A ((y k).getD 0)) i).val
structure IsCommitted (c : open.OpenCommitted) (k : Token ℓ (φ.world κ)) : Prop where
  (owner : owns c.owner g a) (hd : dig c.hd = k.u) (set : IsSet c.s k.S.1) (mem : a.i ∈ k.S.1) (tk : dig c.tk = (valuesAt O g a k).tau)
  (seeds : AreSeeds c.seeds.val (valuesAt O g a k).seed) (drawn : Drawn g (valuesAt O g a k).nonce (ℓ.K + 4) c.nonces.val c.highs.val)
  (blur : IsPair (2 ^ 21) c.blur ((valuesAt O g a k).dv.getD 0)) (sd : seed c.sd = (valuesAt O g a k).sd) (cm : dig c.cm = (valuesAt O g a k).cm)
def IsRequest (q : open.OpenRequest) (k : Token ℓ (φ.world κ)) : Req ℓ (φ.world κ) → Prop
  | .reveal u pick cms padded ctx M => IsCommitted O g a q.c k ∧ u = k.u ∧ q.signers = q.c.s ∧ key q.aud = pick ∧
    bytes q.cms.val = members k.S.1 (cms ·) ∧ bytes q.sum.val = wraps padded ∧ bytes q.ctx.val = ctx ∧ bytes q.msg.val = M ∧
    ctx.length < 256 ∧ cms a.i = (valuesAt O g a k).cm ∧ 66 + ctx.length + M.length ≤ Usize.max
  | _ => False
structure IsRevealed (r : open.OpenRevealed) (k : Token ℓ (φ.world κ)) (c : Content ℓ) : Prop where
  (c' : IsCommitted O g a r.c k) (mu : bytes r.mu.val = c.mu) (ssid : dig r.ssid = c.ct) (live : AreLive r.live.val ℓ.K c.pick)
  (cms : bytes r.cms.val = members k.S.1 (c.cms ·)) (sum : bytes r.sum.val = wraps c.sealed)
end Rime.Tie.OpenTie
