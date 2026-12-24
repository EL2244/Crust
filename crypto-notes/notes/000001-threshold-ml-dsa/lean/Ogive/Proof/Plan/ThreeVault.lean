import Ogive.Proof.Plan.ThreeChecks
/-! # Three signers: one code for the vaults of all games: pools, blocks and lists

A record Way says how the vault answers. -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
open Rime (Challenge)
variable {Γ : Setting} {α : Type}

/-- mode: how Sec is answered. even: uniform masks. level: the checks. halves, keys, tables: these are uniform until the last honest party sends. named: closings and releases
are read from the requests. bare: a shown value o is the mask of its kit, and E belongs to the place. strings: Commit sends uniform strings. direct: hidden draws are read
given that none fails, and verdicts are fixed at the opening. -/
structure Way where (mode : Mode) (even : Bool) (level : ℕ) (halves keys tables named bare strings direct : Bool)
abbrev Both (Γ : Setting) (α : Type) := α × Books Γ × Extra Γ
/-- All pieces, from the known ones and the hidden one. -/
def allOf (r : Γ.Party → Pair) (x : Option Pair) : Γ.Party → Pair := update r Γ.u (x.getD 0)
variable (v : Way) (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ)
def oddly (y : α) : C Γ (Both Γ α) := pure (y, β, { e with odd := True })

/-! ## Draws of a group -/
section
variable (S : Seats Γ) (pid toss : Hash) (j : ℕ) (g : Fin 3)
def nonceOf : C Γ Pair := if v.direct ∧ Hidden S g then (fun c => (Γ.D.nonce A c).getD 0) <$> sec (.cell (.coins A (pid, S.group g, toss, j)))
  else (·.getD 0) <$> run (nonce A pid S toss j g)
/-- The value of the nonce at Commit, or none if a draw fails. -/
def drawnOf : C Γ (Option Γ.ρ.Value) := if v.direct ∧ Hidden S g then (fun b : Bool => if b then none else some 0) <$> sec (.cell (.fail A (pid, S.group g, toss, j)))
  else run (drawn A pid S toss j g).run
/-- The value of the nonce at the completion. -/
def valueOf : C Γ Γ.ρ.Value := if v.direct ∧ Hidden S g then (fun y => Γ.ρ.value (image A y)) <$> nonceOf v A S pid toss j g
  else (·.getD 0) <$> run (drawn A pid S toss j g).run
end
def countOf (s : Γ.Party → Pair) (S : Seats Γ) (x : Attempt) (c : Challenge) (g : Fin 3) : C Γ ℤ := if v.direct ∧ Hidden S g then do
    let y ← nonceOf v A S x.pid x.toss x.j g; let ξ : Option Γ.D.Noise ← sec (.cell (.noise (x.pid, S.group g, x.toss, x.j)))
    pure (ξ.elim 0 fun ξ => Γ.D.count ξ y c (triple s S g))
  else run (count A s S x c g)
/-- The verdict bit for the number that the program E gives. -/
def verdictOf (s : Γ.Party → Pair) (S : Seats Γ) (x : Attempt) (c : Challenge) (E : C Γ ℕ) : C Γ (ZMod 2) := do
  let n ← each 3 (countOf v A s S x c)
  pure (Γ.ρ.verdict (← E) 0 ((∑ g, n g : ℤ) + Γ.ρ.lo))

/-! ## Blocks -/
variable (pid : Hash) (a K : ℕ)
def commit : C Γ (Both Γ (Option (Option (Hash × (Fin 64 → Γ.ρ.Half))))) := do
  let x ← if v.strings then sample (commitLaw Γ) else sec (.cmt pid a K i)
  let e := { e with next := update e.next (i, pid) (a + K) }
  (padsOf K x.2).elim (pure (none, β, e)) fun pad => do
    let y ← each 64 fun t => each 3 fun g => if t.val < K ∧ g ≠ P.p + 1 then drawnOf v A P.S pid P.toss (a + t) g else pure (some 0)
    pure (if ∃ t g, y t g = none then (some none, β, e) else
      (some (some (x.1, if v.strings then pad else below K fun t => Γ.ρ.part .three (fun g => (y t g).getD 0) P.p + pad t)),
        { β with sent := update β.sent (i, pid, a) (some (K, x)) }, e))
variable (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
/-- The completion of a content. It gives the sums that open. -/
def complete : C Γ (Fin 64 → Vec 6 Fq) := if v.strings then do
    let y ← each 64 fun t => if t.val < K then each 3 (valueOf v A P.S pid P.toss (a + t)) else pure 0
    let sd ← each 3 fun l => if P.S l = Γ.u then pure 0 else run (sdOf (P.S l) pid a K)
    sec (.write (fitted β P pid a K cm sd y))
    pure (below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l =>
      β.strings P.S pid a K cm l t - if P.S l = Γ.u then 0 else Γ.ρ.part .three (y t) l))
  else do
    sec (.reveal pid P.S a K)
    pure (below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l => β.strings P.S pid a K cm l t))
def «open» : C Γ (Both Γ (Option (Hash × Salt × (Fin 3 → Salt)))) := if (β.sent (i, pid, a)).map (·.2.1) = some (cm P.p) then do
    discard (each 3 fun l => sec (.note (cm l)))
    let ct ← run (H (.content pid P.S a K cm sum))
    if ∀ y o, β.opens y = some o → o.ct = ct → y.2 = (pid, a) ∧ o = ⟨K, cm, sum, ct⟩ then do
      let β := { β with opens := update β.opens (i, pid, a) (some ⟨K, cm, sum, ct⟩) }
      let y ← sec (.gated i P pid a K ct)
      if β.Complete P.S pid a K cm sum then
        (fun w => (some (ct, y), β, { e with plan := update e.plan (pid, a) (some (K, w)) })) <$> complete v A β P pid a K cm sum
      else pure (some (ct, y), β, e)
    else oddly β e none
  else pure (none, β, e)
def take (o : Opened Γ) (sd : Fin 3 → Salt) : C Γ (Both Γ (Option (Fin 64 → Vec 6 Fq))) := do
  let x ← each 3 fun l => open' (H (.commit pid a K (P.S l) (sd l)))
  let β := { β with asked := (List.finRange 3).map (fun l => ⟨pid, a, K, P.S l, sd l, x l⟩) ++ β.asked }
  (sums K o.cm o.sum x).elim (pure (none, β, e)) fun w => if e.plan (pid, a) = some (K, below K w) then
      pure (some w, β, Extra.free { e with taken := (i, pid, a) :: e.taken } i
        (((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => ⟨pid, a + t, P.toss, w t, o.ct⟩))
    else oddly β e none

/-! ## Lists -/
variable (s : Γ.Party → Pair) (t : Vec 6 Fq) (d₁ : Hash)
/-- The verdicts at the opening, for the places from number k on. Each entry says whether the place is live, and whether it passes. -/
def verdicts (mu : Bytes) : List Attempt → ℕ → Bool → C Γ (List (Bool × Bool))
  | [], _, _ => pure []
  | x :: l, k, live => do
    let b : Bool ← if live then do
        let u : Option (Vec 5 ℤ) ← sec (.cell (.shf pid P.S d₁ k))
        let p ← u.elim (pure none) fun u => open' (Γ.ρ.steer .three fips A t mu x.w u)
        p.elim (pure false) fun p => (fun b => decide (b = 1)) <$> verdictOf v A s P.S x p.c (sec (.cell (.num d₁ k)))
      else pure false
    ((live, b) :: ·) <$> verdicts mu l (k + 1) (live && !b)
def list (pk : PK) (r : Ask .three Γ) (places : List Attempt) : C Γ (Both Γ (Fin 3 → Key)) := do
  let (mu, d₁) ← open' (naming pk r places)
  if SameList β i d₁ ⟨r.pid, mu, places, r⟩ then do
    let β := { β with lists := update β.lists (i, d₁) (some ⟨r.pid, mu, places, r⟩) }
    let e := { e with mark := update e.mark i fun x => if x ∈ r.places then none else e.mark i x }
    let (β, e) ← if β.Opens P.S d₁ then do
        sec (.opening r.pid P.S d₁ places.length)
        let y ← if v.direct then verdicts v A P r.pid s t d₁ mu places 0 true else pure []
        pure (({ β with live := update β.live d₁ (some (y.map (·.2))) } : Books Γ),
          ({ e with placed := ((places.zip y).filter (·.2.1)).map (fun x => (x.1.pid, x.1.j)) ++ e.placed } : Extra Γ))
      else pure (β, e)
    (·, β, e) <$> run (own P.p fun g => halfOf r.pid P.S d₁ g P.p)
  else oddly β e 0
def coin (c : Fin 3 → Key) : C Γ (Both Γ Bool) := if (β.live d₁).isSome then
    (fun real => if update c (P.p + 1) 0 = real then (true, β, { e with coined := update e.coined (i, d₁) (some c) }) else (false, β, e)) <$>
      run (own P.p (halves pid P.S d₁))
  else do if ← sec (.coin pid P.S P.p d₁ c) then oddly β e false else pure (false, β, e)
/-- The number in the list of the place that the party called. -/
def called : ℕ := ((β.gave (i, d₁)).bind fun y => (β.stages (i, d₁)).getLast?.bind fun z => z.st.places[y.n - 1]?.map (·.1)).getD 0
def shows (l : Listed (Ask .three Γ)) (value : Key) : C Γ (Both Γ Bool) :=
  let e := { e with shown := (i, d₁) :: e.shown }
  if (β.sealed (i, d₁)).isSome then pure (if β.sealed (i, d₁) = some value then (true, β, e.free i (l.places.drop (called β i d₁ + 1))) else (false, β, e))
  else do if ← sec (.guess P.S P.p ((e.lbs (i, d₁)).elim 0 (·.2.2)) value) then oddly β e false else pure (false, β, e)
end Ogive.Three.Proof
