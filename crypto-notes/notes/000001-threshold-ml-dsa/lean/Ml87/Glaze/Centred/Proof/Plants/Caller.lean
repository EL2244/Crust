import Ml87.Glaze.Centred.Proof.Plants.Safe
-- A copy of `Glaze.Centred.Proof.Plants.Caller` at the constants of ML-DSA-87.
/-! # The caller: the adversary and the checks of the parties that read no key, seed or root -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type}

/-! ## The checks of a party -/
/-- The operations. A run `r` comes with no capsule, seed or root. -/
inductive Act (π : Primitives) (Γ : Setting)
  | ora (z : Ora₅ π Γ.ρ) | describe | toss | deal (cm : Dig) (count : ℕ) (keys : Listed Γ π) | take (cm : Dig) (cms : Party Γ.ρ → Dig) (parcels : Party Γ.ρ → Parcel π Γ.ρ)
  | greet (cm sid : Dig) | coin (r : Run π Γ.ρ) | meet (r : Run π Γ.ρ) (same : Party Γ.ρ → B32) | draw (r : Run π Γ.ρ) (coins : Party Γ.ρ → Dig) | commit (r : Run π Γ.ρ)
  | agree (r : Run π Γ.ρ) (j : Party Γ.ρ) | check (r : Run π Γ.ρ) (agree : Party Γ.ρ → B32) | «open» (r : Run π Γ.ρ)
  | store (r : Run π Γ.ρ) (lst kid : Dig) (u : Residue) (t : Common.Vec 8 Fq) | sign (m : Bytes) | verify (l : Party Γ.ρ) (vk : π.sig.PK) (m : Bytes) (s : π.sig.Sig)
  | load (kid : Dig) | session (kid : Dig) (y : Command (types Γ) ⊕ In₇ Γ)
abbrev Act.Ans : Act π Γ → Type
  | ora z => z.Ans | describe => Listed Γ π | toss | coin _ | commit _ => Dig | deal .. => Party Γ.ρ → Option (Parcel π Γ.ρ)
  | take .. | meet .. | draw .. | check .. | verify .. => Prop | greet .. => Party Γ.ρ → B32 | agree .. => B32 | «open» _ => Opened₅
  | store .. | load _ => Unit | sign _ => Option π.sig.Sig | session .. => Said₇ Γ
abbrev Lead (π : Primitives) (Γ : Setting) := Prog (Act π Γ) Act.Ans
def act (x : Act π Γ) : Lead π Γ x.Ans := call x
variable (i : Party Γ.ρ)
/-- Rounds 2 to 5. -/
def forward (r : Run π Γ.ρ) (f : Folder) : In₅ π Γ → Lead π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) :=
  let stop := pure (.quiet, none, f)
  fun
  | .two cms parcels => if r.round = 2 ∧ cms i = r.cm then do
      if ← act (.take r.cm cms parcels) then
        let sid ← act (.ora (.view cms)); let same ← act (.greet r.cm sid); let r := { r with round := 3, cms, sid }
        pure (.two (← act (.coin r)) same, some r, f)
      else stop
    else stop
  | .three coins same => if r.round = 3 then do
      let d ← each _ fun l => act (.ora (.coin l (coins l))); let ok ← act (.meet r same)
      if (∀ l, d l = r.cms l) ∧ ok then
        let (rho, salt) ← act (.ora (.toss r.sid coins)); let r := { r with round := 4, salt, a := (rho, ← act (.ora (.matrix rho))) }
        if ← act (.draw r coins) then
          let com ← act (.commit r); let agree ← forMembers (univ.erase i) 0 fun j => act (.agree r j)
          pure (.three com agree, some { r with com }, f)
        else stop
      else stop
    else stop
  | .four coms agree => if r.round = 4 then do
      let ok ← act (.check r agree)
      if coms i = r.com ∧ ok then let r := { r with round := 5, coms }; pure (.four (← act (.open r)), some r, f) else stop
    else stop
  | .five ops => if r.round = 5 then do
      let d ← each _ fun l => act (.ora (.commit r.sid l (ops l)))
      let some (u, t) := if ∀ l, d l = r.coms l then outcome r.a.2 ops else none | stop
      let lst ← act (.ora (.list r.sid r.coms)); let kid ← act (.ora (.id ⟨r.sid, lst, r.salt, r.a.1, u, t⟩))
      act (.store r lst kid u t)
      pure (.five (← act (.sign (text kid i))), none, { f with stored := update f.stored kid (some (r.a, t)) })
    else stop
  | _ => stop
/-- `control₅` on these operations. -/
def lead (x : Command (types₅ Γ) ⊕ In₅ π Γ) (r : Option (Run π Γ.ρ)) (f : Folder) : Lead π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) := do
  let keys ← act .describe
  let inner (kid y) : Lead π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) :=
    if kid ∈ f.loaded then (fun o => (.inner o, r, f)) <$> act (.session kid y) else pure (.quiet, r, f)
  match x with
  | .inl (.keygen ..) => if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then (act .toss >>= fun cm =>
      (fun e => (.one cm e, some { round := 2, cm, sent _ := none, seeds _ := none }, { f with count := f.count + 1 })) <$> act (.deal cm f.count keys)) else pure (.quiet, none, f)
  | .inl (.sign y) => inner y.aux (.inl (.sign (plainRequest y)))
  | .inl _ => pure (.quiet, r, f)
  | .inr (.session kid y) => inner kid (.inr y)
  | .inr (.load kid sigs) => (f.stored kid).elim (pure (.quiet, r, f)) fun k => do
      let ok ← each _ fun l => act (.verify l (keys l).1 (text kid l) (sigs l))
      if (∀ l, ok l) ∧ kid ∉ f.loaded then act (.load kid); pure (.loaded k.pk, r, { f with loaded := insert kid f.loaded }) else pure (.quiet, r, f)
  | .inr y => r.elim (pure (.quiet, none, f)) (forward i · f y)

/-! ## The operations in the parties' code -/
/-- What a run holds beside its public values. -/
structure Kept (π : Primitives) (ρ : Row) where
  (sent got : Party ρ → Option (Capsule π) := fun _ => none) (seeds : SeedList ρ := fun _ => none) (roots : Party ρ → Dig := 0)
def Kept.fill (s : Kept π Γ.ρ) (r : Run π Γ.ρ) : Run π Γ.ρ := { r with sent := s.sent, seeds := s.seeds, roots := s.roots }
def Kept.of (r : Option (Run π Γ.ρ)) : Kept π Γ.ρ := r.elim {} fun r => { sent := r.sent, seeds := r.seeds, roots := r.roots }
/-- The run with no capsule, seed or root. -/
def blank (r : Run π Γ.ρ) : Run π Γ.ρ := Kept.fill {} r
def coded : (x : Act π Γ) → Kept π Γ.ρ → Code₅ π Γ (x.Ans × Kept π Γ.ρ)
  | .ora z, s => (·, s) <$> hashed z
  | .describe, s => (·, s) <$> op₅ .describe
  | .toss, s => (·, s) <$> op₅ .toss
  | .deal cm count keys, _ => do
    let s ← sample (Common.unif (Box Γ.ρ))
    let e ← others i none fun j => do
      let e ← op₅ (.crypt (.encaps count j (keys j).2)); let box := Box.only i j (s + (← hashed (.pad i j cm e)))
      pure (some (e, (⟨e.1, box, ← hashed (.tag i j cm e box)⟩ : Parcel π Γ.ρ)))
    pure (fun j => (e j).map (·.2), { sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none })
  | .take _ cms parcels, s => do
    let got ← others i none fun j => do
      let p := parcels j; let e : Capsule π := (p.ct, ← op₅ (.crypt (.decaps p.ct))); let box := Box.only j i p.box
      if p.tag = (← hashed (.tag j i (cms j) e box)) then (fun pad => some (e, box - pad)) <$> hashed (.pad j i (cms j) e) else pure none
    pure (∀ j ≠ i, got j ≠ none, { s with
      got j := (got j).map (·.1), seeds U := if i ∈ U.1 then none else s.seeds U <|> (anyOf (Deals · U)).bind fun j => (got j).map (·.2 U) })
  | .greet _ sid, s => do
    let roots ← each _ fun j => hashed (.root sid {i, j} (among s.seeds {i, j}))
    (·, { s with roots }) <$> others i 0 fun j => (s.got j).elim (pure 0) fun e => hashed (.same sid i j e (roots j))
  | .coin r, s => (·, s) <$> op₅ (.coin (s.fill r))
  | .meet r same, s => (fun e => (∀ j ≠ i, e j = some (same j), s)) <$>
      others i none fun j => (s.sent j).elim (pure none) fun x => some <$> hashed (.same r.sid j i x (s.roots j))
  | .draw r _, s => (·, s) <$> op₅ (.draw (s.fill r))
  | .commit r, s => (·, s) <$> op₅ (.commit (s.fill r))
  | .agree r j, s => (·, s) <$> op₅ (.agree (s.fill r) j true)
  | .check r agree, s => (fun e => (∀ j ≠ i, e j = agree j, s)) <$> others i 0 fun j => op₅ (.agree (s.fill r) j false)
  | .open r, s => (·, s) <$> op₅ (.open (s.fill r))
  | .store r _ kid u t, s => (·, s) <$> op₅ (.store (s.fill r) kid (r.a, t) u)
  | .sign m, s => (·, s) <$> op₅ (.crypt (.sign m))
  | .verify l vk m σ, s => (·, s) <$> op₅ (.crypt (.verify l vk m σ))
  | .load kid, s => (·, s) <$> op₅ (.load kid)
  | .session kid y, s => (·, s) <$> op₅ (.session kid y)
/-- **The checks of a party are `lead` over the parties' code.** -/
def Splits : Prop := ∀ (Γ : Setting) π (i : Party Γ.ρ) x (r : Option (Run π Γ.ρ)) f, control₅ i True True x r f =
  (fun y : (_ × Option _ × _) × Kept π Γ.ρ => (y.1.1, y.1.2.1.map y.2.fill, y.1.2.2)) <$> (lead i x (r.map blank) f).serve (coded i) (Kept.of r)

end Glaze.Game.Generated.Plants
