import AllLive.Proof.Plan.Facts
/-! # From the game to a dealer that draws its values: games and steps -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
variable {G : Setting}
abbrev Play (G : Setting) := Game (Input G) (Reply G) Output
abbrev isOra : Ora G.r G.κ ⊕ Req G → Bool := Sum.isLeft
/-- The number of honest parties. -/
abbrev honest (G : Setting) : ℕ := #G.Cᶜ
/-- A bound on the calls that a game makes for one request, and for `M` requests with the first and last step. -/
def effort (r : Row) : ℕ := 2 * r.N * r.K + 20 * r.K + r.N ^ 2 + 70 * r.N + 100
def mine (G : Setting) (M : ℕ) : ℕ := effort G.r * (M + 2)
def eks (seeds : G.Party → Dig) (i : G.Party) : G.κ.EK := (G.κ.gen (seeds i)).1
/-- The dealer's values, which `apart` sends to their own table. -/
def own (u : Use G.r) : G.Code u.Ans := H (.deal 0 u)
/-- The games in which the dealer's values lie in a table of their own. -/
def aparted (caps : (G.Party → G.κ.EK) → G.Party → G.Code (G.κ.CT × Key))
    (loader : (G.Party → Dig) → Dealt G.r G.κ → G.Party → Parcel G.r G.κ → G.Code (Option (Signer G.r))) : Play G :=
  .on (V := Apart G) (fun | .inl z => z.law | .inr u => u.law)
    (do let seeds ← sample (unif (G.Party → Dig)); pure (shown (eks seeds), seeds, (State.start : State G)))
    (fun | .inl z, s => (·, s) <$> call (R := Apart G) (.inl z)
         | .inr x, (seeds, s) => (fun y => (y.1, seeds, y.2)) <$>
           (answer (eks seeds) (fun ek => deal own (caps ek) ek) (loader seeds) x s).via apart)
    fun o s => (verdict o s.2).via apart
/-- Honest parties open their parcels. -/
def opening : Play G := aparted (encapsulate own) fun seeds d i => load d.record i (G.κ.gen (seeds i)).2
/-- Honest parties take the dealt values, and those in `F` have a uniform key in place of the shared key. -/
def faked (F : Finset G.Party) : Play G :=
  aparted (fun ek i => do
    let y ← encapsulate own ek i
    if i ∈ F then (y.1, ·) <$> sample (unif Key) else pure y) fun _ => loadDealt
/-- The dealer draws its values. If `blind` holds, an honest parcel holds uniform bytes beside its ciphertext. -/
def dealDrawn (blind : Bool) (ek : G.Party → G.κ.EK) : G.Code (Option (Dealt G.r G.κ)) :=
  if G.κ.Fit ek then do
    let rho ← sample (unif Rho)
    let x ← sample (each G.r.N fun i => G.r.dealtLaw i 32)
    if ∀ i, (x i).isSome then do
      let x (i : G.Party) := (x i).getD 0
      let table ← sample (unif (G.Party → G.Party → Key))
      let keys (i j : G.Party) := table (min i j) (max i j)
      let t := image (← H (.expandA rho)) (∑ i, x i); let head : Head := ⟨rho, high t, low t⟩
      let parcels ← each G.r.N fun i => do
        let c := G.κ.enc (ek i) (← sample (unif Key))
        if i ∈ G.C then wrap head i (pack (x i), keys i) c
        else if blind then (c.1, ·) <$> sample (unif (Share G.r × Key))
        else wrap head i (pack (x i), keys i) (c.1, ← sample (unif Key))
      pure (some ⟨⟨head, ← each G.r.N fun i => H (.parcel (parcels i))⟩, parcels, x, keys⟩)
    else pure none
  else pure none
def drawn (G : Setting) (blind : Bool) : Play G :=
  .on Ora.law (do let seeds ← sample (unif (G.Party → Dig)); pure (shown (eks seeds), seeds, (State.start : State G)))
    (fun | .inl z, s => (·, s) <$> call z
         | .inr x, (seeds, s) => (fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) (dealDrawn blind) loadDealt x s)
    fun o s => verdict o s.2

/-- A claim on each setting and adversary. -/
def Each (P : (G : Setting) → Adversary G → Prop) : Prop := ∀ G A, G.r.Ok → #G.C < G.r.T → P G A
/-- The same for gains that bound the adversary's calls, and at most `M` requests. -/
def Ruled (P : (G : Setting) → Adversary G → Gains → ℕ → Prop) : Prop :=
  Each fun G A => ∀ (v : Gains) M, v.Bounds isOra A → Sends isOra A M → P G A v M
/-- A step that hides `b` names of a type with `n` values. -/
def Hidden {G : Setting} (Γ Γ' : Play G) (A : Adversary G) (v : Gains) (M b : ℕ) (n : ℝ) : Prop :=
  Near (Γ.chance A) (Γ'.chance A) (v.hideX 1 (mine G M) (b / n)) (v.hideE 1 (mine G M) (b / n) + b ^ 2 / (2 * n))
/-- The dealer's bytes (modules Deal/Bytes). -/
def HidesBytes : Prop := Ruled fun G A v M => Hidden (game G) opening A v M 1 (2 ^ 512)
/-- A second parcel for a digest, and a failed decapsulation (modules Deal/Load). -/
def Loads : Prop := Ruled fun G A v M => (opening (G := G)).chance A ≤
  (faked ∅).chance A + honest G * G.κ.fails + honest G * max 0 (v.search 1 (mine G M) (1 / 2 ^ 256))
/-- The hybrid over honest parcels (modules Deal/Cpa). -/
def Fakes : Prop := Each fun G A => (faked ∅).chance A ≤ (faked G.Cᶜ).chance A + ∑ j ∈ G.Cᶜ, advCpa A j
/-- The seeds of pieces (modules Deal/Seeds). -/
def HidesSeeds : Prop := Ruled fun G A v M => Hidden (faked G.Cᶜ) (drawn G false) A v M (32 * G.r.N) (2 ^ 512)
/-- The keys of honest parcels (modules Deal/Blind). -/
def Blinds : Prop := Ruled fun G A v M => Hidden (drawn G false) (drawn G true) A v M (honest G) (2 ^ 256)
end AllLive.Proof
