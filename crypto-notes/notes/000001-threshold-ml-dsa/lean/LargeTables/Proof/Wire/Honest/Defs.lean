import LargeTables.Statement.Wire.Honest
import LargeTables.Proof.Signer.Honest.May
import LargeTables.Proof.Wire.Sums

/-! # Honest runs on messages: hosts, messages as functions, and what the parts state -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Guide Stocked)
variable {p : Profile} {R : Rings p}

abbrev Tables (R : Rings p) := (z : Table R) → z.Val
abbrev St (R : Rings p) := Tally R × Stock R
variable (H : Bytes → Out) (g : Tables R) (C : Finset p.Party) (Q : ℕ) (C' : Finset p.Party) (key : Key)
/-- The game under fixed oracles. -/
def below : (x : Bytes ⊕ Turn R) → Stock R → PMF (Two (fun _ => Out) Turn.Reply x × Stock R)
  | .inl z, s => pure (H z, s)
  | .inr x, s => fixed (oracles H g) (turn C Q C' (exactNoise p.dev · 0) key x s)
/-- The clerk over the game. -/
def host (named : Item → Named R) (e : Name → Vec 5 Fq) : (x : Bytes ⊕ Call p) → St R → PMF (Two (fun _ => Out) Call.Reply x × St R) :=
  under (below H g C Q C' key) (clerk C named e)

/-! ## Messages as functions of the tables -/
def keyAt (u : Use) (v : View p) (i : ℕ) (j : p.Party) : R.K := g (.key u v i j)
def keysOf (j : p.Party) : (l : Label p) → l.Msg R
  | .number v => Pi.single j (keyAt g .wrap v 0 j)
  | .release v => fun i => (Pi.single j (keyAt g .lock v i j), Pi.single j (keyAt g .next v i j))
  | _ => 0
def bodyAt (v : View p) (i : Fin 16) (j : p.Party) : (Terms R × Terms R) × Vec 5 Fq :=
  g (.hash (.body v i j (keyAt g .wrap (numbered v) 0 j, (List.range i).map fun n => keyAt g .next (home v n) n j)))
def bodiesOf (j : p.Party) : (l : Label p) → l.Msg R × l.Shut R
  | .release v => let b (i : Fin 16) := if p.chain ∧ Released v i then bodyAt g v i j else 0
    (Label.gather j (.release v) fun _ i => (b i).1, fun i => (b i).2)
  | _ => 0
def macsOf (v : View p) (j : p.Party) (y : Numbers R) : Terms R := fun k => if k ∈ (keepers v.list.signers \ C).erase j then g (.mac v j k y) else 0
def lockAt (v : View p) (i : Fin 16) (j : p.Party) (k : R.K) : Vec 5 Fq := g (.hash (.lock v i j k))
def shutOf (m : Mine R) (j : p.Party) (chals : List Chal) : (l : Label p) → l.Shut R
  | .number v => ((m.numbers chals v, macsOf g C v j (m.numbers chals v)) : Numbers R × Terms R) + g (.hash (.wrap v j (keyAt g .wrap v 0 j)))
  | .release v => fun i => if Released v i then m.response (position v i).attempt (chals.getD i 0) + lockAt g v i j (keyAt g .lock v i j) else 0
  | _ => 0
def msgOf (m : Mine R) (j : p.Party) (chals : List Chal) (A : Mat) (y : Pair) (l : Label p) : l.Msg R × l.Shut R :=
  (l.gather j fun O => m.term j A y l O + keysOf g j l + ∑ i ∈ (O \ C).erase j, signed j i ((g (.pads l) : Sym2 p.Party → l.Msg R) s(j, i)),
    shutOf g C m j chals l) + bodiesOf g j l

/-! ## The points after the stock -/
/-- The points of the honest parties are those of the values in V, of the blinds b, and of zeros at C'. -/
structure Shared (n : ℕ) (V : Vault p) (b : Name → Fin p.T → R.K) (m : p.Party → Mine R) : Prop where
  coin : ∀ k < 2, ∀ j ∉ C, (m j).coin k = R.ptsK.fill R.slotK C' (R.enc (V.coins k)) 0 j
  blind : ∀ a < n, ∀ j ∉ C, ∀ i, ((m j).attempt a).blind i = R.ptsK.fill R.slotK C' (b a i) 0 j
  bit : ∀ κ < 2 * n, ∀ j ∉ C, ∀ i, ((m j).kit κ).bit i = R.ptsK.fill R.slotK C' (if (V.kits κ).Passes i.val then 1 else 0) 0 j
  masked : ∀ a < n, ∀ κ < 2 * n, ∀ c, ∃ y, ((R.long.tr y).val : Long) = statistic key.2 (V.nonces a) c + (V.kits κ).mask ∧
    ∀ j ∉ C, (m j).masked a κ c = R.long.fill {R.base} C' (fun _ => y) 0 j
  response : ∀ a < n, ∀ c, ∀ j ∉ C, (m j).response a c = bundled (R := R) C' (V.masks a + modq (scale c key.2.1)) 0 j
/-- The key and the stock, before the lists. -/
def opening (named : Item → Named R) (v : Choices p) : PMF (List Sums × St R) := do
  let r ← lawWith (host H g C Q C' key named 0) (ask .key) ({}, {})
  if r.1 = some key.pub then lawWith (host H g C Q C' key named 0) (stock C v key.pub) r.2 else pure ([], r.2)
/-- The state after the stock. -/
structure Opened (v : Choices p) (b : Name → Fin p.T → R.K) (sums : List Sums) (s : St R) : Prop where
  tally : s.1 = {}
  book : Stocked C v key.pub sums s.2.desk.book
  shifts : s.2.desk.shifts = fun _ => none
  shared : Shared C C' key v.stock s.2.vault b s.2.desk.mine
  beyond : sums.length = v.stock ∧ ∀ a, v.stock ≤ a → s.2.vault.masks a = 0

/-- **The stock.** The key shows, each end has the state above, and one end has zero nonces, quiet sums, blinds 1 and kits with chosen verdicts. -/
def PartStock : Prop := ∀ (p : Profile) (R : Rings p) (H : Bytes → Out) (g : Tables R) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (named : Item → Named R)
  (v : Choices p), Runs C Q v key → Wired C C' named key →
  (∀ r ∈ (lawWith (host H g C Q C' key named 0) (ask .key) ({}, {})).support, r.1 = some key.pub) ∧
  (∀ r ∈ (opening H g C Q C' key named v).support, ∃ b, Opened C C' key v b r.1 r.2) ∧
  ∀ (c : Name → Chal) (pass : Name → Prop), Verdict → (∀ κ, MoulinTables.Fit (c κ) ∧ MoulinTables.ShortShift (MoulinTables.shift (c κ) key.2)) →
    ∃ r ∈ (opening H g C Q C' key named v).support, Opened C C' key v 1 r.1 r.2 ∧
      (∀ a < v.stock, r.2.2.vault.nonces a = 0 ∧ r.2.2.vault.masks a = 0 ∧ r.1.getD a 0 = MoulinTables.Honest.quiet key.1.2 0) ∧
      ∀ κ < 2 * v.stock, ((r.2.2.vault.kits κ).Passes (index (statistic key.2 0 (c κ) + (r.2.2.vault.kits κ).mask)) ↔ pass κ)

end LargeTables.Wire.Calm
