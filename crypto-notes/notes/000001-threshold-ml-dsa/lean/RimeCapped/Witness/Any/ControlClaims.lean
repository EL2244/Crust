import RimeCapped.Witness.Any.Claims
/-! # Any T of N, controls: masks, their labels, tags and the division of counts

The first three controls take one rule out of the game, at a signer set with at least two holders, and show an event that the proof excludes. Guarded shows
that the same callers fail against the true code, at exactly two holders, on two different messages and with at most 256 parties and attempts. The last control keeps all rules, and shows that the counts and ledgers of the holders add up on one
hidden piece. Steady contradicts the premise on draws, so clauses under it hold on toys alone, and NearClaims has forms of the first three controls that hold beside it. -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
open RimeCapped.Wit (smallChoice)
variable {G : Sharing} {α : Type} (D : Draws G)

/-- Masks, the view and the commitment hash in the label of a mask, and (C9). -/
inductive Rule | masks | labels | tags deriving DecidableEq
/-- Without masks, each mask is 0. Without the view and the commitment hash (and the challenge that this hash gives), the label reads the number of the
attempt alone. Without (C9), each tag is 0,
so the test passes on tags that everyone knows. -/
def rewire (r : Rule) (p : Code D α) : Code D α := p.via fun
  | .inr (.inr (.mask i l x)) => if r = .masks then pure 0 else Code.keyed D (.mask i l x)
  | .inr (.inl (.mask vw j ct c)) => if r = .labels then Code.ask D (.mask 0 j [] 0) else Code.ask D (.mask vw j ct c)
  | .inr (.inr (.tag i l x)) => if r = .tags then pure 0 else Code.keyed D (.tag i l x)
  | c => call c
/-- The holders without the rule r. -/
def without (r : Rule) : Host D := fun a key m s => rewire D r (answer D a key m s)
/-- One session for each pair of a signer set and a message, in turn. Each gives the responses on the attempt j. -/
def turns (x : Input G) (t : Vec 6 Fq) (gid : Dig) (j : Fin G.ρ.K) :
    List (Signers G × Bytes) → (first : ℕ) → Lead D (List (Option (Fin G.ρ.T → Masked)))
  | [], _ => pure []
  | (S, msg) :: l, first => do
    let P : Plan G := ⟨x.1, x.2.1, t, gid, S, first⟩
    let z ← crewed D P (gather D P msg fun _ => some j).run
    pure (z.1.map (·.2.2) :: (← turns x t gid j l (first + #S.honest)))
def sessions (gid : Dig) (j : Fin G.ρ.K) (l : List (Signers G × Bytes)) (x : Input G) : Lead D (List (Option (Fin G.ρ.T → Masked))) := do
  turns D x (← dealt D (others x) gid) gid j l 0
/-- The response with no mask of the holder at the place n. -/
def View.clear (v : View G α) (S : Signers G) (first : ℕ) (n : Fin G.ρ.T) (j : Fin G.ρ.K) : Option Masked :=
  v.state.sessions[number S first n]?.bind (Wit.clear v.key j)
/-- The largest centred value of a response. -/
def reach (z : Masked) : ℕ := size fun p => (z p).valMinAbs

/-- **Without masks a response shows.** Each holder surely sends y + c s on its answering share s, which for the least holder holds all of the hidden piece,
while its test read 1/h of it (Shares). With short draws the response is then short, where the proof needs it uniform modulo 2^20. -/
def Unmasked : Prop := ∀ (G : Sharing) (D : Draws G) gid msg j (S : Signers G), Steady D 1 → 2 ≤ #S.honest →
  odds D (without D .masks) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z] ∧
    ∀ n, S.at n ∉ G.C.1 → v.clear S 0 n j = some (z n))) = 1 ∧
  ∀ η γ1 γ2 γ β, Short D η γ1 γ2 γ β → odds D (without D .masks) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z] ∧
    ∀ n, reach (z n) ≤ γ1 + 49 * (G.N.choose (G.ρ.T - 1) * η))) = 1
/-- **The label of a mask must name the session.** If it omits both the view and the commitment hash, the masks of a holder surely cancel between two
sessions of one signer set. -/
def Cancels : Prop := ∀ (G : Sharing) (D : Draws G) gid msg msg' j (S : Signers G), Steady D 2 → 2 ≤ #S.honest →
  odds D (without D .labels) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'] ∧
    ∀ n, S.at n ∉ G.C.1 → ∃ y ∈ v.clear S 0 n j, ∃ y' ∈ v.clear S #S.honest n j, z n - z' n = y - y')) = 1
/-- The caller tells the party l that no attempt is live, and sends Sign to all others. -/
def split (gid : Dig) (S : Signers G) (msg : Bytes) (l : Party G) : Input G → Lead D (Option (Fin G.ρ.T → Option (Fin G.ρ.K → Bool)) × State G) :=
  run D gid S fun P => (do signs D P {l} (← reveals D P msg {l}) : OptionT (Crew D) _).run
/-- **The proof needs (C9).** Without it each other holder surely sets all its flags, on a view with live attempts that the holder at the place n never
revealed. This is no attack on the key. -/
def Untagged : Prop := ∀ (G : Sharing) (D : Draws G) gid (S : Signers G) msg n, Steady D 1 → 2 ≤ #S.honest → S.at n ∉ G.C.1 →
  odds D (without D .tags) (split D gid S msg (S.at n)) (fun v => pure ((∀ i ∈ S.honest.erase (S.at n), ∀ j, ∃ vw y, (i, S, vw, j, y) ∈ v.state.flags) ∧
    v.state.sessions.length = #S.honest ∧ ∃ u, v.state.sessions[number S 0 n]? = some (S.at n, .revealed u) ∧ ∀ j, u.live j = none)) = 1
/-- **With all rules these callers fail,** at a signer set with two holders. The response of a holder is clear or short, the masks cancel between sessions
on two messages, and a flag shows on the split view, each with a small chance alone. The responses still come if nothing can fail. The toy of Signs meets all
premises, with b = 843. -/
def Guarded : Prop := ∀ (G : Sharing) (D : Draws G) gid msg msg' j (S : Signers G), G.N ≤ 256 → G.ρ.K ≤ 256 → #S.honest = 2 →
  odds D (answer D) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z] ∧
    ∃ n, S.at n ∉ G.C.1 ∧ v.clear S 0 n j = some (z n))) ≤ 1 / 2 ^ 1200 ∧
  (∀ η γ1 γ2 γ β, Short D η γ1 γ2 γ β → let b := γ1 + 49 * (G.N.choose (G.ρ.T - 1) * η); b ≤ 2 ^ 16 →
    odds D (answer D) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z] ∧ ∃ n, S.at n ∉ G.C.1 ∧ reach (z n) ≤ b)) ≤ 1 / 2 ^ 1200) ∧
  (msg ≠ msg' → odds D (answer D) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'] ∧
    ∃ n, S.at n ∉ G.C.1 ∧ ∃ y ∈ v.clear S 0 n j, ∃ y' ∈ v.clear S 2 n j, z n - z' n = y - y')) ≤ 1 / 2 ^ 180) ∧
  (∀ l ∈ S.honest, odds D (answer D) (split D gid S msg l) (fun v => pure (v.state.flags ≠ [])) ≤ 1 / 2 ^ 180) ∧
  (Steady D 2 → odds D (answer D) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'])) = 1)

/-- In the list l each signer set holds one holder, and each holder signs n times. -/
def InTurn (l : List (Signers G)) (n : ℕ) : Prop := (∀ S ∈ l, #S.honest = 1) ∧ ∀ i ∉ G.C.1, l.countP (i ∈ ·.1) = n
/-- The grid sharing with one slot for a session and larger counts. Here ε_Z is about 2^-7 (computed). -/
def long (m : ℕ) (C : One) : Sharing := { grid m C with ρ := { (grid m C).ρ with ns := 1, Qa := 2 ^ 20, Q := 2 ^ 20 } }
/-- **Counts and ledgers add up over the holders.** The corrupt parties sign with each holder in turn, against the true code. For each n that Steady allows,
each holder surely gives n responses, none under a mask, so g n responses read the hidden piece. At a sharing and samplers that meet all premises, the two
ledgers together pass 1.99 times the budget of one in some direction, on some run with a good matrix. So a pool of one budget is not an invariant of the
game. No rate is claimed: the run that shows this has keys and nonces 0 and a constant hash, and it repeats one challenge input. -/
def Adds : Prop := (∀ (G : Sharing) n, 1 ≤ G.ρ.T → ∃ l : List (Signers G), InTurn l n) ∧
  (∀ (G : Sharing) (D : Draws G) gid j l n, Steady D n → InTurn (l.map (·.1)) n → odds D (answer D) (sessions D gid j l) (fun v => pure (
    ∑ i ∈ G.C.1ᶜ, (v.state.books i).res = #G.C.1ᶜ * n ∧ ∀ h, ∀ x ∈ l[h]?, ∃ z, v.out[h]? = some (some z) ∧
      ∀ k, x.1.at k ∉ G.C.1 → v.clear x.1 h k j = some (z k))) = 1) ∧
  ∀ m, 1 ≤ m → m ≤ 256 → ∀ C, let G := long m C; Fit G smallChoice 2 ∧ ∃ D : Draws G, D.Near smallChoice ∧ ∀ gid j l, InTurn (l.map (·.1)) (2 ^ 19) →
    0 < odds D (answer D) (sessions D gid j l) fun v => pure (Good G.ρ smallChoice v.a.2 ∧ v.key.Passes v.checks ∧
      ((∃ u, 1.99 * G.ρ.pool1 * energy u < ∑ i ∈ G.C.1ᶜ, charge1 (v.state.books i).charged u) ∨
        ∃ u, 1.99 * G.ρ.pool2 * energy u < ∑ i ∈ G.C.1ᶜ, charge2 (v.state.books i).charged u))
end RimeCapped.Any.Wit
