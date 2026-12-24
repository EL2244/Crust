import RimeCapped.Levers.Earned.Any.Statement
import RimeCapped.Levers.Witness.Any.Claims
/-! # Witnesses for earned responses with levers, for any signer set

No session is played here. SignClaims plays sessions to a signature, and RimeCapped/Levers/Witness/Any plays one under two counts. -/
noncomputable section
namespace RimeCapped.Levers.Earned.AnySet.Wit
open Classical Finset Function Common Levers.Row
open Any.Wit (guess)
open RimeEarned (Price)

/-- The widest sound tests beside the programs Off, score and list of t: each passes just what the premises allow, with no filter. -/
def widest {r : Ints} (t : Programs r) : Programs r :=
  { t with
    passes c := c + (r.row t).fixed ∈ Ball
    admits I c := (r.row t).Admissible I c
    check x s := (r.row t).excess x ≤ 0 ∧ ∀ z < r.counts.length,
      #{i | ∀ y ∈ s i, (r.row t).Admissible y.1 y.2 ∧ (r.row t).level z < nu (ρ := r.row t) y.1 y.2 x} ≤ r.counts.getD z 0 }
/-- **The premises of Figures hold together at row 5** and each corrupt set. Some programs exist, the widest tests are sound, some samplers meet the premise on
draws within the allowance of Figures, and all holders pass their checks with positive chance. The caller that guesses the hidden piece 0 opens no session, lies
within the counts and wins each way with positive chance. The path in the proof has the key 0, whose mass is tiny, so no rate follows. -/
def RowsLive : Prop := ∀ r ∈ rows, Nonempty (Programs r) ∧ ∀ (t : Programs r) C, let G := r.sharing (widest t) C
  (widest t).Sound ∧ (1 / 2 ^ 60 + 0 : ℝ) ≤ 1 / 2 ^ 59 ∧ ∃ D : Any.Draws G, D.Near (r.choice (1 / 2 ^ 60) 0) ∧
    (0 < mean D.key fun k => mean D.checks fun s => ind (k.Passes s)) ∧ ∀ (U : Type) (u : Any.Party G × U) msg,
      let 𝒜 : Attacker D U := fun y => (guess D 0 msg y).via fun m => call (Request.base u m)
      Counted D 𝒜 4 1 ∧ Any.hashes G 4 (4 * 1) ≤ 2 ^ 128 ∧ ∀ w, 0 < chance r.price D 0 w 𝒜
/-- **The widest tests admit a pair:** the vector flat, on each set within the first 34 places of the scored rows. That such a set exists and that the challenge
flat + c° is fit is not stated. -/
def RowsAdmit : Prop := ∀ r ∈ rows, ∀ (t : Programs r) (I : (r.row t).Places), (∀ p ∈ I.1, p.modNat.val < 34) → (widest t).admits I Levers.Wit.flat
/-- **Half the price passes the count.** On credits alone, with no copy, at most 2^44 attempts give more than ⌊2^44/D⌋ responses at the price ⌊D/2⌋. -/
def Halved : Prop := ∀ r ∈ rows, ∃ w : RimeEarned.Credit.World Unit Unit,
  Relation.ReflTransGen (RimeEarned.Credit.Step r.K ⟨r.D / 2, r.C, 4⟩) ⟨0, 0, 0, 0⟩ w ∧ w.att () ≤ 2 ^ 44 ∧ w.copies () = 0 ∧ 2 ^ 44 / r.D < w.res ()
/-- **Respond waits, then answers.** On a written state with one flagged attempt, which is not shown reachable, its owner gets a wait at a credit under D and the masked
response at D or more. -/
def Answers : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) a key (s : Any.State G) i v (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) j x,
  ready j = some x → s.sessions = [(i, .flagged v ready)] → ∀ cr, 1 ≤ pr.cap → let p : Purses G Unit := ⟨[(i, ())], fun _ => ∅, fun _ => cr, 0⟩
    (cr < pr.D → party pr D a key (.respond (i, ()) 0 [j]) (s, p) = pure (.wait, s, p)) ∧
    (pr.D ≤ cr → ∃ s' p', party pr D a key (.respond (i, ()) 0 [j]) (s, p) = (fun z => (.sent [z], s', p')) <$> Any.respond D i key v j x)
end RimeCapped.Levers.Earned.AnySet.Wit
