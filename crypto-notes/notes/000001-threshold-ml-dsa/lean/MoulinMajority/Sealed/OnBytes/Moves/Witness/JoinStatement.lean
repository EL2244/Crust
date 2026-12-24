import MoulinMajority.Sealed.OnBytes.Moves.Filed.CallerStatement
/-! # The caller notes a false key file

The claim reads the whole start on a key file in `Filed/CallerStatement`, with its tests. It fails for a caller whose tests let no false file through, and for one that notes the file and refuses the start or later inputs. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
variable {G : Setup}
/-- At the tables o, the file has the hash u and a valid signature under a listed key, and its report is short and holds the hash of the committee, the name in the task and the given key, but no listed share. -/
def Slips (T : Site) (K : MoulinMajority.Kem) (o : (z : Octet G) → Octet.Ans G z) (s : Filed.Notes) (task : Bytes) (key known : KeyInfo) (report : Bytes) (σ : Sig) (u : Dig) : Prop :=
  fixed o (fn (hashIn "holds" [report])) = .pure u ∧ fixed o ((onBytes T K G).verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn u) σ) = .pure True ∧ Brief [report] ∧
    (∃ z ∈ s.seen, z.2 = known) ∧ Filed.Holds s.cx report (((decodeParts task).getD []).getD 5 [], key) ∧ ¬ ∃ z ∈ s.seen, Filed.Holds s.cx report z
/-- Each such file is noted, if none was noted before, and the caller that does not halt passes the start and each later input on to the machine. Each task with a name of at most 64 bytes has such a file. -/
def JoinNotes : Prop :=
  (∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : (z : Octet G) → Octet.Ans G z) (R : Model (onBytes T K G)) (c : Config (onBytes T K G)) (s : Filed.Notes) i run p task period seed key known report σ u,
    s.bad = none → Slips T K o s task key known report σ u → let f : Filing := ⟨known, report, (s.filed.lookup (255 :: List.ofFn u)).getD report, u, σ, s.cx⟩
    (∀ halts, ∀ r ∈ (fixed o ((Filed.serve halts (.join i run p task period seed key known report σ) s).serve R.answer c)).support, r.1.2.bad = some f) ∧
    fixed o ((Filed.serve false (.join i run p task period seed key known report σ) s).serve R.answer c) =
      fixed o ((Filed.stepping i run (.inr (.open p task period seed (some key))) { s with bad := some f }).serve R.answer c)) ∧
  (∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (s : Filed.Notes) (i : Party G) run p y, Filed.serve (T := T) (K := K) false (.move (.step i run (.inr (.feed p y)))) s = Filed.stepping i run (.inr (.feed p y)) s) ∧
  ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ Nonempty (Party G) ∧
    ∀ (task other : Bytes) (cx : ℕ → Bytes), let name := ((decodeParts task).getD []).getD 5 []; name.length ≤ 64 → (∀ ρ, (cx ρ).length ≤ 64) → other ≠ name →
      ∃ (o : (z : Octet G) → Octet.Ans G z) (key : _) (report : _) (σ : _) (u : _), Slips T K o { cx := cx, seen := [(other, key)] } task key key report σ u
end MoulinMajority.Sealed.OnBytes.Moves.Making
