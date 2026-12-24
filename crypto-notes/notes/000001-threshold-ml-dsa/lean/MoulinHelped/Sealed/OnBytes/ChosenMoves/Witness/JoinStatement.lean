import MoulinHelped.Sealed.OnBytes.ChosenMoves.Filed.CallerStatement
/-! # Helped Moulin: the caller notes a false key file

The claim reads the whole start on a key file in `Filed/CallerStatement`, with its tests. It fails for a caller whose tests let no false file through, and for one that notes the file and refuses the start or later inputs. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
variable {G : Setup}
/-- At the tables o, the file has the hash u and a valid signature under a listed key, report and bytes are short, and its report holds the hash of the bytes, the name in the task and the given key, but shows no listed share on these bytes. -/
def Slips (K : MoulinHelped.Kem) (o : (z : Octet G) → Octet.Ans G z) (s : Filed.Notes) (task : Bytes) (key known : KeyInfo) (old report : Bytes) (σ : Sig) (u h : Dig) : Prop :=
  fixed o (fn (hashIn "holds" [report])) = .pure u ∧ fixed o (fn (hashIn "cohort" [old])) = .pure h ∧
    fixed o ((onBytes K G).verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn u) σ) = .pure True ∧ Brief [report, old] ∧ cohortIn report = List.ofFn h ∧
    (∃ z ∈ s.seen, z.2.1 = known) ∧ Filed.Holds report (((decodeParts task).getD []).getD 5 []) key ∧ ¬ ∃ z ∈ s.seen, Filed.Shows old report z
/-- Each such file is noted, if none was noted before, and the caller that does not halt passes the start and each later input on to the machine. Each task with a name of at most 64 bytes has such a file on any short bytes, beside a listed share that differs in the bytes alone. -/
def JoinNotes : Prop :=
  (∀ (G : Setup) (K : MoulinHelped.Kem) (o : (z : Octet G) → Octet.Ans G z) (R : Model (onBytes K G)) (c : Config (onBytes K G)) (s : Filed.Notes) i run p task period seed key known old report σ new u h,
    s.bad = none → Slips K o s task key known old report σ u h → let y := (s.filed.lookup (255 :: List.ofFn u)).getD (old, report); let f : Filing := ⟨known, old, report, y.1, y.2, u, σ⟩
    (∀ halts, ∀ r ∈ (fixed o ((Filed.serve halts (.join i run p task period seed key known old report σ new) s).serve R.answer c)).support, r.1.2.bad = some f) ∧
    fixed o ((Filed.serve false (.join i run p task period seed key known old report σ new) s).serve R.answer c) =
      fixed o ((Filed.stepping i run (.inr (.open p task period seed (some key) old new)) { s with bad := some f }).serve R.answer c)) ∧
  (∀ (G : Setup) (K : MoulinHelped.Kem) (s : Filed.Notes) (i : Party G) run p y, Filed.serve (K := K) false (.move (.step i run (.inr (.feed p y)))) s = Filed.stepping i run (.inr (.feed p y)) s) ∧
  ∃ (G : Setup) (K : MoulinHelped.Kem), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ Nonempty (Party G) ∧
    ∀ (task old other : Bytes), let name := ((decodeParts task).getD []).getD 5 []; name.length ≤ 64 → old.length < 2 ^ 64 → other ≠ old →
      ∃ (o : (z : Octet G) → Octet.Ans G z) (key : _) (report : _) (σ : _) (u h : _), Slips K o { seen := [(name, key, other)] } task key key old report σ u h
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
