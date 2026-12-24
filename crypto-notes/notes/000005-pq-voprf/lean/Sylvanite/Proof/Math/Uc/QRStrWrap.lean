import Sylvanite.Proof.Math.Uc.QRStrGen
/-! The wrappers for honest keys and the middle worlds under a tariff. -/
namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q O Kl Leak α : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {K : Wrap.Kit S O} {M : Model Q R} {t : Tariff Q Kl} {cKey cLoad cBlind cEval cFin cVal : ℕ}
  (hC : S.Paces C t cKey cLoad cBlind cEval cFin cVal) (hA : ∀ pk a r x, Runs t none (K.again pk a r x) cEval)
  {lim : ℕ∞} {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF h : ℕ}

namespace Wrap
omit [Fintype O] [Nonempty O] in
theorem low_reads (q : Low) {n} : Reads t (low q : M.Adv Low (Low.Ans Leak) _) n := Pays.call _ (Nat.zero_le _)

theorem tests_reads (s : Own S.St) (ys) {n} : Reads t (tests (M := M) s ys) n := by
  refine Runs.mono (n := S.nOut * 0) (Runs.map (runs_take (fun _ => ?_) _ _) _) (Nat.zero_le _)
  exact low_reads _

def corePace (cLoad cBlind cEval cFin : ℕ) : SimQ → ℕ
  | .accept .. => cEval | .respond .. | .finish .. => cFin | .load _ => cLoad | .start .. => cBlind | _ => 0

include hC hA
theorem core_reads (q s) : Reads t (core (M := M) K q s) (corePace cLoad cBlind cEval cFin q) := by
  cases q <;> simp only [core, corePace]
  iterate 3 exact (low_reads _).map _
  · split
    exacts [(Pays.hon (hA ..)).map _, (low_reads _).map _]
  · split
    · exact .pure ..
    · refine (Runs.bind (n := 0) (low_reads _) fun _ => ?_).mono (Nat.zero_add _).le
      split
      · refine (Pays.hon (hC.finalize ..)).bind (m := 0) fun o => Runs.bind (n := 0) (m := 0) ?_ fun _ => .pure ..
        rcases o with ⟨⟨_, _ | _⟩, _⟩
        exacts [.pure .., tests_reads ..]
      · exact .pure ..
  · exact .pure ..
  · exact .pure ..
  · exact (Pays.hon (hC.load ..)).map _
  · split
    · exact .pure ..
    split
    · exact .pure ..
    split
    · exact (Pays.hon (hC.blind ..)).map _
    · refine (Runs.bind (n := 0) (m := cBlind) (.coin _) fun xs => ?_).mono (Nat.zero_add _).le
      refine Runs.bind' (n := xs.length * 0) (m := cBlind) (runs_mapM (fun x => low_reads (.hide (_, _, x))) _) (fun _ => ?_)
        (Nat.zero_add _).le
      exact (Pays.hon (hC.blind ..)).bind (m := 0) fun _ => .pure ..
  · split
    · exact .pure ..
    refine (Pays.hon (hC.finalize ..)).bind (m := 0) fun o => ?_
    rcases o with ⟨⟨_, _ | _⟩, _⟩
    · exact .pure ..
    · dsimp only
      split
      · exact .pure ..
      · exact (tests_reads ..).bind (n := 0) (m := 0) fun _ => .pure ..

/-- The prices of the middle world. -/
abbrev midPace (n cKey cLoad cEval cVal f : ℕ) : Call (fun _ : Q => False) → ℕ
  | .key _ => cKey + 1 | .upkeep _ => cKey | .eval .. => cEval | .value .. | .check .. => cVal
  | .cli (.load _) => cLoad | .cli (.start ..) => n * cVal | .cli (.finish ..) => f | _ => 0

theorem mid_pays (dec : Bool) (q s) :
    Pays t (Sum.elim (srvPace cKey cLoad cBlind cEval cFin cVal) fun _ => 0) (mid (M := M) K dec lim q s)
      (midPace S.nOut cKey cLoad cEval cVal (2 * S.nOut * cVal) q) := by
  set w : Both → ℕ := Sum.elim (srvPace cKey cLoad cBlind cEval cFin cVal) fun _ => 0
  have sv : ∀ q, Pays t w (toS (M := M) (Leak := Leak) q) (srvPace cKey cLoad cBlind cEval cFin cVal q) :=
    fun q => Pays.call _ le_rfl
  have cl : ∀ q n, Pays t w (toC (M := M) (Leak := Leak) q) n := fun q n => Pays.call _ (Nat.zero_le _)
  have vals : ∀ i a xs, Pays t w (values (M := M) (Leak := Leak) i a (List.take S.nOut xs)) (S.nOut * cVal) :=
    fun _ _ _ => runs_take (n := cVal) (fun _ => (sv _).map _) _ _
  have chk : ∀ e ys, Pays t w (checks (M := M) (Leak := Leak) S.nOut e ys) (S.nOut * cVal) :=
    fun _ _ => (runs_take (n := cVal) (fun _ => (sv _).map _) _ _).map _
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (l | _ | _) <;> simp only [mid, midPace]
  · exact h.elim
  · exact (sv _).map _
  · split; exacts [.pure .., (sv _).map _]
  · split; exacts [.pure .., (sv _).map _]
  · split; · exact .pure ..
    split
    · exact ((Pays.hon (hA ..)).map _).bind (m := 0) fun r => by split <;> exact .pure ..
    · exact (sv _).bind (m := 0) fun r => by split <;> exact .pure ..
  · split; exacts [.pure .., (sv _).map _]
  · split; exacts [.pure .., (sv _).map _]
  · refine (cl _ 0).bind' (m := cLoad) (fun r => ?_) (by omega)
    split
    · refine (Pays.hon ?_).bind (m := 0) fun _ => .pure ..
      cases l; exacts [.pure .., (hC.shorten _).map _]
    · exact .pure ..
  · split; · exact (cl ..).map _
    split; · exact (cl ..).map _
    rw [bind_map_left]
    refine (Runs.coin _ (n := 0)).bind' (fun _ => (cl _ 0).bind (m := S.nOut * cVal) fun r => ?_) (by omega)
    split
    · exact (vals ..).bind (m := 0) fun _ => .pure ..
    · exact .pure ..
  · split; · exact .pure ..
    split; · exact .pure ..
    refine (cl _ 0).bind' (m := S.nOut * cVal + S.nOut * cVal) (fun r => ?_) (le_of_eq (by ring))
    split
    · exact .pure ..
    · exact .pure ..
    have one := fun i a xs (k : _ → _ × Mid) =>
      (vals i a xs).bind' (m := 0) (fun v => Runs.pure _ (k v : (List Leak × Option (List Bytes)) × Mid) 0)
        (show _ ≤ S.nOut * cVal + S.nOut * cVal by omega)
    split
    · exact one ..
    · split
      · exact (chk ..).bind fun _ => (vals ..).bind (m := 0) fun _ => .pure ..
      · exact one ..

theorem mid_reads (b : Bound Z qH u qU qE qV qL qS qF) (r : Reads t Z h) (dec : Bool) :
    Reads t (Prod.fst <$> absorb S.servers (midAdv K dec lim Z) {})
      (tMid S.nOut cKey cLoad cEval cVal h u qU qE qV qL qS qF) :=
  ((reads_absorb hC.servers (Pays.wrap (mid_pays hC hA dec) (b.pays r _ _ _ _ _ _ _) _) _).map _).mono
    (le_of_eq (by unfold tMid; ring))
end Wrap

end Sylvanite.Final.Uc
