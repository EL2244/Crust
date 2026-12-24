import Rime.Mldsa87.Proof.KeyGeneration.ShellEufCount
import Rime.Mldsa87.Statement.Identity
import Rime.Proof.Bound.RowSide
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell Rime.Tool
open Rime.Identity (scheme hedged GivesUp strip)
open Rime.Bound (made_signer signer_steps sends_on)
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem lift_one (x : Call T) (m : ℕ) (c) : Law.Calls (fun _ => true) (liftR (T := T) (if x.isOra then call else fresh m) c) 1 ∧
    Law.Calls (onBelow fun _ => true) (liftR (T := T) (if x.isOra then call else fresh m) c) (onBelow (fun _ => true) c).toNat := by
  rcases c with c | z
  · exact ⟨fun _ _ => calls_one _, fun _ _ => calls_one _⟩
  · split_ifs
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
    · simp only [liftR]; unfold fresh; split <;> first | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem freshShape (fit : Keygen.Fit T C' ld w) :
    (toRedraw T).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => refused) (fun _ => 1) ∧
    (toRedraw T).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
    (toRedraw T).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1 := by
  obtain ⟨a, b, c⟩ := eufShape G T C' ld w fit
  refine ⟨⟨fun s x o => ?_, a.weigh⟩, ⟨b.first, fun x s _ _ => ?_, b.last⟩, ⟨c.first, fun x s _ _ => ?_, c.last⟩⟩
  · cases x
    case ora z => exact congrArg (Prog.via (liftR call)) (a.host s _ o)
    all_goals cases o
  · exact spends_of (calls_less (Law.calls_mono (calls_via (k := 1) (cnt_serve fit x s).1 fun c => (lift_one x _ c).1) (by omega)))
      (leaves_true _)
  · exact spends_of (calls_via (k := 1) (cnt_serve fit x s).3 fun c => Law.calls_mono (lift_one x _ c).2 (by omega)) (leaves_true _)
theorem strip_steps (L : Scheme) (d : L.Sig) (c) (n) (h : ∀ y, (c (.inl y)).toNat ≤ n) :
    (strip L d).Steps (fun _ => false) c (fun _ => True) n := ⟨fun _ => trivial, fun _ _ _ _ => ⟨h _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
theorem made_strip (L : Scheme) (d : L.Sig) (j : ℕ) : Shaped (strip L d) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False :=
  ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩, strip_steps L d _ 0 fun _ => le_rfl, fun _ _ => trivial, False.elim⟩
theorem made_forger (fit : Keygen.Fit T C' ld w) (i : HonestParty G) (d : G.W.identity.Sig) {j : ℕ} (hj : 1 ≤ j) :
    Shaped ((toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d))) Call.isOra (fun _ => false) (fun _ => ((), (), ()))
      (fun _ => True) (fun _ => 1) (work G w) j False := by
  obtain ⟨a, b, c⟩ := freshShape fit
  obtain ⟨ans, Inv, r, s, -⟩ := made_signer G.W.identity i j
  have s' : (toSigner G.W.identity i).Steps (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) 0 := by
    refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
    simp only [toSigner]; split
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  exact (Shaped.comp' tools lasts hj (fits := fun _ => True) ⟨_, _, a, b, c, fun _ _ => trivial, False.elim⟩
    (Shaped.comp' tools lasts hj (fits := fun _ => True) ⟨ans, _, r, s', signer_steps _ i, fun _ _ => trivial, False.elim⟩
      (made_strip G.W.identity d j))).mono (by simp) fun _ _ => trivial
theorem row : Row := fun G T C' ld w i d fit => by
  refine ⟨(made_forger fit i d le_rfl).solver' tools lasts (fun A => by rw [tools.composes, tools.composes]; rfl) rfl False.elim False.elim,
    fun A N s y => ?_⟩
  obtain ⟨a, -, c⟩ := freshShape fit
  obtain ⟨_, b⟩ := (made_signer G.W.identity i 1).reads
  obtain ⟨_, e⟩ := (made_strip G.W.identity d 1).reads
  exact Law.calls_mono (sends_on tools e (strip_steps _ d _ 1 fun _ => le_rfl) (sends_on tools b (signer_steps _ i) (sends_on tools a c s)) y)
    (by beta_reduce; omega)
end Rime.Mldsa87.Identity
