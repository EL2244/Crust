import Rime.Proof.Bound.RowSide
import Rime.Proof.ExpandA.Row
import Rime.Proof.IdentityClaims
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Bound Rime.Tool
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
theorem leads_rec (T : Signer G) (j : ℕ) : ShapedAbove (Whole.toRec T) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 0 1 j False := by
  obtain ⟨ans, r⟩ := (Whole.shape G T).2
  have s (c : Call T ⊕ Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) :
      (Whole.toRec T).Steps Call.isOra c (fun _ => True) n :=
    ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ⟨ans, _, r, s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], s _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem _root_.Rime.Model.Identity.rows : Model.Identity.Rows := fun G T C' ld w i d fit => by
  have r {j} (hj : 1 ≤ j) := (Shaped.comp' tools lasts hj (leads_rec T j) (made_forger fit i d hj)).mono (w' := 2 * work G w)
    (fits' := fun _ => True) (by simp) fun _ _ => trivial
  refine ⟨(r le_rfl).solver' tools lasts (fun A => ?_) rfl False.elim False.elim,
    ((Shaped.comp' tools lasts (j := 2) one_le_two (Wide.leads_mat T 2) (made_forger fit i d one_le_two)).mono (by simp; omega)
      fun _ _ => trivial).solver' tools lasts (fun A => ?_) rfl False.elim False.elim,
    ((Shaped.comp' tools lasts (j := 2) one_le_two (Wide.leads_mat T 2) (r one_le_two)).mono (by simp; omega)
      fun _ _ => trivial).solver' tools lasts (fun A => ?_) rfl False.elim False.elim⟩
  all_goals simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; rfl
end Rime.Identity
