import Refine.NilasRoot.Statement.Faces
import Refine.NilasRoot.Statement.StockRoot
import Refine.NilasRoot.Proof.Game.Tables
import Refine.NilasRoot.Witness.Serial
import Refine.Nilas.Witness.Stock
/-! # Faces of the named roots, and testers for FIPS 204 -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Common.Threshold Refine.Nilas.Code Classical
open _root_.NilasRoot (Root sharedH graupelHash moulinHash majorityHash gyreHash)

variable {Y : Setting} {O : _root_.NilasRoot.Oracles} (ι : sharedH.Among O) (t : Tables Y ι.rest)
/-- The table on the root's own names for its oracles. -/
def named (x : O.Z) : O.V x := if h : ∃ y, ι.point y = x then
  cast ((ι.val _).symm.trans (congrArg O.V h.choose_spec)) (t (.inl (.h h.choose))) else t (.inr ⟨x, h⟩)
theorem fixed_named {α : Type} (p : O.Code α) : Common.fixed t (ofRoot (p.via ι.place)) = Common.fixed (named ι t) p := by
  refine (fixed_ofRoot t _).trans (fixed_via _ _ (fun x => ?_) p)
  unfold _root_.NilasRoot.Oracles.Among.place named
  split <;> rfl
theorem named_point (y : Bytes) : named ι t (ι.point y) = cast (ι.val y).symm (t (.inl (.h y))) := by
  have h : ∃ y', ι.point y' = ι.point y := ⟨y, rfl⟩
  have e : h.choose = y := ι.inj h.choose_spec
  rw [named, dif_pos h]
  exact eq_of_heq ((cast_heq ..).trans ((show HEq (t (.inl (.h h.choose))) (t (.inl (.h y))) by rw [e]).trans (cast_heq ..).symm))
theorem named_rest {x : O.Z} (h : ¬ ∃ y, ι.point y = x) : named ι t x = t (.inr ⟨x, h⟩) := dif_neg h

theorem scheme_face {τ : Types} {X : Scheme τ O.Z O.V} (M : Model X) (C level) (enc : τ.Msg → Bytes) (msg : Bytes → τ.Msg)
    (sig : Sig → τ.Sig) (h1 : ∀ m, enc (msg m) = m) (h2 : ∀ m, msg (enc m) = m) (h3 : Function.Surjective sig)
    (pk : Tables Y ι.rest → τ.Key → PK) (hv : ∀ t pub k m σ, Common.fixed (named ι t) (X.verify pub k (msg m) (sig σ)) =
      Common.fixed t.nilas (accepts Nilas.hashH 55 (pk t k) m σ)) :
    HasFace Y (Root.scheme ι M C enc level) fun t k _ => pk t k := fun holds both anchors => by
  have law (t : Tables Y ι.rest) (k m) (w : Forgery τ) (s : Config X) :
      Common.fixed t (ofRoot ((Root.scheme ι M C enc level).valid k m w s)) =
        (Common.fixed (named ι t) (X.verify s.log.pub w.origin.key w.msg w.sig)).map fun v =>
          (v ∧ M.Protects s.log (strictAt level) w.origin) ∧ w.origin.key = k ∧ enc w.msg = m := by
    refine (fixed_named ι t _).trans ((fixed_map ..).trans ?_)
    rw [show Common.fixed (named ι t) (M.valid s.log level w) = _ from fixed_map .., PMF.map_comp]; rfl
  refine ⟨⟨Holding τ, (·.key), fun h m σ => ⟨h, msg m, sig σ⟩, fun t h _ => pk t h.key,
    fun _ h _ s => M.Protects s.log (strictAt level) h, holds, both, anchors, fun t h m σ s => ?_, fun t k m w s hw => ?_⟩,
    rfl, rfl, rfl, fun _ _ _ => rfl⟩
  · rw [law, hv]; simp only [h1, and_true]
  · rw [law] at hw
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 hw
    obtain ⟨-, rfl, rfl⟩ := of_eq_true e
    obtain ⟨σ, e⟩ := h3 w.sig
    exact ⟨w.origin, σ, rfl, by rw [h2, e]⟩
/-- The games' verifier reads the table of `H` alone. -/
theorem accepts_on {Q : Type} {R : Q → Type} (f : (x : Q) → R x) (hash : Bytes → Prog Q R Out) (g : Y.Table)
    (h : ∀ y, Common.fixed f (hash y) = PMF.pure (g (.h y))) (k m σ) :
    Common.fixed f (accepts hash 55 k m σ) = Common.fixed g (accepts Nilas.hashH 55 k m σ) := by
  have fb : ∀ {α β : Type} (p : Prog Q R α) (k : α → Prog Q R β),
    Common.fixed f (p >>= k) = (Common.fixed f p).bind fun x => Common.fixed f (k x) := fun p k => fixed_bind f p k
  have fp : ∀ {α : Type} (x : α), Common.fixed f (pure x : Prog Q R α) = PMF.pure x := fun _ => rfl
  simp only [accepts, verify, recompute, digest, fb, h, fp, PMF.pure_bind]
  rfl

theorem stockFace : StockFace := fun _ _ _ holds both anchors =>
  ⟨⟨Unit, id, fun _ _ σ => σ, fun _ _ s => .of s.1.1 s.1.2, fun _ _ _ _ => True, holds, both, anchors, fun t _ m σ s => by
    simp only [and_true]
    exact ((fixed_ofRoot t _).trans (accepts_on _ _ t.nilas (fun _ => rfl) ..)).trans (PMF.map_id _).symm,
    fun _ _ _ w _ _ => ⟨(), w, rfl, rfl⟩⟩, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => trivial⟩
theorem namedFaces : NamedFaces := by
  refine ⟨⟨fun z => ?_, fun z => ?_, fun z => ?_, fun p z => ?_⟩, fun Y => ?_⟩
  · show Countable (Graupel.Oracle.Ans z.1)
    rcases z with ⟨x, -⟩; cases x <;> infer_instance
  · show Countable (Moulin.IdealSigner.Oracle.Answer z.1)
    rcases z with ⟨x, -⟩; cases x <;> infer_instance
  · show Countable (Moulin.Proof.Box.Ora.Ans z.1)
    rcases z with ⟨x, -⟩; cases x <;> infer_instance
  · show Countable (Gyre.Engine.Scheme.Oracle.Ans p z.1)
    rcases z with ⟨x, -⟩; cases x <;> infer_instance
  refine ⟨fun Z₀ L holds both anchors => ⟨⟨Unit, id, fun _ _ σ => σ, fun _ _ s => .of s.1.1 s.1.2, fun _ _ _ _ => True, holds,
    both, anchors, fun t _ m σ s => ?_, fun _ _ _ w _ _ => ⟨(), w, rfl, rfl⟩⟩, rfl, rfl, rfl, fun _ _ _ => rfl⟩, fun E F T N C => ?_, fun Q C => ?_,
    fun G level => ?_, fun p E => ?_⟩
  · simp only [and_true]
    exact ((fixed_ofRoot t _).trans (accepts_on _ _ t.nilas (fun _ => rfl) ..)).trans (PMF.map_id _).symm
  · exact scheme_face (τ := Graupel.types) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id (fun _ k => k)
      fun t _ k m σ => accepts_on (named graupelHash t) (fun x => call (Graupel.Oracle.H x)) t.nilas
        (fun y => congrArg PMF.pure (named_point graupelHash t y)) k m σ
  · refine scheme_face (τ := MoulinUnaided.τ) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id _ fun t _ k m σ => ?_
    rw [← named_rest moulinHash t]
    exact accepts_on (named moulinHash t) (fun x => call (Moulin.IdealSigner.Oracle.hash x)) t.nilas
      (fun y => congrArg PMF.pure (named_point moulinHash t y)) _ m σ
  · refine scheme_face (τ := MoulinMajority.Threshold.types G) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id _
      fun t _ k m σ => ?_
    rw [← named_rest majorityHash t]
    exact accepts_on (named majorityHash t) (fun x => call (Moulin.Proof.Box.Ora.h x)) t.nilas
      (fun y => congrArg PMF.pure (named_point majorityHash t y)) _ m σ
  · exact scheme_face (τ := Gyre.Engine.Scheme.types p) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id
      (fun _ k => k) fun t _ k m σ => accepts_on (named (gyreHash p) t) (fun x => call (Sum.inl x)) t.nilas
        (fun y => congrArg PMF.pure (named_point (gyreHash p) t y)) k m σ

theorem noDraw_programs (G Λ p k m σ) : NoDraw ((programs G Λ p).verify k m σ) := by
  have r (x) : NoDraw (readLong Λ x) := fun _ _ _ _ => trivial
  exact _root_.NilasRoot.noDraw_bind (_root_.NilasRoot.noDraw_bind (r _) fun _ => _root_.NilasRoot.noDraw_bind (r _) fun _ =>
    _root_.NilasRoot.noDraw_bind (r _) fun _ => _root_.NilasRoot.noDraw_bind (r _) fun _ => trivial) fun _ => trivial
theorem stockFits : StockFits := fun T row s G Λ => by
  refine ⟨programs G Λ _, programs_standard G Λ _, ⟨?_, fun k m => ?_, fun pk m σ => ?_⟩, noDraw_programs G Λ _,
    ⟨⟨outsideWith _ (fun g a => standardAnswers (Fips204.xofOf (Λ.long fun x => g (.h x)) (setG G a)))
      (fun g a x hx => out_long _ (setG G a) hx) (fun g a => ?_) (fun g a => standard_short _ g a _), setG G, setAt_setG G,
      fun g a => standard_is _ g a _⟩, _, _, fun g a => ⟨serial_with _ g a _, apart_with _ g a _⟩⟩, fun S f h hf =>
    ⟨S.calls (programs_standard G Λ _), ⟨fun a pk m σ => (Mldsa.Filled (Mldsa.par (setFrom (setOf pk))) pk ∧ ·) <$>
      (programs (S.G' a) Λ (Mldsa.par (setFrom (setOf pk)))).verify pk m σ,
      fun g a pk m σ => ?_, f, fun g a => (hf g a).1, h, fun g a => (hf g a).2⟩, rfl,
      fun a k m σ => (Nilas.Programs.calls_verifyP (calls_readLong Λ) _ _ _).map.map.mono (by decide)⟩⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0)
      (Nilas.Programs.calls_keyGenP (calls_readLong Λ) _).map (fun _ => trivial) (by cases s <;> decide)
  · refine Prog.Calls.sample_bind fun _ => ?_
    cases k.secret
    exacts [trivial, (Nilas.Programs.calls_signP (calls_readLong Λ) _ _ _).map.mono (by cases s <;> decide)]
  · exact (Nilas.Programs.calls_verifyP (calls_readLong Λ) _ _ _).map.mono (by decide)
  · obtain ⟨A, hA, e⟩ := (setAt_setG G a).1
    show Fips204.matrixOf (setG G a) _ _ = _
    rw [Fips204.matrixOf, Option.mem_def.1 hA]; exact e
  · rw [fixed_onH, Hop.fixed_map, (programs_standard (S.G' a) Λ _ _).2.2, PMF.pure_map]
    have e : setOf pk = Refine.Nilas.setNo (setFrom (setOf pk)) := by unfold setOf; split <;> rfl
    exact congrArg _ (propext (((S.standard g a).verify _ ..).symm.trans (by rw [← e]; rfl)))
theorem works_weak {O : _root_.NilasRoot.Oracles} {G : _root_.NilasRoot.Challenger O} {c w} (h : G.Works true c w) :
    G.Works false c w := by
  obtain ⟨J, f, h⟩ := h
  simp only [_root_.NilasRoot.within_iff] at f h
  exact ⟨J, _root_.NilasRoot.within_iff.2 f.weak, fun x s j => _root_.NilasRoot.within_iff.2 (h x s j).weak⟩
theorem solversFit : SolversFit := by
  refine ⟨⟨⟨fun z => z.elim, fun z => z.elim⟩, fun L => works_weak (_root_.NilasRoot.Main.allCalls.1 _ L)⟩,
    ⟨⟨[Out, Mat, Moulin.IdealSigner.Oracle.Answer (.weights default default)], ?_, ?_⟩,
      fun Q C => works_weak (_root_.NilasRoot.Main.allCalls.2 Q C)⟩,
    ⟨[Out, Mat, Moulin.Proof.Box.Ora.Ans (.tie default default)], ?_, ?_⟩,
    fun G level => works_weak (_root_.NilasRoot.Main.moulinMajorityWorks G level true)⟩
  · rintro ⟨_ | _ | _, _⟩
    exacts [⟨(inferInstance : Fintype Out), (inferInstance : Nonempty Out), rfl⟩,
      ⟨(inferInstance : Fintype Mat), (inferInstance : Nonempty Mat), rfl⟩,
      ⟨(inferInstance : Fintype (Moulin.IdealSigner.Oracle.Answer (.weights default default))),
        (inferInstance : Nonempty (Moulin.IdealSigner.Oracle.Answer (.weights default default))), rfl⟩]
  · rintro ⟨_ | _ | _, _⟩
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
  · rintro ⟨_ | _ | _, _⟩
    exacts [⟨(inferInstance : Fintype Out), (inferInstance : Nonempty Out), rfl⟩,
      ⟨(inferInstance : Fintype Mat), (inferInstance : Nonempty Mat), rfl⟩,
      ⟨(inferInstance : Fintype (Moulin.Proof.Box.Ora.Ans (.tie default default))),
        (inferInstance : Nonempty (Moulin.Proof.Box.Ora.Ans (.tie default default))), rfl⟩]
  · rintro ⟨_ | _ | _, _⟩
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
end Refine.NilasRoot.Code
