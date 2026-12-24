import Sylvanite.Spec.Code.Pw.Works
import Sylvanite.Proof.Impl.Pw.Restart
import Sylvanite.Proof.Impl.Pw.LimitPlay
import Sylvanite.Proof.Impl.Pw.RecoverApi
import Sylvanite.Proof.Math.Passwords.Login.LiveSuites
/-! A story in code fails as seldom as its specification; the shapes of refs.rs describe the suites. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Sylvanite.Pw.Login Code Suites
variable {η K St SK : Type} {ans : ∀ q : Call K St SK, η → q.Ans × η}

theorem newKey_agrees (T : RecoverPlay.ShortRefs ans) (c) : AgreesE ans (fun a b => a = b ∧ b.stretch = c ∧ b.kref.length < 256)
    (newKey ans c) (Sylvanite.Pw.newKey c) := fun h => by
  have lift : ∀ q : OQ K St SK, AgreesE ans Eq (ExceptT.lift (Run.ask ans q)) (call (.oprf q)) :=
    fun q _ => ⟨_, _, _, rfl, rfl, rfl⟩
  refine AgreesE.bind (R := fun a b => a = b ∧ ∀ k ∈ b, k.2.2.length < 256)
    (fun h => ⟨.ok _, .ok _, _, rfl, rfl, rfl, T h⟩) ?_ h
  rintro (_ | ⟨sk, pk, kref⟩) _ ⟨rfl, l⟩
  · exact .throw _
  refine (lift (.validate pk kref)).bind ?_
  rintro (_ | k) _ rfl
  exacts [.throw _, .pure ⟨rfl, rfl, l _ rfl⟩]

theorem keys_agrees (T : RecoverPlay.ShortRefs ans) (cs : List Stretch) :
    AgreesE ans (fun a b => a = b ∧ b.map (·.stretch) = cs ∧ ∀ k ∈ b, k.kref.length < 256)
      (cs.mapM (newKey ans)) (cs.mapM Sylvanite.Pw.newKey) := by
  induction cs with
  | nil => exact .pure ⟨rfl, rfl, by simp⟩
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine (newKey_agrees T c).bind ?_
    rintro a _ ⟨rfl, e, l⟩
    refine ih.bind ?_
    rintro b _ ⟨rfl, e', l'⟩
    exact .pure ⟨rfl, by simp [e, e'], by simpa using ⟨l, l'⟩⟩

theorem Setting.works (X : Setting) {cs ε} {p : Sylvanite.Pw.Story} {pc : X.Story} (hl : (Sylvanite.Pw.told cs p).Linear)
    (h : ∀ O ks, ks.map (·.stretch) = cs → (∀ b ∈ ks, b.kref.length < 256) →
      AgreesE ((X.coins O).ans X.hard) Eq (pc O ks) (p ks))
    (w : Sylvanite.Pw.Works (X.S.mapLeak Code.noAttempt) X.hard cs p ε) : X.Works cs pc p ε := by
  have s := X.same .rom hl (cg := fun O => told ((X.coins O).ans X.hard) cs (pc O)) (fun O => ⟨Eq,
    Agrees.map (R := Both Eq) (AgreesE.bind (keys_agrees (RecoverPlay.shortRefs X O) cs) (by
      rintro a _ ⟨rfl, e, l⟩
      exact h O a e l)) (fun a b x => by
        rcases a with _ | a <;> rcases b with _ | b <;> first | exact x.elim | cases x; rfl),
    fun q => q.elim, fun _ _ _ e => e, fun _ _ _ e => e⟩) fun _ _ => ⟨rfl, rfl⟩
  exact ⟨s, ((s (pure ())).1 (fun _ => Classical.arbitrary _) false).trans_le w⟩

/-- The shape that the code gives to the references of suite `id`, and to no other string another one. -/
theorem code_shape {id : U8} {s} (twice hard short) (es : sylvanite_core.suites.suite id = .ok (some s))
    (h5 : Scheme.Known id.val) (ht : s.tau.val = 2) :
    let sh : Shape := ⟨decide (s.mode ≠ sylvanite_core.params.MODE_PLAIN), (Api.sizesN s).minReq, (Api.sizesN s).maxReq, (Api.sizesN s).resp⟩
    let shape k := ((Given.code id twice hard short).shape k).map shapeV
    (∀ k x, shape k = some x → x = sh) ∧ ∀ k, k.head? = some id.bv → k.length = num(digestBytes + 1) → shape k = some sh := by
  intro sh shape
  obtain ⟨s', es', hs⟩ := Scheme.naming.shape id h5
  cases Result.ok_injective (es.symm.trans es')
  obtain ⟨_, e, t, rfl, hs⟩ := WP.spec_imp_exists hs
  obtain ⟨h1, h2, h3, -, h4, -, h6, h7, h8⟩ := hs
  have hd : ∀ {k : Str}, (bv k).head? = some id.bv → k.val.head? = some id := fun {k} h => by
    rw [bv, bytesV, List.head?_map, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, ey⟩ := h
    rw [hy, U8.bv_eq_imp_eq _ _ ey]
  have one : ∀ k x, shape k = some x → x = sh := fun k x h => by
    simp only [shape, Given.code] at h
    split at h
    swap; · cases h
    obtain ⟨y, g, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b, eb, h⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨o, eo, ho, -⟩ := WP.spec_imp_exists (lengths_spec b)
    rw [eo, value_ok] at h
    obtain ⟨-, c, u, n, rfl⟩ := ho y h
    have ek : bv b = k := by
      rcases slice_cases k with ⟨-, e⟩ | ⟨-, s', e, h⟩ <;> rw [e] at eb <;> cases eb
      exact h
    obtain rfl := Option.some.inj (n.2.2.2.2.symm.trans (hd (ek ▸ ‹_›)))
    cases Result.ok_injective (e.symm.trans n.1)
    simp only [shapeV, sh, h6, h7, h8, ← h3, Bool.decide_eq_true]
  refine ⟨one, fun k h l => ?_⟩
  obtain ⟨b, eb, rfl⟩ := slice_of_fits (b := k) (fits_of_le (by omega))
  obtain ⟨o, eo, -, ho⟩ := WP.spec_imp_exists (lengths_spec b)
  rcases o with _ | y
  · exact (ho rfl id t ⟨e, h2.2 ht, tagged_one e (h2.2 ht), by simpa [bv, bytesV, h4] using l.symm, hd h⟩).elim
  have : shape (bv b) = some (shapeV y) := by simp only [shape, Given.code, h, if_true, eb, Option.bind_some, eo, value_ok]; rfl
  rw [this, one _ _ this]

end Sylvanite.Impl.Pw
