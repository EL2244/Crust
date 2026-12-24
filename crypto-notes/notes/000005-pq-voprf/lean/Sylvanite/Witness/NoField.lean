import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.ServerSuites
import Sylvanite.Witness.Fields
import Sylvanite.Proof.Math.Final.LawsLast
/-!
POPRF is lost when the call of H2 leaves out the symbol: one hash call predicts an output. The
attacker's string is not a last query of the unchanged scheme, so it spends no credit.
-/
open ENNReal
namespace Sylvanite.Witness.Live
open Final Final.Model Final.Scheme Suite Seeding Bridge Function Hash Suites
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- H2 on the key id, the tag and the input only. -/
def threeFields (C : Consts P) (kid t x : Bytes) : Bytes := frame (tg C.id 2 0) [kid, t, x]

def hashThree (C : Consts P) (kid t x : Bytes) : Comp Bytes (RB Bytes Block) Bytes :=
  (fun r => encD (digest r)) <$> Comp.ask (R := RB Bytes Block) (threeFields C kid t x)

/-- Where `o` holds an output, the output without the symbol takes its place. -/
def replaceOut (C : Consts P) (kid t x : Bytes) (o : Option Bytes) :
    Comp Bytes (RB Bytes Block) (Option Bytes) :=
  if o.isSome then some <$> hashThree C kid t x else pure none

variable (T : Setting C N)

/-- The specification, except that outputs are `hashThree`. -/
noncomputable def noField : Scheme Bytes (RB Bytes Block) ℕ :=
  let ev := fun (sk : (C.suite N).ServerKey × Bytes) t x => do
    let r ← (spec T).evaluate sk t x
    (r.1, ·) <$> replaceOut C (encD sk.1.kid) t x r.2
  { spec T with
    evaluate := ev
    verify := fun sk t x y => (fun r => (r.1, decide (r.2 = some y))) <$> ev sk t x
    finalize := fun (st : Option (C.suite N).ClientState) resp => do
      let o ← (spec T).finalize st resp
      match st, o.1.2 with
      | some s, some _ => (fun ys => ((o.1.1, some ys), o.2)) <$>
          (Prober.each (hashThree C (encD s.kid) (T.W.tag s.tag)) (T.W.inputs s.inputs))
      | _, _ => pure o
    fn := fun pk ref t x => (spec T).fn pk ref t x >>= replaceOut C ref.tail t x }

/-- The attacker's one hash call. -/
def askThree (C : Consts P) (t x _pk ref : Bytes) : Comp Bytes (RB Bytes Block) (Option Bytes) :=
  some <$> hashThree C (ref.tail.take num(digestBytes)) t x

theorem hashThree_eval (O) (kid t x) :
    (hashThree C kid t x).eval O = PMF.pure (encD (digest (O (threeFields C kid t x)))) := by
  rw [hashThree, eval_map]; exact PMF.pure_map ..

theorem noField_eval (hL : T.Lens) (O) (sk : (C.suite N).ServerKey × Bytes) (t x) : ∃ l o,
    ((spec T).evaluate sk t x).eval O = PMF.pure (l, o) ∧
    ((noField T).evaluate sk t x).eval O = PMF.pure (l, if o.isSome then
      some (encD (digest (O (threeFields C (encD sk.1.kid) t x)))) else none) := by
  obtain ⟨⟨l, o⟩, h⟩ := (laws T hL O).evaluate sk t x
  refine ⟨l, o, h, ?_⟩
  show (((spec T).evaluate sk t x) >>= _).eval O = _
  rw [eval_bind, show ((spec T).evaluate sk t x).eval O = _ from h, PMF.pure_bind, eval_map,
    replaceOut]
  split_ifs
  · rw [eval_map, hashThree_eval, PMF.pure_map, PMF.pure_map]
  · exact PMF.pure_map ..

theorem noField_ge (hL : T.Lens) {tg : Bool} {ε : ℝ≥0∞}
    (he : ∀ t xs, Allowed P.nMain tg t xs → Pr (out (unif _) (once (spec T) t xs) []) (· = false) ≤ ε)
    {t x : Bytes} {Q' : Type} {R' : Q' → Type} {M' : Model Q' R'}
    (X : Simulator (Final.rom Bytes (RB Bytes Block)) M' ℕ) (h : Allowed 1 tg t [x]) :
    1 - ε ≤ (noField T).poprfAdv X (predict (offline (askThree C t x)) (0, t, x)) + 1 / 2 ^ num(digestBits) := by
  refine (defined_one T hL he h).trans (le_trans (le_of_eq ?_)
    (offline_wins _ X ?_ (out_le T.W T.Good T.β)))
  · unfold onKey
    refine congrArg (fun p : PMF Bool => p true) (ro_eq_of_eval _ fun O _ => ?_)
    simp only [eval_bind]
    refine congrArg _ (funext fun ⟨_, k⟩ => ?_)
    rcases k with _ | k
    · rfl
    obtain ⟨l, o, h1, h2⟩ := noField_eval T hL O k.1 t x
    simp only [Option.elim, eval_map]
    erw [h1, h2]
    cases o <;> simp [PMF.pure_map]
  · intro O (sk : (C.suite N).ServerKey × Bytes) pk _ l y hy o ho
    obtain ⟨l', a, -, h2⟩ := noField_eval T hL O sk t x
    rw [h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    have e : ((noField T).ref sk).tail.take num(digestBytes) = encD sk.1.kid :=
      List.take_of_length_le (length_encD sk.1.kid).le
    rw [askThree, e, eval_map, hashThree_eval, PMF.pure_map, PMF.mem_support_pure_iff] at ho
    split_ifs at hy
    exacts [ho.trans hy.2.symm, nomatch hy.2]

/-- Three short fields are not the four fields of H2. -/
theorem three_not_last {kid t x : Bytes} (hk : kid.length ≤ num(digestBytes)) (ht : t.length < 65535)
    (hx : x.length < 65535) : partialInv (h2In C) (threeFields C kid t x) = none := by
  refine partialInv_none.2 fun ⟨k, e⟩ => ?_
  have l : (threeFields C kid t x).length < 2 ^ 64 := by
    simp [threeFields, frame, Fips202.length_bytesOfLane]; omega
  have := (frame_inj (fun y hy => (le_length_frame hy).trans_lt ((congrArg List.length e).trans_lt l))
    (fun y hy => (le_length_frame hy).trans_lt l) e).2
  simp at this

theorem noField_paid (D : Data C N) {t x : Bytes} (ht : t.length < 65535) (hx : x.length < 65535) :
    Paid (M := Rom) D.spec D.last.parse (predict (offline (askThree C t x)) (0, t, x)) := by
  refine ⟨trivial, fun k g _ => ?_⟩
  rcases k with ⟨l, _ | k⟩
  · exact ⟨trivial, fun _ _ _ => trivial⟩
  refine ⟨fun p hp => ?_, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
  have : D.last.parse (threeFields C (k.2.tail.take num(digestBytes)) t x) = none :=
    congrArg (Option.map _) (three_not_last (List.length_take_le ..) ht hx)
  exact absurd (this ▸ hp) (by simp)

set_option maxRecDepth 8000
variable {t x : Bytes} {Q' : Type} {R' : Q' → Type} {M' : Model Q' R'}
  (X : Simulator (Final.rom Bytes (RB Bytes Block)) M' ℕ)

protected theorem _root_.Sylvanite.SuiteId.noField_won (s : SuiteId) (h : Allowed 1 s.tagged t [x]) : 1 - 1 / 2 ^ 70 ≤ (noField s.setting).poprfAdv X
    (predict (offline (askThree s.C t x)) (0, t, x)) :=
  bits_le (noField_ge s.setting s.lens (fun _ _ => s.once) X h) (small_of s.err_le).2.1

end Sylvanite.Witness.Live
