import Sylvanite.Spec.Cost.Drive
import Sylvanite.Spec.WireGames
import Sylvanite.TCB.Traces.SeqReduce
/-! The reductions of one-more unforgeability: code/reduce/src/omu.rs under the driver. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Leak Seeding

/-- `omu::step` with its constants `cf` and `cx`. -/
@[reducible] noncomputable def omuProgram (cf : omu.Conf) (cx : params_ctx.Ctx) : Program where
  σ := omu.Phase
  init := .Fresh
  step O := @omu.step (Hasher.oracle O) cf cx
  stepTr O := @Of.sylvanite_reduce.omu.step.tr (Hasher.oracle O) oracleTr cf cx
  route := publish.is_public
  routeTr := Of.sylvanite_reduce.publish.is_public.tr
  seq := Seq.of.sylvanite_reduce.omu.step cf cx

/-- The constants for a kind of challenge and a column, with the Gaussian's table `cs`. -/
def confOf {n : Usize} (cs : Array U64 n) (bits : U32) (kind col : ℕ) : omu.Conf :=
  ⟨⟨.ofNat _ kind⟩, ⟨.ofNat _ col⟩, .from cs.val (by scalar_tac), bits⟩

variable {S : Suite} (o : S.H.Out → Bytes)

/-- The calls of a forger; `o` writes an output. -/
def omuCodec : Codec (WOQ S) WOR where
  enc
    | .inl b => (1#u8, [b])
    | .inr (.eval info req) => (2#u8, [info, req])
    | .inr (.check info input out) => (3#u8, [info, input, o out])
  dec
    | .inl _, m => fun i => Hash.wordAt (m.headD []) i
    | .inr (.eval ..), m => m.head?
    | .inr (.check ..), m => !m.isEmpty
  direct := false

/-- The forgery: its tag, its pairs, and an end mark. -/
def omuOut (f : WForgery S) : List Msg :=
  (4#u8, [f.1]) :: f.2.map (fun io => (5#u8, [io.1, o io.2])) ++ [(6#u8, [])]

/-- The reduction on the challenge `x`. Its output is the machine's last verdict. -/
noncomputable def omuMachine {X : Type} {RX : X → Type} (dec : List Bytes → Option X)
    (enc : ∀ x, RX x → List Bytes) (cf : omu.Conf) (cx : params_ctx.Ctx) (x : List Word)
    (A : Bytes → timed.Adv (WOQ S) WOR (Option (WForgery S))) : Machine X RX (Option Bool) :=
  Upper.compile (Option.map (fun r => !(r.getLastD []).isEmpty) <$>
    (tableEnv (omuProgram cf cx) dec enc).drive (omuProgram cf cx) (omuCodec o) ((0#u8, []), x)
      (fun m => A (m.headD [])) (omuOut o))

/-- Ring elements as the words of their coefficients. -/
noncomputable def coeffWords {P : Params} {n : ℕ} (v : Fin n → P.Rq) : List Word :=
  (List.ofFn v).flatMap fun a => List.ofFn fun i => BitVec.ofNat 64 (Neg.coeff a i).val

/-- Against Module-LWE: the challenge is a matrix, row by row, and a vector. -/
noncomputable def mlweMachine (cf : omu.Conf) (cx : params_ctx.Ctx)
    (A : Bytes → timed.Adv (WOQ S) WOR (Option (WForgery S))) {r : ℕ} (M : Fin r → Fin S.P.n → S.P.Rq)
    (y : Fin r → S.P.Rq) : Machine Empty Empty.elim (Option Bool) :=
  omuMachine o (fun _ => none) (fun x => x.elim) cf cx
    ((List.ofFn fun i => coeffWords (M i)).flatten ++ coeffWords y) A

/-- Against the PRF: points and values are field elements of `fpBytes` bytes. -/
noncomputable def prfMachine (cf : omu.Conf) (cx : params_ctx.Ctx)
    (A : Bytes → timed.Adv (WOQ S) WOR (Option (WForgery S))) : Machine S.P.F (fun _ => S.P.F) (Option Bool) :=
  omuMachine o (fun m => m.head?.map fun b => ((Nat.ofDigits 256 (b.map (·.toNat)) : ℕ) : S.P.F))
    (fun _ y => [Params.encF y]) cf cx [] A

end Sylvanite.Cost
