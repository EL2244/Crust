import Sylvanite.Proof.Math.Quantum.ChainOnline
import Sylvanite.Proof.Math.Quantum.QSound
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.PkCert.SuiteTables
import Sylvanite.Proof.Math.Nizk.ClientSuites
/-! Soundness of the compiled proofs against quantum provers. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum
open Sylvanite.Comp hiding pure
variable {St Ctx Tab Wit Mask Coins Msg Part Leaf X D : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Inhabited D] [DecidableEq D] [Fintype Coins] [Nonempty Coins]
  {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {tab : St → Ctx → Wit → Mask → Tab}
  {Rel : St × Ctx → Tab → Prop} {l g : ℕ}

theorem sound_one {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop} {ε a εm}
    [DecidableEq (Q St Msg Leaf D)] (r : Rbr P Rel ε a) (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) {M : Reg (Q St Msg Leaf D)}
    {B : Prog (Ans St Msg Leaf D X) M _ (Ans St Msg Leaf D X) (St × Proof Msg Part D)} {T}
    (hT : B.Cost (weight 1 fun _ => 1) T) :
    Pr ((Final.qrom _ M).run (B >>= fun o => (o, ·) <$> liftR (ver P o)))
      (fun o => ¬ (o.2 = true → ∃ W, Rel o.1.1 W)) ≤
      dlOf D D εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) T 1 ^ 2 := by
  let _ : DecidableEq (QL St Msg Leaf D D) := Classical.decEq _
  let c : VProg M Part X Bool ((St × Proof Msg Part D) × Bool) :=
    B.subst (callsBy hashL) >>= fun o => (o, ·) <$>
      ask (Q := _ ⊕ _) (R := SumR OpR (SumR _ fun _ => Bool)) (.inr (.inr o))
  have key := sound_link (Lk := D) hp hε hq r (c := c)
    (T := T) (n := 1) (E := fun o => o.2 = true → ∃ W, Rel o.1.1 W)
    ((Cost.subst (fun x => by rcases x with (_ | _) | _ <;> exact Cost.ask _) hT).bind (m := 0)
      fun o => (Cost.ask _).map _)
    (Cost.bind (n := 0) (m := 1) (Cost.subst (fun x => by
      rcases x with (_ | _) | _ <;> exact Cost.ask _) (Cost.zero B)) fun o => (Cost.ask _).map _) (by
      clear hT
      induction B with
      | pure a => exact ⟨fun h => (by cases h), fun h _ => h⟩
      | sample p k ih => exact ih
      | query x k ih => rcases x with (_ | _) | _ <;> exact ih)
  rw [den_subst' (hash' := ask) fun _ => rfl, ← qrom_run] at key
  have e : c.subst (callsBy (serveBy (ver P))) = B >>= fun o => (o, ·) <$> liftR (ver P o) := by
    simp only [c, subst_bind, subst_subst, subst_map, subst_ask]
    congr 1
    conv_rhs => rw [← subst_ask_id B]
    congr 1
    funext x
    rcases x with (_ | _) | _ <;> rfl
  rwa [e] at key

theorem Iop.toSys_qsound {ε a εm} (r : Rbr P Rel ε a) (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    {RelW : St → Ctx → Wit → Prop} (hw : ∀ st ctx W, Rel (st, ctx) W → ∃ w, RelW st ctx w) :
    (P.toSys D tab).QSound RelW fun T =>
      dlOf D D εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) T 1 ^ 2 := fun ctx _ _ _ hT => by
  refine le_trans ?_ (@sound_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P.toSys D tab).decQ
    (r.comap fun s => (s, ctx s)) hp hε hq _ _ _ hT)
  exact Privacy.Pr_mono _ fun _ _ h h' => h.2 ((h' h.1).elim fun W => hw _ _ W)

/-- `dlOf` for round errors of `2 ^ -level` and digests as links. -/
noncomputable def dl192 (cc cv T n : ℕ) : ℝ≥0∞ := dlOf Digest Digest (2 ^ num(level))⁻¹ cc cv T n

open KeyLayout in
theorem KeyCfg.qsound {P : Params} {c : KeyCfg P} {a} (ok : c.Ok num(level) a) (H : Hashes P) :
    (c.sys H).QSound (c.Rel H) fun T => dl192 7 (6 + c.l * (c.logD + 1) + 3) T 1 ^ 2 :=
  Iop.toSys_qsound (D := Digest) (tab := fun _ _ => c.table)
    (TailB.rbr (ok.wf H) (ok.front_sound H) ok.num.thr) (ok.wf H).pos
    (fun i _ => ok.num.eps_le _ _ _ _ le_rfl i) ok.num.epsQuery_le fun pk A W h => ⟨c.wit W, by
      obtain ⟨_, _, -, hB, -⟩ := ok.guard
      exact (rel_of_holds ok.layout h.2).good ok.fits
        (normSq_guard (st := (pk, A)) W ▸ by have := h.1; omega)⟩

end Sylvanite.Nizk
