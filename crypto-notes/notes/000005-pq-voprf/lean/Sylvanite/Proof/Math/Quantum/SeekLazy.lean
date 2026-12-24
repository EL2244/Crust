import Sylvanite.Proof.Math.Quantum.SeekLazyTame
/-! The search has the same value whether typed queries are read lazily or in full. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Final Model Scheme
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q T D β Y α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}

/-- Answers the classical reads of the outer oracle from `H`. -/
def TProg.fixed (H : ∀ q, R q) : ∀ x : TQry R M T D β Y, TProg R M T D β Y RY (TAns RY x)
  | .inl (.inl (.inr (.inr q))) => .pure (H q)
  | x => TProg.call x

theorem TProg.fixed_reads (H : ∀ q, R q) (p : Comp (T ⊕ Q) (SumR (fun _ => D) R) α) :
    (TProg.reads (M := M) (β := β) (RY := RY) p).subst (TProg.fixed H) = (p.subst (atR H)).subst
      fun t => TProg.call (.inl (.inl (.inr (.inl t)))) := by
  rw [TProg.reads, subst_subst, subst_subst]
  congr 1; funext x
  rcases x with t | q
  exacts [(subst_ask ..).trans (subst_ask ..).symm, subst_ask ..]

theorem Carve.val_fixed {DT : Finset T} [DecidableEq T] [Fintype D] [Nonempty D] [∀ q, Nonempty (R q)]
    (S : Carve R T D) (hD : S.Dom M DT) (H G) (c : TProg R M T D β Y RY Bool) :
    S.val hD H G (c.subst (TProg.fixed H)) = S.val hD H G c := by
  rw [Carve.val, sim_subst, Carve.val]
  congr 2; funext x s
  rcases x with ((o | t | q) | e) | y <;> first | exact sim_ask .. | rfl
end Quantum

namespace Final.QPrf
open Suite.QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {u : ℕ} {α : Type}

/-- Counts key ids, queries of the key proof and the hashes of `XQ`. The server with symbols asks none of them. -/
def wKeyed : Q₂ C N ⊕ (C.suite N).SymQ → ℕ
  | .inl (.inl (.kid ..)) => 1
  | .inl (.inr _) => 1
  | _ => 0

theorem symSrv_wKeyed (K G) (n : Fin u) (y s) :
    (symSrv (RR := RR C N) K G n (.inr y) s).Cost wKeyed 0 := by
  have k : ∀ i {β} (c : (C.suite N).Sym β), (Suite.QPrf.onKey (RR := RR C N) G n i c).Cost wKeyed 0 := fun i _ c => by
    unfold Suite.QPrf.onKey; split
    · exact Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := wKeyed) (.inr q)) (Cost.zero _)
    · exact Cost.subst (w := fun _ => 0) (fun _ => .pure ..) (Cost.zero _)
  rcases y with _ | _ | _
  · refine .bind (m := 0) (Cost.ask _) fun _ => ?_
    split
    swap; · exact .pure ..
    split; · exact .pure ..
    split; · exact .pure ..
    refine .bind (m := 0) (k _ _) fun _ => ?_
    dsimp only
    split
    · exact .pure ..
    · exact .bind (m := 0) ((Cost.ask _).map _) fun _ => .pure ..
  · refine .bind (m := 0) (Cost.ask _) fun _ => ?_
    split
    swap; · exact .pure ..
    refine .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (k _ _) fun _ => ?_
    split
    exacts [.pure .., (Cost.ask _).map _]
  · exact .pure ..

theorem subst_congr_cost {Q Y α : Type} {R : Q → Type} {RY : Y → Type} {w : Q → ℕ} {c : Comp Q R α}
    (h : c.Cost w 0) {g g' : ∀ q, Comp Y RY (R q)} (e : ∀ q, w q = 0 → g q = g' q) :
    c.subst g = c.subst g' := by
  generalize z : 0 = n at h
  induction h with
  | pure => rfl
  | sample p c n _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b z)
  | query q c n _ ih => rw [subst_query, subst_query, e q (by omega), funext fun r => ih r (by omega)]

variable (T : Setting C N) (d : (C.suite N).ServerKey) {E : (C.suite N).cl.Thin} {M : Reg Bytes}
  {ρ ρ' : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)} {O : Bytes → Block}
  {okCl okPk shut} {H H' : ∀ q, TR C N q} (z : ProgAlike T.W okCl okPk shut H H')
  (hs : ∀ q, shut q → E.src q = none)
  (aux : ∀ st π, okCl π → (E.aux st π).subst
      (fun q => (.pure (H (.inr (.inl (.inr (.inl q))))) : Comp E.T (fun _ => E.D) _)) =
    (E.aux st π).subst fun q => .pure (H' (.inr (.inl (.inr (.inl q))))))
  (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q)))
  (hρ' : ∀ q, (liftR (ρ' q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H' (.inr q)))

/-- The maker runs alike on both functions. -/
def Maker.Alike (J : Maker C N) (H H' : ∀ q, TR C N q) (k : (C.suite N).Pub) : Prop :=
  ∀ {Y : Type} {RY : Y → Type},
  SameP (RY := RY) (via₂ fun q => .pure (H (.inr q))) (via₂ fun q => .pure (H' (.inr q))) (J.first k) ∧
  ∀ n, SameP (RY := RY) (via₂ fun q => .pure (H (.inr q))) (via₂ fun q => .pure (H' (.inr q))) (iter J.mk n)

include z in
theorem Maker.alike_plain (k) : (Maker.plain T).Alike H H' k :=
  ⟨rfl, iter_mk₂ T z (fun _ _ => rfl) fun _ _ => rfl⟩

include hρ in
theorem rdS_fixed (q) : (rdS (M := M) E ρ q).subst (TProg.fixed O) =
    via₂ (fun q => .pure (H (.inr q))) q := by
  rw [rdS, TProg.fixed_reads]
  rcases q with q | q | q <;> simp only [via₂] <;> erw [hρ] <;> rfl

include z hs aux hρ hρ'

theorem check_fixed {Y RY} (st K) {π : (C.suite N).cl.Proof} (h : okCl π) :
    (E.check (M := M) (Y := Y) (RY := RY) (fun q => ρ (.inl (.inr (.inl q)))) st K π).subst (TProg.fixed O) =
    (E.check (fun q => ρ' (.inl (.inr (.inl q)))) st K π).subst (TProg.fixed O) := by
  have a : ∀ {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)} {H : ∀ q, TR C N q},
      (∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q))) →
      (liftR ((E.aux st π).subst fun q => ρ (.inl (.inr (.inl q))))).subst (atR O) = (E.aux st π).subst
        fun q => (.pure (H (.inr (.inl (.inr (.inl q))))) : Comp E.T (fun _ => E.D) _) := fun e => by
    rw [liftR, subst_subst, subst_subst]
    congr 1; funext q
    exact (subst_subst ..).symm.trans (e _)
  simp only [ProofSys.Thin.check, Comp.subst_bind, TProg.fixed_reads]
  rw [subst_subst _ (atR O), subst_subst _ (atR O),
    funext (E.read_at _ fun q => hρ (.inl (.inr (.inl q)))),
    funext (E.read_at _ fun q => hρ' (.inl (.inr (.inl q))))]
  erw [z.verify ⟨fun q e => congrArg (fun x => Option.elim _ (Comp.pure x) _) e,
    fun q e => by erw [hs q e]; rfl, fun q e => by erw [hs q e]; rfl⟩
    st K π h]
  congr 1; funext b
  split
  · rw [Comp.subst_bind, Comp.subst_bind, TProg.fixed_reads, TProg.fixed_reads, a hρ, a hρ', aux _ _ h]
  · rfl

theorem seekStep_concur (ks) (n : Fin u) : Concur shut H H' (okV okCl)
    (fun _ r s => Comp.pure (some (r, s)))
    (fun x s => (seekStep (M := M) T d E ρ ks n x s).subst (TProg.fixed O))
    fun x s => (seekStep T d E ρ' ks n x s).subst (TProg.fixed O) := by
  have sh : ∀ {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)} {H : ∀ q, TR C N q},
      (∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q))) →
      ∀ q s, Shut shut q → (seekStep (M := M) T d E ρ ks n (.inl (.inr q)) s).subst (TProg.fixed O) =
        .pure (some (H q, s)) := by
    rintro ρ H e (_ | q) s a
    · exact a.elim
    rw [seekStep, subst_map, TProg.fixed_reads, readS_atF O e]
    rcases q with (q | q | q) | q
    case inl.inr.inl => rw [atF, ProofSys.Thin.at, hs q a]; rfl
    case inl.inr.inr => rfl
    all_goals exact a.elim
  refine ⟨?_, fun q a => funext fun s => sh hρ q s a, fun q a => funext fun s => sh hρ' q s a⟩
  rintro ((o | b | q) | v | y) e <;> funext s
  · rfl
  · rfl
  · simp only [seekStep, subst_map, TProg.fixed_reads, readS_atF O hρ, readS_atF O hρ']
    rcases q with (q | q | q) | q
    case inl.inr.inl => simp only [atF, ProofSys.Thin.at]; rw [show H _ = H' _ from e]
    all_goals simp only [atF]; rw [show H _ = H' _ from e]
  · simp only [seekStep, subst_map]; rw [check_fixed T z hs aux hρ hρ' _ _ e]
  · simp only [seekStep, subst_map, subst_subst]
    congr 1
    refine subst_congr_cost (symSrv_wKeyed ..) ?_
    rintro ((q | q) | q) w
    · rw [rdS_fixed hρ, rdS_fixed hρ']
      exact congrArg Comp.pure (z.near.hash q (by rintro _ _ rfl; cases w))
    · cases w
    · rfl

theorem seekS_fixed {J : Maker C N} {k} (hJ : J.Alike H H' k) {A : Fin (u + 1) → RestS T M α} (h : ∀ n m, TameA shut H H' (A n m)) (W) :
    (seekG T d E ρ J A W k).subst (TProg.fixed O) = (seekG T d E ρ' J A W k).subst (TProg.fixed O) := by
  simp only [seekG, amongS, Comp.subst_bind, subst_subst, funext (rdS_fixed hρ), funext (rdS_fixed hρ')]
  rw [hJ.1]
  congr 1; funext l; congr 1; funext n
  rw [hJ.2]
  congr 1; funext ks
  split
  · rw [subst_map, subst_map, Nizk.subst_simE, Nizk.subst_simE,
      (tame_advF T z d (h n) _ _).simE (seekStep_concur T d z hs aux hρ hρ' _ n)]
  · rfl

theorem val_seekS {J : Maker C N} {k} (hJ : J.Alike H H' k) {DT} (hD : (carve T.β E).Dom M DT) {A : Fin (u + 1) → RestS T M α}
    (h : ∀ n m, TameA shut H H' (A n m)) (W G) : (carve T.β E).val hD O G (seekG T d E ρ J A W k) =
      (carve T.β E).val hD O G (seekG T d E ρ' J A W k) := by
  rw [← Carve.val_fixed, seekS_fixed T d z hs aux hρ hρ' hJ h, Carve.val_fixed]

end Final.QPrf

namespace Final
open Nizk Consts QPrf
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) (T : Setting C (proofs C.hashes c k)) (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k) {M : Reg Bytes}

/-- Tame for lazy and full reading, under every function on strings. -/
def Setting.Lazy {G RG α} (A : (T.qmodel M).Adv G RG α) : Prop :=
  ∀ O, TameA (fun q => Sum.isRight q) (lazyFn O T.β) (fullFn T.β O) A

/-- The maker runs alike under lazy and full reading. -/
def Setting.LazyMaker (J : Maker C (proofs C.hashes c k))
    (key : (C.suite (proofs C.hashes c k)).Pub) : Prop :=
  ∀ O, J.Alike (lazyFn O T.β) (fullFn T.β O) key

include s z eβ eW

theorem Setting.progAlike (O) : ProgAlike (N := proofs C.hashes c k) T.W ((C.clCodec c).Wf c.l)
    (ShortPk C k) (fun q => Sum.isRight q) (lazyFn O T.β) (fullFn T.β O) := by
  rw [eβ, eW]; exact Final.progAlike h f s z O

section
variable {α : Type} {A : (Qrom M).Adv Srv (Srv.Ans ℕ) α} {B : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes}

theorem Setting.Lazy.slimRest {A : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (a : T.Lazy A) (m) :
    T.Lazy (T.sch.slimRest T.lst T.sim (echo T.W T.Good) A m) :=
  fun O => (a O).slimRest (T.progAlike h f s z eβ eW O) _ m

theorem Setting.lazy_up {G RG} (A : (Qrom M).Adv G RG α) : T.Lazy (upA T.β.lower askStr A) :=
  fun O => .upA (T.progAlike h f s z eβ eW O) _ A

theorem Setting.lazy_omu (A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery) (u n) :
    T.Lazy (T.sch.omu (focusS u n (upA T.β.lower askStr A))) :=
  fun O => ((T.lazy_up h f s z eβ eW A O).focusS u n).omu

theorem Setting.lazy_pwPlain (g u n) :
    T.Lazy (pwPlain T.sim g (focus u n (upA T.β.lower askStr B))) :=
  fun O => ((T.lazy_up h f s z eβ eW B O).focus u n).pwPlain (T.progAlike h f s z eβ eW O) _ g

end

theorem Setting.lazy_plain (key) : T.LazyMaker (.plain T) key := fun O =>
  Maker.alike_plain T (T.progAlike h f s z eβ eW O) key

/-- **The search has the same value** under lazy and full reading. -/
theorem val_seek_lazy {a : ℕ} (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks)
    {J key} (hJ : T.LazyMaker J key) {DT} (hD : (carve T.β (ok.thin C.hashes hn ha pk)).Dom M DT) {u α}
    {A : Fin (u + 1) → RestS T M α} (hA : ∀ n m, T.Lazy (A n m)) (d W O G) :
    (carve T.β _).val hD O G (seekG T d _ (lazyTyped T.β) J A W key) =
      (carve T.β _).val hD O G (seekG T d _ T.β.read J A W key) :=
  val_seekS T d (T.progAlike h f s z eβ eW O)
    (fun | .inl _, e => nomatch e | .inr _, _ => rfl)
    (by rw [eβ]; exact (readAlike h f s z ok hn ha pk O).aux) (lazyTyped_at _ O) (read_at _ _ O)
    (hJ O) hD (fun n m => hA n m O) W G

end Final
end Sylvanite
