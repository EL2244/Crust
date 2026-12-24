import Sylvanite.Proof.Math.Quantum.SimDefs
import Sylvanite.Proof.Math.Quantum.SeekLazy
/-! Game R4 on strings has the same value whether typed queries are read lazily or in full. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α : Type}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey} {O : Bytes → Block}

variable (T E O) in
/-- Answers the classical reads of strings from `O`. -/
noncomputable def fixM : ∀ x : MOp (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u)
    (M.on (inD T u E M)) (outD T u M) 67 ⊕ Out C N u, SimM T u E M (SumR MOpR (OutR N u) x)
  | .inr (.inl b) => .pure (O b)
  | x => ask x

theorem pure_subst {Q X Y : Type} {R : Q → Type} {RX : X → Type} {RY : Y → Type}
    [∀ x, Nonempty (RX x)] {H H' : ∀ q, R q} {c c' : Comp Q R α}
    (h : c.subst (fun q => (.pure (H q) : Comp X RX _)) = c'.subst fun q => .pure (H' q)) :
    c.subst (fun q => (.pure (H q) : Comp Y RY _)) = c'.subst fun q => .pure (H' q) := by
  have := congrArg (Comp.subst (fun x => (.pure (Classical.arbitrary (RX x)) : Comp Y RY _))) h
  rwa [subst_subst, subst_subst] at this

variable {ρ ρ' : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {okCl okPk shut} {H H' : ∀ q, TR C N q} (z : ProgAlike T.W okCl okPk shut H H')
  (hs : ∀ q, shut q → E.src q = none)
  (aux : ∀ st π, okCl π → (E.aux st π).subst
      (fun q => (.pure (H (.inr (.inl (.inr (.inl q))))) : Comp E.T (fun _ => E.D) _)) =
    (E.aux st π).subst fun q => .pure (H' (.inr (.inl (.inr (.inl q))))))
  (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q)))
  (hρ' : ∀ q, (liftR (ρ' q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H' (.inr q)))

include hρ in
theorem read_pure {Y RY} (q) :
    (ρ q).subst (fun b => (.pure (O b) : Comp Y RY _)) = .pure (H (.inr q)) :=
  pure_subst (c' := .pure _) (H' := O) ((subst_subst ..).symm.trans (hρ q))

include hρ in
theorem strs_fixed (q) : (strs T E (u := u) (M := M) (ρ q)).subst (fixM T E O) = .pure (H (.inr q)) :=
  (subst_subst ..).trans (read_pure hρ q)

include hρ in
theorem tryRead_fixed (q) : (E.tryRead (fun q => strs T E (ρ (.inl (.inr (.inl q)))))
    (peekT T E (u := u) (M := M)) q).subst (fixM T E O) =
    E.tryRead (fun q => .pure (H (.inr (.inl (.inr (.inl q)))))) (peekT T E) q := by
  unfold ProofSys.Thin.tryRead; cases E.src q
  · rw [Option.elim_none, subst_map, strs_fixed hρ]; rfl
  · rw [Option.elim_some, subst_map]; rfl

include z hs aux hρ hρ'
variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u)

omit hs aux in
theorem hash_fixed (q) (h : ∀ a b, q ≠ .kid a b) :
    (strs T E (u := u) (M := M) (ρ (.inl (.inl q)))).subst (fixM T E O) =
      (strs T E (ρ' (.inl (.inl q)))).subst (fixM T E O) := by
  rw [strs_fixed hρ, strs_fixed hρ']; exact congrArg _ (z.near.hash q h)

omit hs aux in
theorem hashM_fixed (s q y) : (hashM (M := M) T E K G s ρ q y).subst (fixM T E O) =
    (hashM T E K G s ρ' q y).subst (fixM T E O) := by
  unfold hashM; split
  · rfl
  · rfl
  simp only [Comp.subst_bind]
  congr 1; funext r
  split_ifs
  · rw [Comp.subst_bind, Comp.subst_bind, hash_fixed z hρ hρ' _ fun _ _ h => by cases h]
  · rfl

open Classical in
theorem stepM_concur (ctx) : Concur shut H H' (okV okCl) (fun _ r s => Comp.pure (some (r, s)))
    (fun x s => (stepM (M := M) T E K G ρ Pt hT ctx x s).subst (fixM T E O))
    fun x s => (stepM T E K G ρ' Pt hT ctx x s).subst (fixM T E O) := by
  have sh : ∀ {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)} {H : ∀ q, TR C N q},
      (∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q))) →
      ∀ q s, Shut shut q → (stepM (M := M) T E K G ρ Pt hT ctx (.inl (.inr q)) s).subst (fixM T E O) =
        .pure (some (H q, s)) := by
    rintro ρ H e (_ | (q | q | q) | q) s a
    case inr.inl.inr.inl => rw [stepM, subst_map, readM, tryRead_fixed e, ProofSys.Thin.tryRead, hs q a]; rfl
    case inr.inl.inr.inr => rw [stepM, subst_map]; erw [subst_map, strs_fixed e]; rfl
    all_goals exact a.elim
  refine ⟨?_, fun q a => funext fun s => sh hρ q s a, fun q a => funext fun s => sh hρ' q s a⟩
  rintro (((I | q) | b | (q | q | q) | q) | v | y) e <;> funext s
  · rfl
  · rfl
  · simp only [stepM, readM, subst_map, Comp.subst_bind]
    congr 2; funext a
    split
    · rw [subst_map, subst_map, hashM_fixed z hρ hρ']
    · rfl
  · simp only [stepM, readM, subst_map, Comp.subst_bind, strs_fixed hρ, strs_fixed hρ',
      hashM_fixed z hρ hρ']
    rw [show H _ = H' _ from e]
  · simp only [stepM, readM, subst_map, tryRead_fixed hρ, tryRead_fixed hρ']
    rw [ProofSys.Thin.tryRead, ProofSys.Thin.tryRead, show H _ = H' _ from e]
  · simp only [stepM, readM, subst_map, strs_fixed hρ, strs_fixed hρ']
    rw [show H _ = H' _ from e]
  · simp only [stepM, readM, subst_map, strs_fixed hρ, strs_fixed hρ']
    rw [show H _ = H' _ from e]
  · simp only [stepM, subst_map, ProofSys.Thin.tryCheck, Comp.subst_bind, Nizk.subst_simE,
      tryRead_fixed hρ, tryRead_fixed hρ']
    congr 2
    · refine simE_of_mark
        (f := fun q => if shut q then some (H (.inr (.inl (.inr (.inl q))))) else none)
        (f' := fun q => if shut q then some (H' (.inr (.inl (.inr (.inl q))))) else none)
        (b := fun q => decide (H (.inr (.inl (.inr (.inl q)))) ≠ H' (.inr (.inl (.inr (.inl q))))))
        (z.verify ⟨fun q e => ?_, fun q e => ?_, fun q e => ?_⟩ _ _ _ e) ?_ ?_ ?_ _
      · rw [marked₂, marked₂]; erw [decide_eq_false (not_not.2 e)]; rw [e]
      · simp only [marked₂, if_pos e]; rfl
      · simp only [marked₂, if_pos e]; rfl
      iterate 2
        intro q r _ a
        split_ifs at a with c; cases a
        unfold ProofSys.Thin.tryRead; erw [hs q c]; rfl
      · intro q a
        simp only [ProofSys.Thin.tryRead, show H _ = H' _ by simpa using a]
    · funext o
      rcases o with _ | ⟨_ | _, _⟩ <;> try rfl
      simp only [Comp.subst_bind, subst_subst, strs_fixed hρ, strs_fixed hρ']
      rw [pure_subst (aux _ _ e)]
  · simp only [stepM, subst_map, subst_sim]
    congr 2; funext x s
    cases x <;> try rfl
    all_goals simp only [worldM, subst_map]; exact congrArg _ (hash_fixed z hρ hρ' _ fun _ _ h => by cases h)

omit z hs aux hρ hρ' in
theorem wp_fixM (c : SimM T u E M α) (Z s f ψ) :
    wp ((c.subst (fixM T E O)).sim (krausAt T E O Z) s) f ψ = wp (c.sim (krausAt T E O Z) s) f ψ := by
  rw [sim_subst]
  induction c generalizing s ψ with
  | pure => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b s ψ
  | query x k ih =>
    rw [sim_query, sim_query, wp_bind, wp_bind]
    simp only [ih]
    rcases x with o | b | p
    · rw [fixM, sim_ask]; nofun
    · simp only [fixM, krausAt, krausM, wp_map, wp_coin, ex_pure]; rfl
    · rw [fixM, sim_ask]; nofun

theorem gameOf_congr {mk} {A : RestS T M α} (h : ∀ m, TameA shut H H' (A m))
    (hk : ((iter mk u).subst (via₂ ρ)).eval O = ((iter mk u).subst (via₂ ρ')).eval O) (W) :
    gameOf T E ρ Pt hT d mk A W O = gameOf T E ρ' Pt hT d mk A W O := by
  unfold gameOf
  rw [hk]
  refine ex_congr _ fun ks _ => ?_
  split_ifs; swap; · rfl
  refine ex_congr _ fun Z _ => ?_
  rw [valM, valM, ← wp_fixM, runM, Nizk.subst_simE,
    (tame_advF T z d h _ _).simE (stepM_concur z hs aux hρ hρ' _ _ _), ← Nizk.subst_simE, wp_fixM, runM]

theorem gameM_congr {A : RestS T M α} (h : ∀ m, TameA shut H H' (A m)) (W) :
    gameM T E ρ Pt hT d A W O = gameM T E ρ' Pt hT d A W O := by
  have k : ∀ {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)} {H : ∀ q, TR C N q},
      (∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q))) →
      ((iter (mk₂ T) u).subst (via₂ ρ)).eval O =
        ((iter (mk₂ T) u).subst (via₂ fun q => .pure (H (.inr q)))).eval O := fun {ρ H} e => by
    have : ∀ q, (ρ q).eval O = PMF.pure (H (.inr q)) := fun q =>
      (eval_subst_of (H := O) O (fun b => .pure (O b)) (fun _ => rfl) _).symm.trans
        (by rw [read_pure e]; rfl)
    exact (eval_subst_of (H := fun q => H ((into C N).img q).1 |> ((into C N).img q).2) O _
      (by rintro (_ | _ | _) <;> exact this _) _).trans
      (eval_subst_of _ O _ (by rintro (_ | _ | _) <;> rfl) _).symm
  refine gameOf_congr z hs aux hρ hρ' h ?_ W
  rw [k hρ, k hρ', iter_mk₂ T z (fun _ _ => rfl) fun _ _ => rfl]

end Sylvanite.Final.QPrf.TS

namespace Sylvanite.Final.QPrf.TS
open Nizk Consts Quantum Bridge
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)
  {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f)) {M : Reg Bytes}
include eβ

theorem tags_bridge (he : P.e ≤ 1) : Tags T := fun kid t => by
  rw [← Nat.card_eq_fintype_card, eβ]
  change Nat.card (Option (Fin P.e × Fin 64)) ≤ 65
  simp; omega

theorem singles_bridge : Singles T := by
  unfold Singles; rw [eβ]
  rintro (_ | _ | _ | _ | _ | _) e <;> first | (cases e; done) | exact inferInstanceAs (Subsingleton Unit)

/-- The same as `gameM_lazy` for keys whose law is the same under both ways of reading. -/
theorem gameOf_lazy (s : C.Small c k) (z : LazyFits c k) (eW : T.W = C.wire c k) {a : ℕ} (ok : c.Ok)
    (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) {u α mk} {A : RestS T M α}
    (hA : ∀ m, T.Lazy (A m)) (hk : ∀ O, ((iter mk u).subst (via₂ (lazyTyped T.β))).eval O =
      ((iter mk u).subst (via₂ T.β.read)).eval O) (Pt hT d W) :
    gameOf (u := u) T (ok.thin C.hashes hn ha pk) (lazyTyped T.β) Pt hT d mk A W =
      gameOf T (ok.thin C.hashes hn ha pk) T.β.read Pt hT d mk A W := funext fun O =>
  gameOf_congr (T.progAlike h f s z eβ eW O) (fun | .inl _, e => nomatch e | .inr _, _ => rfl)
    (by rw [eβ]; exact (readAlike h f s z ok hn ha pk O).aux) (lazyTyped_at _ O)
    (Seeding.read_at _ _ O) (fun m => hA m O) (hk O) W

/-- **The game has the same value** under lazy and full reading. -/
theorem gameM_lazy (s : C.Small c k) (z : LazyFits c k) (eW : T.W = C.wire c k) {a : ℕ} (ok : c.Ok)
    (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) {u α} {A : RestS T M α}
    (hA : ∀ m, T.Lazy (A m)) (Pt hT d W) :
    gameM (u := u) T (ok.thin C.hashes hn ha pk) (lazyTyped T.β) Pt hT d A W =
      gameM T (ok.thin C.hashes hn ha pk) T.β.read Pt hT d A W := funext fun O =>
  gameM_congr (T.progAlike h f s z eβ eW O) (fun | .inl _, e => nomatch e | .inr _, _ => rfl)
    (by rw [eβ]; exact (readAlike h f s z ok hn ha pk O).aux) (lazyTyped_at _ O)
    (Seeding.read_at _ _ O) (fun m => hA m O) W

end Sylvanite.Final.QPrf.TS
