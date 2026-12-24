import Sylvanite.Proof.Impl.ReduceSimDefs
import Sylvanite.Proof.Impl.ReduceKeys
import Sylvanite.Proof.Impl.ProtoTop
/-! What `publish` of code/reduce computes. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Cost
open Impl _root_.Sylvanite.Comp

/-- The function after the entries are set, first to last. -/
def putAll (es : List (Bytes × Block)) (O : Bytes → Block) : Bytes → Block :=
  es.foldl (fun O e => Function.update O e.1 e.2) O

section
variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R)

/-- The function after `setQ β e`. -/
noncomputable def setFn (e : Σ q, S.R q) (O : Bytes → Block) : Bytes → Block :=
  Function.extend (fun i => β.enc ⟨.inl e.1, i⟩)
    ((β.split (.inl e.1)).symm (e.2, (β.split (.inl e.1) fun j => O (β.enc ⟨.inl e.1, j⟩)).2)) O

/-- The function after the entries of a log are set, oldest first. -/
noncomputable def setAll (E : Log S.Q S.R) (O : Bytes → Block) : Bytes → Block :=
  E.foldr (setFn β) O

variable {X : Type} {RX : X → Type} (G : ∀ x, RX x)

theorem run_puts {ι} (g : ι → Bytes × Block) (es : List ι) (H : Fun2) :
    (es.forM fun e => (op (.put (g e).1 (g e).2) : Upper X RX Unit)).run (semF G) H =
      PMF.pure ((), putAll (es.map g) H.1, H.2) := by
  induction es generalizing H with
  | nil => rfl
  | cons e es ih =>
    rw [List.forM, run_bind, op, run_ask]
    simp only [semF, PMF.pure_bind]
    exact ih _

theorem putAll_of_not {es : List (Bytes × Block)} {b} (h : ∀ e ∈ es, e.1 ≠ b) (O) :
    putAll es O b = O b := by
  induction es generalizing O with
  | nil => rfl
  | cons e es ih =>
    exact (ih (fun x hx => h x (.tail _ hx)) _).trans (Function.update_of_ne (h e (.head _)).symm ..)

theorem putAll_of_mem {es : List (Bytes × Block)} {b v} (h : (b, v) ∈ es)
    (hf : ∀ w, (b, w) ∈ es → w = v) (O) : putAll es O b = v := by
  induction es generalizing O with
  | nil => cases h
  | cons e es ih =>
    by_cases hm : ∃ w, (b, w) ∈ es
    · obtain ⟨w, hw⟩ := hm
      obtain rfl := hf w (.tail _ hw)
      exact ih hw (fun w' h' => hf w' (.tail _ h')) _
    · obtain rfl : (b, v) = e := (List.mem_cons.1 h).resolve_right fun h' => hm ⟨v, h'⟩
      exact (putAll_of_not (es := es) (fun x hx e => hm ⟨x.2, by cases e; exact hx⟩) _).trans (Function.update_self ..)

theorem putAll_append (a b : List (Bytes × Block)) (O) : putAll (a ++ b) O = putAll b (putAll a O) :=
  List.foldl_append

theorem setFn_enc (e : Σ q, S.R q) (O) (i) : setFn β e O (β.enc ⟨.inl e.1, i⟩) =
    (β.split (.inl e.1)).symm (e.2, (β.split (.inl e.1) fun j => O (β.enc ⟨.inl e.1, j⟩)).2) i :=
  Function.Injective.extend_apply (f := fun i => β.enc ⟨.inl e.1, i⟩)
    (fun _ _ h => by cases β.enc_inj h; rfl) _ _ i

theorem setFn_ne (e : Σ q, S.R q) (O) {b} (h : ∀ i, β.enc ⟨.inl e.1, i⟩ ≠ b) : setFn β e O b = O b :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi

theorem setAll_ne {E : Log S.Q S.R} (O) {b} (h : ∀ e ∈ E, ∀ i, β.enc ⟨.inl e.1, i⟩ ≠ b) :
    setAll β E O b = O b := by
  induction E with
  | nil => rfl
  | cons e E ih => exact (setFn_ne β e _ (h e (.head _))).trans (ih fun x hx => h x (.tail _ hx))

theorem run_setQ (e : Σ q, S.R q) (H : Fun2) :
    (setQ β e : Upper X RX Unit).run (semF G) H = PMF.pure ((), setFn β e H.1, H.2) := by
  classical
  have rd : ∀ is, (β.readList (.inl e.1) is).val (R := Bridge.RB Bytes Block) H.1 =
      some fun j => if j ∈ is then H.1 (β.enc ⟨.inl e.1, j⟩) else Classical.arbitrary _ := by
    intro is
    induction is with
    | nil => simp [Bridge.readList]
    | cons i is ih =>
      simp only [Bridge.readList, Comp.val, Comp.val_map, ih, Option.map_some]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  rw [setQ, run_bind, runF_onPub, eval_of_val (rd _), PMF.pure_map, PMF.pure_bind]
  rw [show (fun j => if j ∈ Finset.univ.toList then H.1 (β.enc ⟨.inl e.1, j⟩) else Classical.arbitrary _)
    = fun j => H.1 (β.enc ⟨.inl e.1, j⟩) from funext fun j => if_pos (by simp)]
  set v := (β.split (.inl e.1)).symm (e.2, (β.split (.inl e.1) fun j => H.1 (β.enc ⟨.inl e.1, j⟩)).2)
  refine (run_puts G (fun i => (β.enc ⟨.inl e.1, i⟩, v i)) _ H).trans ?_
  congr 3; funext b
  by_cases hb : ∃ i, β.enc ⟨.inl e.1, i⟩ = b
  · obtain ⟨i, rfl⟩ := hb
    rw [setFn_enc]
    refine putAll_of_mem (List.mem_map.2 ⟨i, by simp, rfl⟩) (fun w hw => ?_) _
    obtain ⟨j, -, hj⟩ := List.mem_map.1 hw
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hj
    cases β.enc_inj h1; rfl
  · rw [setFn_ne β e _ fun i hi => hb ⟨i, hi⟩]
    exact putAll_of_not (fun x hx h => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact hb ⟨j, h⟩) _

theorem run_setAll (E : Log S.Q S.R) (H : Fun2) :
    (E.reverse.forM (setQ β) : Upper X RX Unit).run (semF G) H =
      PMF.pure ((), setAll β E H.1, H.2) := by
  rw [setAll, ← List.foldl_reverse]
  induction E.reverse generalizing H with
  | nil => rfl
  | cons e E ih => rw [List.forM, run_bind, run_setQ, PMF.pure_bind, ih]; rfl
end

open Nizk Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {𝒪 : List Sylvanite.Byte → Sylvanite.Block}
  [Sylvanite.Hashing 𝒪] {cx : params_ctx.Ctx} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

/-- The code's result `p` for the specification's key, proof and entries `x`. -/
structure Published (L : Link wf h f) (M : P.MatA) (mat : P.PubMat)
    (p : sylvanite_reduce.publish.Published)
    (x : PubKey C.hashes × (C.full c k).pk.Proof × Log (C.full c k).Q (C.full c k).R) : Prop where
  mat_eq : x.1.mat = mat
  pk : bytesV p.pk.val = C.encPk x.1 ((C.pkCodec k).words x.2.1)
  puts : putAll (p.entries.val.map entV) 𝒪 = setAll (bridge h (proofBytes h f)) x.2.2 𝒪
  kid : ((C.seeded c k).lift (Suite.hash (.kid x.1 x.2.1))).val
    (Hs h (proofBytes h f) (setAll (bridge h (proofBytes h f)) x.2.2 𝒪)) = some (digestV p.key.kid)
  key : L.env.KeyRep p.key ⟨digestV p.key.kid, ⟨mat, M⟩⟩
  count : p.entries.val.length ≤ 2 ^ 23
  short : ∀ e ∈ p.entries.val, e.1.val.length ≤ 2 ^ 24
  pkLen : p.pk.val.length ≤ 2 ^ 25

def PublishOk (L : Link wf h f) : Prop :=
  ∀ st k₀ k₁ M mat (cs : Slice U64) (b : U32) (c0 c1 c2 c3 c4 : Slice U64),
    Reduce.StartRep wf st k₀ k₁ M mat → 1 ≤ b.val → b.val ≤ 28 → cs.length ≤ 64 →
    [c0.length, c1.length, c2.length, c3.length, c4.length] =
      [num(digestWords), k.J * (2048 * (cs.length + 1)), k.nCoins * 5, num(digestWords) * (2 * 2 ^ k.logD), num(digestWords) * 4] →
    ∃ r, ((C.seeded c k).lift (C.publish c k (gaussZ P.q (k.J + 0) (cs.val.map (·.val)) b.val) M mat
        [wordsV c0.val, wordsV c1.val, wordsV c2.val, wordsV c3.val, wordsV c4.val])).val L.env.H
          = some r ∧
      sylvanite_reduce.publish.publish cx st cs b c0 c1 c2 c3 c4 ⦃ o =>
        match o, r with
        | none, none => True
        | some p, some x => Published L M mat p x
        | _, _ => False ⦄

end Sylvanite.Cost
