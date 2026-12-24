import Sylvanite.Proof.Impl.ReduceCheck
import Sylvanite.Proof.Impl.ProtoGames
import Sylvanite.Proof.Math.Cost.MidVal
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! Each handler of the reduction on strings, under fixed functions, is the two-phase run of the code. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Cost Suite _root_.Sylvanite.Comp
variable {E : Env} {β : Bridge Bytes Block E.Z.Q E.Z.R} {Y : Parts E.S}
  {s : serve.State} {k : E.S.Pub} {k₁ : Fin E.P.e → E.P.F} {t : St E.S}

/-- The symbols of `Mid` when `G` answers at `a + h k₁`. -/
abbrev shifted {S : Suite} (G : S.P.F → S.P.F) (k₁ : Fin S.P.e → S.P.F) : S.SymQ → S.P.F :=
  fun q => G (q.2 + q.1 ⬝ᵥ k₁)

theorem inv_tag {b} {tag : E.S.H.Tag} (e : b = tag.1.1) : partialInv E.codec.tag b = some tag :=
  e ▸ partialInv_left (f := E.codec.tag) (fun _ _ h => Subtype.ext (Subtype.ext h)) tag
theorem inv_input {b} {x : E.S.H.Input} (e : b = x.1) : partialInv E.codec.input b = some x :=
  e ▸ partialInv_left (f := E.codec.input) (fun _ _ h => Subtype.ext h) x
theorem inv_req {b} {rq : E.S.Request} (e : b = E.reqBytes rq) : partialInv E.codec.req b = some rq :=
  e ▸ partialInv_left (f := E.codec.req) (fun _ _ h => E.reqBytes_inj h) rq

variable (hH : E.H = β.typedFn 𝒪) (G : E.P.F → E.P.F) (O' : Bytes → Block)
include hH

theorem handler_rej {info req} (h : ∀ (tag : E.S.H.Tag) (rq : E.S.Request), info = tag.1.1 →
      req = E.reqBytes rq → ¬ E.Accepts ⟨k.kid, k.full⟩ tag rq) :
    (handler E.codec β Y k (.inr (.eval info req)) t).run (semF (shifted G k₁)) (𝒪, O') =
      PMF.pure ((none, t), (𝒪, O')) := by
  simp only [handler]
  split
  · rename_i tag rq e1 e2
    have := val_eval_rej (Seeding.induced E.H) (shifted G k₁) Y.X k t.2.2 t.2.1 tag rq
      (fun h => E.nz.detVerCl _ _ _) (h tag rq (partialInv_some e1).symm (partialInv_some e2).symm)
    rw [← Seeding.val_lift, hH] at this
    rw [run_map, runF_lower_val β _ _ (𝒪, O') this, PMF.pure_map]; rfl
  · rfl

open Classical in
theorem handler_acc {tag rq hv p r} (ho : Opened Y.X k t tag rq hv p)
    (er : (E.Z.lift (E.S.respondSym k.kid tag rq.ct fun j => if p.1 j = 0 then E.P.chi (p.2 j) else
      E.P.chi (p.1 j) * G (p.2 j / p.1 j + hv ⬝ᵥ k₁))).val E.H = some r) :
    (handler E.codec β Y k (.inr (.eval tag.1.1 (E.reqBytes rq))) t).run (semF (shifted G k₁)) (𝒪, O') =
      PMF.pure ((some (E.C.encResponse E.N r), update t.1 tag.1.1 (t.1 tag.1.1 + 1),
        fun t' c => if t' = tag ∧ c = rq.ct then some p else t.2.1 t' c, t.2.2), (𝒪, O')) := by
  obtain ⟨o1, o2, w, o3, o4⟩ := ho
  have := val_eval_acc (Seeding.induced E.H) (shifted G k₁) Y.X k t.2.2 t.2.1 tag rq o1 o2 o3 o4
    ((Seeding.val_lift _ _).symm.trans er)
  rw [← Seeding.val_lift, hH] at this
  simp only [handler, inv_tag (E := E) rfl, inv_req (E := E) rfl]
  rw [run_map, runF_lower_val β _ _ (𝒪, O') this, PMF.pure_map]; rfl

theorem check_step {Ix} (hs : E.StRep Ix s k k₁ t) (info input : Slice U8) (out) :
    serve.probe E.cx s info input ⦃ o => ∃ b,
      (check E.codec β k.kid (bytesV info.val) (bytesV input.val) (digestV out)).run
        (semF (shifted G k₁)) (𝒪, O') = PMF.pure (b, (𝒪, O')) ∧
      match o with
      | none => b = false
      | some pt => (info.val.length < 65535 ∧ input.val.length < 65535) ∧ ∃ x, bytesV pt.val = encF x ∧ ∀ ans : Slice U8, bytesV ans.val = encF (G x) →
          serve.judge E.cx s info input ans out ⦃ b' => b' = b ⦄ ⦄ := by
  have key := fun tag x => runF_lower_val β (shifted G k₁) (E.S.checkM k.kid tag x (digestV out)) (𝒪, O')
    ((congrArg (Comp.val · _) hH).symm.trans
      ((Seeding.val_lift _ _).trans (val_checkM (Seeding.induced E.H) _ k.kid tag x _)))
  have ex : ∀ tag (x : Short), E.S.H.toX (Seeding.induced E.H (.inl (.h1 k.kid tag x))) =
      pointOf E.C k.kid tag.1.1 x.1 := fun tag x => congrArg (Consts.wideP E.P) (E.eqs.h1 k.kid tag x)
  have et : ∀ tag, Seeding.induced E.H (.inl (.ht k.kid tag)) = E.H (.inl (.inl (.ht k.kid tag))) :=
    fun _ => rfl
  simp only [et] at key
  apply WP.spec_mono (probe_spec hs info input)
  rintro (_ | pt) h
  · refine ⟨false, ?_, rfl⟩
    unfold check
    split
    · rename_i tag x e1 e2
      rw [key]
      rcases h tag x (partialInv_some e1).symm (partialInv_some e2).symm with c | c
      · rw [c]
      · have z := (ex tag x).trans c
        split
        · rfl
        · exact congrArg (fun b => PMF.pure (b, 𝒪, O')) (@decide_eq_false _ (_) fun a => a.1 z)
    · rfl
  · obtain ⟨tag, x, hv, hi, hx, e, c, hp⟩ := h
    refine ⟨_, by simp only [check, inv_tag hi, inv_input hx]; exact key tag x,
      ⟨by rw [← length_bytesV, hi]; exact tag.1.2, by rw [← length_bytesV, hx]; exact x.2⟩, _, hp, fun ans ha => ?_⟩
    apply WP.spec_mono (judge_spec hs info input ans out ha)
    intro b hb
    rw [hb, e, hi, hx, ← ex tag x]
    rw [← ex tag x] at c
    refine decide_eq_decide.2 ((and_congr_right fun _ => ?_).trans (and_iff_right c).symm)
    exact Eq.congr_left (E.eqs.h2 k.kid tag x _).symm

/-- The same, for the verdict as a function. -/
theorem check_val {Ix} (hs : E.StRep Ix s k k₁ t) (info input : Slice U8) (out) :
    serve.probe E.cx s info input ⦃ o =>
      let b := checkVal β (shifted G k₁) E.codec 𝒪 k.kid (bytesV info.val) (bytesV input.val) (digestV out)
      match o with
      | none => b = false
      | some pt => (info.val.length < 65535 ∧ input.val.length < 65535) ∧ ∃ x, bytesV pt.val = encF x ∧ ∀ ans : Slice U8, bytesV ans.val = encF (G x) →
          serve.judge E.cx s info input ans out ⦃ b' => b' = b ⦄ ⦄ := by
  apply WP.spec_mono (check_step hH G 𝒪 hs info input out)
  rintro o ⟨b, e, h⟩
  replace e := (run_check β _ E.codec (𝒪, 𝒪) _ _ _ _).symm.trans e
  have m := PMF.mem_support_pure_iff _ _ |>.1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  obtain rfl := (Prod.mk.inj m).1
  exact h

omit hH
variable {G' : E.S.SymQ → E.P.F} {O : Bytes → Block} {kid n} {info : Bytes}
  {l : List (Bytes × E.S.H.Out)}

theorem not_wins_tag (h : ¬ info.length < 65535) : ¬ Wins β G' E.codec O kid (n + 1) (info, l) := by
  rintro ⟨a, -, d⟩
  obtain ⟨io, m⟩ := List.exists_mem_of_length_pos (l := l) (by simp at a; omega)
  obtain ⟨tag, e⟩ := (checkVal_valid _ _ _ (d io m)).1
  exact h ((show tag.1.1 = info from e) ▸ tag.1.2)

/-- `enter` refuses the input `x` after the pairs `a`. -/
theorem not_wins_enter {a b : List (Bytes × E.S.H.Out)} {x y}
    (h : ¬ (((a.map Prod.fst).reverse).length < n ∧ x.length < 65535 ∧ x ∉ (a.map Prod.fst).reverse)) :
    ¬ Wins β G' E.codec O kid n (info, a ++ (x, y) :: b) := by
  rintro ⟨h1, h2, d⟩
  refine h ⟨by simp at h1 ⊢; omega, ?_, fun m => ?_⟩
  · obtain ⟨i, e⟩ := (checkVal_valid _ _ _ (d (x, y) (by simp))).2
    exact (show E.codec.input i = x from e) ▸ i.2
  · rw [List.map_append, List.nodup_append] at h2
    exact h2.2.2 x (List.mem_reverse.1 m) x (by simp) rfl

/-- Winning means that all inputs were entered and every pair passes `checkVal`. -/
theorem wins_iff {T} (hT : TallyRep T n (l.map Prod.fst).reverse) :
    Wins β G' E.codec O kid n (info, l) ↔
      T.left.val = 0 ∧ ∀ io ∈ l, checkVal β G' E.codec O kid info io.1 io.2 = true := by
  have := hT.left
  have nd := List.nodup_reverse.1 hT.nodup
  simp only [List.length_reverse, List.length_map] at this
  exact ⟨fun ⟨a, _, d⟩ => ⟨by simp at a; omega, d⟩, fun ⟨a, d⟩ => ⟨by simp; omega, nd, d⟩⟩

end Sylvanite.Impl
