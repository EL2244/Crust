import Frm.AdWNeed
import Frm.AdWMix
namespace Frm.Ad.W
open Skel Skel.Prog Comp Classical Frm.Sum
variable {Pt K HX HY : Type}

noncomputable def mixN (sum : Lab Unit Unit → Bool) (B : BoxPar Pt K K) :
    Bs Pt K Unit → VN Pt (Lab Unit Unit) K K → SP Pt (Option K) K (VD Pt (Lab Unit Unit) K K × Bs Pt K Unit) := (mbox sum B).net
theorem mixN_look (sum) (B : BoxPar Pt K K) (b : Bs Pt K Unit) (r) : mixN sum B b (.look r) =
    .ret (.val (if Shown sum B.cor b.log r then some (r.fn (b.c.val B.x0)) else none), b) := rfl
/-- **The premise of mix_realizes is needed.** If step 1 on a one-time slot is an opening, the approval of one honest member i opens
the slot. If each allowed set has another honest member, each simulator errs by at least 1 − 1/|ks|. -/
theorem first_needed {ks : List K} (hn : ks.Nodup) (hk : ks ≠ []) {W : List Pt} {P : Pol Pt} (ok : P.ok W) {i : Pt} (hi : i ∈ W)
    (ci : P.cor i = false) (uY : List HY) (o0 : K) (B : BoxPar Pt K K) (hc : B.cor = P.cor) (hQ : B.Q W) (ha : B.adm [1] fun v => v 1)
    {δ : Rat} {sum : Lab Unit Unit → Bool} (h1 : sum ((), (), 1) = false) (two : ∀ W', P.ok W' → ∃ j ∈ W', j ≠ i ∧ P.cor j = false) {σ}
    (h : Realizes δ (scheme (bare W Unit HX HY o0) P uY ((mbox sum B).on (vault Pt ks))) σ
      (ideal (bare W Unit HX HY o0) P B.x0 uY (vault Pt ks))) : 1 - (ks.length : Rat)⁻¹ ≤ δ := by
  refine no_sim (vault_plain ks) B.x0 uY onOne_local (Safe := fun _ _ _ => False) (l := [(i, (), none)])
    (fun _ => ⟨fun _ _ z => ?_, nofun⟩) hn i
    (.ask (.inl (i, .begin () ())) fun _ =>
      .ask (.inr (.inl (.inl (.look ⟨((), (), 1), W, [1], fun v => v 1⟩)))) fun a => match a with
      | .inr (.inl (.inl (.val (some y)))) => .ret y
      | _ => .ret o0) (oS_one ks uY _ P B (mixN sum B) hk _ fun x => ?_) h
  · obtain ⟨W', o, g⟩ := z
    obtain ⟨j, m, e, c⟩ := two W' o
    rcases g j m c with z | z <;> cases List.mem_singleton.1 z
    exact e rfl
  · have cb : B.cor i = false := hc ▸ ci
    simp only [guess, Sum.approveAll, inR, Prog.bind, E_ask, oS_hon, oP, run, Frm.run, E_ret, oS_act _ _ _ _ _ _ _ _ _ _ _ ci, put_self, party,
      pstep, E_run_map]
    simp only [bare, onOne, Frm.infos, E_run_bind, E_run_map, E_ask, E_ret, oL_box, oH, Frm.box, read1, readAll, vH_eq, Cache.keep, put_self,
      Approved, ok, hi, Frm.advance, HP.prog, inR, opn, cb, hQ, ha, oS_net, Prog.bind, Nat.one_ne_zero, if_false, if_true, Option.isSome_none,
      Option.isSome_some, Option.map_some, Option.bind_some, Bool.false_eq_true, List.mem_cons_self, true_or, and_self, List.length_nil,
      Nat.le_refl, mixN_look, Shown, Nat.zero_add, h1]
    rw [if_pos ⟨i, hi, cb, _, List.mem_cons_self⟩]
    simp [inR, E_ask, E_ret, oL_box, oH, Frm.box, read1, vH_eq, Cache.keep, Cache.val, hit, oS_hon, oP, run, Frm.run, E_run_map, put]

end Frm.Ad.W
