import Frm.SumDrop
import Frm.AdWStatic
namespace Frm.Ad.W
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Sum
variable {Pt Pb K In Sl X O HX HY N D : Type}

/-- One step, which opens x. -/
def bare (W : List Pt) (In HX HY : Type) (o0 : K) : Prg Pt (Option K) In Unit K K HX HY := onOne W 0 (fun _ _ x => x) o0
/-- Verified sums whose labels leave out the input: requests that differ in the input only count as one. -/
noncomputable def blind (B : BoxPar Pt X O) :
    Proto (BH Pt (Lab Sl In) X O) (BB Pb O) (VN Pt (Lab Sl In) X O) (VD Pt (Lab Sl In) X O) (Pt × Nat) (Option (Pb × X)) :=
  { vbox B with
    net := fun s q => match q with
      | .look r => .ret (.val (if (∀ j ∈ r.W, B.cor j = false → ∃ m, s.Asked j { r with lab := (r.lab.1, m, r.lab.2.2) }) ∧
          ∃ j ∈ r.W, B.cor j = false then some (r.fn (s.c.val B.x0)) else none), s)
      | q => (vbox B).net s q }

section run
abbrev Bs (Pt K In : Type) := BSt Pt (Option K) (Lab Unit In) K K
abbrev LoV (Pt K In HX HY : Type) := (Bs Pt K In × (K × Bool)) × Table HX HY
variable (ks : List K) (uY : List HY) (Γ : Prg Pt (Option K) In Unit K K HX HY) (P : Pol Pt) (B : BoxPar Pt K K)
  (net : Bs Pt K In → N → SP Pt (Option K) K (D × Bs Pt K In))
noncomputable def vH : Step (K × Bool) (Pt × Nat) (Option (Option K × K)) := (vault Pt ks).hon
noncomputable def oH : Bs Pt K In → BH Pt (Lab Unit In) K K → SP Pt (Option K) K (BB (Option K) K × Bs Pt K In) := (Frm.box B).hon
noncomputable def boxN : Bs Pt K In → Frm.BN Pt (Lab Unit In) K K → SP Pt (Option K) K (Frm.BD Pt (Lab Unit In) K K × Bs Pt K In) := (Frm.box B).net
noncomputable def blindN : Bs Pt K In → VN Pt (Lab Unit In) K K → SP Pt (Option K) K (VD Pt (Lab Unit In) K K × Bs Pt K In) := (blind B).net
theorem boxN_log (b : Bs Pt K In) : boxN B b .log = .ret (.log b.log, b) := rfl
theorem blindN_look (b : Bs Pt K In) (r) : blindN B b (.look r) = .ret (.val (if (∀ j ∈ r.W, B.cor j = false →
    ∃ m, b.Asked j { r with lab := (r.lab.1, m, r.lab.2.2) }) ∧ ∃ j ∈ r.W, B.cor j = false then some (r.fn (b.c.val B.x0)) else none), b) := rfl
noncomputable def oB : Proto (BH Pt (Lab Unit In) K K) (BB (Option K) K) N D (Pt × Nat) (Option (Option K × K)) :=
  ⟨Bs Pt K In, ⟨fun _ => none, [], []⟩, oH B, net⟩
noncomputable def oL : Step (LoV Pt K In HX HY) (RH Pt In Unit K K HX) (BB (Option K) K ⊕ HY) :=
  (((Frm.box B).on (vault Pt ks)).par (oracle uY)).hon
noncomputable def oS : Step ((Pt → PSt Pt (Option K) In Unit K K) × LoV Pt K In HX HY)
    (SH Pt In HX ⊕ ((Pt × Frm.Act Unit In) ⊕ ((N ⊕ Empty) ⊕ HX))) (SB (Option K) HY ⊕ (Unit ⊕ ((D ⊕ Empty) ⊕ HY))) :=
  (scheme Γ P uY ((oB B net).on (vault Pt ks))).sys.step
theorem vH_eq (s q G) : (vH (Pt := Pt) ks s q).E G =
    G (if q.2 = 0 then (if s.2 then none else some (some s.1, s.1), (s.1, true)) else (some (none, s.1), s)) := E_pure _ _
theorem oL_box (b : Bs Pt K In) (s) (τ : Table HX HY) (q G) : (oL ks uY B ((b, s), τ) (.inl q)).E G =
    ((oH B b q).run (vH ks) s).E fun r => G (.inl r.1.1, ((r.1.2, r.2), τ)) := (E_map _ _ _).trans (E_wrap (oH B) (vH ks) b s q _)
noncomputable def oP : (Pt → PSt Pt (Option K) In Unit K K) → SH Pt In HX →
    RP Pt (Option K) In Unit K K HX HY (SB (Option K) HY × (Pt → PSt Pt (Option K) In Unit K K)) := (run Γ P).hon
theorem oS_hon (ps z q G) : (oS ks uY Γ P B net (ps, z) (.inl q)).E G =
    ((oP Γ P ps q).run (oL ks uY B) z).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap (oP Γ P) (oL ks uY B) ps z q _)
theorem oS_act (ps z i x G) (ci : P.cor i = false) : (oS ks uY Γ P B net (ps, z) (.inr (.inl (i, x)))).E G =
    ((party Γ P.ok i (ps i) x).run (oL ks uY B) z).E fun r => G (.inr (.inl ()), (put ps i r.1, r.2)) := by
  refine (E_map _ _ _).trans ((on_l (run Γ P) (((oB B net).on (vault Pt ks)).par (oracle uY)) ps z (i, x) _).trans ?_)
  simp only [run, ci, Bool.false_eq_true, if_false]; exact E_run_map _ _ _ _ _
theorem oS_net (ps b s τ q G) : (oS ks uY Γ P B net (ps, ((b, s), τ)) (.inr (.inr (.inl (.inl q))))).E G =
    ((net b q).run (vH ks) s).E fun r => G (.inr (.inr (.inl (.inl r.1.1))), (ps, ((r.1.2, r.2), τ))) :=
  (E_map _ _ _).trans ((on_r (run Γ P) (((oB B net).on (vault Pt ks)).par (oracle uY)) ps _ _ _).trans
    ((padv_l ((oB B net).on (vault Pt ks)) (oracle uY) (b, s) τ _ _).trans (on_l (oB B net) (vault Pt ks) b s _ _)))
theorem oS_one (hk : ks ≠ []) (T) (h : ∀ x, ((T.run (oS ks uY Γ P B net)
      (fun _ => {}, ((⟨fun _ => none, [], []⟩, (x, false)), []))).E fun r => ind r.1) = 1) :
    (Prog.out T (scheme Γ P uY ((oB B net).on (vault Pt ks))).sys).E ind = 1 :=
  (Comp.E_out _ _ _).trans ((on_init (run _ P) _ _).trans ((ora_init _ uY _).trans ((on_init (oB B net) _ _).trans
    ((E_map (fun x => (x, false)) (unif ks) _).trans ((E_congr _ h).trans (mass_unif hk))))))
end run

variable {ks : List K} (hn : ks.Nodup) (hk : ks ≠ []) {W : List Pt} {P : Pol Pt} (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false)
  (uY : List HY) (o0 : K) (B : BoxPar Pt K K) (hc : B.cor = P.cor) (hQ : B.Q W) (ha : B.adm [1] fun v => v 1) {δ : Rat}
include hn hk ok hi ci hc hQ ha
/-- **With no echo, the first step must be a sum.** Over F_open in place of verified sums, the approval of one honest member i opens a
one-time slot. If each allowed set has another honest member, each simulator errs by at least 1 − 1/|ks|. -/
theorem sums_needed (two : ∀ W', P.ok W' → ∃ j ∈ W', j ≠ i ∧ P.cor j = false) {σ}
    (h : Realizes δ (scheme (bare W Unit HX HY o0) P uY ((Frm.box B).on (vault Pt ks))) σ
      (ideal (bare W Unit HX HY o0) P B.x0 uY (vault Pt ks))) : 1 - (ks.length : Rat)⁻¹ ≤ δ := by
  refine no_sim (vault_plain ks) B.x0 uY onOne_local (Safe := fun _ _ _ => False) (l := [(i, (), none)])
    (fun _ => ⟨fun _ _ z => ?_, nofun⟩) hn i
    (.ask (.inl (i, .begin () ())) fun _ => .ask (.inr (.inl (.inl .log))) fun a => match a with
      | .inr (.inl (.inl (.log l))) => .ret ((l.map (·.2.2)).headD o0)
      | _ => .ret o0) (oS_one ks uY _ P B (boxN B) hk _ fun x => ?_) h
  · obtain ⟨W', o, g⟩ := z
    obtain ⟨j, m, e, c⟩ := two W' o
    rcases g j m c with z | z <;> cases List.mem_singleton.1 z
    exact e rfl
  · have cb : B.cor i = false := hc ▸ ci
    simp only [guess, Sum.approveAll, inR, Prog.bind, E_ask, oS_hon, oP, run, Frm.run, E_ret, oS_act _ _ _ _ _ _ _ _ _ _ _ ci, put_self, party, pstep,
      E_run_map]
    simp [bare, onOne, Frm.infos, E_run_bind, E_run_map, E_ask, E_ret, oL_box, oH, Frm.box, read1, readAll, vH_eq, Cache.keep, put_self, Approved,
      ok, hi, Frm.advance, HP.prog, inR, opn, cb, hQ, ha, oS_net, boxN_log, Cache.val, hit, oS_hon, oP, run, Frm.run, Prog.bind, put]
/-- **The labels must hold the input.** If the two honest members i and j approve different inputs, the slot opens although no input is
accepted, and each simulator errs by at least 1 − 1/|ks|. -/
theorem input_needed {j : Pt} (hj : j ∈ W) (cj : P.cor j = false) (ne : i ≠ j) (only : ∀ k ∈ W, P.cor k = false → k = i ∨ k = j)
    (both : ∀ W', P.ok W' → i ∈ W' ∧ j ∈ W') {σ}
    (h : Realizes δ (scheme (bare W Bool HX HY o0) P uY ((blind B).on (vault Pt ks))) σ
      (ideal (bare W Bool HX HY o0) P B.x0 uY (vault Pt ks))) : 1 - (ks.length : Rat)⁻¹ ≤ δ := by
  refine no_sim (vault_plain ks) B.x0 uY onOne_local (Safe := fun _ _ _ => False) (l := [(i, false, none), (j, true, none)])
    (fun _ => ⟨fun _ m z => ?_, nofun⟩) hn i
    (.ask (.inl (i, .begin () false)) fun _ => .ask (.inl (j, .begin () true)) fun _ =>
      .ask (.inr (.inl (.inl (.look ⟨((), false, 1), W, [1], fun v => v 1⟩)))) fun a => match a with
      | .inr (.inl (.inl (.val (some y)))) => .ret y
      | _ => .ret o0) (oS_one ks uY _ P B (blindN B) hk _ fun x => ?_) h
  · obtain ⟨W', o, g⟩ := z
    have a := g i (both W' o).1 ci; have b := g j (both W' o).2 cj
    cases m <;> simp [Approved, ne, ne.symm] at a b
  · have cb : B.cor i = false := hc ▸ ci
    have cb' : B.cor j = false := hc ▸ cj
    have all : ∀ v v' : K, ∀ k ∈ W, B.cor k = false → ∃ m y, (k, (⟨((), m, 1), W, [1], fun v => v 1⟩ : Req Pt (Lab Unit Bool) K K), y) ∈
        [(j, ⟨((), true, 1), W, [1], fun v => v 1⟩, v), (i, ⟨((), false, 1), W, [1], fun v => v 1⟩, v')] := fun v v' k m c =>
      (only k m (hc ▸ c)).elim (fun e => ⟨false, v', by simp [e]⟩) fun e => ⟨true, v, by simp [e]⟩
    simp only [guess, Sum.approveAll, inR, Prog.bind, E_ask, oS_hon, oP, run, Frm.run, E_ret, oS_act _ _ _ _ _ _ _ _ _ _ _ ci,
      oS_act _ _ _ _ _ _ _ _ _ _ _ cj, put_self, put_ne _ _ ne, put_ne _ _ ne.symm, party, pstep, E_run_map]
    simp only [bare, onOne, Frm.infos, E_run_bind, E_run_map, E_ask, E_ret, oL_box, oH, Frm.box, read1, readAll, vH_eq, Cache.keep, put_self, Approved,
      ok, hi, hj, Frm.advance, HP.prog, inR, opn, cb, cb', hQ, ha, oS_net, Prog.bind, Nat.one_ne_zero, if_false, if_true, Option.isSome_none,
      Option.isSome_some, Option.map_some, Option.bind_some, Bool.false_eq_true, List.mem_cons_self, true_or, and_self, List.length_nil,
      Nat.le_refl, blindN_look, BSt.Asked]
    rw [if_pos ⟨all _ _, i, hi, cb⟩]
    simp [inR, E_ask, E_ret, oL_box, oH, Frm.box, read1, vH_eq, Cache.keep, Cache.val, hit, oS_hon, oP, run, Frm.run, E_run_map, put]

end Frm.Ad.W
