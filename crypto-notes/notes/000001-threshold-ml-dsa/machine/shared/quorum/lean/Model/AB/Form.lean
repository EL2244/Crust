import Model.AB.FormB
/-! Entries and strings. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
open E2E.PB.Rf (Sure Ext Kept kept_sub covers_mono formed_cases at_some at_none same_msg rows_snd flatP_len map_some_inj)
namespace Fm
attribute [local irreducible] form shut work FKey.kr StS.tru StS.full Views.out Views.key
variable {c : Cx} {h : VHA} {s : S1} {σ σ' : SE} {z : c.Z} {τ : Tb}
theorem ex_getV (q : QS Job) (F : VA × SE → c.Z → Tb → Rat) : exF c.E c.k c.cap.blk (σ.getV q) z τ F =
    ex (funZ c.E c.k c.cap.blk z q) τ fun r τ' => match r.1 with
      | .a (.vec v) => F (.vec v, σ) r.2 τ' | .a (.bytes x) => F (.bytes x, σ) r.2 τ' | _ => 0 := by
  unfold SE.getV; rw [exF_ask]
  congr 1; funext r τ'
  obtain ⟨a, y⟩ := r
  rcases a with (_ | _ | _ | _ | _) | _ | _ <;> first | exact exF_ret .. | exact exF_fail ..
theorem ex_lin0 (z : c.Z) {y : StS} {i} (w) (ok : AW.LinOk c.k y none w) (ne : z.1.shs ≠ []) (a : y.shs = z.1.shs) (b : y.h.kr.w = z.1.h.kr.w)
    (F : VA × SE → c.Z → Tb → Rat) :
    exF c.E c.k c.cap.blk (σ.getV (.lin none i w)) (y, z.2) τ F = F (.vec (form c.E (tru c.k z 0 i) .zero w), σ) (y, z.2) τ := by
  have t : tru c.k z 0 i = y.tru c.k z.2.1 0 i := by unfold tru StS.tru AW.hidS; rw [a, b]
  rw [ex_getV, t]
  simp only [funZ, AW.funS, AW.funG, PB.ex_map]
  rw [if_pos ⟨ok, a ▸ ne⟩, PB.ex_ret]
theorem ex_kg {q a t} (e : c.k.kr c.E z.1.h.kr q = Dist.pure (a, t)) {β : Type} (P : FS' β) (F : β → c.Z → Tb → Rat) :
    exF c.E c.k c.cap.blk (.ask (.kg q) fun _ => P) z τ F = exF c.E c.k c.cap.blk P
      ({ z.1 with h := { z.1.h with kr := t }, tie := match q with | .tie V => some V | _ => z.1.tie }, z.2) τ F := by
  rw [exF_ask]
  simp only [funZ, AW.funS, AW.funG, PB.ex_map, PB.ex_coin, e, E_pure, PB.ex_ret]
  cases q <;> rfl
section
variable {n b : Nat} {r : VS} {c0 B V} (hB : Bat c.E c.k σ z n b r c0 B V) {i : Id}
include hB
theorem ex_job {sh} (ke : z.1.h.kr.e = some sh) (hi : i ∈ B.H ∧ i ∉ z.1.C (σ.par n).1) (w : Job) (F : AS × c.Z → Tb → Rat) :
    ex (funZ c.E c.k c.cap.blk z (.job b i w)) τ F =
      ex (work c.E c.k sh z.1.h b B V i w) τ fun y τ' => F (.a y.1, { z.1 with h := y.2 }, z.2) τ' := by
  obtain ⟨V0, rd, rfl⟩ := hB.rd
  simp only [funZ, AW.funS, AW.funG, PB.ex_map, hB.bat, rd, ke]
  rw [if_pos hi, PB.ex_map, PB.ex_map]
theorem ex_load (F : VA × SE → c.Z → Tb → Rat) : exF c.E c.k c.cap.blk (σ.getV (.lin (some b) i (.load c.k.rho 32))) z τ F =
    F (.vec (form c.E (V.out c.k B i) (V.key c.k i) (.load c.k.rho 32)), σ) z τ := by
  obtain ⟨V0, rd, rfl⟩ := hB.rd
  rw [ex_getV]
  simp only [funZ, AW.funS, AW.funG, PB.ex_map, hB.bat, rd]
  rw [if_pos (show AW.LinOk c.k z.1 (some b) (.load c.k.rho 32) from ⟨rfl, rfl⟩), PB.ex_ret]
end
theorem partySlot (A : At c h s σ z τ) {n b : Nat} {r : VS} {c0 B V} (e : s.runs[n]? = some r) (bk : σ.blk n = some b)
    (hB : Bat c.E c.k σ z n b r c0 B V) {i cs} (p : (flat h).Passed n i cs) (x : Here (flat h) n i) :
    s.v.out n i = V.out c.k B i ∧ (s.v.key n i).sec = V.key c.k i ∧ (i ∈ B.H ∧ i ∉ z.1.C (σ.par n).1) ∧ ∃ sh, z.1.h.kr.e = some sh := by
  obtain ⟨a1, a2, a3⟩ := A.entry e bk hB p
  obtain ⟨R, q, x⟩ := x
  cases Option.some.inj ((A.par e).symm.trans q)
  obtain ⟨_, _, _, sh, -, -, -, -, -, -, -, ke, -⟩ := A.loads (A.r.blk n b bk).1 e (by rw [hB.kind]; decide)
  exact ⟨a1, a2, a3 x, sh, ke⟩
end Fm
open Fm
attribute [local irreducible] form shut work FKey.kr StS.tru StS.full Views.out Views.key

theorem step_form (c : Cx) (n i w) : StepQ c (.form n i w) := by
  intro h s σ z τ M f f' A hl hx C
  have hl : Legal c.E (flat h) c.cap (.form n i w) := hl
  have same : ∀ v, Cov σ σ.e σ.tied z.1.h n v w → f (.a (.vec v), ((.q (.form n i w) M, .a (.vec v)) :: h, s)) τ ≤ f' (.a (.vec v), (σ, z)) τ :=
    fun v a => C.le _ _ _ _ (link_form A (Ext.refl τ) ⟨rfl, rfl⟩ (PhL.next A _) a)
  simp only [coreQ, PB.ex_ret, simQ]
  by_cases hn : n ∈ σ.lin
  case neg =>
    obtain ⟨-, e1, e2⟩ := A.r.off n hn
    rw [if_neg hn, exF_ret, e1, e2]
    exact same _ fun x => absurd x hn
  rw [if_pos hn]
  obtain ⟨r, e, -, W⟩ := A.where hn (.inl hl)
  have kr := A.f.kr
  rw [if_neg (Nat.not_le.2 (A.late hn))] at kr
  obtain ⟨w0, kr⟩ := kr
  have ne : Shr c.k σ z 0 r → z.1.shs ≠ [] := fun S q => by obtain ⟨F, a, -⟩ := S.fam; rw [q] at a; cases a
  obtain ⟨-, -, -, _, cs, -, p, -⟩ := id hl
  have job : ∀ b c0 B V, σ.blk n = some b → Bat c.E c.k σ z n b r c0 B V → Does c h s σ z τ n b B V i w →
      f (.a (.vec (form c.E (s.v.out n i) (s.v.key n i).sec w)), ((.q (.form n i w) M, .a (.vec (form c.E (s.v.out n i) (s.v.key n i).sec w))) :: h, s)) τ ≤
      exF c.E c.k c.cap.blk (σ.getV (.job ((σ.blk n).getD 0) i w.job)) z τ fun r z' τ' => f' (.a r.1, (r.2, z')) τ' := fun b c0 B V bk hB D => by
    obtain ⟨a1, a2, a3, sh, ke⟩ := partySlot A e bk hB p hx
    rw [bk, Option.getD_some, ex_getV, ex_job hB ke a3, a1, a2]
    refine (D M sh ke _ rfl).le (C.stable _) fun y τ' ⟨u, L⟩ => ?_
    dsimp only; rw [u]
    exact C.le _ _ _ _ L
  cases w with
  | seed =>
    simp only [SE.entry]
    rw [ex_lin0 z (y := z.1) .seed trivial (ne W.2.1) rfl rfl, W.2.2, (PB.form_nokey _ _ _ .zero).1]
    exact same _ fun _ => ⟨trivial, fun _ _ => trivial⟩
  | tz ρ d =>
    have hρ := (A.tz hn (.inl hl)).1
    simp only [SE.entry]
    rw [W.2.2, (PB.form_nokey _ _ _ .zero).2.1]
    split
    · next q =>
      rw [ex_lin0 z (y := z.1) (.tz ρ d) ⟨hρ, by rw [kr]; exact q⟩ (ne W.2.1) rfl rfl]
      exact same _ fun _ => ⟨fun x => (by rw [x] at q; cases q), fun _ _ => trivial⟩
    · next q =>
      have q : σ.e = none := by simpa using q
      rw [ex_kg (PB.Rf.kr_shift (w := w0) (shiftOf σ.vq d) (by rw [kr]) (by rw [kr]; exact q)),
        ex_lin0 z (.tz ρ d) (by exact ⟨hρ, rfl⟩) (ne W.2.1) (by rfl) (by rfl)]
      have L := link_of A (M := M) (q := .form n i (.tz ρ d)) (a := .vec (form c.E (tru c.k z 0 i) .zero (.tz ρ d))) (t := σ.tied)
        (y := { z.1 with h := { z.1.h with kr := { z.1.h.kr with e := some (shiftOf σ.vq d) } } }) (.inl ⟨_, _, _, rfl⟩) (Ext.refl τ)
        (.inr ⟨q, n, hn, i, ρ, d, _, List.mem_cons_self, rfl⟩) (.inl ⟨rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
        (by rw [if_neg (Nat.not_le.2 (A.late hn))]; exact ⟨w0, by show ({ z.1.h.kr with e := _ } : KSt) = _; rw [kr]⟩)
        (let P := PhL.next A _; ⟨P.phs, P.one, P.cov, P.msgs⟩) (cov_form fun _ => ⟨nofun, fun _ _ => trivial⟩)
      exact C.le _ _ _ _ L
  | tee V =>
    obtain ⟨hV, hu⟩ := A.tee hn hl
    have o := A.f.tie
    simp only [SE.entry]
    rw [W.2.2, (PB.form_nokey _ _ _ .zero).2.2]
    split
    · next q =>
      rw [if_pos q] at o
      obtain ⟨n', a1, i', V', v', a2, a3⟩ := o
      rw [hu n' a1 i' V' v' a2] at a3
      rw [ex_lin0 z (y := z.1) (.tee V) a3 (ne W.2.1) rfl rfl]
      exact same _ fun _ => ⟨q, fun _ _ => trivial⟩
    · next q =>
      rw [ex_kg (PB.Rf.kr_conv (w := w0) (by rw [kr]) (by rw [kr]; simpa using q) hV),
        ex_lin0 z (.tee V) (by exact rfl) (ne W.2.1) (by rfl) (by rfl)]
      have L := link_of A (M := M) (q := .form n i (.tee V)) (a := .vec (form c.E (tru c.k z 0 i) .zero (.tee V))) (e := σ.e) (t := true)
        (y := { z.1 with h := { z.1.h with kr := { z.1.h.kr with tied := true } }, tie := some V }) (.inl ⟨_, _, _, rfl⟩) (Ext.refl τ)
        (.inl rfl) (.inr ⟨rfl, n, hn, i, V, _, List.mem_cons_self, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
        (by rw [if_neg (Nat.not_le.2 (A.late hn))]; exact ⟨w0, by show ({ z.1.h.kr with tied := _ } : KSt) = _; rw [kr]⟩)
        (let P := PhL.next A _; ⟨P.phs, P.one, P.cov, P.msgs⟩) (cov_form fun _ => ⟨rfl, fun _ _ => trivial⟩)
      exact C.le _ _ _ _ L
  | load ρ K =>
    obtain ⟨b, c0, B, V, bk, hB⟩ := W
    obtain ⟨rfl, rfl⟩ := A.load e bk hB (.inl hl)
    obtain ⟨a1, a2, -⟩ := partySlot A e bk hB p hx
    simp only [SE.entry]
    rw [bk, ex_load hB, a1, a2]
    exact same _ fun _ => ⟨trivial, fun _ _ => trivial⟩
  | psi I M' => obtain ⟨b, c0, B, V, bk, hB⟩ := W; exact job b c0 B V bk hB (does_psi A e bk hB hl)
  | v st I L => obtain ⟨b, c0, B, V, bk, hB⟩ := W; exact job b c0 B V bk hB (does_v A e bk hB hl)
  | row G I L => obtain ⟨b, c0, B, V, bk, hB⟩ := W; exact job b c0 B V bk hB (does_row A e bk hB hl)
  | chk G I l ys => obtain ⟨b, c0, B, V, bk, hB⟩ := W; exact job b c0 B V bk hB (does_chk A e bk hB hl)
  | key I l y => obtain ⟨b, c0, B, V, bk, hB⟩ := W; exact job b c0 B V bk hB (does_key A e bk hB hl)

theorem step_encResp (c : Cx) (n i I x) : StepQ c (.encResp n i I x) := by
  intro h s σ z τ M f f' A hl hx C
  have hl : ShutOk ((flat h).Formed n) i I x := hl.2.2.2
  have fin : ∀ b τ', Ext τ τ' → f (.a (.bytes b), ((.q (.encResp n i I x) M, .a (.bytes b)) :: h, s)) τ' ≤ f' (.a (.bytes b), (σ, z)) τ' :=
    fun b τ' e => C.le _ _ _ _ (link_encResp A e)
  simp only [coreQ, PB.ex_map, simQ]
  by_cases hn : n ∈ σ.lin
  · obtain ⟨w, v, a, r, b, c0, B, V, e, bk, hB⟩ : ∃ w v, (flat h).Formed n i w v ∧ ∃ r b c0 B V, s.runs[n]? = some r ∧ σ.blk n = some b ∧
        Bat c.E c.k σ z n b r c0 B V := by
      cases x with
      | encResp l y =>
        obtain ⟨st, L, v, _, _, a, -⟩ := hl
        obtain ⟨r, e, -, b, c0, B, V, u⟩ := A.where hn (.inr ⟨v, a⟩)
        exact ⟨_, _, a, r, b, c0, B, V, e, u⟩
      | part G L l =>
        obtain ⟨-, -, -, v, a⟩ := hl
        obtain ⟨r, e, -, b, c0, B, V, u⟩ := A.where hn (.inr ⟨v, a⟩)
        exact ⟨_, _, a, r, b, c0, B, V, e, u⟩
    obtain ⟨_, _, _, cs, -, -, -, -, p, -⟩ := A.hs.formed _ _ _ _ a
    obtain ⟨a1, a2, a3, sh, ke⟩ := partySlot A e bk hB p hx
    rw [if_pos hn, bk, Option.getD_some, ex_getV, ex_job hB ke a3, encResp_eq A e bk hB hl, PB.ex_map, a1, a2]
    exact PB.Rf.ex_ext _ _ fin
  · obtain ⟨-, e1, e2⟩ := A.r.off n hn
    rw [if_neg hn, exF_map, exF_liftS, e1, e2]
    exact PB.Rf.ex_ext _ _ fin

end E2E.AB
