import Moulin.LkTry
import Moulin.LkRedDef
/-! What free hands out. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L u : Lim} {U : Setup} {w : World Lang.Store} {s : Shadow} {t t' : RWorld K} {b : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {Q Q' : Proc Lang.Store} {P P' : SP} {rid rid' : Y} {p g : Nat}

theorem out_one (z : Bytes) : outOf (.msg {} [] [z]) = z := by
  have e := out_nil
  simp only [outOf, List.flatten_nil, List.append_nil] at e
  simp only [outOf, e, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append]
theorem shut_encResp (H : Bytes → Y) (z key : Sec) (I : List Nat) (g : Nat) (c : Sig.NP Int) : evalH H (shut z key I (.encResp g c)) =
    List.zipWith (· ^^^ ·) (encRespText (zShare z key ((nonces I).getD (g / 2) 0) c)) (flatY ((tab 85 (encRespPt g (keyOf z (phNo I) g))).map H)) := by
  rw [shut, encRespProg, Prog.map, evalH_bind H (noCoin_all _), evalH_all]; rfl
attribute [local irreducible] evalH shut valsRead phaseAt in
theorem free_file (o : Ops) (P : SP) (inp msg : Bytes) : (call o U P .free inp msg).2.2 = none := by
  unfold call Spec.free
  dsimp only
  repeat' split
  all_goals rfl
attribute [local irreducible] evalH shut zShare encRespText keyOf in
theorem free_says {o : Ops} (hI : SInv U P) {x : List FP} {msg : Bytes} {r : Res} (e : call o U P .free ([p, g, 1] ++ encP x) msg = r)
    (ne : outOf r.1 ≠ []) : P.dead = false ∧ P.cs ≠ none ∧ P.hd.kind = .batch ∧ P.rid.isSome ∧ x.length = 10 ∧ ∃ φ ∈ P.phases, phNo φ.I = p ∧
      φ.r = 3 ∧ g < 2 * (nonces φ.I).length ∧ outOf r.1 = List.zipWith (· ^^^ ·)
        (encRespText (zShare P.out P.share.sec ((nonces φ.I).getD (g / 2) 0) (φ.picks.getD g 0))) (flatY ((tab 85 (encRespPt g x)).map o.H)) := by
  have no : ∀ Q, Spec.still Q ≠ r := fun _ z => ne (z ▸ rfl)
  have hS : ¬ Stuck P := fun z => no _ ((stuck_call hI z ..).symm.trans e)
  have d := (alive hS).1
  unfold call at e
  dsimp only at e
  rw [if_neg (by rw [d]; nofun)] at e
  change (match phaseAt P p, valsRead 10 (encP x) with
    | some y, some v => if 1 ≤ 1 then Spec.free o P y.2 y.1 g (decide (1 = 1)) v else Spec.still P
    | _, _ => Spec.still P) = r at e
  split at e
  case h_2 => exact absurd e (no _)
  next y v f k =>
  obtain ⟨rid, cs, _, r1, c, -, m, -⟩ := in_phase (h := 0) hI d f
  have kb : P.hd.kind = .batch := not_not.1 fun n => by rw [(hI.idle fun ⟨_, _, y, _⟩ => n y).2] at m; cases m
  have ep : phNo y.1.I = p := by
    unfold phaseAt at f
    have z := List.find?_some f
    exact (of_decide_eq_true z).1
  have ev : v.length = 10 ∧ encP v = encP x := by
    unfold valsRead at k
    split at k
    · next z => cases k; exact choose_spec z
    · cases k
  have ln : x.length = 10 := by
    have := congrArg List.length ev.2
    rw [length_encP, length_encP, ev.1] at this
    unfold lenP at this; omega
  cases encP_inj' (ev.1.trans ln.symm) ev.2
  rw [if_pos (Nat.le_refl 1)] at e
  unfold Spec.free at e
  dsimp only at e
  split at e
  · exact absurd e (no _)
  next a1 =>
  split at e
  · exact absurd e (no _)
  next a2 =>
  split at e
  · next a3 =>
    subst e
    refine ⟨d, by rw [c]; nofun, kb, by rw [r1]; rfl, ln, y.1, List.mem_of_getElem? m, ep, not_not.1 a2, by omega, ?_⟩
    rw [if_pos (decide_eq_true rfl), out_one, shut_encResp, ← a3]
  · subst e; exact absurd rfl ne
theorem encResp_stream {O : Lang.Oracle} {o : Ops} (h : Tied O o) {x : List FP} (l : x.length = 10) (n g : Nat) :
    ((tab n (encRespPt g x)).map fun u => O (.shake256, u, 0)) = (tab n (encRespPt g x)).map o.H := List.map_congr_left fun v m => h.H v (by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 m
  simp only [encRespPt, List.length_cons, List.length_append, length_six, l, List.length_nil]; omega)
attribute [local irreducible] tab encRespText zShare in
theorem encResps (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (f : REncResp (setup W hW) t) (o : List Try) (r ns p g) :
    EncResps W (o.filterMap (triedOf (oracleOf Ω E pad) code .free (fun g x => tab 85 (encRespPt g x)) w)) r ns p g := by
  generalize hl : o.filterMap _ = l
  have k : ∀ y ∈ l, y.2.1.2.2.2.1 = g → y.2.1.2.1.nat = [p, g, 1] ++ encP y.2.1.2.2.2.2 → ∀ z ∈ y.2.2.1, z.1 ≠ [] →
      ∃ P rid v, Sits W (setup W hW) Ω b t y.1 P rid ∧ z.1 = List.zipWith (· ^^^ ·) (encRespText v) y.2.2.2 ∧ ∃ Z ∈ t.procs, ∃ φ ∈ Z.phases,
        Z.dead = false ∧ Z.cs ≠ none ∧ Z.hd = P.hd ∧ Z.rid = some rid ∧ Z.i = P.i ∧ phNo φ.I = p ∧ φ.r = 3 ∧ g < 2 * (nonces φ.I).length ∧
          v = zShare Z.out Z.share.sec ((nonces φ.I).getD (g / 2) 0) (φ.picks.getD g 0) := fun y m a1 a2 z a3 a4 => by
    obtain ⟨x, -, m2⟩ := List.mem_filterMap.1 (hl ▸ m)
    obtain ⟨-, rfl, hon, -, c1, c2 | ⟨P, j, -, -, c3, c4⟩⟩ := tried hR hE hp h (.inr rfl) m2
    · rw [c2] at a3; cases List.mem_singleton.1 a3; exact absurd rfl a4
    rw [c4 (free_file ..), a2] at a3
    cases List.mem_singleton.1 a3
    obtain ⟨s1, s2, s3, s4, s5, φ, s6, s7, s8, s9, s10⟩ := free_says c3.inv rfl a4
    obtain ⟨rid, r3⟩ := Option.isSome_iff_exists.1 s4
    obtain ⟨-, k2, k3, k4, -⟩ := st_after_keeps (o := opsOf Ω E) y.1.calls P c3.started.inv
    obtain ⟨rp, r1, r2⟩ := c3.box
    obtain ⟨-, e2, e3, e4, -, e6, e7, -, -, -, -, -, e13, e14, e15, -, -, -, -, e20, -⟩ := r2.same
    have mp := List.mem_of_getElem? r1
    refine ⟨P, rid, _, ⟨hon, c3.started, k2 ▸ s3, ⟨c3.said.1, c3.rid rid r3⟩, rp, mp, e2.trans k2, e3.trans k3⟩, s10.trans ?_, rp, mp, φ,
      e20 ▸ s6, e13.trans s1, e14 ▸ s2, e2.trans k2, e7.trans r3, e4.trans k4, s7, s8, s9, by rw [e15, e6]⟩
    rw [c1, a1, encResp_stream (tied Ω hE hp) s5]
  by_cases ex : ∃ y ∈ l, y.1.In W y.1.who r ns ∧ y.2.1.2.2.2.1 = g ∧ y.2.1.2.1.nat = [p, g, 1] ++ encP y.2.1.2.2.2.2 ∧ ∃ z ∈ y.2.2.1, z.1 ≠ []
  case neg => exact ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const .., fun y m a1 a2 a3 z a4 a5 => absurd ⟨y, m, a1, a2, a3, z, a4, a5⟩ ex⟩
  obtain ⟨y₀, m₀, i₀, t₀, u₀, z₀, x₀, n₀⟩ := ex
  obtain ⟨P₀, rid₀, -, h₀, -⟩ := k y₀ m₀ t₀ u₀ z₀ x₀ n₀
  obtain ⟨fam, x, o1, o2⟩ := f.2 P₀.hd rid₀ p g
  obtain ⟨g1, -, g2, -⟩ := h₀.good i₀
  refine ⟨fam, x, fun t => g1 ▸ (o1 t).subset g2, fun y m i a1 a2 z a3 a4 => ?_⟩
  obtain ⟨P, rid, v, q, e, Z, z1, φ, z2, z3, z4, z5, z6⟩ := k y m a1 a2 z a3 a4
  obtain ⟨eh, rfl⟩ := q.same h.good f.1 h₀ i i₀
  obtain ⟨c1, c2⟩ := o2 P.i v ⟨Z, z1, φ, z2, z3, z4, z5.trans eh, z6⟩
  obtain ⟨c3, c4⟩ := (q.good i).2.2.2 (eh ▸ (List.mem_filter.1 c1).1)
  exact ⟨c3, by rw [e, c2, c4]⟩
end Threshold.Moulin
