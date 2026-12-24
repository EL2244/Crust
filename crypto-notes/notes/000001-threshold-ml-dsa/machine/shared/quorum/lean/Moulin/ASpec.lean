import Moulin.ARedDef
import Moulin.JSim
/-! What a reply in a phase sends. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {o : Ops} {U : Setup} {P : SP}

attribute [local irreducible] Plan.read valsRead mates phaseAt in
theorem cmds_aimed (f : Face) (q : Party) (h : Nat) (inp : Bytes) :
    cmds U f q h .phase inp [] = [] ∨ ∃ c, cmds U f q h .phase inp [] = [c] ∧ Aimed h c := by
  unfold cmds stepCmds
  dsimp only
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl, rfl⟩
theorem cmds_one {f : Face} {h : Nat} {inp : Bytes} {c} (e : (cmds U f (0, 0) h .phase inp []).head?.bind asReply = some c) (q : Party) :
    c.1 = h ∧ cmds U f q h .phase inp [] = [.phase c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2] := by
  show _ ∧ cmds U f (0, 0) h .phase inp [] = _
  rcases cmds_aimed (U := U) f (0, 0) h inp with z | ⟨d, z, a⟩ <;> rw [z] at e ⊢
  · cases e
  · cases d <;> cases e
    exact ⟨a, rfl⟩
theorem phase_log (hI : SInv U P) (inp msg : Bytes) : logOf o P .phase inp msg (call o U P .phase inp msg) = [] := by
  by_cases hS : Stuck P
  · rw [stuck_call hI hS]; rfl
  rcases phase_cases (o := o) hI hS inp msg with ⟨a, z, k⟩ | ⟨x, n, g, -⟩
  · rw [z]; rcases k with rfl | ⟨-, rfl | ⟨_, rfl, -⟩⟩ <;> rfl
  · cases next_cases (pinv hI) n
    obtain ⟨m, tg, ex, z, -⟩ := g.ans
    unfold logOf
    rw [z]
theorem out_ent {v : Vec} (h : v.q = []) (tg : List (Place × Bytes)) (ex : List Bytes) :
    outOf (.msg { ent := v } tg ex) = encP v.p ++ (tg.flatMap (fun x => x.2.map (· % 256)) ++ ex.flatten) := by
  have e : ids.flatMap (fun _ => ([] : Bytes)) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  simp only [outOf, encM, body, Vec.nil, encP, encQ, h, e, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
theorem encP_two : ∀ {l : List FP}, 2 ≤ l.length → ∀ z, ∃ u rest, encP l ++ z = encP (l.take 1 ++ [u]) ++ rest
  | _ :: b :: l, _, z => ⟨b, encP l ++ z, by simp only [List.take, List.cons_append, List.nil_append, encP, List.append_nil, List.append_assoc]⟩
  | [], h, _ | [_], h, _ => by simp at h
theorem form_v (E : Env) (z key : Sec) (st I L) : (form E z key (.v st I L)).q = [] := rfl
theorem form_row (E : Env) (z key : Sec) (G I L) : (form E z key (.row G I L)).q = [] ∧ 2 ≤ (form E z key (.row G I L)).p.length :=
  ⟨rfl, by simp only [form, partOf, partAt, tab, List.length_append, List.length_cons, List.length_map, List.length_range]; omega⟩
theorem length_tags (kb : P.hd.kind = .batch) (th nm x) :
    ((Spec.tagsFor o U P th nm x).flatMap fun x => x.2.map (· % 256)).length = 32 * (mates U P.hd P.i).length := by
  rw [length_flat (n := 32)]
  · simp only [Spec.tagsFor, Spec.mkTags, SP.at, kb, reduceCtorEq, if_false, List.length_map, mates]
  · intro a m
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
    simp only [Spec.tag, Big.take, tab, List.length_map, List.length_range]
/-- The bytes of the answer to step a start with the entry v, or with its first value. -/
def Starts (n a : Nat) (v : List FP) (out : Bytes) : Prop :=
  ∃ u rest, if a = 1 then out = encP v ++ rest ∧ rest.length = 32 * n else out = encP (v.take 1 ++ [u]) ++ rest
attribute [local irreducible] form evalH picksOf Counted Spec.tagsFor shuts valV in
theorem online_says {cs k t φ x sum lk r} (hs : Shape φ.I) (kb : P.hd.kind = .batch) (g : P.phases[t]? = some φ)
    (e : Spec.online o U P cs k t φ x sum lk = r) (ne : outOf r.1 ≠ []) : r.1.ent.p ≠ [] ∧
      Starts (mates U P.hd P.i).length φ.r r.1.ent.p (outOf r.1) ∧ ∃ ψ, r.2.1.phases[t]? = some ψ ∧ ψ.I = φ.I ∧ ψ.r = φ.r + 1 := by
  have lt := st_lt_of_get g
  unfold Spec.online at e
  dsimp only at e
  split at e
  · next a =>
    split at e
    · subst e; exact absurd rfl ne
    split at e
    · subst e; exact absurd out_nil ne
    · next L z =>
      subst e
      refine ⟨v_ne _ _ _ _ (by rw [length_picks z]; have := nonces_pos hs; omega), ?_, _, List.getElem?_set_self lt, rfl, by rw [a]⟩
      unfold Starts
      simp only [if_pos a]
      exact ⟨0, _, out_ent (form_v ..) _ _, by rw [List.flatten_nil, List.append_nil, length_tags kb]⟩
  next a1 =>
  split at e
  · next a =>
    split at e
    · subst e; exact absurd rfl ne
    subst e
    refine ⟨row_ne _ _ _ _ _ _, ?_, _, List.getElem?_set_self lt, rfl, by rw [a]⟩
    unfold Starts
    simp only [if_neg a1]
    rw [out_ent (form_row ..).1]
    exact encP_two (form_row ..).2 _
  · subst e; exact absurd rfl ne
attribute [local irreducible] Spec.online Plan.read valsRead mates phasePlan in
theorem phase_says (hI : SInv U P) {inp : Bytes} {p a : Nat} (h2 : inp.take 2 = [p, a]) (ha : a = 1 ∨ a = 2) {r : Res}
    (e : call o U P .phase inp [] = r) (ne : outOf r.1 ≠ []) (h : Nat) : ¬ Stuck P ∧ P.hd.kind = .batch ∧ P.rid.isSome ∧ r.1.ent.p ≠ [] ∧
      Starts (mates U P.hd P.i).length a r.1.ent.p (outOf r.1) ∧ ∃ c ψ, (cmds U (face P) (0, 0) h .phase inp []).head?.bind asReply = some c ∧
        r.2.1.phases[c.2.1]? = some ψ ∧ phNo ψ.I = p ∧ ψ.r = a + 1 := by
  have no : Spec.still P ≠ r := fun z => ne (z ▸ rfl)
  have hS : ¬ Stuck P := fun z => no ((stuck_call hI z ..).symm.trans e)
  have d := (alive hS).1
  obtain ⟨z, rfl⟩ : ∃ z, inp = p :: a :: z := ⟨inp.drop 2, by rw [← List.take_append_drop 2 inp, h2]; rfl⟩
  unfold call at e
  unfold cmds
  dsimp only [List.headD_cons] at e ⊢
  rw [if_neg (by rw [d]; nofun)] at e
  rw [phaseAt_face]
  cases f : phaseAt P p with
  | none => rw [f] at e; revert e; cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> exact fun e => absurd e no
  | some x =>
    obtain ⟨rid, cs, k, r1, c, kh, g, -⟩ := in_phase (h := h) hI d f
    have kb : P.hd.kind = .batch := not_not.1 fun n => by rw [(hI.idle fun ⟨_, _, y, _⟩ => n y).2] at g; cases g
    have ep : phNo x.1.I = p := by
      unfold phaseAt at f
      have y := List.find?_some f
      exact (of_decide_eq_true y).1
    simp only [r1, c, kh, f] at e
    simp only [Option.map_some]
    rw [cmds_face]
    change steps o U P rid cs k x.1 x.2 a z = r at e
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∃ c ψ, (stepCmds U P h x.1 x.2 a z).head?.bind asReply = some c ∧ _
    unfold steps at e
    unfold stepCmds
    dsimp only at e ⊢
    rw [if_neg (by omega), if_neg (by omega)] at e ⊢
    by_cases c4 : a ≠ x.1.r ∨ a = 2 ∧ 4 ^ (nonces x.1.I).length ≤ z.headD 255
    · rw [if_pos c4] at e; exact absurd e no
    rw [if_neg c4] at e ⊢
    have ea : a = x.1.r := not_not.1 fun n => c4 (.inl n)
    cases y : (phasePlan U P x.1).read (z.drop (a - 1)) with
    | none => rw [y] at e; exact absurd e no
    | some v =>
      rw [y] at e
      obtain ⟨s1, s2, ψ, s3, s4, s5⟩ := online_says (hI.spent x.1 (List.mem_of_getElem? g)).1 kb g e ne
      exact ⟨hS, kb, by rw [r1]; rfl, s1, ea ▸ s2, _, ψ, rfl, s3, s4 ▸ ep, ea ▸ s5⟩
end Threshold.Moulin
