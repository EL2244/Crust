import Model.AR.BxH
import Model.AR.BxLa
set_option linter.unusedSimpArgs false
/-! Calls on KEM keys run alike on the store of the game and on that of the simulator. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β : Type} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT

def KeyQ : BQ K → Prop | .enc .. => True | .encTo .. => True | .dec .. => True | .pair .. => True | _ => False
def KeyX : AK.BQX K → Prop
  | .q (.enc ..) => True | .q (.dec ..) => True | .q (.pair ..) => True | .q _ => False | .open _ => False | _ => True
def AllXq : AK.XP K α → Prop
  | .ret _ => True
  | .ask q k => KeyX q ∧ ∀ a, AllXq (k a)
  | .coin _ k => ∀ b, AllXq (k b)
theorem xq_fail : AllXq (Prog.fail : AK.XP K α) := fun b => b.elim
theorem xq_low {q} {f : BA K → AK.XP K α} (h : KeyX q) (hf : ∀ a, AllXq (f a)) : AllXq (AK.low q f) :=
  ⟨h, fun a => by cases a <;> first | exact hf _ | exact xq_fail⟩
theorem xq_lowH {q} {f : Nat → AK.XP K α} (h : KeyX q) (hf : ∀ a, AllXq (f a)) : AllXq (AK.lowH q f) :=
  xq_low h fun a => by cases a <;> first | exact hf _ | exact xq_fail
theorem xq_named {L} {f : List (KN K) → AK.XP K α} (hf : ∀ a, AllXq (f a)) : AllXq (AK.named L f) :=
  ⟨trivial, fun a => by cases a <;> first | exact hf _ | exact xq_fail⟩
theorem xq_half {L u d} {f : AK.LSt K → Bytes → AK.XP K α} (hf : ∀ a b, AllXq (f a b)) : AllXq (AK.halfL L u d f) := by
  unfold AK.halfL; split
  · exact hf _ _
  · exact fun _ => hf _ _
theorem xq_boxL (L : AK.LSt K) {q : BQ K} (h : KeyQ q) : AllXq (AK.boxL L (.q q)) := by
  cases q <;> first | exact h.elim | simp only [AK.boxL]
  · refine xq_named fun l => xq_low trivial fun a => ⟨trivial, fun b => ⟨trivial, fun g => ?_⟩⟩
    dsimp only; split
    · trivial
    · exact xq_fail
  · refine xq_named fun l _ => xq_low trivial fun a => ?_
    split
    · trivial
    · exact xq_fail
  · refine xq_lowH trivial fun h => ⟨trivial, fun b => ?_⟩
    dsimp only; split <;> first | trivial | exact xq_fail
  · split
    · exact xq_lowH (by split <;> split <;> trivial) fun _ => trivial
    · refine xq_half fun _ _ => xq_half fun _ _ => ?_
      split
      · exact xq_lowH trivial fun _ => trivial
      · split
        · exact xq_named fun _ => xq_lowH trivial fun _ => trivial
        · exact xq_lowH trivial fun _ => trivial

section
variable (t : Table Bytes Y) (pd : List (Pend K))
noncomputable def reA (r : BA K × ISt K) : BA K × ISt K := (r.1, re r.2 t pd)
theorem fail_reA : (Prog.fail : KP K (BA K × ISt K)) = (Prog.fail : KP K (BA K × ISt K)).map (reA t pd) :=
  congrArg (Prog.coin _) (funext fun e => e.elim)
theorem half_reA (s : ISt K) (n : KN K) (i j cx lo hi) {f f' : ISt K → KN K → KP K (BA K × ISt K)}
    (h : ∀ s u, f' (re s t pd) u = (f s u).map (reA t pd)) :
    (re s t pd).half n (.pair i j cx lo hi) f' = (s.half n (.pair i j cx lo hi) f).map (reA t pd) := by
  cases n with
  | val v =>
    have e := re_ro s t pd (c := .key v (.pair i j cx lo hi)) rfl
    have o : ∀ s : ISt K, ownC s (.key v (.pair i j cx lo hi)) = none := fun s => owner_no rfl v
    simp only [ISt.half]
    cases q : look s.ro (.key v (.pair i j cx lo hi)) with
    | some b => rw [call_some (o _) q, call_some (o _) (e.trans q)]; exact h _ _
    | none =>
      rw [call_key (o _) q rfl, call_key (o _) (e.trans q) rfl]
      exact congrArg (Prog.coin _) (funext fun b => h { s with ro := (.key v (.pair i j cx lo hi), b) :: s.ro } _)
  | _ => exact h _ _
theorem box_reA (cd : Codec) (s : ISt K) {q : BQ K} (h : KeyX (.q q)) :
    boxI cd true (re s t pd) q = (RO.early (boxI cd true) s q).map (reA t pd) := by
  cases q <;> first | exact h.elim | simp only [RO.early, boxI]
  · rename_i sv tk i j p
    rw [show look (re s t pd).encs (((re s t pd).name sv, tk), i, j, .inl p) = look s.encs ((s.name sv, tk), i, j, .inl p) from rfl]
    cases look s.encs ((s.name sv, tk), i, j, .inl p) with
    | some => rfl
    | none =>
      refine congrArg (Prog.ask _) (funext fun a => ?_)
      cases a with
      | ct ct k =>
        by_cases d : ct ∈ s.made.map (·.2.1) ∨ ct ∈ s.decd
        · exact (if_pos d).trans ((fail_reA t pd).trans (congrArg (Prog.map (reA t pd)) (if_pos d).symm))
        · refine Eq.trans (if_neg d) (Eq.trans ?_ (congrArg (Prog.map (reA t pd)) (if_neg d).symm)); rfl
      | _ => exact fail_reA t pd
  · refine congrArg (Prog.ask _) (funext fun a => ?_)
    rw [show (re s t pd).made = s.made from rfl]
    generalize List.find? _ s.made = o
    cases a <;> cases o <;> first | rfl | exact fail_reA t pd
  · refine half_reA t pd s _ _ _ _ _ _ fun s u => half_reA t pd s _ _ _ _ _ _ fun s v => ?_
    split <;> rfl
theorem kx_reA (cd : Codec) (nk cm : Nat) (x : SB K) {q : AK.BQX K} (h : KeyX q) (F : AK.BAX K × SB K → Rat) :
    (kx (boxI cd true) nk cm (re x.1 t pd, x.2) q).E F = (kx (RO.early (boxI cd true)) nk cm x q).E fun r => F (r.1, re r.2.1 t pd, r.2.2) := by
  simp only [kx, E_map]
  cases q with
  | q y =>
    have e := box_reA t pd cd x.1 h
    cases y <;> first | exact h.elim | simp only [AK.boxX, e]
    · rw [show (re x.1 t pd).encs = x.1.encs from rfl, show (re x.1 t pd).name = x.1.name from rfl]
      split
      · rfl
      · simp only [E_map, Prog.E_run_map, reA]
    all_goals simp only [E_map]; exact Prog.E_run_map ..
  | «open» => exact h.elim
  | plant sv tk i j e m =>
    simp only [AK.boxX]
    rw [show (re x.1 t pd).encs = x.1.encs from rfl, show (re x.1 t pd).name = x.1.name from rfl]
    split
    · rfl
    · split <;> simp only [ISt.again, Prog.run, E_map, E_pure] <;> rfl
  | key p =>
    simp only [AK.boxX, withKey]
    split
    · simp only [E_pure]
    · split
      · rfl
      · simp only [E_bind, E_pure]
  | _ => simp only [AK.boxX, ISt.give, Prog.run, E_map, E_pure] <;> rfl
theorem run_reA (cd : Codec) (nk cm : Nat) {T : AK.XP K α} (h : AllXq T) (x : SB K) (F : α × SB K → Rat) :
    (T.run (kx (boxI cd true) nk cm) (re x.1 t pd, x.2)).E F =
      (T.run (kx (RO.early (boxI cd true)) nk cm) x).E fun r => F (r.1, re r.2.1 t pd, r.2.2) := by
  induction T generalizing x with
  | ret a => simp only [Prog.run, E_pure]
  | ask q k ih => simp only [Prog.run, E_bind]; rw [kx_reA t pd cd nk cm x h.1]; exact E_congr _ fun r => ih r.1 (h.2 _) r.2
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b (h b) x
theorem ks_reA (c : Cx) (x : SB K) {q : BQ K} (h : KeyQ q) (F : BA K × SB K → Rat) :
    (kst K c.cd c.nk c.cm (re x.1 t pd, x.2) q).E F = (c.st K x q).E fun r => F (r.1, re r.2.1 t pd, r.2.2) := by
  simp only [kst, Cx.st, kse, ks, ksA, E_bind, E_map]
  rw [run_reA t pd _ _ _ (xq_boxL _ h)]
  refine E_congr _ fun r => ?_
  dsimp only; split
  · simp only [E_pure]; rfl
  · rfl
end

/-- What such a call does on the left. -/
structure KeyOut (x y : SB K) (n : KN K) : Prop where
  grow : Grow x y
  sound : Sound y
  eq : y.1 = { x.1 with ro := y.1.ro, names := x.1.names ++ [n], encs := y.1.encs, made := y.1.made, decd := y.1.decd }
  hid : HidEq x.1 y.1
  low : isVk n = false
theorem KeyOut.names {y n} (o : KeyOut x y n) : y.1.names = x.1.names ++ [n] := by rw [o.eq]
theorem KeyOut.lt {y n} (o : KeyOut x y n) : x.1.names.length < y.1.names.length := by rw [o.names, List.length_append]; exact Nat.lt_succ_self _
theorem tri_key {D} {q : BQ K} (h : KeyQ q) (hs : Same x z) {P : BA K → SB K → Prop}
    (H : ∀ r, (c.st K x q).Supp r → (∃ n, KeyOut x r.2 n) ∧ P r.1 r.2) :
    Tri c D (.ask q .ret) (fun x => locImpl c.cd c.nk c.cm σ.shown x q) x z
      fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv ∧ P a y := by
  intro f g H1 _ g0 _
  have e : locImpl c.cd c.nk c.cm σ.shown z.x q = .coin (kst K c.cd c.nk c.cm z.x q) .ret := by cases q <;> first | exact h.elim | rfl
  rw [ask_E, runR_coin (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x q) e]
  have ez := hs.eq
  generalize z.x.1.τ = t at ez
  have e2 : (kst K c.cd c.nk c.cm z.x q) = kst K c.cd c.nk c.cm (re x.1 t z.x.1.pend, x.2) q := congrArg (kst K c.cd c.nk c.cm · q) ez
  rw [e2, ks_reA _ _ c x h, E_congr_supp (g := fun r => if (c.st K x q).Supp r then f r else 0) fun r hr => by simp only [hr, if_true]]
  refine E_mono _ fun r => ?_
  split
  case isFalse => exact g0 _
  rename_i hr
  obtain ⟨⟨n, o⟩, p⟩ := H r hr
  have et : r.2.1.τ = x.1.τ := by rw [o.eq]
  have ep : r.2.1.pend = x.1.pend := by rw [o.eq]
  refine H1 r (r.1, { z with x := (re r.2.1 t z.x.1.pend, r.2.2) }) ⟨rfl, ⟨hs.step (et.trans hs.tau) rfl (ep ▸ hs.pend) (ep ▸ hs.fail) rfl o.hid.1 o.hid.2,
    o.grow, o.sound, rfl, by rw [et, hs.tau], ⟨ep, rfl⟩, by rw [o.eq], by rw [o.eq], fun th i w ids l m => ?_, fun _ h => h, fun _ h => .inl h⟩,
    rfl, by rw [o.eq], p⟩
  rw [o.names] at m
  exact (List.mem_append.1 m).resolve_right fun q => by have := o.low; rw [← List.mem_singleton.1 q] at this; cases this

end E2E.AR
