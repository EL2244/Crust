import MoulinCores.Proof.Engine.First.CoreSimKeep
import MoulinCores.Proof.Engine.SimLateValues
import MoulinCores.Proof.Engine.Wired.Values

/-! # What signers and helpers hold, on both sides -/
noncomputable section
namespace MoulinCores.Run.CoreSide
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Core AfterMessage
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {s : F.Home C C'} {f : (F.setting C C').Func} {T : Tab (ZV F C C')} {s₁ : Vec 5 ℤ} {rid : F.Dg} {B : (F.setting C C').Record} {o : F.Order}

theorem sends_le {a} (h : o.Has .attempts a) : o.sends ≤ o.depth :=
  (le_max_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (by simp only [Order.depth, h.1]; exact le_max_right _ _)))
/-- The run holds the named reply of the terms, and a pass shows it. -/
theorem run_terms (vs : ValuesShown) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (hx : B.x = .inl o) (st : o.depth ≤ B.stage)
    {a} (ha : o.Has .attempts a) (t x) : B.run t x (.terms a) = B.named (.terms a) ∧
    ∀ j g got y, (B.result t x rid j g got y).shown (.terms a) = B.named (.terms a) := by
  obtain ⟨o', u, sz, q, -, -, fair, -⟩ := S.request rid B e
  obtain rfl := Sum.inl.inj (hx.symm.trans u)
  have e' : B.req.prog = o.program' (X.layout o) := by rw [q]; rfl
  obtain ⟨Z, d, w, c, role⟩ : ∃ S t w c, (o.program' (X.layout o)).role (.terms a) = .sum S t w c true := ⟨_, _, _, _, if_pos ha⟩
  have run := (vs p F C C' X o s₁ _ (B.privs x) B.named B.stage G sz (e' ▸ fair t)).2.2.2 (.terms a) (by simp [Program.Formed, role])
  have round : (o.program' (X.layout o)).round (.terms a) = o.sends := by
    have : o.role (X.layout o) (.terms a) = _ := role
    simp only [Order.program', this]; rfl
  rw [round, if_pos ⟨Nat.succ_pos _, (sends_le ha).trans st⟩] at run
  refine ⟨by rw [← run, Record.run, e'], fun j g got y => ?_⟩
  rw [← run]
  simp only [Record.result, Program.showing, Program.pub, Record.run, e', role]
theorem sum_fit (t : F.Streams) {y} (l : B.req.prog.Loose y) (x) : ∑ U, (fit t B rid U).2 y =
    B.req.prog.truth (B.hand t) x (B.run t 0) y + ∑ U, (t U).2 y - Draws.tau F rid y := by
  have tr : B.req.prog.truth (B.hand t) x (B.run t 0) y = B.req.prog.truth (B.hand t) 0 (B.run t 0) y := by
    obtain ⟨_, _, _, r⟩ := l; simp only [Program.truth, r]
  have at' : (fit t B rid C').2 y = (t C').2 y + B.req.prog.truth (B.hand t) 0 (B.run t 0) y - Draws.tau F rid y :=
    (congrFun (congrArg Prod.snd (if_pos rfl)) y).trans (if_pos l)
  rw [← add_sum_erase _ _ (mem_univ C'), ← add_sum_erase _ (fun U => (t U).2 y) (mem_univ C'), at', tr,
    sum_congr rfl fun U hU => by rw [fit_off t B rid (ne_of_mem_erase hU)]]
  abel
theorem wire_mask {G : Setting} (P : G.Program) {k : Kind G.H G.σ} (z) (m : G.Stream → k.V) (h e) :
    P.wire (Setting.Wire.mask z none m : G.Wire k) none h e = ∑ U, k.up (m (h.t U)) := by
  simp [Program.wire, Setting.Wire.mask, Setting.Wire.family, Setting.Wire.seeds, Points.at]

/-- The stored tag keys are those of `K`. -/
def Keyed (f : (F.setting C C').Func) (K : p.Party → F.Weights) : Prop :=
  (∀ i v, f.store .low i = some v → v.1 = F.keyLow (K i.1) i.2) ∧ ∀ i v, f.store .high i = some v → v.1 = F.keyTop (K i.2.1) i.2.2
/-- **The masks of the tags.** -/
theorem mask_values (vl : ValuesLoose) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (hx : B.x = .inl o) (st : o.depth ≤ B.stage)
    {K} (hK : Keyed f K) {a v} (tg : o.Tags a v) {ψ : Vec 6 F.F.Λ} {W : Place × Fin 4 → F.K.Λ}
    (hψ : ∀ i, F.embQ (B.req.prog.wire (o.coreWire a i) none (B.hand (f.streams B.req.prog rid)) (B.run (f.streams B.req.prog rid) 0)) = ψ i)
    (hW : ∀ y : Place × Fin 4, F.embE (B.req.prog.wire (o.topWire a y.1 y.2) none (B.hand (f.streams B.req.prog rid)) (B.run (f.streams B.req.prog rid) 0)) = W y) :
    let ζ := Wire.First.tagOf (R := F.rings) (K v) W ψ - First.replies (Draws.tau F rid) a v
    (B.outputs (fit (f.streams B.req.prog rid) B rid) 0 rid .low (a, v)).map (·.2) = some ζ.1 ∧
    (B.outputs (fit (f.streams B.req.prog rid) B rid) 0 rid .high (a, v)).map (·.2) = some ζ.2 := by
  obtain ⟨o', u, sz, q, -, -, fair, -⟩ := S.request rid B e
  obtain rfl := Sum.inl.inj (hx.symm.trans u)
  obtain ⟨las, -, need⟩ := S.las rid B e
  have e' : B.req.prog = o.program' (X.layout o) := by rw [q]; rfl
  have low (m) : B.las .low (v, m) = F.keyLow (K v) m := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (need .low (v, m) (by rw [e']; exact ⟨tg.1, tg.2.1.1⟩))
    rw [las, ← hK.1 _ _ hz]; simp [Store.at, hz]
  have high (l m) : B.las .high (l, v, m) = F.keyTop (K v) m := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (need .high (l, v, m) (by rw [e']; exact ⟨tg.1, tg.2.1.1⟩))
    rw [las, ← hK.2 _ _ hz]; simp [Store.at, hz]
  obtain ⟨v₁, v₂⟩ := (vl p F C C' X o s₁ _ (B.privs 0) B.named B.stage G sz (e' ▸ fair (f.streams B.req.prog rid))).2 a v tg st
  have l₁ : B.req.prog.Loose (.tagLow a v) := by rw [e']; exact ⟨_, _, _, if_pos tg⟩
  have l₂ : B.req.prog.Loose (.tagTop a v) := by rw [e']; exact ⟨_, _, _, if_pos tg⟩
  have s₁ := sum_fit (rid := rid) (f.streams B.req.prog rid) l₁ (B.privs 0)
  have s₂ := sum_fit (rid := rid) (f.streams B.req.prog rid) l₂ (B.privs 0)
  have o₁ : B.req.prog.out .low (a, v) = _ := (congrArg (·.out .low (a, v)) e').trans (if_pos tg)
  have o₂ : B.req.prog.out .high (a, v) = _ := (congrArg (·.out .high (a, v)) e').trans (if_pos tg)
  rw [← e'] at v₁ v₂
  obtain ⟨w₁, w₂⟩ := G.frame.tags tg.1
  have A : ∑ m, B.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ (B.req.prog.wire (o.coreWire a i) none (B.hand (f.streams B.req.prog rid)) (B.run (f.streams B.req.prog rid) 0)) =
      ∑ i, F.weighLow (K v) i * ψ i := by
    simp only [low, hψ, w₁, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have A' : ∑ y : Place × Fin 4, ∑ m, B.las .high (o.bitSlot a y.1, v, m) * (F.sumTop m y *
      F.embE (B.req.prog.wire (o.topWire a y.1 y.2) none (B.hand (f.streams B.req.prog rid)) (B.run (f.streams B.req.prog rid) 0))) = ∑ y, F.weighTop (K v) y * W y := by
    simp only [high, hW, w₂, sum_mul, mul_assoc]
  have r : First.replies (Draws.tau F rid) a v = (Draws.tau F rid (.tagLow a v), Draws.tau F rid (.tagTop a v)) := dif_pos a.2
  intro ζ
  have z₁ : ζ.1 = ∑ i, F.weighLow (K v) i * ψ i - Draws.tau F rid (.tagLow a v) := by simp only [ζ, r, Wire.First.tagOf, Prod.fst_sub]
  have z₂ : ζ.2 = ∑ y, F.weighTop (K v) y * W y - Draws.tau F rid (.tagTop a v) := by simp only [ζ, r, Wire.First.tagOf, Prod.snd_sub]
  rw [z₁, z₂, ← A, ← A']
  simp only [Record.outputs, o₁, o₂, Option.map_some]
  exact ⟨congrArg some ((wire_mask (G := F.setting C C') (k := F.kind .low) _ _ _ _ _).trans (s₁.trans (congrArg (· - _) v₁))),
    congrArg some ((wire_mask (G := F.setting C C') (k := F.kind .high) _ _ _ _ _).trans (s₂.trans (congrArg (· - _) v₂)))⟩

variable {c : F.Copy C C'} {W : Desk F.rings} {V : Vault p} {y' : Name → p.Party → Vec 5 Fq} {T' : Tab (ZV F C C')}
theorem outs_eq (R : Rel N X key ((s, f), T) ((c, W, V, y'), T')) {n g y} (A : At s f c.name n o rid B) (e : B.first = some (g, y)) : outs c n = y := by
  obtain ⟨B', a, k⟩ := R.twin.record A.2.2.1
  have a : c.func.records rid = some B' := a
  simp only [Core.outs, A.2.1, Option.bind_some, a, ← k.first, e, Option.map_some, Option.getD_some]
/-- The values that a signer saw, read from the copy. -/
theorem shown_eq (R : Rel N X key ((s, f), T) ((c, W, V, y'), T')) {j n} (h : s.desk.book.status j n = .passed) :
    (if e : ∃ m out, c.runs j m = some n ∧ c.func.stand j m = .passed out then e.choose_spec.choose.shown else 0) =
      (s.results j n).elim 0 (·.shown) := by
  obtain ⟨out, e⟩ := Option.isSome_iff_exists.1 ((R.names.results j n).1.2 h)
  obtain ⟨-, m, hm, hst⟩ := (R.names.results j n).2 out e
  have hr : c.runs = s.runs := congrArg (·.runs) R.front
  have twin (m) : StandRel (f.stand j m) (c.func.stand j m) := R.twin.stand j m
  have at' {m z} (a : s.runs j m = some n) (b : f.stand j m = .passed z) : ∃ rid, c.name n = some rid ∧ RunsOn f j m rid := by
    obtain ⟨-, -, o, rid, B, A, -, u | u⟩ := R.names.runs.1 j m n a
    exacts [(by cases b.symm.trans u), ⟨rid, A.2.1, u⟩]
  have ex : ∃ m out, c.runs j m = some n ∧ c.func.stand j m = .passed out := by
    have := twin m
    rw [hst] at this
    rcases z : c.func.stand j m with _ | _ | _ | _ | out' <;> rw [z] at this <;> first | exact this.elim | exact ⟨m, _, hr ▸ hm, z⟩
  rw [dif_pos ex, e]
  obtain ⟨a, b⟩ := ex.choose_spec.choose_spec
  generalize ex.choose_spec.choose = out' at b ⊢
  generalize ex.choose = m' at a b
  have t := twin m'
  rw [b] at t
  rcases z : f.stand j m' with _ | _ | _ | _ | out'' <;> rw [z] at t <;> first | exact t.elim | skip
  obtain ⟨r₁, n₁, u₁⟩ := at' hm hst
  obtain ⟨r₂, n₂, u₂⟩ := at' (hr ▸ a) z
  obtain rfl := Option.some.inj (n₁.symm.trans n₂)
  obtain rfl := R.sound.once j m m' _ u₁ u₂
  cases hst.symm.trans z
  exact t.2.symm

end MoulinCores.Run.CoreSide
