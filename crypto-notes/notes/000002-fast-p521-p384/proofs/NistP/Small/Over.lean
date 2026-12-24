import NistP.Small.Check.Wipe
import NistP.Small.Plan
import NistP.Small.Overlap
/-! # Calls on secrets whose output may lie on their inputs -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

/-- The call ends for all inputs, keeps to its regions, returns, relates inputs and results by spec, shows an observer addresses only,
and leaves nothing behind (the registers that need not be kept are zero, if wide also those of AVX-512); out may lie on in0 and in1; no code for public data is reached. -/
def SecretOver (env : Env) (p : Program) (A : Abi) (g : Call) (margin : Nat) (spec : List W → List W → Prop) (wide : Bool) : Prop :=
  ∃ c f, ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧
    g.wipes A p.data.length margin c ∧ zeroed (scratch A wide) c ∧ p.forSecrets g.entry ∧ ∀ x, spec x (f x)

/-- A run that shows an observer addresses and the cells named in shown only, writes none of the cells named in keeps, and leaves its inputs nowhere but in its results. -/
def QuietCall (env : Env) (p : Program) (A : Abi) (g : Call) (given : List W → Prop) (spec : List W → List W → Prop) : Prop :=
  ∃ c f, Valid env p c f given ∧ g.secret ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.tidy A p.data.length c ∧ g.unwritten p.data.length c ∧
    p.forSecrets g.entry ∧ ∀ x, spec x (f x)

variable {env : Env} {p : Program}
variable {q : ℕ} {X : Format q} {D : SmallBase.Trace.Ideal} {F : Calls}

theorem calls_pre {d : Done} (hp : ∀ i x, F.pre i x) {f : Fn} (k : d.calls f) (x) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 k s hs
  cases s <;> first | trivial | exact hp _ _ | cases this

theorem constant_paced {D : Dump} (v i) : (D.paced v).constant i = D.constant i := by
  unfold Dump.constant Dump.paced slot
  congr 1
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact List.getElem?_set_ne (by omega)
  · rfl

theorem Dump.run_paced {D : Dump} (v i) : (D.paced v).run i = { D.run i with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by
  have c : (D.paced v).cells = D.cells := by funext x; cases x <;> rfl
  have l (l n) : (D.paced v).places n l = D.places n l := by induction l generalizing n <;> simp only [Dump.places, *]
  have m (i a b k x y z s) : (D.paced v).make i a b k x y z s = { D.make i a b k x y z s with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by
    simp only [Dump.make, c, l]; rfl
  have p : (D.paced v).points = D.points := rfl
  have a : (D.paced v).made = D.made := rfl
  have f : (D.paced v).form = D.form := rfl
  have h : (D.paced v).has = D.has := rfl
  have b (j) : (D.paced v).batch j = { D.batch j with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by
    unfold Dump.batch; simp only [c, m, f]; split <;> rfl
  have t (j n) : (D.paced v).lift j n = { D.lift j n with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by simp only [Dump.lift, m, f]; rfl
  simp only [Dump.run, Dump.plain, Dump.idle, c, m, p, a, f, h, b, t, show (D.paced v).sums = D.sums from rfl, show (D.paced v).method = D.method from rfl]
  split <;> first | rfl | (split_ifs <;> rfl)

theorem digestRun_paced {D : Dump} (v n) : digestRun (D.paced v) n = { digestRun D n with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by
  unfold digestRun; dsimp only

theorem judged_paced {D : Dump} (v i le means f a) : (D.paced v).judged i le means f a = D.judged i le means f a := by
  simp only [Dump.judged, Dump.spurns, Dump.accepts, Dump.consts, constant_paced, Dump.run_paced]; rfl

/-- STATUS: a whole call that the check accepts in two parts is valid with its output on its inputs, and its units mean their lanes. -/
theorem Done.over_sound (hl : Loaded env p) {d : Done} (hp : ∀ i x, F.pre i x) (G : d.Good X D F env p) {A g cut steps c f} (h : d.over p A g cut steps = some (c, f)) :
    ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] (f.eval F) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧
      ∀ i args k, .app i args k ∈ f.body → Means X D (F.fn i) k (d.means i) := by
  simp only [Done.over, Option.filter_eq_some_iff, Bool.and_eq_true] at h
  obtain ⟨e, ⟨k, op⟩, re⟩ := h
  refine ⟨check2_sound hl e (fun u hu => G.uses u (List.mem_reverse.1 hu)) (calls_pre hp k), op, re, fun i args n hs => ?_⟩
  have := List.all_eq_true.1 k _ hs
  unfold Done.means
  cases e : d.lanes.get i with
  | none => exact fun _ _ h => nomatch h
  | some r => simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this; exact this.1 ▸ G.lanes i r.1 r.2 e

end NistP.Small
