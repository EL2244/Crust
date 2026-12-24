import Gyre.Records.Proof.FollowEasy
/-! # Tools for the step of the test -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α β : Type} {Dc : Party p × Sid p → Prop}

inductive Early (p : Setup) (π : Primitives)
  | refused | halt | object (σ : Sigs p π) (late : Finset (Party p)) | keys (k : Party p → Option Key)
section
variable (enc) (x : Proc p π) (sid : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p π)) (s : Sigs p π)
  (a : Party p → Option (π.kem.CT × Key))
def sigsOf : Code p π (Party p → Prop) := each p.N fun i => (h i).elim (pure True) fun k => signedBy enc i (.head sid k) (s i)
def hashedOf : Code p π (Party p → Prop) := each p.N fun i => (h i).elim (pure True) fun k => (k.gamma = ·) <$> ask (.deal sid i k.wires)
def okOf (i : Party p) : Prop :=
  if (h i).isSome then i ∈ D ∧ (sid.2 i).isSome ∧ (((h i).bind (·.wires x.party)).isSome ∨ i = x.party) ∧
    ∀ k ∈ h i, x.job.com.cut k.sigma = k.sigma else i ∉ D
def keysOf : Code p π (Party p → Option Key) :=
  each p.N fun i => ((h i).bind (·.wires x.party)).elim (pure none) fun w => unmask x sid i w (a i)
/-- The test up to the reading of streams. -/
def checks : Code p π (Early p π) := do
  let signed ← sigsOf enc sid h s
  if ∃ i, ¬ signed i then return .refused
  let hashed ← hashedOf sid h
  if ∃ i, ¬ hashed i then return .refused
  if ¬ (x.party ∈ D ∧ x.job.com.T ≤ #D ∧ h x.party = x.own ∧ ∀ i, okOf x sid D h i) then return .halt
  let keys ← keysOf x sid h a
  let late : Finset (Party p) :=
    {i | keys i = none ∧ ∃ w ∈ (h i).bind (·.wires x.party), ¬ w.spare ∧ ¬ (i ∈ x.objected ∧ (a i).isSome)}
  if late.Nonempty then
    (.object · late) <$> each p.N fun i => if i ∈ late then use (.sign x.party (enc (.objection (x.job.record.keys x.party) i))) else pure none
  else pure (.keys keys)
def streamsOf (keys : Party p → Option Key) : Code p π (Party p → Rows p Fq) :=
  each p.N fun i => match keys i, (h i).bind (·.wires x.party) with
    | some k, some w => (fun v => spread sid.rows v + w.item) <$> ask (.stream k sid i x.party)
    | _, _ => pure (if i = x.party then x.mine else 0)
abbrev Passes (keys : Party p → Option Key) (points : Party p → Rows p Fq) : Prop :=
  ∀ i ∈ D, ((keys i).isSome ∨ i = x.party) ∧ ∀ k ∈ h i, ∑ e, x.job.com.point x.party ^ e.val • k.sigma e = total k.gamma (points i)
def verdict (keys : Party p → Option Key) (points : Party p → Rows p Fq) : Proc p π :=
  if Passes x D h keys points then { x with keys, points, script := some ⟨D, h, []⟩ } else { x with keys, halted := true }
def later : Early p π → Code p π (Sent p π × Proc p π)
  | .refused => pure ({}, x)
  | .halt => pure ({}, { x with halted := true })
  | .object σ late => pure ({ sigs := σ }, { x with objected := x.objected ∪ late })
  | .keys keys => (fun points => ({}, verdict x D h keys points)) <$> streamsOf x sid h keys
theorem test_eq : test enc x sid D h s a = checks enc x sid D h s a >>= later x sid D h := by
  simp only [test, checks, bind_assoc]
  refine congrArg _ (funext fun _ => ?_)
  split; · rfl
  simp only [bind_assoc]
  refine congrArg _ (funext fun _ => ?_)
  split; · rfl
  unfold okOf
  split; · rfl
  simp only [bind_assoc]
  refine congrArg _ (funext fun _ => ?_)
  split
  · simp only [bind_map_left]; rfl
  · simp only [pure_bind, later]; exact bind_pure_comp _ _
theorem calm_early : Calm (checks enc x sid D h s a) := by
  have el {γ δ : Type} (o : Option γ) {c : Code p π δ} {f : γ → Code p π δ} (h : Calm c) (hf : ∀ y, Calm (f y)) : Calm (o.elim c f) := by
    cases o; exact h; exact hf _
  refine .bind (Path.each' fun _ => el _ (.pure _) fun _ => .signedBy ..) fun _ => ?_
  split; · exact .pure _
  refine .bind (Path.each' fun _ => el _ (.pure _) fun _ => .map _ (.ask _ trivial)) fun _ => ?_
  split; · exact .pure _
  split; · exact .pure _
  refine .bind (Path.each' fun _ => el _ (.pure _) fun _ => ?_) fun _ => ?_
  · unfold unmask; dsimp only
    split <;> split <;> first
      | exact .bind (.pure _) fun _ => .bind (.ask _ trivial) fun _ => .bind (.ask _ trivial) fun _ => .pure _
      | exact .bind (.use _) fun _ => .bind (.ask _ trivial) fun _ => .bind (.ask _ trivial) fun _ => .pure _
  · dsimp only; split
    · exact .map _ (Path.each' fun _ => by split; exacts [Calm.use _, Calm.pure _])
    · exact .pure _
end
theorem run_bind (c : Code p π α) (f : α → Code p π β) : run z wd (c >>= f) = run z wd c >>= fun a => run z wd (f a) :=
  funext fun _ => serve_seq ..
theorem trueRun_bind (c : Code p π α) (f : α → Code p π β) : trueRun z wd ω gf (c >>= f) = trueRun z wd ω gf c >>= fun a => trueRun z wd ω gf (f a) :=
  funext fun _ => serve_seq ..
theorem run_each {n : ℕ} (f : Fin n → Code p π α) : run z wd (each n f) = each n fun i => run z wd (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, run_bind, ih]; rfl
theorem trueRun_each {n : ℕ} (f : Fin n → Code p π α) : trueRun z wd ω gf (each n f) = each n fun i => trueRun z wd ω gf (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, trueRun_bind, ih]; rfl
theorem run_ask' (x : In p π) : run z wd (ask x) = read z wd True x := funext fun _ => serve_call ..
theorem trueRun_ask (x : In p π) : trueRun z wd ω gf (ask x) = trueRead z wd ω gf x := funext fun _ => serve_call ..
theorem Tri.both' {c : Sim p π α} {s a b} (h : Tri g Dc c s a) (h' : Tri g Dc c s b) : Tri g Dc c s fun x u => a x u ∧ b x u := by
  unfold Tri at *
  generalize c s = d at h h'
  induction d with
  | ret => exact ⟨h, h'⟩
  | draw l k ih => exact fun r => ih r (h r) (h' r)
  | ask x k ih => exact ⟨h.1, fun r e => ih r (h.2 r e) (h'.2 r e)⟩
/-- A loop of the parties' code, with a property of each result that later states keep. -/
theorem tri_each {n : ℕ} {f : Fin n → Code p π α} {P : Fin n → α → Shadow p π → Prop} {s : Shadow p π} (L : Listed g s) (K : Shows Dc s)
    (keep : ∀ i a u v, P i a u → Moved g u v → P i a v) (h : ∀ i u, Moved g s u → Tri g Dc (run z wd (f i)) u (P i)) :
    Tri g Dc (run z wd (each n f)) s fun a v => Moved g s v ∧ ∀ i, P i (a i) v := by
  rw [run_each]
  exact (Tri.each (R := fun u v => Moved g s u ∧ Moved g u v) (fun a b => ⟨a.1, a.2.trans b.2⟩) (fun i a u v c r => keep i a u v c r.2)
    (fun i u r => ((tri_run (f i) r.1.listed (K.moved r.1)).both' (h i u r.1)).imp fun _ _ m =>
      ⟨⟨r.1, m.1⟩, ⟨r.1.trans m.1, (Grown.refl m.1.listed).moved⟩, m.2⟩) ⟨(Grown.refl L).moved, (Grown.refl L).moved⟩).imp
    fun _ _ m => ⟨m.1.2, m.2.2⟩
/-- What the checks before the streams have shown. -/
structure Checked (g : Whole p π) (x : Proc p π) (sid : Batch p π) (A : Sid p) (D : Finset (Party p)) (h : Party p → Option (Head p π))
    (s : Shadow p π) (keys : Party p → Option Key) (u : Shadow p π) : Prop where
  mem : x.party ∈ D
  size : x.job.com.T ≤ #D
  own : h x.party = x.own
  out : ∀ i ∉ D, h i = none
  inn : ∀ i ∈ D, (sid.2 i).isSome ∧ ∃ k ∈ h i, ((k.wires x.party).isSome ∨ i = x.party) ∧ x.job.com.cut k.sigma = k.sigma ∧
    ∀ e, i ∈ p.C → s.find sid i k.wires = some e → k.gamma = gHash g (A, .inl (i, some e.points))
  hashed : ∀ i ∈ p.C, ∀ k ∈ keys i, ∃ w ∈ (h i).bind (·.wires x.party), (k, sid, i, x.party, w.kappa) ∈ u.hashed
theorem tri_unmask {x : Proc p π} {sid i w a} {s : Shadow p π} (L : Listed g s) (K : Shows Dc s) :
    Tri g Dc (run z wd (unmask x sid i w a)) s fun r v => i ∈ p.C → ∀ k ∈ r, (k, sid, i, x.party, w.kappa) ∈ v.hashed := by
  have last (k : Key) (v) (mv : Moved g s v) : Tri g Dc (run z wd (ask (.kappa k sid i x.party) >>= fun (d : Digest) =>
      pure (if d = w.kappa then some k else none))) v fun r v => i ∈ p.C → ∀ k ∈ r, (k, sid, i, x.party, w.kappa) ∈ v.hashed := by
    rw [run_bind, run_ask']
    refine (Tri.keyed True _ k sid i x.party fun _ => id).bind fun d v' c ci k' hk' => ?_
    rcases c with ⟨y, hy, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd ci (K.moved mv sid i y hy).1
    · dsimp only at hk'; split at hk' <;> cases hk'
      simp [Tri.logged, *]
  have two (c : Code p π Key) (f : Key → Code p π Key) (e : Key) : Tri g Dc (run z wd (c >>= fun K => f K >>= fun m =>
      ask (.kappa (e - m) sid i x.party) >>= fun (d : Digest) => pure (if d = w.kappa then some (e - m) else none))) s
      fun r v => i ∈ p.C → ∀ k ∈ r, (k, sid, i, x.party, w.kappa) ∈ v.hashed := by
    rw [run_bind]; refine (tri_run _ L K).bind fun _ v c => ?_
    rw [run_bind]; exact (tri_run _ c.listed (K.moved c)).bind fun m v' c' => last (e - m) v' (c.trans c')
  rw [unmask_eq, unmaskAt]
  split
  · exact two (pure _) (fun K => ask (.mask _ K _ sid i x.party w.kappa)) _
  · exact two (use (.decaps x.slot _)) (fun K => ask (.mask _ K _ sid i x.party w.kappa)) _
theorem tri_early {x : Proc p π} {sid A D h σ a} {s : Shadow p π} (L : Listed g s) (K : Shows Dc s) (hA : trSid s sid = some A) :
    Tri g Dc (run z wd (checks enc x sid D h σ a)) s fun o u => ∀ keys, o = .keys keys → Checked g x sid A D h s keys u := by
  simp only [checks, run_bind]
  refine (tri_run _ L K).bind fun sg u₁ m₁ => ?_
  split; · exact fun _ e => by cases e
  rw [run_bind]
  refine (tri_each (P := fun i (r : Prop) _ => r → ∀ k ∈ h i, ∀ e, i ∈ p.C → s.find sid i k.wires = some e → k.gamma = gHash g (A, .inl (i, some e.points))) m₁.listed (K.moved m₁)
    (fun _ _ _ _ c _ => c) fun i u m => ?_).bind fun ok u₂ ⟨m₂, hok⟩ => ?_
  · cases hi : h i with
    | none => exact fun _ _ e => by cases e
    | some k =>
      simp only [Option.elim, run_map]
      have w := (m₁.trans m).wider
      refine Tri.map (Tri.imp (run_ask' (z := z) (wd := wd) (.deal sid i k.wires) ▸ Tri.readDeal m.listed True sid i k.wires) fun r v c => ?_)
      rintro c4 _ ⟨⟩ e ci he; exact c4.trans ((c.2.2 A (w.sid hA)).1 e ci (w.find he)).2
  split; · exact fun _ e => by cases e
  rename_i hall
  split; · exact fun _ e => by cases e
  rename_i pass
  obtain ⟨p1, p2, p3, p4⟩ := not_not.1 pass
  rw [run_bind]
  have m₂' := m₁.trans m₂
  refine (tri_each (P := fun i (r : Option Key) u => i ∈ p.C → ∀ k ∈ r, ∃ w ∈ (h i).bind (·.wires x.party),
      (k, sid, i, x.party, w.kappa) ∈ u.hashed) m₂.listed (K.moved m₂')
    (fun _ _ _ _ c m ci k hk => let ⟨w, a, b⟩ := c ci k hk; ⟨w, a, m.hashed.subset b⟩) fun i u m => ?_).bind fun ks u₃ ⟨m₃, hk⟩ => ?_
  · cases hw : (h i).bind (·.wires x.party) with
    | none => exact fun _ _ e => by cases e
    | some w =>
      exact (tri_unmask m.listed (K.moved (m₂'.trans m))).imp fun _ _ c ci k hk => ⟨w, rfl, c ci k hk⟩
  split
  · rw [run_map]; exact Tri.map ((tri_run _ m₃.listed (K.moved (m₂'.trans m₃))).imp fun _ _ _ _ e => by cases e)
  · rintro _ ⟨⟩
    refine ⟨p1, p2, p3, fun i hi => ?_, fun i hi => ?_, fun i ci => hk i ci⟩
    · have := p4 i; unfold okOf at this; cases e : h i; rfl; rw [e, if_pos Option.isSome_some] at this; exact absurd this.1 hi
    · have := p4 i; unfold okOf at this
      cases e : h i <;> rw [e] at this
      · exact absurd hi this
      · rw [if_pos Option.isSome_some] at this; exact ⟨this.2.1, _, rfl, this.2.2.1, this.2.2.2 _ rfl, hok i (not_not.1 (not_exists.1 hall i)) _ e⟩
end Gyre.Records
