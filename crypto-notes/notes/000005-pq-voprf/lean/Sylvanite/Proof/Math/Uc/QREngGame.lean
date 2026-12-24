import Sylvanite.Proof.Math.Uc.QREngBase
import Sylvanite.Proof.Math.Uc.QMixEngCost
import Sylvanite.Proof.Math.Uc.QRStrGen
/-! The middle game under a tariff. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Mix
open Sylvanite.Comp hiding pure
variable {Q O K Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q}

section
variable {W : World Q R O} (Y : Engine M W Leak) (t : Tariff Q K) (cls : W.M.E → Option K) (w : W.M.E → ℕ)

/-- Effects have classes and prices; the ideal oracle and purchases are idle. -/
abbrev tW : Tariff (W.M.E ⊕ (Q ⊕ Point)) K := .of (Sum.elim cls fun _ => none) (Sum.elim w fun _ => 0)
abbrev tA : Tariff ((W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple) K :=
  .of (Sum.elim (Sum.elim cls fun _ => none) fun _ => none) (Sum.elim (Sum.elim w fun _ => 0) fun _ => 0)

/-- `Priced`, with hash calls charged by `t`. -/
structure Rated (Up : Y.σ → Prop) (b : ℕ) (p : Prices) : Prop where
  gate : ∀ L e, Fits (tA cls w) (tW cls w) 1 (.inl (.inl e)) (W.gate L e)
  unit : t.e = 1 ∧ (∀ q, t.w q ≤ 1) ∧ 1 ≤ p.hash
  first : ∀ s, Ran (tA cls w) (Up ·.2) (Y.step (.inr (.key none)) s) b
  act : ∀ I s, Up s → Ran (tA cls w) (Up ·.2) (Y.step (.inl (.inl (.act I))) s) 0
  query : ∀ q s, Up s → Ran (tA cls w) (Up ·.2) (Y.step (.inl (.inl (.query q))) s) p.hash
  hash : ∀ q s, Up s → Fits t (tA cls w) p.hash q (Y.step (.inl (.inr q)) s) ∧
    (Y.step (.inl (.inr q)) s).Ends (Up ·.2)
  call : ∀ q s, Up s → Ran (tA cls w) (Up ·.2) (Y.step (.inr q) s) (p.of q)
  names : ∀ l s, Up s → Ran (tA cls w) Up (Y.note (.names l) s) 0
  note : ∀ pk s, Up s → Ran (tA cls w) Up (Y.note (.accepted pk) s) p.note

variable {Y t cls w} {Up : Y.σ → Prop} {b : ℕ} {p : Prices} (h : Rated Y t cls w Up b p)

theorem idle_read (x) : Comp.Within (tW cls w) none (read (W := W) x) := .query _ _ (.inl ⟨rfl, rfl⟩) fun _ => .pure _
theorem runs_read (x) : Runs (tW cls w) none (read (W := W) x) 0 := .of_idle (idle_read x)

include h
theorem Rated.access {n} (q) (f) (hf : Sized n f) :
    Fits (tA cls w) (tW cls w) 1 q (access (W := W) q f) ∧ (access (W := W) q f).Ends (Sized n ·.2) := by
  have e : ∀ {γ} {c : W.M.Prog γ} {g : γ → _ × Fn}, (∀ a, Sized n (g a).2) →
      (g <$> c).Ends fun o : SumR (SumR W.M.RE (XR R O)) (fun _ => Option O) q × Fn => Sized n o.2 :=
    fun hg => Ends.mapOf ((Ends.triv _).mono fun a _ => hg a)
  rcases q with (e' | q | x) | ⟨i, t, x⟩
  · exact ⟨(h.gate _ e').map _, e fun _ => hf⟩
  · exact ⟨.quiet (.map (.query _ _ (.inl (And.intro rfl rfl)) fun _ => .pure _) _), e fun _ => hf⟩
  · dsimp only [Uc.access]; split
    exacts [⟨.pure _, .pure _ hf⟩, ⟨.quiet ((idle_read _).map _), e fun _ => hf⟩]
  · dsimp only [Uc.access]; split
    · rename_i g e'
      refine ⟨.quiet ((idle_read _).map _), e fun _ => ?_⟩
      unfold Fn.spend at e'; split_ifs at e' <;> cases e' <;> exact hf
    · exact ⟨.pure _, .pure _ hf⟩

theorem Rated.sim {n m} {q s} (e : Ran (tA cls w) (Up ·.2) (Y.step q s.1) m) (ht : Sized n s.2) :
    Ran (tW cls w) (Ok Up n ·.2) (sim Y.toSimulator q s) m :=
  (e.sim₁ (t' := tW cls w) (Nat.le_refl 1) h.access ht).map fun _ e => e

theorem Rated.tell {n m} {a s} (e : Ran (tA cls w) Up (Y.note a s.1) m) (ht : Sized n s.2) :
    Ran (tW cls w) (Ok Up n) (tell Y a s) m := e.sim₁ (t' := tW cls w) (Nat.le_refl 1) h.access ht

theorem Rated.fn (v q t) (ht : Ok Up S.nOut t) :
    Ran (tW cls w) (Ok Up S.nOut ·.2) (fn (S := S) Y v q t) (fnPrice p S.nOut 0 q) := by
  obtain ⟨t, f⟩ := t
  have sm := fun q t (e : Ok Up S.nOut t) => h.sim (h.call q t.1 e.1) e.2
  unfold Mix.fn
  rcases q with ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | ⟨j, r⟩)
  · exact e.elim
  · exact (sm _ _ ht).bind (m := 0) fun _ e => .pure e
  · dsimp only [functionality]; split
    exacts [.pure ht, sm _ _ ht]
  · dsimp only [functionality]; split
    exacts [.pure ht, sm _ _ ht]
  · dsimp only [functionality]; split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    split
    · exact .pure e
    refine Ran.bind (m := 0) (sm (.respond ..) _ ⟨e.1, ?_⟩) fun _ e => .pure e
    unfold Fn.grant; split <;> exact e.2
  · dsimp only [functionality]; split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    split
    exacts [.pure e, Ran.mono (.ofMap (runs_read _) fun _ => by exact e) (Nat.le_add_right ..)]
  · dsimp only [functionality]; split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    split
    · exact (Ran.of ((runs_read _).map _)).bind fun _ _ => (sm _ _ e).map fun _ e => e
    · exact Ran.mono (Ran.map (sm (.verdict ..) _ e) fun _ e => by exact e) (Nat.le_add_left ..)
  · exact (sm _ _ ht).bind (m := 0) fun _ e => .pure e
  · dsimp only [functionality]; split
    · exact .pure ⟨ht.1, fun e he => ht.2 e (by simpa using he)⟩
    refine (sm _ _ ht).bind (m := 0) fun o e => .pure ⟨e.1, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact e.2 x hx
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 hx).symm
      simpa using (of_decide_eq_true (Option.filter_eq_some_iff.1 ha).2).2
  · dsimp only [functionality]; split
    · exact .pure ht
    rename_i s hs
    have ls : s.inputs.length = S.nOut := ht.2 s (List.mem_of_getElem? (Option.join_eq_some_iff.1 hs))
    split
    · exact .pure ht
    refine (sm _ _ ht).bind fun o e => ?_
    have st : ∀ x, some x ∈ o.2.2.sessions.set j (some { s with isOpen := false }) → x.inputs.length = S.nOut :=
      fun x hx => (List.mem_or_eq_of_mem_set hx).elim (e.2 x) fun e => by cases e; exact ls
    split
    · exact .pure ⟨e.1, st⟩
    · rename_i is g e'
      refine .ofMap ((runs_mapM (n := 0) (fun _ => (runs_read _).map _) _).mono (by simp)) fun _ => ⟨e.1, ?_⟩
      split at e'
      swap; · cases e'
      exact fun x hx => st x (by have := settle_keeps e'; rw [show g.sessions = _ from this] at hx; exact hx)

theorem Rated.look {n} (P : Log Q R) (q s) (e : Ok Up n s) :
    let d := (P.get q).elim (Uc.sim Y.toSimulator (.inl (.inr q)) s) fun r => pure (r, s)
    Fits t (tW cls w) p.hash q d ∧ d.Ends (Ok Up n ·.2) := by
  cases P.get q
  · have := (h.hash q s.1 e.1).1.sim (b := 1) (t'' := tW cls w) (Nat.le_refl 1) h.access e.2
    rw [one_mul] at this
    exact ⟨this.map _, (h.sim ⟨(h.hash q s.1 e.1).1.pay, (h.hash q s.1 e.1).2⟩ e.2).2⟩
  · exact ⟨.pure _, .pure _ e⟩

theorem Rated.onOracle {n m} (P) {c : Comp Q R β} {E} (hc : Ran t E c m) (s) (ht : Ok Up n s) :
    Ran (tW cls w) (fun o => E o.1 ∧ Ok Up n o.2) (onOracle Y P c s) (m * p.hash) :=
  (hc.sim (a := p.hash) (by rw [h.unit.1, mul_one]; exact h.unit.2.2) (h.look P) ht).mono (mul_comm ..).le

variable {D : Dummy S} {out : Y.σ → Site → W.M.Prog (Option O)} {o cLoad cStart cFin : ℕ}

variable (D t) in
/-- `FrontCosts` under `t`. -/
structure FrontRates (cLoad cStart cFin : ℕ) : Prop where
  validate : ∀ pk r, Runs t none (S.validate pk r) cLoad
  stored : ∀ sh r, Runs t none (S.stored sh r) cLoad
  start : ∀ k a l, Runs t none (D.start k a l) cStart
  finish : ∀ st r, Ran t (fun o => ∀ ls ∈ o.1.2, ls.length ≤ S.nOut) (D.finish st r) cFin

theorem Rated.step (hD : FrontRates t D cLoad cStart cFin) (ho : ∀ s x, Runs (tW cls w) none (out s x) o)
    (v made lim q s) (hs : Ok Up S.nOut s.2) : Ran (tW cls w) (Ok Up S.nOut ·.2.2) (step D Y v out made lim q s)
      (stepPrice (S := S) p S.nOut 0 o cLoad cStart cFin q) := by
  obtain ⟨s, t⟩ := s
  have fn := fun q => h.fn (S := S) v q t hs
  have live : ∀ q i d, Ran (tW cls w) (Ok Up S.nOut ·.2.2) (onLive D Y v q i d (s, t)) (fnPrice p S.nOut 0 q) :=
    fun q i d => by
      unfold onLive; split
      exacts [(fn q).map fun _ e => e, .pure hs]
  rcases q with ((I | q) | q) | ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, r⟩ | ⟨sh, r⟩) | _ | ⟨j, r⟩)
  · exact (h.sim (h.act I _ hs.1) hs.2).map fun _ e => e
  · exact (h.sim (h.query _ _ hs.1) hs.2).map fun _ e => e
  · exact Ran.mono (Ran.map (f := Prod.map id (s, ·)) (h.onOracle _ (.of (.ask q (h.unit.2.1 q))) t hs)
      fun _ e => e.2) (one_mul _).le
  · exact e.elim
  · exact .pure hs
  · exact live (.corrupt _) ..
  · exact live (.upkeep _) ..
  · exact live (.eval ..) ..
  · exact live (.value ..) ..
  · exact live (.check ..) ..
  · refine (h.onOracle _ (.of (hD.validate ..)) t hs).bind fun ⟨⟨l, ck⟩, t⟩ e => ?_
    cases ck
    · exact .pure e.2
    dsimp only; split_ifs
    · exact Ran.mono (Ran.map (h.fn v (.cli (.load _)) t e.2) fun _ e => by exact e) (Nat.le_add_left ..)
    · exact .pure e.2
    · exact Ran.mono (Ran.map (h.tell (h.note _ _ e.2.1) e.2.2) fun _ e => by exact e) (Nat.le_add_right ..)
  · dsimp only [Mix.step, answer]; split_ifs
    · exact Ran.mono (Ran.map (fn (.cli (.load _))) fun _ e => by exact e) (by simp [stepPrice, fnPrice]; omega)
    · exact Ran.mono (Ran.map (h.onOracle _ (.of (hD.stored ..)) t hs) fun _ e => by exact e.2) (Nat.le_add_right ..)
    · exact .pure hs
  · dsimp only [Mix.step, answer]; split
    · exact .pure hs
    · exact Ran.mono (Ran.map (fn (.cli (.start ..))) fun _ e => by exact e) (Nat.le_add_left ..)
    · exact Ran.mono (Ran.map (h.onOracle _ (.of (hD.start ..)) t hs) fun _ e => by exact e.2) (Nat.le_add_right ..)
  · dsimp only [Mix.step, answer]; split
    · exact .pure hs
    split
    · exact .pure hs
    refine Ran.map (P := (Ok Up S.nOut ·.2.2)) ?_ fun _ e => e
    split
    · exact Ran.mono (Ran.map (fn (.cli (.finish ..))) fun _ e => by exact e) (by simp [stepPrice, fnPrice]; omega)
    refine (h.onOracle _ (hD.finish ..) t hs).bind fun ⟨⟨⟨l, ls⟩, st⟩, t⟩ e => ?_
    cases ls with
    | none => exact .pure e.2
    | some ls =>
      refine Ran.mono (Ran.bind (m := 0) (.of (runs_mapM (fun _ => ho _ _) _)) fun _ _ => .pure e.2) ?_
      refine (Nat.mul_le_mul_right o (le_trans (by simp) (e.1 ls rfl))).trans ?_
      rw [mul_add]; omega

theorem Rated.firstKeys (v u) (hu : 0 < u ∨ Up Y.init) :
    Ran (tW cls w) (Ok Up S.nOut ·.2) (firstKeys (S := S) Y v u (Y.init, {})) (b + u * p.key) := by
  induction u with
  | zero => exact .pure ⟨hu.resolve_left (lt_irrefl _), fun _ e => by cases e⟩
  | succ u ih =>
    by_cases e : 0 < u ∨ Up Y.init
    · exact ((ih e).bind fun o e => Ran.map (f := Prod.map (fun r => o.1 ++ [r]) id)
        (h.fn v (.key none) o.2 e) fun _ e => e).mono (by simp [fnPrice, add_mul, add_assoc])
    · obtain rfl : u = 0 := by omega
      exact Ran.mono (Ran.map (P := (Ok Up S.nOut ·.2))
        ((h.sim (s := (Y.init, {})) (h.first _) fun _ e => by cases e).bind (m := 0) fun _ e => .pure e)
        fun _ e => e) (Nat.le_add_right ..)

variable {Z : Env (qrom R M) (fun _ => False) Leak α} {u u' qH qR qC qU qE qV qL qS qF : ℕ}
  (hD : FrontRates t D cLoad cStart cFin) (ho : ∀ s x, Runs (tW cls w) none (out s x) o)
  (hu : 0 < u ∨ Up Y.init) (hZ : Bound Z qH u' qU qE qV qL qS qF) (hC : Calls Z wCorrupts qC) (hR : Reads t Z qR)
include hD ho hu hZ hC hR

omit hu in
theorem Rated.env (v made lim) (s) (hs : Ok Up S.nOut s.2) :
    Ran (tW cls w) (Ok Up S.nOut ·.2.2) (Z.sim (Mix.step D Y v out made lim) s)
      (gamePrice p 0 S.nOut 0 o cLoad cStart cFin 0 qR qC qU qE qV qL qS qF) := by
  let π := stepPrice (R := R) (M := M) (S := S) p S.nOut 0 o cLoad cStart cFin
  have c : Calls Z (fun q => π (.inr q)) (gamePrice p 0 S.nOut 0 o cLoad cStart cFin 0 0 qC qU qE qV qL qS qF) :=
    (((((((Cost.smul p.corrupt hC).add (Cost.smul p.upkeep hZ.upkeep)).add (Cost.smul (p.accept + p.respond) hZ.eval)).add
      (Cost.smul (p.permit + (0 + p.verdict)) hZ.value)).add (Cost.smul (cLoad * p.hash + (p.note + p.load)) hZ.load)).add
      (Cost.smul (cStart * p.hash + p.start) hZ.start)).add
      (Cost.smul (cFin * p.hash + (p.finish + S.nOut * (0 + o))) hZ.finish)).mono_weight (by
        rintro (_ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;>
          simp [π, stepPrice, fnPrice, wCorrupts, Cli.wLoad, Cli.wStart, Cli.wFinish]) |>.mono (by simp [gamePrice])
  let τ : Tariff ((Op R M ⊕ Q) ⊕ Call fun _ : Q => False) K := { (qrom R M).tariff t fun _ => 0 with
    w := fun | .inl (.inr q) => p.hash * t.w q | x => π x, e := p.hash }
  have r : Runs τ none Z _ := hR.scale_add (a := p.hash) c rfl (fun _ e => e) (by
      rintro (((_ | _) | q) | q)
      exacts [Nat.zero_le _, (mul_one _).ge, le_rfl, Nat.le_add_left ..])
    (by rw [show ((qrom R M).tariff t fun _ => 0).e = t.e from rfl, h.unit.1, mul_one])
  refine Ran.mono (m := _) ⟨((Ran.of r).sim₁ (I := (Ok Up S.nOut ·.2)) h.unit.2.2 (fun q s e => ?_) hs).1,
    (((Ran.of r).sim₁ (t' := tW cls w) (I := (Ok Up S.nOut ·.2)) h.unit.2.2 (fun q s e => ?_) hs).2.mono
      fun _ e => e.2)⟩ (by simp only [gamePrice]; omega)
  all_goals
    have st := h.step hD ho v made lim q s e
    refine ⟨?_, st.2⟩
    rcases q with (q | q) | q
    · exact .loud st.1 (by cases q <;> exact (one_mul _).ge) id rfl
    · have f : Fits t (tW cls w) (p.hash * 1) q (Mix.onOracle Y s.1.patch (ask q) s.2) :=
        Fits.sim (t' := t) (I := Ok Up S.nOut) ⟨.ask _ (one_mul _).ge, fun e => .ask (.inl e),
          fun _ e => .ask (.inr ⟨nofun, e⟩)⟩ (by rw [h.unit.1, mul_one]; exact h.unit.2.2) (h.look _) e
      exact ⟨(f.pay.map _).mono (by simp [τ]), fun x => (f.idle x).map _, fun k x => (f.cls k x).map _⟩
    · exact .loud st.1 (one_mul _).ge id rfl

theorem Rated.midJ (v lim) {j : List (S.CK × Bytes × List Bytes) → Comp Q R β} {cJ}
    (hj : ∀ l, l.length ≤ qS → (j l).QBound cJ) : Runs (tW cls w) none (midJ D Y v out u lim Z j)
      (gamePrice p b S.nOut 0 o cLoad cStart cFin u qR qC qU qE qV qL qS qF + cJ * p.hash) := by
  have a := fun made t (e : Ok Up S.nOut t) => h.env hD ho hZ hC hR v made lim ({}, t) e
  have b := fun made t => Ends.sim_measure (fun (s : Mid D × Mix.Low Y) (_ : Unit) => s.1.asked.length)
    (fun q s => (step_asked (out := out) v made lim q s).mono fun _ e _ => e)
    (Cost.mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl) hZ.start) ({}, t)
  refine (((h.firstKeys v u hu).bind (P' := fun _ => True) fun o e =>
    (h.tell (h.names _ _ e.1) e.2).bind fun t e => Ran.bind (m := cJ * p.hash)
      ⟨(a o.1 t e).1, (a o.1 t e).2.and' (b o.1 t)⟩ fun o e =>
        (h.onOracle _ (.of (.of_cost ((hj _ (by simpa using e.2 ())).mono_weight h.unit.2.1))) _ e.1).map
          fun _ _ => trivial).1).mono ?_
  simp [gamePrice, add_assoc]

theorem Rated.mid (v lim) : Runs (tW cls w) none (mid D Y v out u lim Z)
    (gamePrice p b S.nOut 0 o cLoad cStart cFin u qR qC qU qE qV qL qS qF) := by
  refine (((h.firstKeys v u hu).bind (P' := fun _ => True) fun o e =>
    (h.tell (h.names _ _ e.1) e.2).bind fun t e =>
      (h.env hD ho hZ hC hR v _ lim ({}, t) e).map fun _ _ => trivial).1).mono ?_
  simp [gamePrice]
end

end Sylvanite.Final.Uc
