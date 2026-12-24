import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.AverageRom
/-! The first hybrid under a fixed hash function, one call of the environment at a time. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}

theorem rom_run_out (c : Comp Q (fun _ => A) β) :
    (Rom Q A).run (hon c) = out (unif fun _ => A) c [] := by
  rw [run_def]; simp only [Rom, rom, PMF.pure_bind]; exact congrArg _ (run_hon (M := Rom Q A) c [])

theorem rom_le {c : Comp Q (fun _ => A) α} {c' : Comp Q (fun _ => A) β} {E E'}
    (h : ∀ H, Pr (c.eval H) E ≤ Pr (c'.eval H) E') :
    Pr ((Rom Q A).run (hon c)) E ≤ Pr ((Rom Q A).run (hon c')) E' := by
  rw [rom_run_out, rom_run_out]; exact ro_le_of_eval _ fun H _ => h H

theorem rom_le_const {c : Comp Q (fun _ => A) α} {E} {ε : ℝ≥0∞} (h : ∀ H, Pr (c.eval H) E ≤ ε) :
    Pr ((Rom Q A).run (hon c)) E ≤ ε := by
  rw [rom_run_out]
  have := out_le_add (unif fun _ : Q => A) (c := c) (c' := c) (c'' := c) (E := E) (E' := fun _ => False)
    (E'' := fun _ => False) (L := []) (ε := ε) fun H _ => by simpa [Pr_false] using h _
  simpa [Pr_false] using this

/-- The trace grows by plain queries outside `p`. -/
def Grows (p : Q → Prop) (u u' : List (RQ Q Point)) : Prop :=
  ∀ x ∈ u', x ∈ u ∨ ∃ q, x = .plain q ∧ ¬ p q

theorem Avoids.query {p : Q → Prop} {q : Q} {k : A → Comp Q (fun _ => A) β}
    (h : Avoids (.query q k) p) : ¬ p q ∧ ∀ a, Avoids (k a) p := by
  obtain ⟨h1, h2⟩ := Cost.of_query h
  refine ⟨fun e => by simp [e] at h1, fun a => by simpa [Avoids] using h2 a⟩

theorem Avoids.bind {p : Q → Prop} {c : Comp Q (fun _ => A) α} {f : α → Comp Q (fun _ => A) β}
    (h : Avoids c p) (hf : ∀ a, Avoids (f a) p) : Avoids (c >>= f) p := Cost.bind h hf
theorem Avoids.map {p : Q → Prop} {c : Comp Q (fun _ => A) α} (f : α → β) (h : Avoids c p) :
    Avoids (f <$> c) p := Cost.map h f
theorem Avoids.pure {p : Q → Prop} (a : α) : Avoids (A := A) (.pure a) p := Cost.pure ..
theorem Avoids.coin {p : Q → Prop} (a : PMF α) : Avoids (A := A) (coin a) p := Cost.coin ..
theorem Avoids.mono {p p' : Q → Prop} {c : Comp Q (fun _ => A) α} (h : Avoids c p)
    (e : ∀ q, p' q → p q) : Avoids c p' :=
  Cost.mono_weight (fun q => by by_cases a : p' q <;> simp [a, e q]) h
theorem Avoids.false (c : Comp Q (fun _ => A) α) : Avoids c fun _ => False := by
  simpa [Avoids] using Cost.zero c

theorem logged_pure (a : α) (L : P.L) : P.logged (.pure a) L = .pure (a, L) := rfl

theorem Avoids.logged {p : Q → Prop} {c : Comp Q (fun _ => A) α} (h : Avoids c p) (L : P.L) :
    Avoids (P.logged c L) p := Cost.sim (fun q _ => (Cost.ask q).map _) h L

theorem eval_logged (c : Comp Q (fun _ => A) α) (L : P.L) :
    ((P.logged c L).eval H).map Prod.fst = c.eval H := by
  induction c generalizing L with
  | pure a => simp [logged_pure, PMF.pure_map]
  | query q k ih => simpa [Shape.logged] using ih _ _
  | sample p k ih => simpa [Shape.logged, PMF.map_bind] using congrArg _ (funext fun b => ih b L)

theorem may_logged {c : Comp Q (fun _ => A) α} {L : P.L} {o} (h : May H (P.logged c L) o) :
    May H c o.1 := by
  rw [May, ← eval_logged c L]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, h, rfl⟩

/-- A program with its queries entered in the trace. -/
def tr (c : Comp Q (fun _ => A) β) (u : List (RQ Q Point)) :
    Comp Q (fun _ => A) (β × List (RQ Q Point)) :=
  c.sim (fun q u => (·, .plain q :: u) <$> Comp.ask q) u

theorem eval_tr (c : Comp Q (fun _ => A) β) (u) : ((tr c u).eval H).map Prod.fst = c.eval H := by
  induction c generalizing u with
  | pure a => simp [tr, PMF.pure_map]
  | query q k ih => simpa [tr] using ih _ _
  | sample p k ih => simpa [tr, PMF.map_bind] using congrArg _ (funext fun b => ih b u)

theorem may_tr {p : Q → Prop} {c : Comp Q (fun _ => A) β} (hc : Avoids c p) {u o}
    (h : May H (tr c u) o) : May H c o.1 ∧ Grows p u o.2 := by
  refine ⟨by rw [May, ← eval_tr c u]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, h, rfl⟩, ?_⟩
  induction c generalizing u with
  | pure a => obtain rfl : o = (a, u) := by simpa [tr, May] using h
              exact fun x hx => .inl hx
  | query q k ih =>
    intro x hx
    rcases ih _ (hc.query.2 _) (u := .plain q :: u) (by simpa [tr, May] using h) x hx with e | e
    · exact (List.mem_cons.1 e).symm.imp_right fun e => ⟨q, e, hc.query.1⟩
    · exact .inr e
  | sample p k ih =>
    obtain ⟨b, -, h⟩ : ∃ b ∈ p.support, May H (tr (k b) u) o := by simpa [tr, May] using h
    exact ih b (Cost.of_sample hc b) h

variable (P) in
/-- The world of keys and the trace. -/
abbrev Low := (Keys P × P.L) × List (RQ Q Point)

variable (U) in
noncomputable def lowStep : ∀ x : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point), Low P → Comp Q (fun _ => A)
    (SumR (SumR (Rom Q A).RE fun _ => A) (SumR (KQ.Ans P) fun _ => A) x × Low P)
  | .inl q, k => (fun o => (o.1.1, o.1.2, o.2)) <$> tr (keyStep U (.inl q) k.1) k.2
  | .inr (.inl q), k => (fun o => (o.1.1, o.1.2, o.2)) <$> tr (keyCall U q k.1) k.2
  | .inr (.inr (q, n)), k => (·, k.1, .named q n :: k.2) <$> Comp.ask q

variable (U) in
/-- A program of the hybrid on the one oracle. -/
noncomputable def low (c : HProg P β) (k : Low P) : Comp Q (fun _ => A) (β × Low P) :=
  c.sim (lowStep U) k

@[simp] theorem low_pure (a : β) (k) : low U (.pure a) k = .pure (a, k) := rfl
@[simp] theorem low_bind (c : HProg P α) (f : α → HProg P β) (k) :
    low U (c >>= f) k = low U c k >>= fun o => low U (f o.1) o.2 := sim_bind ..
@[simp] theorem low_map (c : HProg P α) (f : α → β) (k) :
    low U (f <$> c) k = (fun o => (f o.1, o.2)) <$> low U c k := sim_map ..
theorem low_kq (q : KQ) (k) : low U (kq P q) k =
    (fun o => (o.1.1, o.1.2, o.2)) <$> tr (keyCall U q k.1) k.2 := sim_ask ..
theorem low_named (q n k) : low U (named P q n) k = (·, k.1, .named q n :: k.2) <$> Comp.ask q :=
  sim_ask ..

theorem low_plain (c : Comp Q (fun _ => A) β) (k) : low U (plain P c) k =
    (fun o => (o.1.1, (k.1.1, o.1.2), o.2)) <$> tr (P.logged c k.1.2) k.2 := by
  induction c generalizing k with
  | pure a => rfl
  | query q f ih => exact congrArg (Comp.query q) (funext fun a => ih a _)
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun a => ih a _)

theorem eval_plain (c : Comp Q (fun _ => A) β) (k) :
    ((low U (plain P c) k).eval H).map Prod.fst = c.eval H := by
  rw [low_plain, eval_map, PMF.map_comp, ← eval_logged (P := P) c k.1.2,
    ← eval_tr (P.logged c k.1.2) k.2, PMF.map_comp]
  rfl

theorem may_plain {p : Q → Prop} {c : Comp Q (fun _ => A) β} (hc : Avoids c p) {k o}
    (h : May H (low U (plain P c) k) o) : May H c o.1 ∧ o.2.1.1 = k.1.1 ∧ Grows p k.2 o.2.2 := by
  rw [low_plain, May, eval_map] at h
  obtain ⟨o, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have := may_tr (hc.logged _) h'
  exact ⟨may_logged this.1, rfl, this.2⟩

theorem may_kq {p : Q → Prop} {q : KQ} {k : Low P} (hc : Avoids (keyCall U q k.1) p) {o}
    (h : May H (low U (kq P q) k) o) : May H (keyCall U q k.1) (o.1, o.2.1) ∧ Grows p k.2 o.2.2 := by
  rw [low_kq, May, eval_map] at h
  obtain ⟨o, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact may_tr hc h'

theorem may_named {q n k o} (h : May H (low U (named P q n) k) o) :
    o = (H q, k.1, .named q n :: k.2) := by simpa [low_named, May, PMF.pure_map] using h

theorem may_bind {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {f : α → Comp Q R β} {o} :
    May H (c >>= f) o ↔ ∃ a, May H c a ∧ May H (f a) o := by simp [May]
theorem may_map {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {f : α → β} {o} :
    May H (f <$> c) o ↔ ∃ a, May H c a ∧ f a = o := by simp [May]
theorem may_pure {R : Q → Type} {H : ∀ q, R q} {a o : α} :
    May H (.pure a : Comp Q R α) o ↔ o = a := by simp [May]
theorem Gives.eq {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {a b} (h : Gives H c a)
    (h' : May H c b) : b = a := by rw [May, h] at h'; simpa using h'
theorem Gives.may {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {a} (h : Gives H c a) :
    May H c a := by rw [May, h]; simp

variable (U bytes v lim) in
/-- The hybrid's answer to a query of the environment. -/
noncomputable def hybStep : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ Call free, Hyb C →
    HProg P (SumR (SumR (Rom Q A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q × Hyb C)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => hybHash P q s
  | .inr q, s => hybCall U bytes v lim q s

variable (U bytes v lim) in
/-- The same, except that a session with too many inputs is not finished. No such session exists. -/
noncomputable def guardStep : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ Call free, Hyb C →
    HProg P (SumR (SumR (Rom Q A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q × Hyb C)
  | .inr (.cli (.finish j resp)), s =>
    if s.f.sessions[j]?.join.all (·.inputs.length ≤ S.nOut) then
      hybCall U bytes v lim (.cli (.finish j resp) : Call free) s
    else .pure (([], none), s)
  | q, s => hybStep U bytes v lim q s

theorem hyb_eq (Z : Env (Rom Q A) free Leak α) :
    hyb U bytes v lim Z = Z.sim (hybStep U bytes v lim) {} := by
  unfold hyb; congr 1; funext q s; rcases q with (e | q) | q <;> rfl

theorem closed_semA (Z : Env (Rom Q A) free Leak α) : (closed U bytes v lim Z).subst RQ.semA =
    (fun o => ((o.1, o.2.1), o.2.2)) <$> low U (hyb U bytes v lim Z) (({}, []), []) := by
  have tr_eq : ∀ {β} (c : Comp Q (fun _ => A) β) u, ((c.subst fun q => Comp.ask (RQ.plain q)).sim
      (fun (x : RQ Q Point) u => (·, x :: u) <$> Comp.ask x) u).subst RQ.semA = tr c u := by
    intro β c u
    rw [sim_subst, subst_sim]; rfl
  rw [closed, traced, sim_sim, subst_map, subst_sim, low]
  congr 2; funext x k
  rcases x with q | q | ⟨q, n⟩
  · simp only [closeStep, lowStep, subst_map, tr_eq]
  · simp only [closeStep, lowStep, subst_map, tr_eq]; rfl
  · rfl

variable (U) in
/-- A handler of the hybrid under `H`. -/
noncomputable def under {X σ : Type} {RX : X → Type} (g : ∀ q, σ → HProg P (RX q × σ)) (H : Q → A)
    (q : X) (s : σ × Low P) : PMF (RX q × σ × Low P) :=
  ((low U (g q s.1) s.2).eval H).map fun o => (o.1.1, o.1.2, o.2)

theorem eval_low_sim {X σ : Type} {RX : X → Type} (g : ∀ q, σ → HProg P (RX q × σ))
    (Z : Comp X RX α) (s k) : (low U (Z.sim g s) k).eval H =
      (Z.run (under U g H) (s, k)).map fun o => ((o.1, o.2.1), o.2.2) := by
  rw [low, sim_sim, eval_map, eval_sim]
  congr 2; funext q s; rw [eval_map]; rfl

theorem mem_under {X σ : Type} {RX : X → Type} {g : ∀ q, σ → HProg P (RX q × σ)} {q s o}
    (h : o ∈ (under U g H q s).support) : May H (low U (g q s.1) s.2) ((o.1, o.2.1), o.2.2) := by
  obtain ⟨o, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact h'

theorem eval_closed (Z : Env (Rom Q A) free Leak α) :
    ((closed U bytes v lim Z).subst RQ.semA).eval H =
      (Z.run (under U (hybStep U bytes v lim) H) ({}, ({}, []), [])).map
        fun o => (((o.1, o.2.1), o.2.2.1), o.2.2.2) := by
  rw [closed_semA, eval_map, hyb_eq, eval_low_sim, PMF.map_comp]; rfl

end Sylvanite.Final.Uc
