import Sylvanite.Proof.Math.Passwords.ArgonDefs
import Sylvanite.Proof.Math.Passwords.RaidCost
/-! Couplings of programs under fixed answers. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp
variable [Channel]

section
variable {Q Q' Q₀ α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type}
/-- The two programs, under the answers `F` and `F'`, give related results. -/
def LE (F : ∀ q, R q) (F' : ∀ q, R' q) (Φ : α → β → Prop) (c : Comp Q R α) (c' : Comp Q' R' β) : Prop :=
  Lift Φ 0 (c.eval F) (c'.eval F')

namespace LE
variable {F : ∀ q, R q} {F' : ∀ q, R' q} {Φ Φ' : α → β → Prop} {c : Comp Q R α} {c' : Comp Q' R' β}
theorem pure {a b} (h : Φ a b) : LE F F' Φ (Pure.pure a) (Pure.pure b) := Lift.pure h
theorem of_eq {a b} (e : c.eval F = PMF.pure a) (e' : c'.eval F' = PMF.pure b) (h : Φ a b) : LE F F' Φ c c' := by
  rw [LE, e, e']; exact Lift.pure h
theorem mono (h : LE F F' Φ c c') (e : ∀ a b, Φ a b → Φ' a b) : LE F F' Φ' c c' := Lift.mono h e le_rfl
theorem bind {Ψ : γ → δ → Prop} {k : α → Comp Q R γ} {k' : β → Comp Q' R' δ} (h : LE F F' Φ c c')
    (hk : ∀ a b, Φ a b → LE F F' Ψ (k a) (k' b)) : LE F F' Ψ (c >>= k) (c' >>= k') := by
  simp only [LE, eval_bind]
  exact zero_add (0 : ℝ≥0∞) ▸ Lift.bind h fun a _ b _ e => hk a b e
theorem map {Ψ : γ → δ → Prop} {k : α → γ} {k' : β → δ} (h : LE F F' Φ c c') (e : ∀ a b, Φ a b → Ψ (k a) (k' b)) :
    LE F F' Ψ (k <$> c) (k' <$> c') := h.bind fun _ _ x => pure (e _ _ x)
theorem mapL {Ψ : γ → β → Prop} {k : α → γ} (h : LE F F' Φ c c') (e : ∀ a b, Φ a b → Ψ (k a) b) :
    LE F F' Ψ (k <$> c) c' := id_map c' ▸ h.map e
theorem mapR {Ψ : α → δ → Prop} {k : β → δ} (h : LE F F' Φ c c') (e : ∀ a b, Φ a b → Ψ a (k b)) :
    LE F F' Ψ c (k <$> c') := id_map c ▸ h.map e
theorem coin (p : PMF α) : LE F F' (fun a b => a = b ∧ a ∈ p.support) (coin p) (coin p) := by
  simp only [LE, eval_coin]
  exact Lift.refl p fun a ha => ⟨rfl, ha⟩
/-- One program under two handlers. Calls of positive weight do not occur. -/
theorem sim {w : Q₀ → ℕ} {fit P} {d : Comp Q₀ R₀ α} (hd : SP w fit P d 0)
    {h : ∀ q, σ → Comp Q R (R₀ q × σ)} {h' : ∀ q, τ → Comp Q' R' (R₀ q × τ)} (I : σ → τ → Prop)
    (step : ∀ q s t, w q = 0 → I s t → LE F F' (fun o o' => o.1 = o'.1 ∧ fit q o.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    {s t} (e : I s t) : LE F F' (fun o o' => o.1 = o'.1 ∧ P o.1 ∧ I o.2 o'.2) (d.sim h s) (d.sim h' t) := by
  induction d generalizing s t with
  | pure a => exact pure ⟨rfl, hd, e⟩
  | query q k ih =>
    refine (step q s t (Nat.le_zero.1 hd.1) e).bind ?_
    rintro ⟨a, s⟩ ⟨_, t⟩ ⟨rfl, f, e⟩
    exact ih a (by simpa using hd.2 a f) e
  | sample p k ih =>
    change LE F F' _ (Comp.coin p >>= fun b => (k b).sim h s) (Comp.coin p >>= fun b => (k b).sim h' t)
    refine (coin p).bind ?_
    rintro a _ ⟨rfl, m⟩
    exact ih a (hd a m) e
theorem sim' (d : Comp Q₀ R₀ α)
    {h : ∀ q, σ → Comp Q R (R₀ q × σ)} {h' : ∀ q, τ → Comp Q' R' (R₀ q × τ)} (I : σ → τ → Prop)
    (step : ∀ q s t, I s t → LE F F' (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    {s t} (e : I s t) : LE F F' (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (d.sim h s) (d.sim h' t) :=
  (sim (fit := fun _ _ => True) (P := fun _ => True) (.of_cost (Cost.zero d)) I
    (fun q s t _ e => (step q s t e).mono fun _ _ x => ⟨x.1, trivial, x.2⟩) e).mono fun _ _ x => ⟨x.1, x.2.2⟩
theorem eq {f : α → γ} {g : β → γ} (h : LE F F' (fun a b => f a = g b) c c') :
    (c.eval F).map f = (c'.eval F').map g := close_zero (Lift.close h fun _ _ e => e)
end LE
end

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {P α : Type} {RP : P → Type}

/-- The answers of fixed functions when there is no effect. -/
def ans (he : IsEmpty ef.E) (ω : Fns O RP) : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ P, SumR (SumR (ef.model blank).RE (RX O)) RP q
  | .inl (.inl e) => he.elim e.1
  | .inl (.inr x) => ω (.inl x)
  | .inr p => ω (.inr p)

theorem ev_ans (he : IsEmpty ef.E) (ω : Fns O RP) (c : (ef.model blank).Adv P RP α) :
    ef.ev blank ω c = c.eval (ans he ω) := by
  have : ef.stepAt blank ω = fun q t => PMF.pure (ans he ω q, t) := by
    funext q t
    rcases q with (e | x) | p
    · exact he.elim e.1
    all_goals simp [Effect.stepAt, Effect.lower, PMF.pure_map, ans]
  rw [Effect.ev, this, eval_eq_run, PMF.map_comp]
  exact PMF.map_id _

section
variable {K SK : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)
theorem finishS_noHard {s : Site K St' SK} (h : s.Short) {j : Job St'} (hj : j.Short) (resp rogue) :
    Sp { hard := 1 } (·.2.Short) (finishS s j resp rogue) 0 := by
  obtain ⟨t, m, p, _ | _ | ⟨i, _, _⟩⟩ := j
  · refine SP.map (m := 0) (SpP.run (P := fun _ => True) ((SpP.agree 2 hj.1).zb fun _ _ =>
      (SpP.lift _).zb fun _ _ => (sym_cost _).discard'.zb fun _ _ => .pure' trivial))
      fun r _ => ⟨h.1, fun x m => ?_, h.2.2⟩
    refine (List.mem_append.1 m).elim (h.2.1 x) fun m => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact hj.2
  · refine SP.map (m := 0) (SpP.run (P := (·.secret.length ≤ 32))
      ((SpP.agree 1 hj).discard'.zb fun _ _ => (SpP.check ..).zb fun _ _ => (nameOf_cost ..).zb fun _ _ => (SpP.check ..).zb fun _ _ =>
        (cell_cost ..).zb fun _ _ => (SpP.check ..).zb fun _ _ => (cell_cost ..).zb fun _ _ =>
          .pure' (by simp [opens, xor]))) fun r e => ⟨fun x m => ?_, h.2.1, h.2.2⟩
    refine (List.mem_append.1 m).elim (h.1 x) fun m => ?_
    rw [mem_ok m] at e; exact e
  · refine SP.map (m := 0) (SpP.run (P := (·.secret.length ≤ 32))
      ((SpP.agree 1 hj).zb fun _ _ => (sym_cost _).zb fun _ _ => (SpP.need ..).discard'.zb fun _ _ =>
          .pure' ?_)) fun r e => ⟨fun x m => ?_, h.2.1, h.2.2⟩
    · cases e : s.made[i]? with
      | none => simp [opens]
      | some m => exact h.2.1 m (List.mem_of_getElem? e)
    refine (List.mem_append.1 m).elim (h.1 x) fun m => ?_
    rw [mem_ok m] at e; exact e

/-- The game on cells does not call Argon2id. -/
theorem stepS_noHard (b q) (s : Site K St' SK) (h : s.Short) : Sp { hard := 1 } (·.2.Short) (stepS shape rates b q s) 0 := by
  have jb : ∀ {j x}, s.jobs[j]?.join = some x → Job.Short x := fun e =>
    h.2.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
  cases q <;> simp only [stepS, Site.step]
  · refine SP.bind (m := 0) (SP.ask _) (fun r _ => ?_) le_rfl
    split
    · exact SP.bind (m := 0) (SP.ask _) (fun r _ => h) le_rfl
    · exact h
  · exact SP.map (m := 0) (SP.ask _) (fun _ _ => h) le_rfl
  · rename_i i
    cases s.secrets[i]?
    · exact h
    · exact SP.map (m := 0) (SP.ask _) (fun _ _ => h) le_rfl
  · exact .ite (fun _ => h) fun _ => (SP.coin _).map fun _ _ => h
  · exact (send_keeps shape rates ..).mono (fun _ e => ⟨e.1 ▸ h.1, e.2.1 ▸ h.2.1, e.2.2 ▸ h.2.2⟩) le_rfl
  · refine begin_cost h fun w => (SpP.check ..).zb fun _ e =>
      (SpP.need ..).zb fun _ _ => (enrol_cost shape ..).map (fun _ e' => ?_) le_rfl
    refine ⟨e'.1, ?_⟩
    rw [e'.2]; simp only [decide_eq_true_eq] at e; split_ifs <;> omega
  · exact begin_cost h fun w => (SpP.need ..).zb fun _ _ => (verify_cost shape ..).map (fun _ e => by exact e) le_rfl
  · exact begin_cost h fun w => (SpP.need ..).zb fun _ e => (rekey_cost shape ..).map
      (fun _ e' => by exact ⟨e'.1, e'.2 ▸ h.1 _ (List.mem_of_getElem? e)⟩) le_rfl
  · rename_i i _
    cases s.made[i]?
    · exact h
    · simp only [Option.elim]
      exact begin_cost h fun w => (SpP.need ..).zb fun _ _ => (verify_cost shape ..).map (fun _ e => by exact e) le_rfl
  · rename_i j _
    cases e : s.jobs[j]?.join
    · exact h
    refine (send_keeps shape rates ..).bind (n := 0) (fun ⟨r, s'⟩ e' => ?_) le_rfl
    have h' : s'.Short := ⟨e'.1 ▸ h.1, e'.2.1 ▸ h.2.1, e'.2.2 ▸ h.2.2⟩
    cases r
    exacts [h', (finishS_noHard (h'.close _) (jb e) ..).map fun _ e => e]
  · rename_i j _
    cases e : s.jobs[j]?.join
    · exact h
    exact .ite (fun _ => finishS_noHard (h.close _) (jb e) ..) fun _ => h
  · rename_i i
    cases s.made[i]?
    exacts [h, (stolenS_cost ..).run.map (fun _ _ => h) le_rfl]
end

end Sylvanite.Pw.Raid.Argon
