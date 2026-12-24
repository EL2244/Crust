import Flurry.Proof.CollideMark
import Flurry.Proof.Base.BaseOra
import Flurry.Proof.Tool
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.OracleGames.Statement.Probe
import Common.Dist
import Common.Oracle
import Common.OracleGames.Statement.Collide
import Common.Tools.Mean
import Common.OracleGames.Proof.CountLaw
import Common.Laws
/-! # Acts whose log follows their calls

An act is fine with k calls if it makes at most k calls, and each entry that it adds to the log is the mark of a call
that it made. The lemmas give this for each way in which acts are built. -/
noncomputable section
open Common
namespace Flurry.Clash
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {σ α β : Type}

abbrev Calls (G : Setting) := List ((z : Pt G) × Plain G z)
abbrev Log (G : Setting) := List ((GIn G ⊕ Bytes) × Dig)
abbrev Code' (G : Setting) := Prog (Pt G) (Plain G)
/-- Each entry of the log is the digest of a listed call. -/
def Listed (lg : Log G) (l : Calls G) : Prop := ∀ a ∈ lg, ∃ y, ⟨ptOf a.1, y⟩ ∈ l ∧ digOf (ptOf a.1) y = some a.2
theorem Listed.cons {lg : Log G} {l : Calls G} (h : Listed lg l) (c) : Listed lg (c :: l) :=
  fun a ha => (h a ha).imp fun _ hy => ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩
theorem Listed.note {lg : Log G} {l : Calls G} (h : Listed lg l) (x : GIn G ⊕ Bytes) (v : Plain G (ptOf x)) {d : Dig}
    (e : digOf (ptOf x) v = some d) : Listed ((x, d) :: lg) (⟨ptOf x, v⟩ :: l) := fun a ha => by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨v, List.mem_cons_self, e⟩
  · exact h.cons _ a ha
/-- On each path the result meets P, with the calls made added to the list. -/
def Trail : Code' G α → Calls G → (α → Calls G → Prop) → Prop
  | .ret a, l, P => P a l
  | .draw _ k, l, P => ∀ b, Trail (k b) l P
  | .ask z k, l, P => ∀ v, Trail (k v) (⟨z, v⟩ :: l) P
theorem Trail.bind {p : Code' G α} {f : α → Code' G β} {l} {P : α → Calls G → Prop} {P' : β → Calls G → Prop}
    (h : Trail p l P) (hf : ∀ a l, P a l → Trail (f a) l P') : Trail (p >>= f) l P' := by
  induction p generalizing l with
  | ret a => exact hf a l h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem Trail.map {p : Code' G α} {f : α → β} {l} {P : β → Calls G → Prop} (h : Trail p l fun a => P (f a)) :
    Trail (f <$> p) l P := h.bind (f := fun a => pure (f a)) fun _ _ h => h
theorem trail_any (p : Code' G α) {lg : Log G} {l} (h : Listed lg l) : Trail p l fun _ l => Listed lg l := by
  induction p generalizing l with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b h
  | ask z k ih => exact fun v => ih v (h.cons _)
abbrev Looked (G : Setting) := Prog (Probe (Pt G)) fun c => Plain G c.point
def looks (z : Pt G) : Looked G (Plain G z) := call (Probe.look z)
/-- At a fixed oracle, the run whose calls are looks has the same results, and the challenger lists the calls. -/
theorem Trail.le (g : (z : Pt G) → Plain G z) {p : Code' G α} {P : α → Calls G → Prop} (F : α → ℝ≥0∞)
    (F' : α × Calls G → ℝ≥0∞) (hF : ∀ a l, P a l → F a ≤ F' (a, l)) : ∀ l, Trail p l P →
    mean (Common.fixed g p) F ≤ mean (Common.fixed g ((p.via looks).serve Collide.answer l)) F' := by
  induction p with
  | ret a => intro l h; exact (mean_pure _ _).trans_le ((hF a l h).trans_eq (mean_pure _ _).symm)
  | draw p k ih =>
    intro l h
    exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b l (h b)).trans_eq (mean_bind ..).symm)
  | ask z k ih => intro l h; exact ih (g z) _ (h _)

variable (lg : σ → Log G)
def Fine (k : ℕ) (p : σ → Code' G (α × σ)) : Prop := (∀ s, Law.Calls (fun _ => true) (p s) k) ∧
  ∀ s l, Listed (lg s) l → Trail (p s) l fun r l => Listed (lg r.2) l
variable {lg}
theorem Fine.mono {k m : ℕ} {p : σ → Code' G (α × σ)} (h : Fine lg k p) (l : k ≤ m) : Fine lg m p :=
  ⟨fun s => Law.calls_mono (h.1 s) l, h.2⟩
theorem Fine.seq {a b : ℕ} {p : σ → Code' G (α × σ)} {f : α → σ → Code' G (β × σ)} (h : Fine lg a p)
    (hf : ∀ x, Fine lg b (f x)) : Fine lg (a + b) fun s => p s >>= fun r => f r.1 r.2 :=
  ⟨fun s => Law.calls_bind.2 (Law.spends_of_calls (h.1 s) (Nat.le_add_right ..) fun r _ hm =>
      Law.calls_mono ((hf r.1).1 r.2) (by omega)),
    fun s l hl => (h.2 s l hl).bind fun r l hr => (hf r.1).2 r.2 l hr⟩
theorem fine_ret (f : σ → α × σ) (h : ∀ s, lg (f s).2 = lg s) : Fine lg 0 fun s => pure (f s) :=
  ⟨fun _ => trivial, fun s l hl => show Listed (lg (f s).2) l from (h s).symm ▸ hl⟩
theorem Fine.map {k : ℕ} {p : σ → Code' G (α × σ)} (h : Fine lg k p) (f : α → β) :
    Fine lg k fun s => (fun r => (f r.1, r.2)) <$> p s :=
  ⟨fun s => Law.calls_map.2 (h.1 s), fun s l hl => Trail.map (h.2 s l hl)⟩
/-- One call, after which the state may log it. -/
theorem fine_call (z : Pt G) (f : Plain G z → σ → α × σ)
    (h : ∀ v s l, Listed (lg s) l → Listed (lg (f v s).2) (⟨z, v⟩ :: l)) :
    Fine lg 1 fun s => (fun v => f v s) <$> (call z : Code' G (Plain G z)) :=
  ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun s l hl v => h v s l hl⟩

/-! ## Programs with a state -/
theorem st_bind {a b : ℕ} {p : StateT σ (Code' G) α} {f : α → StateT σ (Code' G) β} (h : Fine lg a p)
    (hf : ∀ x, Fine lg b (f x)) : Fine lg (a + b) (p >>= f : StateT σ (Code' G) β) := h.seq hf
theorem st_pure (a : α) : Fine lg 0 (pure a : StateT σ (Code' G) α) := fine_ret (fun s => (a, s)) fun _ => rfl

/-! ## Acts -/
abbrev Act' (G : Setting) (σ : Type) := Act σ (Plain G)
theorem run_bind_act (p : Act' G σ α) (f : α → Act' G σ β) : (p >>= f).run =
    fun s => p.run s >>= fun r => (r.1.elim (pure none) fun a => (f a).run : StateT σ (Code' G) (Option β)) r.2 := by
  funext s
  show (OptionT.run (p >>= f)) s = _
  rw [OptionT.run_bind]
  show (StateT.run (_ >>= _) s) = _
  rw [StateT.run_bind]
  congr 1
theorem a_bind {a b : ℕ} {p : Act' G σ α} {f : α → Act' G σ β} (h : Fine lg a p.run) (hf : ∀ x, Fine lg b (f x).run) :
    Fine lg (a + b) (p >>= f).run := by
  rw [run_bind_act]
  exact h.seq (b := b) (f := fun o => (o.elim (pure none) fun a => (f a).run : StateT σ (Code' G) (Option β))) fun o => by
    cases o with
    | none => exact (st_pure none).mono (Nat.zero_le _)
    | some x => exact hf x
theorem a_pure (a : α) : Fine lg 0 (pure a : Act' G σ α).run := st_pure (some a)
theorem a_map {k : ℕ} {p : Act' G σ α} (f : α → β) (h : Fine lg k p.run) : Fine lg k (f <$> p).run := by
  rw [map_eq_pure_bind]; exact a_bind (b := 0) h fun _ => a_pure _
theorem a_need (o : Option α) : Fine lg 0 (need o : Act' G σ α).run := st_pure o
theorem a_test (p : Prop) : Fine lg 0 (test p : Act' G σ Unit).run := a_need _
theorem a_get : Fine lg 0 (get : Act' G σ σ).run := fine_ret (fun s => (some s, s)) fun _ => rfl
theorem a_modify (f : σ → σ) (h : ∀ s, lg (f s) = lg s) : Fine lg 0 (modify f : Act' G σ PUnit).run :=
  fine_ret (fun s => (some PUnit.unit, f s)) h
theorem a_up {k : ℕ} {p : Code' G α} (h : Law.Calls (fun _ => true) p k) : Fine lg k (up p : Act' G σ α).run :=
  ⟨fun _ => Law.calls_map.2 h, fun _ _ hl => Trail.map (trail_any p hl)⟩
theorem a_sample (p : PMF α) : Fine lg 0 (up (sample p) : Act' G σ α).run := a_up fun _ _ => trivial
theorem a_own (x : Own G) : Fine lg 1 (up (own x) : Act' G σ x.Ans).run := a_up ⟨le_rfl, fun _ => trivial⟩
theorem a_lift {k : ℕ} {p : StateT σ (Code' G) α} (h : Fine lg k p) : Fine lg k (liftM p : Act' G σ α).run :=
  st_bind (b := 0) h fun a => st_pure (some a)
theorem a_ite {k : ℕ} (c : Prop) [Decidable c] {p q : Act' G σ α} (hp : Fine lg k p.run) (hq : Fine lg k q.run) :
    Fine lg k (if c then p else q).run := by split <;> assumption
theorem a_each {n : ℕ} {f : Fin n → Act' G σ α} (h : ∀ i, Fine lg 1 (f i).run) : Fine lg n (each n f).run := by
  induction n with
  | zero => exact a_pure _
  | succ n ih =>
    exact (a_bind (h 0) fun _ => a_bind (b := 0) (ih fun i => h i.succ) fun _ => a_pure _).mono (by omega)
/-- The log of the second part of a pair of states. -/
abbrev snd (lg : σ → Log G) : Mem G × σ → Log G := fun s => lg s.2
theorem a_sec {k : ℕ} {p : Act' G σ α} (h : Fine lg k p.run) : Fine (snd lg) k (sec p).run :=
  ⟨fun s => Law.calls_map.2 (h.1 s.2), fun s l hl => Trail.map (h.2 s.2 l hl)⟩
theorem a_mem : Fine (snd lg) 0 (mem : Act' G (Mem G × σ) (Mem G)).run := fine_ret (fun s => (some s.1, s)) fun _ => rfl
theorem a_put (m : Mem G) : Fine (snd lg) 0 (put m : Act' G (Mem G × σ) Unit).run :=
  fine_ret (fun s => (some (), m, s.2)) fun _ => rfl
end Flurry.Clash
