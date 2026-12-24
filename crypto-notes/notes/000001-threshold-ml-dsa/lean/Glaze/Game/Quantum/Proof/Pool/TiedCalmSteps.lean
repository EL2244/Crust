import Glaze.Game.Quantum.Proof.Pool.TiedCalm
/-! # Commands, and the steps Commit, Reveal, Score and Prove -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (mid)
open Hybrid.Lay (Runs)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
  {c c' : Clerk Γ} {seats : Party Γ.ρ → B32 → Option (Seat Γ)} {l : Ledger Γ}
/-- The ledger of one party fits its seats. -/
def Owes (l : Ledger Γ) (seats : Party Γ.ρ → B32 → Option (Seat Γ)) (c : Clerk Γ) (i : Party Γ.ρ) : Prop :=
  ∀ id P, l.pools id = some P → ∃ p, seats i id = some p ∧ p.set = P.set ∧ p.size = P.blocks * Γ.ρ.K ∧ 1 ≤ p.step ∧ (p.step = 7 → P.tag ≠ none) ∧
    (∀ b, P.stage b ≠ .fresh → b < P.blocks) ∧ ∀ b ct n x os, P.stage b = .proved ct n x os → c.block (id, b, i) = some (ct, number b n)
theorem Owed.put {o} (a : Owed o seats c) {y : Hybrid.Own Γ} (e : Owes y.1 seats c' i) (bl : ∀ id b j, j ≠ i → c'.block (id, b, j) = c.block (id, b, j)) :
    Owed (update o i y) seats c' := fun j id P h => by
  by_cases u : j = i
  · subst u; rw [update_self] at h; exact e id P h
  · rw [update_of_ne u] at h
    obtain ⟨p, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := a j id P h
    exact ⟨p, x₁, x₂, x₃, x₄, x₅, x₆, fun b ct n x os y => (bl id b j u).trans (x₇ b ct n x os y)⟩
theorem Owes.staged (a : Owes l seats c i) {P b st} (e : l.pools id = some P) (lt : b < P.blocks)
    (new : ∀ ct n x os, st = .proved ct n x os → c'.block (id, b, i) = some (ct, number b n))
    (bl : ∀ id' b', (id', b', i) ≠ (id, b, i) → c'.block (id', b', i) = c.block (id', b', i)) : Owes (l.staged id P b st) seats c' i := fun id' P' h => by
  by_cases u : id' = id
  · subst u
    obtain rfl : _ = P' := by simpa [Ledger.staged] using h
    obtain ⟨p, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := a id' P e
    refine ⟨p, x₁, x₂, x₃, x₄, x₅, fun b' y => ?_, fun b' ct n x os y => ?_⟩ <;> by_cases v : b' = b
    · exact v ▸ lt
    · exact x₆ b' (by simpa [update_of_ne v] using y)
    · subst v; exact new ct n x os (by simpa using y)
    · exact (bl _ _ (by simp [v])).trans (x₇ b' ct n x os (by simpa [update_of_ne v] using y))
  · obtain ⟨p, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := a id' P' (by simpa [Ledger.staged, update_of_ne u] using h)
    exact ⟨p, x₁, x₂, x₃, x₄, x₅, x₆, fun b ct n x os y => (bl _ _ (by simp [u])).trans (x₇ b ct n x os y)⟩
theorem Owes.plain (a : Owes l seats c i) {P b st} (e : l.pools id = some P) (lt : b < P.blocks) (new : ∀ ct n x os, st ≠ .proved ct n x os) :
    Owes (l.staged id P b st) seats c i := a.staged e lt (fun _ _ _ _ h => (new _ _ _ _ h).elim) fun _ _ _ => rfl
theorem Owes.lt (a : Owes l seats c i) {P b st} (e : l.pools id = some P) (x : P.stage b = st) (ne : st ≠ .fresh) : b < P.blocks :=
  let ⟨_, y⟩ := a id P e; y.2.2.2.2.2.1 b (x ▸ ne)
theorem Owes.number (a : Owes l seats c i) {P b} (e : l.pools id = some P) (lt : b < P.blocks) {p} (h : seats i id = some p) (n : Fin Γ.ρ.K) :
    number b n < p.size ∧ p.set = P.set := by
  obtain ⟨p₀, x₁, x₂, x₃, -⟩ := a id P e
  obtain rfl := Option.some.inj (h.symm.trans x₁)
  refine ⟨?_, x₂⟩
  rw [x₃, Game.number]
  calc b * Γ.ρ.K + n < (b + 1) * Γ.ρ.K := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left n.2 _
    _ ≤ _ := Nat.mul_le_mul_right _ lt
theorem gentle_digest (m) : Runs (Gentle seats i) (fun _ => True) (digest (fun x => op (.hash x)) k.pk m) :=
  .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => trivial
theorem gentle_members {S : Finset (Party Γ.ρ)} {v : α} {f : Party Γ.ρ → Code Γ α} (h : ∀ j ∈ S, Runs (Gentle seats i) (fun _ => True) (f j)) :
    Runs (Gentle seats i) (fun _ => True) (forMembers S v f) := .each fun j => .ite (h j) fun _ => trivial
/-- The inputs after which the clerk notes nothing. -/
def Bare : Command (types Γ) ⊕ In Γ → Prop | .inl _ | .inr (.commit ..) | .inr (.reveal ..) | .inr (.score ..) => True | _ => False
theorem gentle_bare (h : Owes l seats c i) {x} (hx : Bare x) : Runs (Gentle seats i) (fun a => Owes a.2 seats c i) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> simp only [control] <;> try exact h
    refine .pure ?_; split_ifs <;> exact h
  cases x <;> simp only [control] <;> try exact hx.elim
  case commit id b =>
    split
    · rename_i P e
      exact .ite (fun m => .seq (.call fun p x n => (h.number e m.2.1 x n).1) fun _ => h.plain e m.2.1 nofun) fun _ => h
    · exact h
  case reveal id b cms sums =>
    split
    · rename_i P M e _
      exact .ite (fun m => .seq (gentle_digest _) fun _ => .seq (.call nofun) fun _ => .seq (.call trivial) fun _ =>
        h.plain e (h.lt e m nofun) nofun) fun _ => h
    · exact h
  case score id b seeds =>
    split
    · rename_i P e
      split
      · rename_i v ct a
        refine .seq (gentle_members fun _ _ => .call nofun) fun _ => .ite (fun _ => .seq (gentle_digest _) fun _ => .seq (.each fun n =>
          .seq (gentle_members fun _ _ => .call nofun) fun _ => .seq ?_ fun x => .map ?_) fun _ => h.plain e (h.lt e a nofun) nofun) fun _ => h
        · exact .seq (.each fun _ => .call trivial) fun _ => .seq (.each fun _ => .map (.call trivial)) fun _ => trivial
        · cases x
          · trivial
          · exact .call trivial
      · exact h
    · exact h
theorem gentle_prove (h : Owes l seats c i) (b n os) : Runs (Gentle seats i) (fun a => a.1 = .refused ∧ Owes a.2 seats c i ∨ ∃ ct o, a.1 = .proved ct n o ∧
    Owes a.2 seats { c with block := update c.block (id, b, i) (some (ct, number b n)) } i) (control k i run (.inr (.prove id b n os)) l) := by
  simp only [control]
  split
  · rename_i P e
    split
    · rename_i ct picks o a
      have lt := h.lt e a nofun
      have no := h.plain (st := .used) e lt nofun
      split
      · refine .ite (fun _ => .seq (.call fun p x => (h.number e lt x n).1) fun _ => .ite (fun _ => .inr ⟨_, _, rfl, ?_⟩) fun _ => .inl ⟨rfl, no⟩)
          fun _ => .inl ⟨rfl, no⟩
        exact h.staged e lt (fun _ _ _ _ y => by cases y; exact update_self ..) fun _ _ y => update_of_ne y ..
      · exact .inl ⟨rfl, no⟩
    · exact .inl ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩
variable (g C K k D Qa Qs Qr) in
/-- What a step that is no step 2 to 7 of a pool leaves, where `f` is the clerk's work on the reply. -/
def Noted (f : Said₂ Γ → OnDesk V Γ (Said₂ Γ × Clerk Γ)) (o : Party Γ.ρ → Hybrid.Own Γ) (i : Party Γ.ρ) (d : τ) (a : Said₂ Γ × Hybrid.Own Γ)
    (s : Under Γ × τ × Unit) (b : Said₂ Γ × Hybrid.Own Γ) (t : Over Γ × Unit) : Prop :=
  s.2 = (d, ()) ∧ b.2 = a.2 ∧ (b.1 = a.1 ∨ ∃ z z', a.1 = .inner (.response z) ∧ b.1 = .inner (.response z')) ∧ ∃ c',
    (∀ w, lawWith (deskR g C K k D Qa Qs Qr) (f b.1) (d, (w, t.1), ()) = .pure ((a.1, c'), d, (w, t.1), ())) ∧ Core g C K k s.1 c' t.1 ∧
      Owed (update o i a.2) s.1.1.seats c'
theorem stepped_noted {x : Command (types Γ) ⊕ In₂ Γ} {f : Clerk Γ → Said₂ Γ → OnDesk V Γ (Said₂ Γ × Clerk Γ)}
    (e : ∀ c, clerking (V := V) C (.inl (.step i run x)) c = outside (.step i run x) >>= fun y => y.elim (pure (none, c)) fun y =>
      (fun r => (some (r.1, y.2), r.2)) <$> f c y.1)
    (H : ∀ (w : Room Γ) c (s : Hall Γ) d, Knit g C K k w c s → i ∉ C → Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr)
      (Hybrid.stepping k i run x (w.1.2 i)) (w.2, d, ()) (Hybrid.stepping k i run x (w.1.2 i)) (s.2, ()) (Noted g C K k D Qa Qs Qr (f c) w.1.2 i d)) :
    Stepped g C K k D Qa Qs Qr (.step i run x) := fun w c s d a => by
  rw [law_stepL, e, lawWith_seq, law_stepR, a.log.takes, a.own]
  split_ifs with tk
  · rw [PMF.bind_map, PMF.map]
    refine (Until.of_cp (Bad := fun _ => False) (H w c s d a tk.1)).bind (fun _ => False.elim) ?_
    rintro ⟨y, u⟩ ⟨y', t⟩ - ⟨e₁, e₂, e₃, c', e₄, e₅, e₆⟩
    simp only [comp_def, Option.elim_some, lawWith_map]
    erw [e₄]
    rw [PMF.pure_map]
    exact .pure fun _ => ⟨rfl, congrArg Prod.fst e₁, a.log.step x e₃, congrArg (update w.1.2 i) e₂, e₆, e₅⟩
  · rw [PMF.pure_bind]; exact .pure fun _ => ⟨rfl, rfl, a⟩
theorem clerking_other {x : In₂ Γ} (hx : poolOf x = none) (c : Clerk Γ) : clerking (V := V) C (.inl (.step i run (.inr x))) c =
    outside (.step i run (.inr x)) >>= fun y => y.elim (pure (none, c)) fun y => (fun r => (some (r.1, y.2), r.2)) <$> c.note C i x y.1 := by
  rw [clerking, hx, Option.elim_none]
  congr 1; funext y; cases y <;> rfl
theorem sim_bare {x} (hx : Bare x) {w : Room Γ} {s : Hall Γ} (a : Knit g C K k w c s) (hi : i ∉ C) {f : Said₂ Γ → OnDesk V Γ (Said₂ Γ × Clerk Γ)}
    (e : ∀ y, f y = pure (y, c)) : Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr)
      ((fun r => (Said₂.inner r.1, r.2)) <$> Hybrid.within k i run (fun _ => none) x (w.1.2 i)) (w.2, d, ())
      ((fun r => (Said₂.inner r.1, r.2)) <$> Hybrid.within k i run (fun _ => none) x (w.1.2 i)) (s.2, ()) (Noted g C K k D Qa Qs Qr f w.1.2 i d) :=
  .map ((sim_gentle hi (gentle_bare (a.owed i) hx) (u := (w.2, d, ())) (u' := (s.2, ())) ⟨a.core, rfl, rfl⟩).mono fun _ _ _ _ y => by
    obtain ⟨rfl, y, B, st, z⟩ := y
    exact ⟨z, rfl, .inl rfl, c, fun _ => by rw [e]; rfl, B, st ▸ a.owed.put y fun _ _ _ _ => rfl⟩)
theorem stepped_command (t) : Stepped g C K k D Qa Qs Qr (.step i run (.inl t)) :=
  stepped_noted (f := fun c y => pure (y, c)) (fun c => by
    show (·, c) <$> outside (.step i run (.inl t)) = _
    rw [← bind_pure_comp]; congr 1; funext y; cases y <;> rfl) fun _ _ _ _ a hi => sim_bare (x := .inl t) trivial a hi fun _ => rfl
theorem stepped_commit (b) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.commit id b))) :=
  stepped_noted (clerking_other rfl) fun _ _ _ _ a hi => sim_bare (x := .inr (.commit id b)) trivial a hi fun _ => rfl
theorem stepped_reveal (b cms sums) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.reveal id b cms sums))) :=
  stepped_noted (clerking_other rfl) fun _ _ _ _ a hi => sim_bare (x := .inr (.reveal id b cms sums)) trivial a hi fun _ => rfl
theorem stepped_score (b seeds) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.score id b seeds))) :=
  stepped_noted (clerking_other rfl) fun _ _ _ _ a hi => sim_bare (x := .inr (.score id b seeds)) trivial a hi fun _ => rfl
theorem sim_link {u : Under Γ × τ × Unit} {u' : Over Γ × Unit} (h : Calm g C K k c seats d u u') (n) :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (mid (.link i id n)) u (mid (.link i id n)) u' fun a s b t => a = b ∧ Calm g C K k c seats d s t :=
  (sim_still (x := .link i id n) (fun _ => rfl) h ⟨.pure _, .pure _⟩).mono fun _ _ _ _ e => ⟨by
    rw [e.1, e.2.1]
    rcases h.1.seats i id with ⟨x, y, -⟩ | ⟨p, p', x, y, z⟩ <;> rw [x, y]
    simp only [Option.elim_some, z.step, z.trip], e.2.2⟩
theorem stepped_prove (b n os) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.prove id b n os))) :=
  stepped_noted (clerking_other rfl) fun w c s d a hi => by
    refine .seq (sim_gentle hi (gentle_prove (id := id) (a.owed i) b n os) (u := (w.2, d, ())) (u' := (s.2, ())) ⟨a.core, rfl, rfl⟩) ?_
    rintro ⟨y, o⟩ u _ u' ⟨rfl, ⟨rfl, x⟩ | ⟨ct, z, rfl, x⟩, h⟩
    · rw [if_pos rfl]
      exact .pure ⟨h.2.2, rfl, .inl rfl, c, fun _ => rfl, h.1, h.2.1 ▸ a.owed.put x fun _ _ _ _ => rfl⟩
    · rw [if_neg nofun]
      refine .map ((sim_link h _).mono ?_)
      rintro ℓ u _ u' ⟨rfl, h⟩
      exact ⟨h.2.2, rfl, .inl rfl, _, fun _ => rfl, h.1.block _, h.2.1 ▸ a.owed.put x fun _ _ _ y => update_of_ne (by simp [y]) ..⟩
end Glaze.Game.Quantum.Pool
