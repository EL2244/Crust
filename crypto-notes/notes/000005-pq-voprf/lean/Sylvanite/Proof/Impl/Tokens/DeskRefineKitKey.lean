import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
/-! Steps with one outcome under the hash function; the period and the key of a refill at work. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem gives_bind {α β} {H : ∀ q, R q} {c : Comp Q R α} {f : α → Comp Q R β} {a b} (h : Gives H c a) (k : Gives H (f a) b) :
    Gives H (c >>= f) b := by rw [Final.Gives, Comp.eval_bind, h, PMF.pure_bind, k]
theorem gives_map {α β} {H : ∀ q, R q} {c : Comp Q R α} (f : α → β) {a} (h : Gives H c a) : Gives H (f <$> c) (f a) := by
  rw [Final.Gives, Comp.eval_map, h, PMF.pure_map]
theorem gives_uniq {α} {H : ∀ q, R q} {c : Comp Q R α} {a b} (h : Gives H c a) (k : Gives H c b) : a = b :=
  (PMF.mem_support_pure_iff ..).1 (h.symm.trans k ▸ (PMF.mem_support_pure_iff a a).2 rfl)
theorem lf_gives {α β} {H : ∀ q, R q} {Φ : α → β → Prop} {c : Comp Q R α} {c' : Comp Q R β} {a b} (h : Gives H c a) (k : Gives H c' b)
    (e : Φ a b) : Lf H Φ c c' := by unfold Lf; rw [h, k]; exact Lift.pure e

theorem ex_vec {x : Bytes} (h : x.length ≤ 2 ^ 26) : ∃ v : Cl.V, vV v = x :=
  ⟨.from (x.map fun y => ⟨y⟩) (by simpa using le_trans h (by scalar_tac)), by simpa using Un.bytesV_from x⟩
theorem plain_bytes {x : Bytes} (h : x.length ≤ 2 ^ 26) : Ind.plain (ofBytes (some x)) = .bytes x := by
  have m : x.length ≤ Usize.max := le_trans h (by scalar_tac)
  have : eventV (ofBytes (some x)) = .bytes x := by rw [Un.ofBytes_view]; simp [Pub.ofBytes, m, Option.filter]
  rw [Ind.plain, this]; rfl
theorem rust_get' (u : Cl.V) (n : Usize) : rust (.get (vV u) n.val) = .Get u n := Visits.rust_of rfl
theorem rust_validate' (u v : Cl.V) : rust (.validate (vV u) (vV v)) = .Validate u v := Visits.rust_of rfl
theorem rust_load' (u v : Cl.V) : rust (.load (vV u) (vV v)) = .Load u v := Visits.rust_of rfl
theorem rust_check' (u v : Cl.V) : rust (.check (vV u) (vV v)) = .Check u v := Visits.rust_of rfl
theorem rust_seal' (u : Cl.V) : rust (.seal (vV u)) = .Seal u := Visits.rust_of rfl
theorem rust_swap1 (u v : Cl.V) : rust (.swap 1 (vV u) (vV v)) = .Swap 1#u8 u v := Visits.rust_of rfl
theorem rust_read1 : rust (.read 1) = .Read 1#u8 := Visits.rust_of rfl
theorem rust_read3 : rust (.read 3) = .Read 3#u8 := Visits.rust_of rfl

abbrev seatIn (a : Whole) (i : ℕ) (x : Seat) : Whole := { a with seats := put a.seats true i x }

/-- The action under way gets `ev`, and the calls that follow end in `act`. -/
def Runs' (Z : Ctx S Λ) (n i : ℕ) (broken : Option ℕ) (now : U64) (fuel : ℕ) (s : ℕ → Whole) (σ : Ind.Notes) (c : Bl S Z.X)
    (ev : Event) (fault : Option Bool) (act : Action) (a' : Whole) (σ' : Ind.Notes) (c' : Bl S Z.X) : Prop :=
  Gives Z.H (flat Z.under (send n (.step true i ev fault now) >>= drive n i broken now fuel) ((s, σ), c))
    (some act, (Function.update s n a', σ'), c')

section
variable {n i : ℕ} {broken now} {s : ℕ → Whole} {σ c ev fault cf b e a₁ b₁ σ₁ c₁ y}
  (hc : (s n).cfg = some cf) (hb : ((s n).seats true i).busy = some b) (r : Ind.Reads 300 σ.time cf.2 now)
  (l : counts b.todo = false)
  (p : Gives Z.H (flat (core Z.X false Z.r) (Ind.perform (M := rom Q R) Z.k Z.short Z.mac (i % 3) (s n) b ev fault σ b.todo) c)
    ((e, a₁, b₁, σ₁), c₁))
  (hy : Client.step (cfgV (completed cf.1)) ((s n).seats true i).mem (filled (cfgV (completed cf.1)) σ b ((s n).no, true, i)) e = y)
  (nh : ∀ x, y.2.2 ≠ .header x) (nt : ∀ d, timed d (rust y.2.2) = false)
include hc hb r l p hy nh nt

theorem send_gives : Gives Z.H (flat Z.under (send n (.step true i ev fault now)) ((s, σ), c))
    (some (rust y.2.2), (Function.update s n (seatIn a₁ i
      (Visits.landed { b₁ with drawn := b.drawn || asks b.todo } now y)), σ₁.keep ((s n).no, true, i) cf.1.sealed b.todo e), c₁) := by
  rw [under_send, one_step hc hb r (by simp [Late, l])]
  refine gives_map (fun o : (List Action × Whole × Ind.Notes) × _ => (o.1.1.head?, (Function.update s n o.1.2.1, o.1.2.2), o.2))
    (a := (([_], _, _), _)) (gives_bind p ?_)
  have cu (x : Busy) : Visits.cut x now y = y := by simp [Visits.cut, nt]
  dsimp only
  rw [hy, flat_seated nh, cu]; rfl

theorem runs_last {fuel} (o : inward (rust y.2.2) = false) : Runs' Z n i broken now fuel s σ c ev fault (rust y.2.2)
    (seatIn a₁ i (Visits.landed { b₁ with drawn := b.drawn || asks b.todo } now y))
    (σ₁.keep ((s n).no, true, i) cf.1.sealed b.todo e) c₁ := by
  unfold Runs'; rw [Ind.flat_bind]
  refine gives_bind (send_gives hc hb r l p hy nh nt) ?_
  cases fuel <;> simp only [drive, o] <;> rfl

theorem runs_more {fuel act a' σ' c'} (o : inward (rust y.2.2) = true) (d : draws (rust y.2.2) = false)
    (k : Runs' Z n i broken now fuel (Function.update s n (seatIn a₁ i
      (Visits.landed { b₁ with drawn := b.drawn || asks b.todo } now y))) (σ₁.keep ((s n).no, true, i) cf.1.sealed b.todo e) c₁
      failed none act a' σ' c') : Runs' Z n i broken now (fuel + 1) s σ c ev fault act a' σ' c' := by
  unfold Runs' at *; rw [Ind.flat_bind]
  refine gives_bind (send_gives hc hb r l p hy nh nt) ?_
  simpa only [drive, o, d, if_true, Bool.false_eq_true, and_false, if_false, Function.update_idem] using k
end

theorem Feed.Reached.lists {F : Feed Λ} {p} (h : F.Reached p) : Λ.Reached p.2 := by
  induction h with
  | init => exact .init
  | @next p x _ ih =>
    rcases x with t | x <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
    · split
      · cases F.tick; exacts [ih, ih.next ..]
      · exact ih
    · exact ih.next ..

/-- A refill works in the period of its start. -/
theorem Busy'.era_eq {e c u a h cl j z} {lead : Fin 3001} (b : Busy' Z e c lead u a h cl j z) (o : j.op = 1#u8) (v : Live e.t j) :
    era Z.P e.t = cl.began / Z.P := by
  obtain ⟨d₁, d₂, -⟩ := b.due o
  have := b.began; have := lead.isLt
  simp only [Live, life, o, if_true] at v
  have := Nat.div_add_mod cl.began Z.P
  unfold era
  refine Nat.div_eq_of_lt_le ?_ ?_ <;> rw [Nat.mul_comm] <;> (try rw [Nat.mul_add]) <;> omega

theorem Globe.top {w σ c s σ' c'} (g : Globe Z w σ c s σ' c') {r} (h : w.issued (era Z.P w.now.1 + 1) = some r) :
    w.newest = some r := by
  rcases e : w.newest with _ | x
  · rw [g.newest.1 e] at h; cases h
  obtain ⟨m, p, q⟩ := g.newest.2 x e
  obtain ⟨n, rfl, le, -⟩ := g.selects _ _ p
  have := q (era Z.P w.now.1 + 1) (by simp [h])
  rw [show n = era Z.P w.now.1 by omega, h] at p; exact p.symm

end Sylvanite.Tok.Desk
