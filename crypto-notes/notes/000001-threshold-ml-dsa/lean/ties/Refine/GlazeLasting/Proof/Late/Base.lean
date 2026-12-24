import Refine.GlazeLasting.Statement.LateLaws
import Refine.GlazeLasting.Proof.Late.Loops
import Refine.GlazeLasting.Proof.Use.Layout
/-! # Rules for steps, and what a read pool meets -/
noncomputable section
namespace Refine.GlazeLasting.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Fips204 (R)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two setOf)
open GlazeJoined (Words Fours Digest cut zeros packF unpackF setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none frames frames_succ frames_none piece branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open Sign
open glaze_lasting.error (Abort)
open GlazeJoined (Key keyOf)
open _root_.Refine.GlazeLasting.Relation (input InputOk Short)
open Strings (front)
open MoulinUnaided.Wire (Holding)

/-! ## Rules -/
section
variable {α β γ δ ε σ : Type}
theorem lift_ok (a : α) (f : α → Run β) : ((liftM (Except.ok a : Except Abort α) : Run α) >>= f) = f a := rfl
theorem lift_error (e : Abort) (f : α → Run β) : ((liftM (Except.error e : Except Abort α) : Run α) >>= f) = throw e := rfl
theorem run_throw (e : Abort) : (throw e : Run α).run = some (.error e) := rfl
theorem run_pure (a : α) : (pure a : Run α).run = some (.ok a) := rfl
theorem run_option (x : Option α) (f : α → Run β) : ((liftM x : Run α) >>= f).run = x >>= fun y => (f y).run := by cases x <;> rfl
theorem keep_throw (s : σ) (e : Abort) : keep s (throw e) = some (.error e, s) := rfl
theorem keep_option (s : σ) (x : Option β) (f : β → Run (Bytes × σ)) : keep s ((liftM x : Run β) >>= f) = x >>= fun y => keep s (f y) := by
  cases x <;> rfl
theorem need_pos {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (e : Abort) : need p e = .error e := if_neg h
theorem ok_bind (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind (e : Abort) (f : α → Except Abort β) : ((Except.error e : Except Abort α) >>= f) = .error e := rfl
theorem else_some (a : α) (e : Abort) : orElse (some a) e = .ok a := rfl
theorem else_none (e : Abort) : orElse (none : Option α) e = .error e := rfl
/-- A call that may refuse or not end, and what follows it. -/
theorem try_map {x : Result γ} {s : Run β} {Q : γ → Except Abort β → Prop} (h : Runs x s.run Q) {k : γ → Result α} {f : β → Run δ}
    {fin : Except Abort δ → ε} {S : α → ε → Prop} (hok : ∀ a b, Q a (.ok b) → Runs (k a) ((f b).run.map fin) S)
    (herr : ∀ a e, Q a (.error e) → Runs (k a) (some (fin (.error e))) S) : Runs (x >>= k) ((s >>= f).run.map fin) S := by
  have := Glaze.Runs.bind (g := fun y => match y with | .ok b => (f b).run.map fin | .error e => some (fin (.error e))) h fun a y _ q => by
    cases y with
    | ok b => exact hok a b q
    | error e => exact herr a e q
  convert this using 1
  rcases s with _ | _ | _ <;> rfl
theorem try_run {x : Result γ} {s : Run β} {Q : γ → Except Abort β → Prop} (h : Runs x s.run Q) {k : γ → Result α} {f : β → Run δ}
    {S : α → Except Abort δ → Prop} (hok : ∀ a b, Q a (.ok b) → Runs (k a) (f b).run S)
    (herr : ∀ a e, Q a (.error e) → Runs (k a) (some (.error e)) S) : Runs (x >>= k) (s >>= f).run S := by
  simpa using try_map (fin := id) h (k := k) (f := f) (S := S) (by simpa using hok) herr
theorem try_keep {x : Result γ} {s : Run β} {Q : γ → Except Abort β → Prop} (h : Runs x s.run Q) {k : γ → Result α} {f : β → Run (Bytes × σ)}
    {z : σ} {S : α → Except Abort Bytes × σ → Prop} (hok : ∀ a b, Q a (.ok b) → Runs (k a) (keep z (f b)) S)
    (herr : ∀ a e, Q a (.error e) → Runs (k a) (some (.error e, z)) S) : Runs (x >>= k) (keep z (s >>= f)) S := try_map h hok herr
theorem spec_of {x : Result α} {y : β} {S : α → β → Prop} (h : Runs x (some y) S) : x ⦃ r => S r y ⦄ := by unfold Glaze.Runs at h; exact h
theorem map_option (f : α → β) (x : Option α) : (f <$> (liftM x : Run α)).run = x.map fun y => .ok (f y) := by cases x <;> rfl
theorem alike_ok {S : α → β → Prop} {r y} (h : Alike S r (.ok y)) : ∃ a, r = .Ok a ∧ S a y := by
  cases r with
  | Ok a => exact ⟨a, rfl, h⟩
  | Err => exact h.elim
theorem alike_error {S : α → β → Prop} {r e} (h : Alike S r (.error e)) : r = .Err e := by
  cases r with
  | Ok => exact h.elim
  | Err => exact congrArg _ h
theorem made_some {S : α → β → Prop} {r y} (h : Relation.Made S r y) : (∃ a b, r = .Ok a ∧ y = .ok b ∧ S a b) ∨ ∃ e f, r = .Err e ∧ y = .error f := by
  cases r <;> cases y <;> first | exact h.elim | exact .inl ⟨_, _, rfl, rfl, h⟩ | exact .inr ⟨_, _, rfl, rfl⟩
theorem short_front {d : Digest} {x : Bytes} (h : Short d x) : front d = x := by rw [front, h.1, List.take_left' h.2]
theorem shorts_front {v : List Digest} {x : List Bytes} (h : List.Forall₂ Short v x) : v.map front = x := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, short_front h]
theorem named_statement : Glaze.Named (Rust.toStr "glaze-lasting/statement") "glaze-lasting/statement" :=
  ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem spells_difference : Spells (Rust.toStr "glaze-lasting/difference") "glaze-lasting/difference" :=
  ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
end

/-! ## Pools -/
/-- What stands with the toss seed. -/
structure Seeded (ρ : Pool.Run) : Prop where
  (e : ρ.e.length = ρ.ask.L.coins) (caps : ρ.caps.length = ρ.ask.L.blocks)
  (leaves : ρ.leaves.length = ρ.ask.L.blocks ∧ ∀ x ∈ ρ.leaves, x.length = 48 * ρ.ask.L.per) (list : ρ.list.length = ρ.size * ρ.ask.entry)
  (tossed : ρ.ask.tossed → ρ.roots.length = ρ.size * ρ.ask.entry ∧ ρ.halves.length = 48 * ρ.ask.L.blocks)
  (session : ∃ σ ∈ ρ.session, σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load)
theorem seeded {ρ : Pool.Run} (h : ρ.Fine) (t : ρ.toss ≠ none) : Seeded ρ := by
  have r := h.toss.1 t
  have l := h.leaves
  have u := h.upload (by split at r <;> omega)
  have k := h.heard (by split at r <;> omega)
  rw [if_pos (by split at r <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> omega)] at l
  refine ⟨u.2.1, u.2.2.1, ⟨l.1, l.2.1⟩, ?_, fun c => ⟨by simpa [c] using k.2, by simpa [c] using l.2.2⟩, u.2.2.2⟩
  split at r
  · exact h.listed (by omega)
  · rename_i c; simpa [c] using k.2
theorem tossed_of {ρ : Pool.Run} (h : ρ.Fine) (t : ρ.record ≠ none) : ρ.toss ≠ none := h.toss.2 (by have := h.record t; split <;> omega)
theorem session_set {r ρ s σ σ'} (h : Pool.RunIs r ρ) (e : ρ.session = some σ) (t : ρ.record ≠ none) (hs : SessionIs s σ') (k : Check.Keeps σ σ') :
    Pool.RunIs { r with session := some s } { ρ with session := some σ' } := by
  obtain ⟨a, f⟩ := h
  have r7 := f.record t
  refine ⟨{ a with session := .some hs }, { f with first := fun c => by simp only at c; omega, upload := fun c => ?_, program := fun _ c => absurd c t }⟩
  obtain ⟨u1, u2, u3, τ, m, u4⟩ := f.upload c
  obtain rfl : σ = τ := Option.some.inj (e.symm.trans m)
  exact ⟨u1, u2, u3, σ', rfl, by rw [k.2.1, k.1, k.2.2.1]; exact u4⟩

variable [Ext] {O : Relation.Fns} {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool O.Part} (h : PoolIs O Γ κ p P)
include h
theorem set_eq : nats p.run.request.set.val = P.run.ask.set := h.run.1.request.set
theorem size_eq : p.run.request.set.val.length = P.run.size ∧ P.run.size = Γ.signers ∧ 2 ≤ P.run.size ∧ P.run.size ≤ 32 := by
  have f := h.run.1.request.fits
  refine ⟨by rw [Pool.Run.size, ← set_eq h, nats_length], ?_, f.1, f.2.1⟩
  rw [Pool.Run.size, h.key.2.1]; exact h.key.1.2.2.2.2.1
theorem place_eq : p.run.place.val = P.run.place ∧ P.run.place < P.run.size := ⟨h.run.1.numbers.2.1, h.run.2.place⟩
theorem fits : P.run.ask.L.Fits := h.run.1.request.layout.fits
theorem per_eq : p.run.request.layout.per_block.val = Γ.per := by rw [← h.key.2.2.2.1, h.run.1.request.layout.fields]
theorem coin_lt {b k : ℕ} (hb : b < P.run.ask.L.blocks) (hk : k < Γ.per) : b * Γ.per + k < P.run.ask.L.coins ∧ P.run.ask.L.coins ≤ 16384 := by
  refine ⟨?_, (fits h).coins_le'⟩
  have := Nat.mul_le_mul_right Γ.per (Nat.succ_le_of_lt hb)
  rw [Layout.coins, h.key.2.2.2.1, Nat.mul_comm Γ.per]; rw [Nat.succ_mul] at this; omega
theorem names [Pool.Starts] : bytes p.run.channel.sid.val = P.run.sid ∧ bytes p.run.channel.digest.val = P.run.last := by
  obtain ⟨a, b⟩ := Pool.Starts.names h.run
  unfold pool.Run.sid at a; unfold pool.Run.last at b
  rw [spec_ok] at a b
  exact ⟨a, b⟩
theorem party_at (l : Usize) (hl : l.val < p.run.request.set.val.length) : P.run.ask.set[l.val]! = p.run.request.set.val[l.val].val := by
  rw [← set_eq h]; exact at_map _ _ hl
theorem state_lt {b : ℕ} : (b < P.state.length ↔ b < p.state.val.length) ∧ (b < P.state.length ↔ b < P.run.ask.L.blocks) := by
  have := h.blocks; simp only [alloc.vec.Vec.length] at this; omega
theorem refused (e : Abort) : Runs (ok (.Err e, p)) (some (.error e, P)) (Gave O Γ κ) := Glaze.Runs.ok ⟨rfl, h⟩
theorem toss_of {b : ℕ} (hb : b < P.state.length) (hx : P.state[b]! ≠ .fresh) : P.run.toss ≠ none := fun c =>
  hx (h.seeded c _ (by rw [getElem!_pos P.state b hb]; exact List.getElem_mem _))
theorem record_of {b : ℕ} (hb : b < P.state.length) (hx : P.state[b]!.Late) : P.run.record ≠ none := fun c =>
  h.ready c _ (by rw [getElem!_pos P.state b hb]; exact List.getElem_mem _) hx
theorem put (v : Vec sign.Block) (b : ℕ) (x X) (hv : v.val = p.state.val.set b x) (hx : BlockIs O Γ P.run.ask b x X) (t : P.run.toss ≠ none)
    (r : X.Late → P.run.record ≠ none) : PoolIs O Γ κ { p with state := v } (P.put b X) := by
  have := h.blocks
  refine ⟨h.run, h.key, ⟨by simpa [hv, Pool.put] using this.1, by simpa [Pool.put] using this.2⟩, fun c hc => ?_, h.called, h.waiting, fun c => absurd c t,
    fun c y hy => ?_, h.stage, h.turn⟩
  · have hc' : c < p.state.val.length := by simpa [hv] using hc
    have hP : c < P.state.length := (state_lt h).1.2 hc'
    by_cases e : b = c
    · subst e; simpa [hv, Pool.put, hP] using hx
    · simpa [hv, Pool.put, hP, List.getElem_set_ne e] using (by simpa [hP] using h.state c hc')
  · rcases List.mem_or_eq_of_mem_set hy with q | rfl
    exacts [h.ready c y q, fun l => r l c]

end Refine.GlazeLasting.Late
