import Gyre.Records.Witness.Begin
/-! # An honest run makes a key -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext trim)
open Gyre.Engine.Witness (Path)
open Gyre.Reshare (Committee program size)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (spread inlay)
variable {p : Setup} {π : Primitives} {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {b : Book p.N π}

/-- With the setting `r`, the dealings of the honest members hold `v` values. -/
def Room (c : Committee p) (r v : ℕ) : Prop := ∀ k n, v ≤ min p.rows (p.used (some (Nat.pair r k)) n) * (#(honest c) - c.f)
/-- In the batches of jobs that meet `J`, the streams carry the polynomials `d`, and the challenges are 1. -/
def Carries (g : (x : In p π) → x.Out) (J : Job p π → Prop) (d : Party p → Rows p (Poly p)) : Prop := ∀ sid : Batch p π, J sid.1 →
  (∀ i l, g (.stream 0 sid i l) = inlay sid.rows (fun t => sid.1.com.at (trim sid.rows (d i) t) l) 0) ∧ ∀ V, g (.coin sid V) = .of 1
variable (w) in
/-- In these batches of the committee `c`, the extracted values are `τ`. -/
def Tapes (J : Job p π → Prop) (c : Committee p) (τ : ℕ → Fq) : Prop := ∀ (B : Bat p π) b, J B.job → B.job.com = c → B.D = honest c →
  B.Ok w b → (∀ x < B.sid.rows * (#B.D - c.f), (B.tape w x).eval 0 = τ x) ∧ ∀ V, w.g (.coin B.sid V) = .of 1
theorem realize (hp : p.rows + 16 ≤ 2 ^ 25) {c : Committee p} (hc : c.Ok) (τ : ℕ → Fq) : ∃ d : Party p → Rows p (Poly p),
    ∀ (w : Scene p π) J, Carries w.g J d → Tapes w J c τ := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := honest c) (Nat.sub_le _ c.f)
  obtain ⟨sol, hs⟩ := Reshare.exists_solve c.point A (hc.inj fun i hi => (mem_honest.1 (hA hi)).1) _ hcard
  refine ⟨fun i t => c.cut fun _ => if i ∈ A then sol (fun g => τ (g + (#(honest c) - c.f) * t)) i else 0,
    fun w J h B b hJ hcm hD ok => ⟨fun x hx => ?_, (h B.sid hJ).2⟩⟩
  subst hcm
  have hr : B.sid.rows ≤ p.rows := min_le_left _ _
  have poly (i) : w.poly B.sid i = trim B.sid.rows fun t => B.job.com.cut fun _ =>
      if i ∈ A then sol (fun g => τ (g + (#(honest B.job.com) - B.job.com.f) * t)) i else 0 := funext fun t => by
    refine through_at hc ok.members (by have := ok.quorum.trans ok.card; have := hc.2.1; omega) i ?_ fun l => ?_
    · unfold trim; split
      exacts [B.job.com.cut_zero, B.job.com.cut_cut _]
    · rw [(h B.sid hJ).1, Keyed.Witness.spread_inlay _ hr hp _ fun t a b => by simp [trim, a, b, Committee.at]]
  rw [hD] at hx
  have hd : 0 < #(honest B.job.com) - B.job.com.f := Nat.pos_of_ne_zero fun e => by simp [e] at hx
  have ht : x / (#(honest B.job.com) - B.job.com.f) < B.sid.rows := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rw [← Nat.mod_add_div x (#(honest B.job.com) - B.job.com.f), ← hs (fun g => τ (g + _)) _ (Nat.mod_lt _ hd), Nat.mod_add_div]
  simp only [Bat.tape, eval_finsetSum, eval_mul, eval_C, hD]
  have val (i) : (nth (fun t => (w.poly B.sid i t).poly) (x / (#(honest B.job.com) - B.job.com.f))).eval 0 =
      if i ∈ A then sol (fun g => τ (g + (#(honest B.job.com) - B.job.com.f) * (x / (#(honest B.job.com) - B.job.com.f)))) i else 0 := by
    rw [Engine.nth_lt _ _ (by omega), Engine.Poly.eval_zero_poly, poly, trim, if_neg (by dsimp only; omega)]
    simp [Committee.cut]
  rw [← sum_subset hA fun i _ hi' => by rw [val, if_neg hi', mul_zero]]
  exact sum_congr rfl fun i hi => by rw [val, if_pos hi]

theorem stored_eq {s : State p π} {j name v} (h : (j, name, v) ∈ s.disk) (u : ∀ v', (j, name, v') ∈ s.disk → v' = v) :
    s.stored j name = some v := by
  unfold State.stored
  cases e : s.disk.find? fun x => x.1 = j ∧ x.2.1 = name with
  | none => simpa using List.find?_eq_none.1 e _ h
  | some x =>
    have := List.find?_some e
    obtain ⟨a, n, y⟩ := x
    obtain ⟨rfl, rfl⟩ : a = j ∧ n = name := by simpa using this
    exact congrArg some (u _ (List.mem_of_find?_eq_some e))
/-- The record of the name stands, and the honest members of its committee hold the shares of `K`. -/
structure Holds (c : Cfg w Γ H E) (name : Label p π) (K : Vec 5 Fq[X]) : Prop where
  seeded : Seeded w c.s.seeds c.b
  listed : Listed w c.s.seeds c.b name.purpose name.record
  low : ∀ i, (K i).natDegree ≤ name.record.com.f
  stored : ∀ j ∈ honest name.record.com, c.s.stored j name = some fun i => (K i).eval (name.record.com.point j)
theorem Holds.mono {c c' : Cfg w Γ H E} {name K n T} (h : Holds c name K) (a : After n T c c') (s : Seeded w c'.s.seeds c'.b) :
    Holds c' name K := ⟨s, h.listed.mono a.seeds a.book, h.low, fun j hj => a.stored (h.stored j hj)⟩
open Engine.Witness (low_sq low_cube places_all) in
theorem key_fits : ∃ o k, (keyPrepare fun _ => Engine.Witness.low).run = (o, some k) ∧ (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10 := by
  obtain ⟨f, hf⟩ := places_all (n := 264) (m := 256) (P := fun i => kA (fun _ => Engine.Witness.low) i * kA (fun _ => Engine.Witness.low) i ≠ 0)
    (fun i hi => by rw [kA, nth_lt _ (by omega), low_sq]; exact one_ne_zero) (by omega)
  obtain ⟨g, hg⟩ := places_all (n := 5640) (m := 5632)
    (P := fun i => kT (fun _ => Engine.Witness.low) i * (kT (fun _ => Engine.Witness.low) i * kT (fun _ => Engine.Witness.low) i) ≠ 0)
    (fun i hi => by rw [kT, nth_lt _ (by omega)]; exact low_cube) (by omega)
  exact ⟨_, _, (congrArg Circ.run (keyPrepare_on _)).trans (keyOn_run ⟨hf, hg⟩), by simp [keyOpen], by simp [keyOpen]⟩

attribute [local irreducible] Engine.rhoVec Engine.tVec Engine.rhoOf Engine.tOf in
/-- Key generation on a tape that gives `k`: each honest member stores its share. -/
theorem makes_key (G : Γ.Good) (c : Cfg w Γ H E) (R : Record p π) (r : ℕ) {X} (q : Quorum R.com X) (hs : Seeded w c.s.seeds c.b)
    (own : Listed w c.s.seeds c.b (none, R.label, R.com) R) (room : Room R.com r 14488) (hl : c.s.procs.length + #(honest R.com) ≤ p.procs)
    (hd : c.s.disk = []) {J τ o k} (hJ : J (.keygen R r)) (tapes : Tapes w J R.com τ)
    (hκ : (keyPrepare fun i => τ (2944 + i)).run = (o, some k)) (ho : (o.map List.length).sum ≤ 16 ^ 6) (h10 : o.length ≤ 10) :
    ∃ c' V rho t K, let name : Label p π := .born R r (listing R.com c.s.procs.length X) V rho t
      After (63 * #(honest R.com)) {.keygen R r} c c' ∧ Holds c' name K ∧ c'.s.seeds = c.s.seeds ∧
      c'.s.procs.length = c.s.procs.length + #(honest R.com) ∧ (rho, t) = (keyFinish E k).run.2 ∧ (fun i => (K i).eval 0) = k.s1 ∧
      ∀ x ∈ c'.s.disk, x.2.1 = name := by
  obtain ⟨slot, c₀, a₀, ok, s₀, d₀, n₀, at₀⟩ := begin c (.keygen R r) q 0 hs own (fun x hx => by cases hx; exact own) hl nofun
  set B := whole (.keygen R r) c.s X slot 0
  have kk {s} : B.Keyed s := ⟨by simp [B], fun _ => rfl, nofun⟩
  obtain ⟨hτ, hg⟩ := tapes B _ hJ rfl rfl ok
  have hn : 14488 ≤ B.sid.rows * (#B.D - R.com.f) := room _ _
  rw [← funext fun i : Fin _ => hτ (2944 + i.val) (lt_of_lt_of_le (by have := i.2; omega) hn)] at hκ
  obtain ⟨c₁, U, sd₁, y₁, d₁, h1, h2⟩ := to_lock G hg ok kk at₀ (d := keyPrepare fun i => (B.tape w (2944 + i)).eval 0)
    (rest := Engine.keyRest E) (if_pos hn) (by rw [hκ]; exact ho) (by rw [hκ]; exact h10)
  rw [hκ, Engine.keyRest_eq] at h1
  obtain ⟨c₂, sd₂, y₂, d₂⟩ := follow G hg [.echoed, .shown (Engine.rhoVec k)] (ok.mono y₁.after.book) kk y₁.here
    (by rw [h1]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inr nofun⟩, trivial⟩) (by simp) (by simp)
  have h3 : (B.plan w Γ H E (U ++ [.echoed, .shown (Engine.rhoVec k)])).1.map (eval 0) =
      .show (Engine.tVec E k (Engine.rhoVec k)) [] fun o' => .store (Engine.rhoOf (Engine.rhoVec k)) (Engine.tOf o') k.s1 := by
    rw [(plan_append U _).1, h1]; rfl
  generalize hc : (B.plan w Γ H E (U ++ [.echoed, .shown (Engine.rhoVec k)])).1 = cc at h3
  obtain ⟨v, n, cc, rfl⟩ : ∃ v n c', cc = .show v n c' := by cases cc <;> first | exact ⟨_, _, _, rfl⟩ | cases h3
  simp only [Plan.map, Plan.show.injEq] at h3
  have h4 := congrFun h3.2.2 (v.map (eval 0))
  generalize he : cc (v.map (eval 0)) = d at h4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases h4
  simp only [Plan.map, Plan.store.injEq] at h4
  obtain ⟨c₃, sd₃, y₃, d₃⟩ := all_show G (ok.mono (y₁.trans y₂).after.book) kk y₂.here hc
  simp only [he, d₂, d₁, d₀, hd, List.nil_append, Plan.map, Bat.stores, B, Job.rows, Nat.unpair_pair, Job.record] at d₃
  have y := (y₁.trans y₂).trans y₃
  have all := a₀.trans y.after
  have low := plan_low (w := w) (H := H) (E := E) G (kk (s := c.s)) (U ++ [.echoed, .shown (Engine.rhoVec k)])
  rw [hc] at low
  refine ⟨c₃, ⟨B.D, B.heads w, U ++ [.echoed, .shown (Engine.rhoVec k)] ++ [.shown (v.map (eval 0))]⟩, rho, t, s1, all.mono (by change 3 * #B.D + (2 * #B.D * 27 + 2 * #B.D * 2 + 2 * #B.D) ≤ 63 * #B.D; omega), ⟨(y.seeds.trans s₀).symm ▸ hs.mono all.book, own.mono all.seeds all.book,
    (he ▸ low.2 _ : (Plan.store rho t s1).Low _), fun j hj => stored_eq ?_ fun v' hv => ?_⟩, y.seeds.trans s₀, y.count.trans n₀, ?_, h4.2.2,
    fun x hx => ?_⟩
  · rw [d₃]; exact List.mem_flatMap.2 ⟨j, mem_toList.2 hj, List.mem_singleton_self _⟩
  · obtain ⟨i, -, e⟩ := List.mem_flatMap.1 (d₃ ▸ hv)
    cases List.mem_singleton.1 e; rfl
  · rw [Engine.keyFinish_eq, h4.1, h4.2.1, h3.1]
    exact (Keyed.Witness.key_run (Engine.rhoVec k) (fun o o' => (Engine.rhoOf o, Engine.tOf o')) (Engine.tVec E k)).symm
  · obtain ⟨i, -, e⟩ := List.mem_flatMap.1 (d₃ ▸ hx)
    cases List.mem_singleton.1 e; rfl
end Gyre.Records.Witness
