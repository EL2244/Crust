import Gyre.Records.Witness.TypedBegin
import Gyre.Records.Witness.Key
/-! # An honest run makes a key -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext trim)
open Gyre.Engine.Witness (Path)
open Gyre.Reshare (Committee program)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Digest spread inlay)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {b : Book p.N π}

/-- The dealings of the job have `r` rows, and those of the honest members hold `v` values. -/
def Room (job : Job) (c next : Committee p) (r v : ℕ) : Prop :=
  (∀ n, min p.rows (p.used (some (Nat.pair (setting job c next) 0)) n) = r) ∧ v ≤ r * (#(honest c) - c.f)
/-- In the batches with names in `J`, the streams under the key 0 carry the first `r` rows of the polynomials `d`. The challenges are 1. -/
def Carries (g : (x : In p π) → x.Out) (J : Set Digest) (c : Committee p) (r : ℕ) (d : Party p → Rows p (Poly p)) : Prop :=
  (∀ sid ∈ J, ∀ i ∈ c.members, ∀ l ∈ c.members, g (.stream 0 sid (num c i) (num c l)) = inlay r (fun t => c.at (trim r (d i) t) l) 0) ∧
    ∀ V, g (.coin V) = .of 1
variable (w) in
/-- In such batches of the committee `c` with `r` rows, the extracted values are `τ`. -/
def Tapes (J : Set Digest) (c : Committee p) (r : ℕ) (τ : ℕ → Fq) : Prop := (∀ V, w.g (.coin V) = .of 1) ∧
  ∀ (B : Bat p π) b, B.sid w ∈ J → B.com = c → B.rows = r → B.D = honest c → B.Ok w b → ∀ x < B.size, (B.tape w x).eval 0 = τ x
theorem realize (hp : p.rows + 16 ≤ 2 ^ 25) {c : Committee p} (hc : c.Ok) (τ : ℕ → Fq) : ∃ d : Party p → Rows p (Poly p),
    ∀ {π : Primitives} [Inhabited π.kem.EK] (w : Scene p π) J r, Carries w.g J c r d → Tapes w J c r τ := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := honest c) (Nat.sub_le _ c.f)
  obtain ⟨sol, hs⟩ := Reshare.exists_solve c.point A (hc.inj fun i hi => (mem_honest.1 (hA hi)).1) _ hcard
  refine ⟨fun i t => c.cut fun _ => if i ∈ A then sol (fun g => τ (g + (#(honest c) - c.f) * t)) i else 0,
    fun w J r h => ⟨h.2, fun B b hJ hcm hr hD ok x hx => ?_⟩⟩
  subst hcm hr
  have hr : B.rows ≤ p.rows := min_le_left _ _
  have poly (i) (hi : i ∈ honest B.com) : B.poly w i = trim B.rows fun t => B.com.cut fun _ =>
      if i ∈ A then sol (fun g => τ (g + (#(honest B.com) - B.com.f) * t)) i else 0 := funext fun t => by
    refine through_eq hc ok.inside ok.many i ?_ fun l hl => ?_
    · unfold trim; split
      exacts [B.com.cut_zero, B.com.cut_cut _]
    · have hl := seeded_listed hl
      rw [Bat.stream, if_pos (by simpa [listed] using hl), h.1 _ hJ _ (mem_honest.1 hi).1 _ (ok.inside l hl), Keyed.Witness.spread_inlay _ hr hp _ fun t a b => by simp [trim, a, b, Committee.at]]
  rw [Bat.size, hD] at hx
  have hd : 0 < #(honest B.com) - B.com.f := Nat.pos_of_ne_zero fun e => by simp [e] at hx
  have ht : x / (#(honest B.com) - B.com.f) < B.rows := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rw [← Nat.mod_add_div x (#(honest B.com) - B.com.f), ← hs (fun g => τ (g + _)) _ (Nat.mod_lt _ hd), Nat.mod_add_div]
  simp only [Bat.tape, eval_finsetSum, eval_mul, eval_C, hD]
  have val (i) (hi : i ∈ honest B.com) : (nth (fun t => (B.poly w i t).poly) (x / (#(honest B.com) - B.com.f))).eval 0 =
      if i ∈ A then sol (fun g => τ (g + (#(honest B.com) - B.com.f) * (x / (#(honest B.com) - B.com.f)))) i else 0 := by
    rw [Engine.nth_lt _ _ (by omega), Engine.Poly.eval_zero_poly, poly i hi, trim, if_neg (by dsimp only; omega)]
    simp [Committee.cut]
  rw [← sum_subset hA fun i hi hi' => by rw [val i hi, if_neg hi', mul_zero]]
  exact sum_congr rfl fun i hi => by rw [val i (hA hi), if_pos hi]

/-- The entry of member `j` for the sharing `K`, and the entries of all honest members. -/
def entry (k : Held p π) (K : Vec 5 Fq[X]) (j : Party p) : Held p π × Vec 5 Fq :=
  ({ k with party := j }, fun i => (K i).eval (k.record.com.point j))
def entries (k : Held p π) (K : Vec 5 Fq[X]) : List (Held p π × Vec 5 Fq) := (honest k.record.com).toList.map (entry k K)
/-- The record of the name stands, and the honest members of its committee hold the shares of `K` as the first entries under the name. -/
structure Holds (c : Cfg w Γ H E) (o : Option Digest) (k : Held p π) (K : Vec 5 Fq[X]) : Prop where
  seeded : Seeded w c.s.seeds c.b
  listed : Listed w c.s.seeds c.b o k.record
  purpose : k.purpose = w.purpose k.record
  committee : k.committee = w.record k.record
  low : ∀ i, (K i).natDegree ≤ k.record.com.f
  disk : ∃ l, l ++ entries k K <+: c.s.disk ∧ ∀ x ∈ l, x.1.name ≠ k.name
variable {c c' : Cfg w Γ H E} {o : Option Digest} {k : Held p π} {K : Vec 5 Fq[X]}
theorem Holds.mono {n T} (h : Holds c o k K) (a : After n T c c') (s : Seeded w c'.s.seeds c'.b) : Holds c' o k K :=
  ⟨s, h.listed.mono a.seeds a.book, h.purpose, h.committee, h.low, h.disk.imp fun _ x => ⟨x.1.trans a.disk, x.2⟩⟩
theorem Holds.find (h : Holds c o k K) {P : Held p π × Vec 5 Fq → Bool} (hP : ∀ x, P x → x.1.name = k.name) {j} (hj : j ∈ honest k.record.com)
    (e : P (entry k K j)) : ∃ i ∈ honest k.record.com, c.s.disk.find? P = some (entry k K i) := by
  obtain ⟨l, ⟨l', hl⟩, no⟩ := h.disk
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, List.mem_map.2 ⟨j, mem_toList.2 hj, rfl⟩, e⟩ : ((entries k K).find? P).isSome)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
  exact ⟨i, mem_toList.1 hi, by
    rw [← hl, List.find?_append, List.find?_append, List.find?_eq_none.2 fun x a b => no x a (hP x b), hx]; rfl⟩
theorem Holds.stored (h : Holds c o k K) {j} (hj : j ∈ honest k.record.com) : c.s.stored j k.name = some (entry k K j) := by
  obtain ⟨i, -, e⟩ := h.find (P := fun x => x.1.party = j ∧ x.1.name = k.name) (fun _ x => (of_decide_eq_true x).2) hj (by simp [entry])
  obtain rfl : i = j := by have := List.find?_some e; exact (of_decide_eq_true this).1
  exact e

/-- The task of key generation for a record. -/
def Scene.keygen (w : Scene p π) (R : Record p π) : Duty p π :=
  ⟨.keygen 0, w.hash (.task (.keygen 0) (w.record R) none none), R, w.purpose R, w.record R, R, (0, 0, 0), 0, R.com.Fit⟩
theorem enlists_keygen {σ disk} {R : Record p π} (hs : Seeded w σ b) (own : Listed w σ b o R) (h₁ : R.origin = 0) (h₂ : R.parent = 0) {i}
    (hi : i ∈ honest R.com) {a} (ha : (w.z.kem a).1 = R.keys i) : Enlists w σ disk b (w.keygen R) 0 i a := by
  obtain ⟨hm, hc⟩ := mem_honest.1 hi
  refine ⟨?_, by funext k; simp [loaded, Scene.keygen], own.seated⟩
  show Gives w b (enlist w.enc σ _ i (.keygen 0) R (w.links R)) _
  unfold enlist
  refine (gives_named R).bind (own.checks.bind ?_)
  rw [if_pos ⟨h₁, h₂, trivial⟩]
  refine ((gives_hash _).map rfl).bind (Gives.pure ?_)
  simp only [Option.bind_some, if_pos (And.intro own.ok hm), hs.slot_eq (own.drawn i hm hc) ha, Option.map_some, Scene.keygen]

attribute [local irreducible] Engine.rhoVec Engine.tVec Engine.rhoOf Engine.tOf in
/-- Key generation on a tape that gives `κ`: each honest member stores its share. -/
theorem makes_key (G : Γ.Good) (c : Cfg w Γ H E) (R : Record p π) {r X} (q : Quorum R.com X) (hs : Seeded w c.s.seeds c.b)
    (own : Listed w c.s.seeds c.b none R) (h₁ : R.origin = 0) (h₂ : R.parent = 0) (room : Room (.keygen 0) R.com R.com r 14488)
    (hl : c.s.procs.length + #(honest R.com) ≤ p.procs) (hd : c.s.disk = []) {τ o κ J} (tapes : Tapes w J R.com r τ)
    (hJ : ∀ M O, w.hash (.list (w.keygen R).task M O) ∈ J)
    (hκ : (keyPrepare fun i => τ (2944 + i)).run = (o, some κ)) (ho : (o.map List.length).sum ≤ 16 ^ 6) (h10 : o.length ≤ 10) :
    ∃ c' k K M O V, let sid := w.hash (.list (w.keygen R).task M O)
      After (63 * #(honest R.com)) {x | x.job = .keygen 0 ∧ x.sid = sid ∧ x.count = 0 ∧ ¬ x.breaks} c c' ∧ Holds c' none k K ∧ c'.s.seeds = c.s.seeds ∧
      c'.s.procs.length = c.s.procs.length + #(honest R.com) ∧ c'.s.disk = entries k K ∧ k.record = R ∧ k.root = k.name ∧
      k.fit = R.com.Fit ∧ k.name = w.hash (.name sid V (w.hash (.key k.rho k.t))) ∧ (k.rho, k.t) = (keyFinish E κ).run.2 ∧
      (fun i => (K i).eval 0) = κ.s1 := by
  obtain ⟨slot, c₀, a₀, ok, s₀, d₀, n₀, at₀⟩ := begin c (w.keygen R) q 0 hs own rfl (by simp) hl fun i hi a ha =>
    enlists_keygen hs own h₁ h₂ hi ha
  set B := w.whole (w.keygen R) c.s X none slot 0
  have hτ := tapes.2 B _ (hJ _ _) rfl (room.1 _) rfl ok
  have hg (U) : w.g (.coin (B.view w U)) = .of 1 := tapes.1 _
  have hn : 14488 ≤ B.size := room.2.trans_eq (congrArg (· * _) (room.1 _).symm)
  rw [← funext fun i : Fin _ => hτ (2944 + i.val) (lt_of_lt_of_le (by have := i.2; omega) hn)] at hκ
  obtain ⟨c₁, U, sd₁, y₁, d₁, h1, h2, -⟩ := to_lock G hg ok at₀ (d := keyPrepare fun i => (B.tape w (2944 + i)).eval 0)
    (rest := Engine.keyRest E) (if_pos hn) (by rw [hκ]; exact ho) (by rw [hκ]; exact h10)
  rw [hκ, Engine.keyRest_eq] at h1
  obtain ⟨c₂, sd₂, y₂, d₂, -⟩ := follow G hg [.echoed, .shown (Engine.rhoVec κ)] (ok.mono y₁.after.book) y₁.here
    (by rw [h1]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inr nofun⟩, trivial⟩) (by simp [Keyed.Witness.Simple])
    (.inl (by rw [h1]; exact ⟨nofun, fun _ _ _ _ e => (Plan.show.inj e).2.1.symm, trivial⟩)) (by simp)
  have h3 : (B.plan w Γ H E (U ++ [.echoed, .shown (Engine.rhoVec κ)])).1.map (eval 0) =
      .show (Engine.tVec E κ (Engine.rhoVec κ)) [] fun o' => .store (Engine.rhoOf (Engine.rhoVec κ)) (Engine.tOf o') κ.s1 := by
    rw [(plan_append U _).1, h1]; rfl
  generalize hc : (B.plan w Γ H E (U ++ [.echoed, .shown (Engine.rhoVec κ)])).1 = cc at h3
  obtain ⟨v, n, cc, rfl⟩ : ∃ v n c', cc = .show v n c' := by cases cc <;> first | exact ⟨_, _, _, rfl⟩ | cases h3
  simp only [Plan.map, Plan.show.injEq] at h3
  have h4 := congrFun h3.2.2 (v.map (eval 0))
  generalize he : cc (v.map (eval 0)) = d at h4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases h4
  simp only [Plan.map, Plan.store.injEq] at h4
  obtain ⟨c₃, sd₃, y₃, d₃⟩ := all_show G (ok.mono (y₁.trans y₂).after.book) y₂.here hc fun _ => .inl h3.2.1
  obtain ⟨j₀, -⟩ : (honest R.com).Nonempty := card_pos.1 (by have := q.quorum; have := own.ok.2.1; omega)
  let V := B.view w (U ++ [.echoed, .shown (Engine.rhoVec κ)] ++ [.shown (v.map (eval 0))])
  let name := w.hash (.name (B.sid w) V (w.hash (.key rho t)))
  let k : Held p π := ⟨j₀, name, rho, t, R, w.purpose R, w.record R, name, R.com.Fit⟩
  replace d₃ : c₃.s.disk = entries k s1 := by
    simp only [d₃, he, d₂, d₁, d₀, hd, List.nil_append, Plan.map, Bat.stores]
    exact List.map_eq_flatMap.symm
  have y := (y₁.trans y₂).trans y₃
  have all := a₀.trans y.after
  have low := plan_low (H := H) (E := E) G ok (U ++ [.echoed, .shown (Engine.rhoVec κ)])
  rw [hc] at low
  refine ⟨c₃, k, s1, _, _, V, all.mono (by change 3 * #B.D + (2 * #B.D * 27 + 2 * #B.D * 2 + 2 * #B.D) ≤ 63 * #B.D; omega) ?_,
    ⟨(y.seeds.trans s₀).symm ▸ hs.mono all.book, own.mono all.seeds all.book, rfl, rfl, (he ▸ low.2 _ : (Plan.store rho t s1).Low _),
      [], d₃ ▸ List.prefix_refl _, nofun⟩, y.seeds.trans s₀, y.count.trans n₀, d₃, rfl, rfl, rfl, rfl, ?_, h4.2.2⟩
  · rintro _ ⟨_, _, rfl | ⟨_, _, _, ⟨⟩⟩, rfl⟩; exact ⟨rfl, rfl, rfl, fun x => nomatch x.1⟩
  · rw [Engine.keyFinish_eq]
    show (rho, t) = _
    rw [h4.1, h4.2.1, h3.1]
    exact (Keyed.Witness.key_run (Engine.rhoVec κ) (fun o o' => (Engine.rhoOf o, Engine.tOf o')) (Engine.tVec E κ)).symm
end Gyre.Records.Typed.Witness
