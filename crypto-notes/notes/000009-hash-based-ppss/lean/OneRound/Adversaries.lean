import OneRound.Dichotomy

/-! The two adversaries: one guesses the password, the other tests two passwords. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} {Server D K : Type} [Fintype Server]

namespace Protocol

variable {P : Protocol Y Server D K} {M : Finset Server}

theorem Adversary.Queries.mono {A : P.Adversary M} {m n : ℕ} (h : A.Queries m) (hmn : m ≤ n) : A.Queries n :=
  let ⟨a, b, hab, h⟩ := h
  ⟨a, b, hab.trans hmn, h⟩

theorem Adversary.recoveries_le_one (A : P.Adversary M) : A.recoveries ≤ 1 := by
  unfold recoveries
  split <;> omega

theorem Adversary.advantage_le_one [Fintype X] [∀ x, Fintype (Y x)] [Fintype D] [Fintype K] (A : P.Adversary M) :
    A.advantage ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (Pr_nonneg _) (Pr_le_one _) (Pr_nonneg _) (Pr_le_one _)

variable (P M) in
/-- An attack that does not see the challenge and ends with two candidate keys. -/
structure Finder where
  Mem : Type
  send : P.Pub → (M → P.State) → (M → P.Msg) → Alg Y ((↥Mᶜ → P.Msg) × Mem)
  keys : Mem → (↥Mᶜ → P.Reply) → Alg Y (Bool → Option K)

namespace Finder

variable (F : P.Finder M)

/-- The candidate keys in a run. -/
def result (pw : D) : P.World → Bool → Option K
  | (O, rs, rc, r) =>
    let u := (P.setup pw rs).run O
    let s := (F.send u.2.1 (fun k => u.2.2 k) fun k => ((P.first pw u.2.1 rc).run O).1 k).run O
    (F.keys s.2 fun k => (P.serve k (u.2.2 k) (s.1 k) (r k)).run O).run O

/-- The key of the set-up is among the candidates. -/
def Finds (w : D × P.World) : Prop := ∃ d, F.result w.1 w.2 d = some ((P.setup w.1 w.2.2.1).run w.2.1).1

/-- Outputs 1 if the challenge is among the candidates. -/
noncomputable def adversary : P.Adversary M where
  Mem := K × F.Mem
  send key pub st m := (F.send pub st m).bind fun s => .ret (s.1, key, s.2)
  guess mem replies := (F.keys mem.2 replies).bind fun l => .ret (decide (∃ d, l d = some mem.1))

theorem adversary_queries {a b : ℕ} (ha : ∀ pub st m, (F.send pub st m).Queries a)
    (hb : ∀ mem r, (F.keys mem r).Queries b) : F.adversary.Queries (a + b) :=
  ⟨a, b, le_rfl, fun _ _ _ _ => (ha ..).map _, fun _ _ => (hb ..).map _⟩

theorem adversary_recoveries (h : ∀ pub st m m', F.send pub st m = F.send pub st m') : F.adversary.recoveries = 0 :=
  ite_eq_left fun _ pub st m m' => by simp only [adversary, h pub st m m']

theorem accepts_iff (real : Bool) (w : D × K × P.World) : F.adversary.Accepts real w ↔
    ∃ d, F.result w.1 w.2.2 d = some (if real then ((P.setup w.1 w.2.2.2.1).run w.2.2.1).1 else w.2.1) := by
  simp [Adversary.Accepts, adversary, result, Alg.run]

/-- The real challenge is accepted when the key is found, and a random one when it hits a candidate. -/
theorem le_advantage [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype D] [Nonempty D] [Fintype K]
    [Nonempty K] : Pr F.Finds - 2 / Fintype.card K ≤ F.adversary.advantage := by
  let e : D × K × P.World ≃ (D × P.World) × K :=
    ⟨fun w => ((w.1, w.2.2), w.2.1), fun w => (w.1.1, w.2, w.1.2), fun _ => rfl, fun _ => rfl⟩
  have real : Pr (F.adversary.Accepts true) = Pr F.Finds := by
    rw [← Pr_marginal e]
    exact congrArg Pr (funext fun w => propext (F.accepts_iff true w))
  have random : Pr (F.adversary.Accepts false) ≤ 2 / Fintype.card K := by
    rw [← Pr_equiv e.symm, Pr_prod]
    refine expect_le univ_nonempty fun w _ => ?_
    simp only [accepts_iff]
    exact (Pr_mem_le (F.result w.1 w.2)).trans_eq (by simp)
  exact le_trans (by linarith) (le_abs_self _)

end Finder

variable (P) (S : Finset Server)

/-- Corrupts `S`, runs the client on its guess of the password, and plays the servers of `S`. -/
noncomputable def guesser (A : P.Pub → (S → P.Msg) → Alg Y D) (c : P.Coins × (S → P.Coins)) : P.Finder S where
  Mem := (S → P.State) × (Server → P.Msg) × P.Mem
  send pub st m := (A pub m).bind fun pw => (P.first pw pub c.1).bind fun v => .ret (fun k => v.1 k, st, v)
  keys mem r₂ := (P.serveAll S mem.1 (fun k => mem.2.1 k) c.2).bind fun r₁ =>
    (P.finish mem.2.2 ((halves S _).symm (r₁, r₂))).bind fun key => .ret fun _ => key

/-- Corrupts the complement of `S`, sends the first move on `b`, and tests the passwords `a` and `b`. -/
noncomputable def tester (a b : D)
    (cand : D → P.Pub → (↥Sᶜ → P.State) → P.Coins → (S → P.Reply) → Oracle Y → (↥Sᶜ → P.Coins) → Alg Y (Option K))
    (c : P.Coins × Oracle Y × (↥Sᶜ → P.Coins)) : P.Finder Sᶜ where
  Mem := P.Pub × (↥Sᶜ → P.State)
  send pub st _ := (P.first b pub c.1).bind fun v => .ret (fun k => v.1 k, pub, st)
  keys mem r := .pi fun β => cand (if β then a else b) mem.1 mem.2 c.1 (fun k => r ⟨k, by simp⟩) c.2.1 c.2.2

variable {P}

/-- A right guess turns the attack into an honest recovery. -/
theorem guesser_finds {A : P.Pub → (S → P.Msg) → Alg Y D} {c c₁ pw O rs rc r}
    (right : (P.split S).observe A pw (O, rs, rc) = pw)
    (recovers : (P.split S).Recovers pw (O, rs, c, c₁, fun k => r k)) :
    (P.guesser S A (c, c₁)).Finds (pw, O, rs, rc, r) := by
  refine ⟨true, ?_⟩
  simp only [Split.observe, Split.Recovers, split, Alg.run_bind, serveAll, Alg.run_pi] at right recovers
  simpa only [Finder.result, guesser, Alg.run_bind, Alg.run, serveAll, Alg.run_pi, right] using recovers

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype D]

theorem Pr_tester {a b : D} (hab : a ≠ b) (cand) :
    (Pr ((P.split S).Finds (cand a) a b) + Pr ((P.split S).Finds (cand b) b b)) / Fintype.card D ≤
      𝔼 c, Pr (P.tester S a b cand c).Finds := by
  let h := halves S P.Coins
  let e : (P.Coins × Oracle Y × (↥Sᶜ → P.Coins)) × D × P.World ≃
      (D × (P.Coins × Oracle Y × (↥Sᶜ → P.Coins)) × Oracle Y × P.Coins × (S → P.Coins)) × P.Coins × (↥Sᶜ → P.Coins) :=
    ⟨fun (c, a, O, rs, rc, r) => ((a, c, O, rs, (h r).1), rc, (h r).2),
      fun ((a, c, O, rs, r₁), rc, r₂) => (c, a, O, rs, rc, h.symm (r₁, r₂)), fun _ => by simp, fun _ => by simp⟩
  rw [← sum_pair (f := fun x => Pr ((P.split S).Finds (cand x) x b)) hab,
    ← Pr_and_mem {a, b} fun w => (P.split S).Finds (cand w.1) w.1 b w.2, ← Pr_marginal e,
    ← Pr_prod fun w : _ × _ => (P.tester S a b cand w.1).Finds w.2]
  refine Pr_mono fun ⟨c, pw, O, rs, rc, r⟩ ⟨mem, finds⟩ => ⟨decide (pw = a), ?_⟩
  have pick : (if pw = a then a else b) = pw := by
    change pw ∈ ({a, b} : Finset D) at mem
    grind
  simp only [Split.Finds, split, serveAll, Alg.run_pi] at finds
  simp only [Finder.result, tester, Alg.run_bind, Alg.run, Alg.run_pi, decide_eq_true_eq, pick]
  exact finds

variable [∀ x, Nonempty (Y x)] [Nonempty D]

theorem Pr_guesser (A : P.Pub → (S → P.Msg) → Alg Y D) {π : ℝ} (hπ : ∀ pw, π ≤ Pr (P.Recovers pw)) :
    Pr (fun w : D × _ => (P.split S).observe A w.1 w.2 = w.1) - (1 - π) ≤ 𝔼 c, Pr (P.guesser S A c).Finds := by
  let h := halves S P.Coins
  let Ω := (P.Coins × (S → P.Coins)) × D × P.World
  let seen : Ω ≃ (D × Oracle Y × P.Coins × P.Coins) × (P.Coins × (S → P.Coins)) × (Server → P.Coins) :=
    ⟨fun (c, pw, O, rs, rc, r) => ((pw, O, rs, rc), c, r), fun ((pw, O, rs, rc), c, r) => (c, pw, O, rs, rc, r),
      fun _ => rfl, fun _ => rfl⟩
  let played : Ω ≃ (D × Oracle Y × P.Coins × P.Coins × (S → P.Coins) × (↥Sᶜ → P.Coins)) × P.Coins × (S → P.Coins) :=
    ⟨fun ((c, c₁), pw, O, rs, rc, r) => ((pw, O, rs, c, c₁, (h r).2), rc, (h r).1),
      fun ((pw, O, rs, c, c₁, r₂), rc, r₁) => ((c, c₁), pw, O, rs, rc, h.symm (r₁, r₂)),
      fun ((_, _), _, _, _, _, _) => by simp, fun _ => by simp⟩
  have recovers : π ≤ Pr fun ω => (P.split S).Recovers (played ω).1.1 (played ω).1.2 := by
    rw [Pr_marginal played fun w => (P.split S).Recovers w.1 w.2, Pr_prod]
    exact le_expect univ_nonempty fun pw _ => (hπ pw).trans_eq (Pr_split_recovers S pw).symm
  have finds := Pr_mono (p := fun ω => (P.split S).observe A (seen ω).1.1 (seen ω).1.2 = (seen ω).1.1)
    (p' := fun ω => (P.guesser S A ω.1).Finds ω.2 ∨ ¬ (P.split S).Recovers (played ω).1.1 (played ω).1.2)
    fun _ right => or_iff_not_imp_right.2 fun h => guesser_finds S right (not_not.1 h)
  rw [← Pr_marginal seen, ← Pr_prod fun ω : Ω => (P.guesser S A ω.1).Finds ω.2]
  linarith [finds.trans (Pr_or ..), Pr_not fun ω => (P.split S).Recovers (played ω).1.1 (played ω).1.2]

variable [Fintype K] [Nonempty K] {q n : ℕ} {p π : ℝ} (hq : P.Queries q)
include hq

theorem exists_of_guessable {blind : Prop} (hπ : ∀ pw, π ≤ Pr (P.Recovers pw)) (h : (P.split S).Guessable blind n p) :
    ∃ A : P.Adversary S, A.Queries (n + q + (q + q)) ∧ (blind → A.recoveries = 0) ∧
      p - (1 - π) - 2 / Fintype.card K ≤ A.advantage := by
  obtain ⟨A, hA, hp⟩ := h
  obtain ⟨c, hc⟩ := (exists_ge_expect _).imp fun _ => (Pr_guesser S A hπ).trans
  refine ⟨(P.guesser S A c).adversary, Finder.adversary_queries _
    (fun _ _ _ => (hA.1 ..).bind fun _ => ((hq.split S).first ..).map _)
    fun _ _ => (hq.serveAll ..).bind fun _ => (hq.finish ..).map _,
    fun hb => Finder.adversary_recoveries _ fun pub _ m m' => by simp only [guesser, hA.2 hb pub m m'], ?_⟩
  linarith [(P.guesser S A c).le_advantage]

theorem exists_of_testable (h : (P.split S).Testable n p) :
    ∃ A : P.Adversary Sᶜ, A.Queries (q + 2 * n) ∧ A.recoveries = 0 ∧
      p - 2 / Fintype.card K ≤ A.advantage := by
  obtain ⟨a, b, hab, cand, hcand, hp⟩ := h
  obtain ⟨c, hc⟩ := (exists_ge_expect _).imp fun _ => (Pr_tester S hab cand).trans
  refine ⟨(P.tester S a b cand c).adversary, Finder.adversary_queries _ (fun _ _ _ => ((hq.split S).first ..).map _)
    fun _ _ => (Alg.Queries.pi fun _ => hcand ..).mono (by simp),
    Finder.adversary_recoveries _ fun _ _ _ _ => rfl, ?_⟩
  linarith [(P.tester S a b cand c).le_advantage]

end Protocol
end OneRound
