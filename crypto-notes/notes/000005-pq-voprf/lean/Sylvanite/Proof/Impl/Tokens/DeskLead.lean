import Sylvanite.Spec.Tokens.DeskLead
import Sylvanite.Proof.Impl.Tokens.DeskFactsBase
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-! The lead of the clock in the ideal client. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind}

theorem mem_finite : Finite Mem :=
  Finite.of_injective (fun m : Mem => (m.lead, m.tried, m.kept, m.purse, m.lease)) (by
    rintro ⟨⟩ ⟨⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; rfl)

theorem startReads : StartReads P := by
  intro j c field u n n' e d
  simp only [Due] at d
  simp only [Job.start, e, d]

theorem add_div_mod {t δ : ℕ} (h : t % P + δ < P) : (t + δ) / P = t / P ∧ (t + δ) % P = t % P + δ := by
  have p : 0 < P := by omega
  have e : t + δ = t % P + δ + P * (t / P) := by have := Nat.mod_add_div t P; omega
  rw [e, Nat.add_mul_div_left _ _ p, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  simp

/-- Off a gate: due at all clocks, in the period of the time, or at none. -/
theorem gate_cases (hP : 86400 ≤ P) {t} (g : ¬ Gate D P t) :
    (∀ δ, δ ≤ D + 300 → δ ≤ 3300 → ¬ Due P (t + δ)) ∨ ∀ δ, δ ≤ D + 300 → Due P (t + δ) ∧ (t + δ) / P = t / P := by
  simp only [Gate, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or, not_and, not_le] at g
  have lt := Nat.mod_lt t (show 0 < P by omega)
  by_cases a : 3600 ≤ t % P ∧ t % P < P - 7200
  · refine .inr fun δ h => ?_
    have := add_div_mod (P := P) (t := t) (δ := δ) (by omega)
    exact ⟨by unfold Due; omega, this.1⟩
  refine .inl fun δ h h' => ?_
  unfold Due
  by_cases b : t % P + δ < P
  · have := add_div_mod b; omega
  · have : (t + δ) % P = t % P + δ - P := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem startBlind (hP : 86400 ≤ P) : StartBlind D P := by
  intro j c field u t a a' jit h h' hj t₀ g
  have := a.isLt
  have := a'.isLt
  by_cases o : j.op = 0#u8
  · have := t₀ o
    simp only [Turn, not_or, not_lt, not_le] at this
    simp only [Job.start, if_pos o, add_assoc, (add_div_mod (P := P) (t := t) (δ := a + jit) (by omega)).1,
      (add_div_mod (P := P) (t := t) (δ := a' + jit) (by omega)).1]
  by_cases o' : j.op = 3#u8
  · simp only [Job.start, if_neg o, if_pos o']
  rw [add_assoc, add_assoc]
  rcases gate_cases hP (g o o') with z | z
  · have x := z (a + jit) (by omega) (by omega)
    have y := z (a' + jit) (by omega) (by omega)
    simp only [Due] at x y
    simp only [Job.start, if_neg o, if_neg o', if_pos x, if_pos y]
  · have x := z (a + jit) (by omega)
    have y := z (a' + jit) (by omega)
    exact startReads _ _ _ _ _ _ (x.2.trans y.2.symm) (iff_of_true x.1 y.1)

theorem opens_eq {c : accept.Config} (h : 86400 ≤ c.period.val) (n now : U64) (hn : n.val < 2 ^ 63) :
    desk.opens c n now = .ok (decide ((3600 ≤ n.val % c.period.val ∧ n.val % c.period.val < c.period.val - 10800) ∧ now.val ≤ n.val + 3600)) := by
  have k (u p : ℕ) : u + 3600 < p - 7200 ↔ u < p - 10800 := by rw [Nat.lt_sub_iff_add_lt, Nat.lt_sub_iff_add_lt, Nat.add_assoc]
  have s := sat n 3600#u64
  unfold desk.opens
  simp only [nums, lift, bind_tc_ok]
  generalize core.num.U64.saturating_add n 3600#u64 = e at *
  have s : e.val = n.val + 3600 := s.trans (min_eq_left (by change n.val + 3600 ≤ _; omega))
  obtain ⟨x, ex, hx⟩ := WP.spec_imp_exists (due_spec h n)
  obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists (due_spec h e)
  rw [ex, bind_tc_ok]
  cases x
  · rw [if_neg nofun, decide_eq_false fun z => Bool.false_ne_true (hx.2 ⟨z.1.1, z.1.2.trans_le (Nat.sub_le_sub_left (by decide) _)⟩)]
  have hx := hx.1 rfl
  rw [s, (add_div_mod (by omega)).2] at hy
  rw [if_pos rfl, ey, bind_tc_ok]
  cases y
  · rw [if_neg nofun, decide_eq_false fun z => Bool.false_ne_true (hy.2 ⟨Nat.le_add_left .., (k _ _).2 z.1.2⟩)]
  · rw [if_pos rfl]
    exact congrArg _ (decide_eq_decide.2 (by rw [UScalar.le_equiv, s, and_iff_right (And.intro hx.1 ((k _ _).1 (hy.1 rfl).2))]))

theorem opensBlind (hP : 86400 ≤ P) : OpensBlind D P := by
  rintro c t a a' jit n n' u u' rfl h h' hj ht e e' d g
  have := a.isLt
  have := a'.isLt
  refine ⟨_, opens_eq hP n u (by omega), (opens_eq hP n' u' (by omega)).trans (congrArg _ (decide_eq_decide.2 (and_congr ?_ (by omega))))⟩
  simp only [Gate, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or, not_and, not_le] at g
  generalize c.period.val = P at *
  have lt := Nat.mod_lt t (show 0 < P by omega)
  have m (δ) (hδ : δ ≤ 3300) : (t + δ) % P = t % P + δ ∧ t % P + δ < P ∨ (t + δ) % P + P = t % P + δ := by
    by_cases b : t % P + δ < P
    · exact .inl ⟨(add_div_mod b).2, b⟩
    · right; rw [← Nat.mod_add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have := m (a + jit) (by omega)
  have := m (a' + jit) (by omega)
  rw [e, e', add_assoc, add_assoc]
  omega

theorem level_write (m : Mem) (j : Job) (t b) (a) : ({ m with lead := a } : Mem).write P j t b = { m.write P j t b with lead := a } := by
  unfold Mem.write; split <;> rfl

theorem level_effect (s : Ideal Λ) (h j c m f b p) :
    (s.level.effect P k h j (c, { m with lead := 0 }) f b p).level = (s.effect P k h j (c, m) f b p).level := by
  simp only [Ideal.effect, Ideal.level]
  congr 1
  funext n
  by_cases e : n = j.owner
  · subst e; simp only [update_self, Option.map_some, level_write]; split <;> rfl
  · simp only [update_of_ne e, Option.map_map]; rfl

theorem level_issue {s s' : Ideal Λ} (e : s.level = s'.level) (ref) : (s.issue P k ref).level = (s'.issue P k ref).level := by
  have f (s : Ideal Λ) : (s.issue P k ref).level = s.level.issue P k ref := by
    unfold Ideal.issue
    by_cases z : Selects P k s.now.2 (era P s.now.1) ref ∧ s.issued (era P s.now.1 + 1) = none
    · erw [if_pos z, if_pos z]; simp only [Ideal.level, Option.map_map]; rfl
    · erw [if_neg z, if_neg z]
  rw [f, f, e]

theorem level_level (s : Ideal Λ) : s.level.level = s.level := by simp only [Ideal.level, Option.map_map]; rfl

theorem goBlind : GoBlind F l D P k := by
  intro Q R M G RG Y s s' σ h x e
  have one (s : Ideal Λ) : (fun o => (o.1, o.2.1.level, o.2.2)) <$> ideal F l D P k Y (.go h x) (s, σ) =
      (fun o => (o.1, o.2.1.level, o.2.2)) <$> ideal F l D P k Y (.go h x) (s.level, σ) := by
    rcases a : s.jobs h with _ | j
    · have a' : s.level.jobs h = none := a
      simp only [ideal, a, a', Option.bind_none, map_pure, level_level]
    have a' : s.level.jobs h = some j := a
    rcases b : s.clients j.owner with _ | ⟨c, m⟩
    · have b' : s.level.clients j.owner = none := by simp [Ideal.level, b]
      simp only [ideal, a, a', b, b', Option.bind_some, Option.map_none, map_pure, level_level]
    have b' : s.level.clients j.owner = some (c, { m with lead := 0 }) := by simp [Ideal.level, b]
    refine ((go_bis σ a a' b b' rfl rfl rfl rfl fun _ => rfl).map ?_).eq
    rintro ⟨o, u, τ⟩ ⟨_, u', _⟩ z
    dsimp only [Went] at z
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, p', key, -, rfl, rfl⟩⟩ := z
    · simp only [level_level]
    · simp only [Ideal.set, Ideal.level, Option.map_map]; rfl
    · have := (level_effect (P := P) (k := k) s h j c m x.fault (bit P m j s.now.1 x.jitter) p').symm
      refine congrArg (fun y => (o, y, τ)) ?_
      simp only [Ideal.fin]
      split
      · cases key
        exacts [this, level_issue this _]
      · exact this
  rw [one s, one s', e]

theorem leadShows (hP : 86400 ≤ P) : LeadShows P := by
  have a : (P - 1) / P = 0 := Nat.div_eq_of_lt (by omega)
  have b : (P - 1 + 1) / P = 1 := by rw [Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
  have c : (P - 1) % P = P - 1 := Nat.mod_eq_of_lt (by omega)
  have d : 3599 % P = 3599 := Nat.mod_eq_of_lt (by omega)
  have e : (3599 + 1) % P = 3600 := Nat.mod_eq_of_lt (by omega)
  refine ⟨fun j cf field u o => ?_, fun j cf field u o n => ?_, ?_⟩
  · simp only [Job.start, if_pos o, a, b]
    split
    · nofun
    split
    · nofun
    · exact fun _ => ⟨rfl, rfl, .inr (by omega)⟩
  · have o₀ : j.op ≠ 0#u8 := by rw [o]; decide
    have o₃ : j.op ≠ 3#u8 := by rw [o]; decide
    have f : (P - 7201) % P = P - 7201 := Nat.mod_eq_of_lt (by omega)
    have g : (P - 7201 + 1) % P = P - 7200 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Job.start, if_neg o₀, if_neg o₃, n, d, e, f, g]
    refine ⟨⟨by simp, ?_, 3600, by simp, by omega, by omega⟩, ?_, by simp, P - 7200, by simp, by omega, by omega⟩
    all_goals
      rw [if_neg (by simp), if_neg (by omega)]
      split <;> nofun
  · rintro cf x y rfl lt hx hy
    have f : (cf.period.val - 10801) % cf.period.val = cf.period.val - 10801 := Nat.mod_eq_of_lt (by omega)
    have g : (cf.period.val - 10801 + 1) % cf.period.val = cf.period.val - 10800 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [opens_eq hP x x (by omega), opens_eq hP y y (by omega), hx, hy, f, g]
    exact ⟨congrArg _ (decide_eq_true (by omega)), congrArg _ (decide_eq_false (by omega)), cf.period.val - 10800, by simp, by omega, by omega⟩

end Sylvanite.Tok.Desk
