import Sylvanite.Proof.Impl.Tokens.DeskFactsPurse
/-! The objects in the two worlds of `exchanged`, and the effect of a step. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
variable {Λ : Keys.Lists} {D P : ℕ} {k : Kind}

def Name.addr (x : Name) (op : U8) : ℕ := if op = 0#u8 then x.now else x.rest

def Phase.op : Phase → U8
  | .look | .take => 0#u8
  | .bar | .read | .clear => 3#u8
  | _ => 1#u8

structure Couple (P : ℕ) (x : Name) (n : ℕ) (op : U8) (T : Finset ℕ) (h t : ℕ) (j j' : Job) : Prop where
  same : j' = { j with owner := x.addr op, fresh := j'.fresh }
  owner : j.owner = n
  is : j.op = op
  ops : op = 0#u8 ∨ op = 1#u8 ∨ op = 3#u8
  kind : j.phase ≠ .idle → j.phase.op = op ∧ j.used
  fresh : j.phase ≠ .idle → (op = 1#u8 → t ≤ j.began + 3600) → ∀ r, (op = 0#u8 → r = .wallet) → j'.fresh r = j.fresh r
  timed : op = 1#u8 → j.phase ≠ .idle → ∃ e, j.shelf = (e + 1) % 3 ∧ e * P + 300 ≤ t ∧ j.began + 7200 < (e + 1) * P
  veiled : x.veiled → op ≠ 3#u8 ∧ (op = 0#u8 → (j.phase ≠ .idle → j.shelf = era P t % 3) ∧ (j.used = false ∨ j.phase ≠ .idle → h ∈ T))

theorem era_eq {e t : ℕ} (a : e * P + 300 ≤ t) (b : t < (e + 1) * P + 300) : era P t = e :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

theorem Couple.shelf {x n T h t j j'} (p : Couple P x n 1#u8 T h t j j') (a : j.phase ≠ .idle) (b : t ≤ j.began + 3600) :
    j.shelf = (era P t + 1) % 3 := by
  obtain ⟨e, s, u, v⟩ := p.timed rfl a
  rw [era_eq u (by omega), s]

structure Tie (D P : ℕ) (N : ℕ → Name) (tabs : ℕ → Option (ℕ × ℕ × U8)) (T : ℕ → Finset ℕ) (s s' : Ideal Λ) : Prop where
  now : s'.now = s.now
  issued : s'.issued = s.issued
  newest : s'.newest = s.newest
  folk : Folks D N (fun n => (N n).left + (T n).card) s.clients s'.clients
  top : ∀ n, (N n).veiled = false → (N n).left = ⊤
  dom : ∀ h, s'.jobs h = none ↔ s.jobs h = none
  age : ∀ h n a op, tabs h = some (n, a, op) → a ≤ (N n).age (op = 1#u8) ∧ s.jobs h ≠ none
  live : ∀ h n op, tabs h = some (n, (N n).age (op = 1#u8), op) →
    ∃ j j', s.jobs h = some j ∧ s'.jobs h = some j' ∧ Couple P (N n) n op (T n) h s.now.1 j j'

variable {N : ℕ → Name} {tabs : ℕ → Option (ℕ × ℕ × U8)} {T T' : ℕ → Finset ℕ} {s s' : Ideal Λ} {h n : ℕ} {op : U8} {j j' u u' : Job}

theorem Tie.issue (x : Tie D P N tabs T s s') (ref) : Tie D P N tabs T (s.issue P k ref) (s'.issue P k ref) := by
  simp only [Ideal.issue, x.now, x.issued, x.newest]
  by_cases c : Selects P k s.now.2 (era P s.now.1) ref ∧ s.issued (era P s.now.1 + 1) = none
  · rw [if_pos c, if_pos (by rw [x.now, x.issued]; exact c)]
    exact ⟨rfl, rfl, rfl, x.folk.map (fun m => { m with kept := m.kept ∧ s.newest = ref }) (fun _ => rfl)
      (fun m m' e => by simp only [Mem.rest, Prod.mk.injEq] at e ⊢; simp [e]) fun _ => rfl, x.top, x.dom, x.age, x.live⟩
  · rw [if_neg c, if_neg (by rw [x.now, x.issued]; exact c)]; exact x

/-- Object `h` is replaced, and the others are mapped. -/
theorem Tie.jobs (x : Tie D P N tabs T s s') (lv : tabs h = some (n, (N n).age (op = 1#u8), op)) {a a' : Folk} {f f' : Job → Job}
    (fo : Folks D N (fun n => (N n).left + (T' n).card) a a') (p : Couple P (N n) n op (T' n) h s.now.1 u u')
    (o : ∀ g m o i i', g ≠ h → tabs g = some (m, (N m).age (o = 1#u8), o) → Couple P (N m) m o (T m) g s.now.1 i i' →
      Couple P (N m) m o (T' m) g s.now.1 (f i) (f' i')) :
    Tie D P N tabs T' { s with clients := a, jobs := update (fun x => (s.jobs x).map f) h (some u) }
      { s' with clients := a', jobs := update (fun x => (s'.jobs x).map f') h (some u') } := by
  refine ⟨x.now, x.issued, x.newest, fo, x.top, fun g => ?_, fun g m b o e => ⟨(x.age g m b o e).1, ?_⟩, fun g m q e => ?_⟩
  · by_cases c : g = h <;> simp [c, x.dom]
  · by_cases c : g = h <;> simp [c, (x.age g m b o e).2]
  · by_cases c : g = h
    · subst c
      obtain ⟨rfl, -, rfl⟩ : m = n ∧ _ ∧ q = op := by simpa only [Option.some.injEq, Prod.mk.injEq] using e.symm.trans lv
      exact ⟨u, u', by simp, by simp, p⟩
    · obtain ⟨i, i', y, y', z⟩ := x.live g m q e
      exact ⟨f i, f' i', by simp [c, y], by simp [c, y'], o g m q i i' c e z⟩

theorem Tie.set (x : Tie D P N tabs T s s') (lv : tabs h = some (n, (N n).age (op = 1#u8), op))
    (p : Couple P (N n) n op (T n) h s.now.1 u u') : Tie D P N tabs T (s.set h u) (s'.set h u') := by
  simpa [Ideal.set] using x.jobs lv (f := id) (f' := id) x.folk p fun _ _ _ _ _ _ _ z => z

theorem Couple.idle {x t} {T : Finset ℕ} (p : Couple P x n op T h t j j') : Couple P x n op T h t { j with phase := .idle } { j' with phase := .idle } :=
  ⟨by rw [p.same], p.owner, p.is, p.ops, nofun, nofun, nofun, fun v => ⟨(p.veiled v).1, fun o => ⟨nofun, fun z =>
    ((p.veiled v).2 o).2 (z.imp id (absurd rfl))⟩⟩⟩

theorem follows_op {p p' : Phase} {a b} (y : Follows p p' a b) (z : p' ≠ .idle) : p'.op = p.op ∧ p ≠ .take := by
  rcases y with y | y
  · exact (z y).elim
  cases p
  case look | bar | read => obtain ⟨-, rfl⟩ := y; exact ⟨rfl, nofun⟩
  case idle | take | clear => exact y.elim
  all_goals
    obtain y | ⟨y, -⟩ := y
    · exact (z y).elim
    · cases p' <;> first | exact ⟨rfl, nofun⟩ | exact absurd y (by decide)

/-- Who meets whose writes is the same in both worlds. -/
theorem meets (x : Tie D P N tabs T s s') {m o g i i' r} (p : Couple P (N n) n op (T n) h s.now.1 j j') (q : Couple P (N m) m o (T m) g s.now.1 i i')
    (a : j.phase ≠ .idle) (b : op = 1#u8 → s.now.1 ≤ j.began + 3600) (a' : i.phase ≠ .idle) (b' : o = 1#u8 → s.now.1 ≤ i.began + 3600)
    (c : o = 0#u8 → r = .wallet) (w : j.phase.writes = some r) (sh : r = .wallet → i.shelf = j.shelf) :
    (N m).addr o = (N n).addr op ↔ m = n := by
  have π {a b} : (N a).now = (N b).now ↔ a = b := x.folk.π.eq_iff
  have ρ {a b} : (N a).rest = (N b).rest ↔ a = b := x.folk.ρ.eq_iff
  have pl a (v : ¬ (N a).veiled) := (x.folk.plain a (by simpa using v)).1
  unfold Name.addr
  by_cases e : op = 0#u8 <;> by_cases e' : o = 0#u8 <;> simp only [e, e', if_true, if_false, π, ρ]
  · by_cases v : (N n).veiled
    swap; · rw [pl n v, ρ]
    have r0 : r = .wallet := by
      have := (p.kind a).1.trans e
      revert this w; cases j.phase <;> simp [Phase.op, Phase.writes, eq_comm]
    have s₁ := ((p.veiled v).2 e).1 a
    by_cases v' : (N m).veiled
    · obtain rfl : o = 1#u8 := by have := q.ops; have := (q.veiled v').1; tauto
      have := q.shelf a' (b' rfl); have := sh r0; omega
    · rw [← pl m v', π]
  · by_cases v : (N m).veiled
    swap; · rw [pl m v, ρ]
    have s₁ := ((q.veiled v).2 e').1 a'
    by_cases v' : (N n).veiled
    · obtain rfl : op = 1#u8 := by have := p.ops; have := (p.veiled v').1; tauto
      have := p.shelf a (b rfl); have := sh (c e'); omega
    · rw [← pl n v', π]

theorem cast_min (a b : ℕ) : min (a : ℕ∞) b = (min a b : ℕ) := (Nat.mono_cast (α := ℕ∞)).map_min.symm

theorem min_pred {a a' : ℕ} {b : ℕ∞} (h : min (a' : ℕ∞) (b + 1) = min (a : ℕ∞) (b + 1)) :
    min ((a' - 1 : ℕ) : ℕ∞) b = min ((a - 1 : ℕ) : ℕ∞) b := by
  cases b with
  | top => simp at h ⊢; rw [h]
  | coe b => simp only [← Nat.cast_succ, cast_min, Nat.cast_inj] at h ⊢; omega

theorem min_zero {a a' : ℕ} {b : ℕ∞} (h : min (a' : ℕ∞) (b + 1) = min (a : ℕ∞) (b + 1)) : a' = 0 ↔ a = 0 := by
  cases b with
  | top => simp at h ⊢; rw [h]
  | coe b => simp only [← Nat.cast_succ, cast_min, Nat.cast_inj] at h ⊢; omega

end Sylvanite.Tok.Desk
