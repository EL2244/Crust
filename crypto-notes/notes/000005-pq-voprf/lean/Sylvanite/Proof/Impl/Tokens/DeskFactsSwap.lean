import Sylvanite.Proof.Impl.Tokens.DeskFactsGo
import Sylvanite.Proof.Impl.Tokens.DeskLead
/-!
Lemmas for the two worlds of `exchanged`: starting jobs, changing names as time passes, and swapping the visits of two
names.
-/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind} {N N' : ℕ → Name} {tabs : ℕ → Option (ℕ × ℕ × U8)}
  {T : ℕ → Finset ℕ} {s s' : Ideal Λ} {h n : ℕ} {op : U8} {j j' : Job}

theorem due_era (hP : 86400 ≤ P) {t δ : ℕ} (h : δ ≤ 3300) (a : 3600 ≤ (t + δ) % P) (b : (t + δ) % P < P - 7200) :
    (t + δ) / P * P + 300 ≤ t ∧ t + δ + 7200 < ((t + δ) / P + 1) * P := by
  have := Nat.div_add_mod' (t + δ) P
  rw [add_mul]; omega

theorem Couple.start (hP : 86400 ≤ P) {x t c field jit} {T : Finset ℕ} {a : Fin 3001} (p : Couple P x n op T h t j j') (d : a.val ≤ D) (jt : jit ≤ 300)
    (id : j.phase = .idle ∨ j.op = 0#u8) (v : op = 0#u8 → x.veiled → ¬ Turn D P t) :
    (j'.start P c field (t + jit) (t + a + jit)).1 = (j.start P c field (t + jit) (t + a + jit)).1 ∧
    Couple P x n op T h t (j.start P c field (t + jit) (t + a + jit)).2 (j'.start P c field (t + jit) (t + a + jit)).2 := by
  have := a.isLt
  have id' := p.idle
  generalize hf : j'.fresh = φ
  obtain rfl : j' = { j with owner := x.addr op, fresh := φ } := hf ▸ p.same
  obtain rfl := p.is
  have mem (v) (o) (u : ¬ j.used = true) := ((p.veiled v).2 o).2 (.inl (by simpa using u))
  unfold Job.start
  dsimp only
  by_cases o : j.op = 0#u8
  · simp only [if_pos o]
    split
    · exact ⟨rfl, id'⟩
    split
    · exact ⟨rfl, id'⟩
    refine ⟨rfl, rfl, p.owner, rfl, p.ops, fun _ => ⟨o.symm, rfl⟩, fun _ _ _ _ => rfl, fun e => by simp [o] at e,
      fun z => ⟨(p.veiled z).1, fun _ => ⟨fun _ => ?_, fun _ => mem z o ‹_›⟩⟩⟩
    have := v o z
    simp only [Turn, not_or, not_lt, not_le] at this
    have e := Nat.div_add_mod' t P
    dsimp only
    rw [add_assoc, (add_div_mod (δ := a + jit) (by omega)).1, era_eq (e := t / P) (by omega) (by rw [add_mul]; omega)]
  simp only [if_neg o]
  have ph := id.resolve_right o
  split
  · exact ⟨rfl, p⟩
  by_cases o' : j.op = 3#u8
  · simp only [if_pos o']
    split
    · exact ⟨rfl, rfl, p.owner, rfl, p.ops, fun _ => ⟨o'.symm, rfl⟩, fun _ _ _ _ => rfl, fun e => by simp [o'] at e,
        fun z => ((p.veiled z).1 o').elim⟩
    · exact ⟨rfl, p⟩
  simp only [if_neg o']
  have o₁ : j.op = 1#u8 := by have := p.ops; tauto
  split
  · exact ⟨rfl, p⟩
  rename_i du
  replace du := not_not.1 du
  split
  · refine ⟨rfl, rfl, p.owner, rfl, p.ops, fun _ => ⟨o₁.symm, rfl⟩, fun _ _ _ _ => rfl, fun _ _ => ⟨_, rfl, ?_⟩,
      fun z => ⟨o', fun e => (o e).elim⟩⟩
    rw [add_assoc] at du ⊢
    have := due_era hP (by omega) du.1 du.2
    dsimp only; omega
  · exact ⟨rfl, rfl, p.owner, rfl, p.ops, fun z => (z ph).elim, fun z => (z ph).elim, fun _ z => (z ph).elim,
      fun z => ⟨o', fun e => (o e).elim⟩⟩

/-- Names change, and time passes; objects whose age stays keep their address. -/
theorem Tie.names (x : Tie D P N tabs T s s') {T' : ℕ → Finset ℕ} {a a' : Folk} {p : ℕ × Λ.H} (le : s.now.1 ≤ p.1)
    (fo : Folks D N' (fun n => (N' n).left + (T' n).card) a a') (top : ∀ n, (N' n).veiled = false → (N' n).left = ⊤)
    (age : ∀ n r, (N n).age r ≤ (N' n).age r)
    (keep : ∀ n (op : U8), (N' n).age (op = 1#u8) = (N n).age (op = 1#u8) → (N' n).addr op = (N n).addr op ∧ ((N' n).veiled → op ≠ 1#u8 →
      (N n).veiled ∧ era P p.1 = era P s.now.1 ∧ T n ⊆ T' n)) :
    Tie D P N' tabs T' { s with now := p, clients := a } { s' with now := p, clients := a' } := by
  refine ⟨rfl, x.issued, x.newest, fo, top, x.dom, fun g m b o e => ⟨(x.age g m b o e).1.trans (age ..), (x.age g m b o e).2⟩,
    fun g m o e => ?_⟩
  have eq := le_antisymm (x.age _ _ _ _ e).1 (age m _)
  obtain ⟨u, u', y, y', z⟩ := x.live g m o (eq ▸ e)
  obtain ⟨ad, vl⟩ := keep m o eq
  refine ⟨u, u', y, y', ad ▸ z.same, z.owner, z.is, z.ops, z.kind, fun a b => z.fresh a fun c => le.trans (b c),
    fun a b => (z.timed a b).imp fun _ c => ⟨c.1, c.2.1.trans le, c.2.2⟩, fun v => ?_⟩
  by_cases o₁ : o = 1#u8
  · subst o₁; exact ⟨by decide, fun e => absurd e (by decide)⟩
  obtain ⟨v, er, sub⟩ := vl v o₁
  exact ⟨(z.veiled v).1, fun e => ⟨fun a => (((z.veiled v).2 e).1 a).trans (congrArg (· % 3) er.symm), fun a => sub (((z.veiled v).2 e).2 a)⟩⟩

theorem Tie.congr {T} (x : Tie D P N tabs T { s with now := s.now, clients := s.clients } { s' with now := s.now, clients := s'.clients })
    (e : s'.now = s.now) : Tie D P N tabs T s s' := by
  obtain ⟨_, _, _, _, _⟩ := s'; cases e; exact x

/-- The two names get new entries. -/
def two (N : ℕ → Name) (n n' : ℕ) (f : Name → Name → Name) : ℕ → Name := update (update N n (f (N n) (N n'))) n' (f (N n') (N n))

theorem two_eq {n n'} (ne : n ≠ n') (f m) : two N n n' f m = if m = n ∨ m = n' then f (N m) (N (Equiv.swap n n' m)) else N m := by
  unfold two
  by_cases a : m = n'
  · simp [a]
  by_cases b : m = n
  · simp [b, ne]
  · simp [a, b]

theorem swap_in {n n' m : ℕ} (h : m = n ∨ m = n') : Equiv.swap n n' m = n ∨ Equiv.swap n n' m = n' := by
  rcases h with rfl | rfl <;> simp
theorem swap_out {n n' m : ℕ} (h : ¬ (m = n ∨ m = n')) : Equiv.swap n n' m = m := by
  rw [not_or] at h; exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

variable {B : ℕ → ℕ∞} {a a' : Folk}

theorem Folks.look_now (x : Folks D N B a a') {q} (le : q ≤ B n) :
    (a' (N n).now).map (fun c => (c.1, c.2.now q)) = (a n).map fun c => (c.1, c.2.now q) := by
  rcases e : a n with _ | ⟨c, m⟩
  · rw [(x.plain n (x.none n e).2).1, (x.none n e).1]
  · obtain ⟨m', f, w⟩ := x.now n c m e
    simp [f, now_mono w le]

theorem Folks.look_rest (x : Folks D N B a a') :
    (a' (N n).rest).map (fun c => (c.1, c.2.rest)) = (a n).map (fun c => (c.1, c.2.rest)) ∧
    ((N n).blurred = false → (a' (N n).rest).map (·.2.lead) = (a n).map (·.2.lead)) := by
  rcases e : a n with _ | ⟨c, m⟩
  · simp [(x.none n e).1]
  · obtain ⟨m', f, w, v⟩ := x.rest n c m e
    simpa [f, w] using v

theorem some_of_map {α β} {f : α → β} {u v : Option α} (e : u.map f = v.map f) : u.isSome = v.isSome := by
  simpa using congrArg Option.isSome e

theorem pair_of {β} {f : accept.Config × Mem → β} {n n'} (s : (a n).isSome) (e : (a n).map f = (a n').map f) {m} (i : m = n ∨ m = n') :
    (a m).isSome ∧ (a (Equiv.swap n n' m)).map f = (a m).map f := by
  rcases i with rfl | rfl
  · simp [s, e]
  · simp [← some_of_map e, s, e]

theorem Tie.visits (x : Tie D P N tabs T s s') {n n' q} (ne : n ≠ n') (l : q ≤ (N n).left) (l' : q ≤ (N n').left) (sm : (s.clients n).isSome)
    (e : (s.clients n).map (fun c => (c.1, c.2.now q)) = (s.clients n').map fun c => (c.1, c.2.now q)) :
    ∃ T', Tie D P (two N n n' fun x y => { x with now := y.now, veiled := true, left := q, age := x.drop false }) tabs T' s s' := by
  refine ⟨fun m => if m = n ∨ m = n' then ∅ else T m, x.names (p := s.now) (a := s.clients) (a' := s'.clients) le_rfl ?_ ?_ ?_ ?_
    |>.congr x.now⟩
  · have nw m : (two N n n' (fun x y => { x with now := y.now, veiled := true, left := q, age := x.drop false }) m).now =
        (N (Equiv.swap n n' m)).now := by rw [two_eq ne]; split; exacts [rfl, by rw [swap_out ‹_›]]
    have rs m : (two N n n' (fun x y => { x with now := y.now, veiled := true, left := q, age := x.drop false }) m).rest =
        (N m).rest := by rw [two_eq ne]; split <;> rfl
    refine ⟨fun u v h => (Equiv.swap n n').injective (x.folk.π (by simpa only [nw] using h)), fun u v h => x.folk.ρ (by simpa only [rs] using h),
      fun m => ?_, fun m h => ?_, fun m c u h => ?_, fun m c u h => ?_, x.folk.lead, x.folk.lead'⟩
    all_goals simp only [two_eq ne]; split
    · nofun
    · exact x.folk.plain m
    · have := (pair_of sm e ‹_›).1; rw [h] at this; cases this
    · exact x.folk.none m h
    · exact x.folk.rest m c u h
    · exact x.folk.rest m c u h
    · rename_i i
      have := (x.folk.look_now (n := Equiv.swap n n' m) (q := q) (le_add_right (by rcases swap_in i with r | r <;> rwa [r]))).trans (pair_of sm e i).2
      rw [h] at this
      obtain ⟨⟨_, u'⟩, f, g⟩ := Option.map_eq_some_iff.1 this
      cases congrArg Prod.fst g
      exact ⟨u', f, by simpa using congrArg Prod.snd g⟩
    · exact x.folk.now m c u h
  all_goals intro m; rw [two_eq ne]; split
  · nofun
  · exact x.top m
  · intro r; simp only [Name.drop]; split <;> omega
  · simp
  · intro o h
    have : o = 1#u8 := by by_contra c; simp [Name.drop, c] at h
    subst this; exact ⟨rfl, by simp⟩
  · exact fun _ _ => ⟨rfl, fun v _ => ⟨v, rfl, by simp [*]⟩⟩

theorem Tie.rest (x : Tie D P N tabs T s s') {n n'} {β : Prop} [Decidable β] (ne : n ≠ n') (sm : (s.clients n).isSome)
    (e : (s.clients n).map (fun c => (c.1, c.2.rest)) = (s.clients n').map fun c => (c.1, c.2.rest))
    (b : ¬ β → (N n).blurred = false → (N n').blurred = false → (s.clients n).map (·.2.lead) = (s.clients n').map (·.2.lead)) :
    ∃ T', Tie D P (two N n n' fun x y => { x with rest := y.rest, veiled := true, age := x.drop true, blurred := x.blurred ∨ y.blurred ∨ β })
      tabs T' s s' := by
  refine ⟨T, x.names (p := s.now) (a := s.clients) (a' := s'.clients) le_rfl ?_ ?_ ?_ ?_ |>.congr x.now⟩
  · have nw m : (two N n n' (fun x y => { x with rest := y.rest, veiled := true, age := x.drop true, blurred := x.blurred ∨ y.blurred ∨ β }) m).rest =
        (N (Equiv.swap n n' m)).rest := by rw [two_eq ne]; split; exacts [rfl, by rw [swap_out ‹_›]]
    have rs m : (two N n n' (fun x y => { x with rest := y.rest, veiled := true, age := x.drop true, blurred := x.blurred ∨ y.blurred ∨ β }) m).now =
        (N m).now := by rw [two_eq ne]; split <;> rfl
    refine ⟨fun u v h => x.folk.π (by simpa only [rs] using h), fun u v h => (Equiv.swap n n').injective (x.folk.ρ (by simpa only [nw] using h)),
      fun m => ?_, fun m h => ?_, fun m c u h => ?_, fun m c u h => ?_, x.folk.lead, x.folk.lead'⟩
    all_goals simp only [two_eq ne]; split
    · nofun
    · exact x.folk.plain m
    · have := (pair_of sm e ‹_›).1; rw [h] at this; cases this
    · exact x.folk.none m h
    · rename_i i
      obtain ⟨y, z⟩ := x.folk.look_rest (n := Equiv.swap n n' m)
      have := y.trans (pair_of sm e i).2
      rw [h] at this
      obtain ⟨⟨_, u'⟩, f, g⟩ := Option.map_eq_some_iff.1 this
      cases congrArg Prod.fst g
      refine ⟨u', f, congrArg Prod.snd g, fun v => ?_⟩
      simp only [decide_eq_false_iff_not, not_or, Bool.not_eq_true] at v
      have := (z v.2.1).trans (pair_of sm (b v.2.2 ?_ ?_) i).2
      · simpa [f, h] using this
      all_goals rcases i with rfl | rfl <;> simp at v <;> simp [v]
    · exact x.folk.rest m c u h
    · exact x.folk.now m c u h
    · exact x.folk.now m c u h
  all_goals intro m; rw [two_eq ne]; split
  · nofun
  · exact x.top m
  · intro r; simp only [Name.drop]; split <;> omega
  · simp
  · intro o h; simp [Name.drop] at h
  · exact fun _ _ => ⟨rfl, fun v _ => ⟨v, rfl, fun _ => id⟩⟩

end Sylvanite.Tok.Desk
