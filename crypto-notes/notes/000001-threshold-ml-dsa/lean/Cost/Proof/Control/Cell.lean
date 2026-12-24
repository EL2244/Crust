import Cost.Proof.Control.Read
/-! # Control: a quantifier over held data costs the data, also with draws and calls

A run of m steps reads at most 2 m held bits on each path, with draws, calls, private oracles and hosts. The distributions must read
no more of their input than their fees pay for. So code that always decides whether a held bit is set takes N/2 steps. -/
noncomputable section
namespace Cost
open Classical Common Val
variable {N : ℕ} {g : Fin N → Bool} {τ ξ : (Fin N → Bool) → Val} {α β σ : Type}

abbrev Calls := List ((Val ⊕ ℕ × Val) × Val)
/-- The run has a path with these calls and replies, which ends with b. -/
def Path : Run α → Calls → α → Prop
  | .ret a, l, b => l = [] ∧ b = a
  | .draw p k, l, b => ∃ x ∈ p.support, Path (k x) l b
  | .ask x k, l, b => ∃ r l', l = (x, r) :: l' ∧ Path (k r) l' b
theorem path_bind {f : α → Run β} {b : β} {p : Run α} : ∀ {l},
    Path (p.bind f) l b ↔ ∃ l₁ l₂ a, l = l₁ ++ l₂ ∧ Path p l₁ a ∧ Path (f a) l₂ b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨[], _, a, rfl, ⟨rfl, rfl⟩, h⟩, by rintro ⟨_, _, _, rfl, ⟨rfl, rfl⟩, h⟩; exact h⟩
  | draw q k ih =>
    exact ⟨fun ⟨x, hx, h⟩ => let ⟨l₁, l₂, a, e, h1, h2⟩ := (ih x).1 h; ⟨l₁, l₂, a, e, ⟨x, hx, h1⟩, h2⟩,
      fun ⟨l₁, l₂, a, e, ⟨x, hx, h1⟩, h2⟩ => ⟨x, hx, (ih x).2 ⟨l₁, l₂, a, e, h1, h2⟩⟩⟩
  | ask x k ih =>
    refine ⟨fun ⟨r, l', e, h⟩ => ?_, ?_⟩
    · obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := (ih r).1 h; exact ⟨(x, r) :: l₁, l₂, a, e, ⟨r, l₁, rfl, h1⟩, h2⟩
    · rintro ⟨_, l₂, a, rfl, ⟨r, l₁, rfl, h1⟩, h2⟩; exact ⟨r, l₁ ++ l₂, rfl, (ih r).2 ⟨l₁, l₂, a, rfl, h1, h2⟩⟩
theorem path_map {f : α → β} {b : β} {p : Run α} {l} : Path (p.bind fun a => .ret (f a)) l b ↔ ∃ a, Path p l a ∧ b = f a :=
  path_bind.trans ⟨by rintro ⟨_, _, a, rfl, h, rfl, e⟩; exact ⟨a, by simpa using h, e⟩,
    fun ⟨a, h, e⟩ => ⟨l, [], a, by simp, h, rfl, e⟩⟩
/-- Calls whose replies may hold the bits. -/
abbrev Lines (N : ℕ) := List ((Val ⊕ ℕ × Val) × ((Fin N → Bool) → Val))
def Lines.at (L : Lines N) (g : Fin N → Bool) : Calls := L.map fun y => (y.1, y.2 g)
def Lines.Ok (L : Lines N) : Prop := ∀ y ∈ L, Shaped y.2
/-- A path of m steps is fixed by 2 m + e bits. -/
def Near (g : Fin N → Bool) (f : (Fin N → Bool) → Run (Val × ℕ)) (e : ℤ) : Prop := ∀ L : Lines N, L.Ok → ∀ w m,
  Path (f g) (L.at g) (w, m) → ∃ ξ, ∃ k : ℕ, Shaped ξ ∧ (k : ℤ) ≤ 2 * m + e ∧ ξ g = w ∧ Pins g k fun g' => Path (f g') (L.at g') (ξ g', m)
variable {f f' : (Fin N → Bool) → Run (Val × ℕ)} {e e' : ℤ}
theorem Near.congr {j : ℕ} (h : Near g f' e) (pin : Pins g j fun g' => f g' = f' g') (he : e + j ≤ e') : Near g f e' :=
  fun L hL w m p => let ⟨ξ, k, h1, h2, h3, h4⟩ := h L hL w m (pin.self ▸ p)
    ⟨ξ, k + j, h1, by push_cast; omega, h3, (h4.and pin).mono le_rfl fun _ x => x.2 ▸ x.1⟩
theorem near_reads (h : Reads g f 0) : Near g f 0 := fun L _ w m p => by
  obtain ⟨ξ, n, k, h1, h2, h3⟩ := h
  rw [h3.self] at p
  obtain ⟨e, p⟩ := p; cases p
  obtain rfl : L = [] := List.map_eq_nil_iff.1 e
  exact ⟨ξ, k, h1, by omega, rfl, h3.mono le_rfl fun _ x => x ▸ ⟨rfl, rfl⟩⟩
theorem near_if (h : Shaped ξ) (h0 : Near g f e) (h1 : Near g f' e) :
    Near g (fun g' => if ξ g' = num 0 then f g' else f' g') (e + 1) := by
  by_cases z : ξ g = num 0
  · exact h0.congr (h.zero.mono le_rfl fun _ x => if_pos (x.2 z)) le_rfl
  · exact h1.congr (h.zero.mono le_rfl fun _ x => if_neg fun y => z (x.1 y)) le_rfl
theorem near_then {h : (Fin N → Bool) → Val → Run (Val × ℕ)} {out : Val → Val → Val} {d : ℕ} {e'' : ℤ} (h1 : Near g f e)
    (h2 : ∀ ξ, Shaped ξ → Near g (fun g' => h g' (ξ g')) e') (he : e + e' ≤ e'' + 2 * d)
    (ho : ∀ a b : (Fin N → Bool) → Val, Shaped a → Shaped b → Shaped fun g => out (a g) (b g)) :
    Near g (fun g' => (f g').bind fun r => (h g' r.1).bind fun r' => .ret (out r.1 r'.1, r.2 + r'.2 + d)) e'' := by
  intro L hL w m p
  obtain ⟨l₁, l₂, ⟨a, n⟩, el, p1, p2⟩ := path_bind.1 p
  obtain ⟨⟨b, n'⟩, p3, eb⟩ := path_map.1 p2; cases eb
  obtain ⟨L₁, L₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 el
  obtain ⟨ξ, k, s1, k1, rfl, q1⟩ := h1 L₁ (fun y hy => hL y (List.mem_append_left _ hy)) a n p1
  obtain ⟨ζ, k', s2, k2, rfl, q2⟩ := h2 ξ s1 L₂ (fun y hy => hL y (List.mem_append_right _ hy)) b n' p3
  exact ⟨_, k + k', ho _ _ s1 s2, by push_cast; omega, rfl, (q1.and q2).mono le_rfl fun g' x =>
    path_bind.2 ⟨_, _, _, List.map_append, x.1, path_map.2 ⟨_, x.2, rfl⟩⟩⟩
theorem near_again (F : Val → Run (Val × ℕ)) (hF : ∀ τ, Shaped τ → Near g (fun g' => F (τ g')) 0) (n : ℕ) :
    ∀ τ, Shaped τ → Near g (fun g' => again F n (τ g')) (-1) := by
  induction n with
  | zero =>
    rintro τ h L - w m ⟨e, p⟩; cases p
    obtain rfl : L = [] := List.map_eq_nil_iff.1 e
    exact ⟨τ, 0, h, by omega, rfl, .all fun _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    have pos : 0 < (n + 1).size := Nat.size_pos.2 n.succ_pos
    exact fun τ h => near_then (h := fun _ a => if a.fst = num 0 then pure (a.snd, 0) else again F n a.snd) (out := fun _ b => b)
      (hF τ h) (fun ξ s => near_if s.fst (near_reads ⟨_, 0, 0, s.snd, le_rfl, .all fun _ => rfl⟩)
        ((ih _ s.snd).congr (j := 0) (.all fun _ => rfl) (by omega))) (by omega) fun _ _ _ b => b
/-- One call, at a price that covers the bits of its input. -/
theorem near_call (h : Shaped τ) (x : Val → Val ⊕ ℕ × Val) (c : Val → ℕ) (hc : ∀ v, v.size ≤ c v) :
    Near g (fun g' => .ask (x (τ g')) fun r => .ret (r, c (τ g'))) 0 := by
  rintro L hL w m ⟨r, l', e, rfl, p⟩; cases p
  obtain ⟨y, L', rfl, e1, e2⟩ := List.map_eq_cons_iff.1 e
  obtain rfl : L' = [] := List.map_eq_nil_iff.1 e2
  have := hc (τ g)
  exact ⟨y.2, _, hL y (by simp), by omega, (Prod.mk.inj e1).2, h.whole.mono le_rfl fun g' z =>
    ⟨y.2 g', [], by rw [z, ← (Prod.mk.inj e1).1]; rfl, rfl, by rw [z]⟩⟩
theorem serve_nil {H : (x : Val ⊕ ℕ × Val) → σ → Run (Val × σ)} {s : σ} {a : α} :
    ∀ {p : Run α}, Path p [] a → Path (p.serve H s) [] (a, s)
  | .ret _, ⟨_, e⟩ => ⟨rfl, e ▸ rfl⟩
  | .draw _ _, ⟨x, hx, h⟩ => ⟨x, hx, serve_nil h⟩
  | .ask _ _, ⟨_, _, e, _⟩ => nomatch e
theorem serve_cons {H : (x : Val ⊕ ℕ × Val) → σ → Run (Val × σ)} {s s' : σ} {a : α} {x r l l₁ l₂ out}
    (h1 : Path (H x s) l₁ (r, s')) (h2 : ∀ p : Run α, Path p l a → Path (p.serve H s') l₂ out) :
    ∀ {p : Run α}, Path p ((x, r) :: l) a → Path (p.serve H s) (l₁ ++ l₂) out
  | .ret _, ⟨e, _⟩ => nomatch e
  | .draw _ _, ⟨y, hy, h⟩ => ⟨y, hy, serve_cons h1 h2 h⟩
  | .ask _ k, ⟨_, _, e, h⟩ => by cases e; exact path_bind.2 ⟨_, _, _, rfl, h1, h2 _ h⟩
/-- The handler of serve. -/
def handle (F : Val → Run (Val × ℕ)) : (x : Val ⊕ ℕ × Val) → Val × ℕ → Run (Val × Val × ℕ)
  | .inl x, s => (fun r => (r.1.fst, r.1.snd, s.2 + r.2 + 1)) <$> F (pair x s.1)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
theorem near_serve (F : Val → Run (Val × ℕ)) (hF : ∀ τ, Shaped τ → Near g (fun g' => F (τ g')) 0) (p : Run α) :
    ∀ τ n (L : Lines N) a s n', Shaped τ → L.Ok → Path (p.serve (handle F) (τ g, n)) (L.at g) (a, s, n') →
    ∃ (L' : Lines N) (ζ : _) (k : ℕ), L'.Ok ∧ Path p (L'.at g) a ∧ Shaped ζ ∧ ζ g = s ∧ k + 2 * n ≤ 2 * n' ∧ Pins g k fun g' =>
      ∀ (p' : Run α) a', Path p' (L'.at g') a' → Path (p'.serve (handle F) (τ g', n)) (L.at g') (a', ζ g', n') := by
  induction p with
  | ret b =>
    rintro τ n L a s n' h - ⟨e, p⟩; cases p
    obtain rfl : L = [] := List.map_eq_nil_iff.1 e
    exact ⟨[], τ, 0, nofun, ⟨rfl, rfl⟩, h, rfl, by omega, .all fun _ _ _ => serve_nil⟩
  | draw q k ih =>
    rintro τ n L a s n' h hL ⟨x, hx, p⟩
    obtain ⟨L', ζ, j, h1, h2, h3⟩ := ih x τ n L a s n' h hL p
    exact ⟨L', ζ, j, h1, ⟨x, hx, h2⟩, h3⟩
  | ask x k ih =>
    intro τ n L a s n' h hL p
    obtain ⟨l₁, l₂, r, el, p1, p2⟩ := path_bind.1 p
    obtain ⟨L₁, L₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 el
    have ok₁ : Lines.Ok L₁ := fun y hy => hL y (List.mem_append_left _ hy)
    have ok₂ : Lines.Ok L₂ := fun y hy => hL y (List.mem_append_right _ hy)
    rcases x with x | z
    · obtain ⟨⟨w, m⟩, p3, rfl⟩ := path_map.1 p1
      obtain ⟨ξ, j, s1, k1, rfl, q1⟩ := hF _ ((Shaped.fixed x).pair h) L₁ ok₁ w m p3
      obtain ⟨L', ζ, j', h1, h2, h3, h4, h5, q2⟩ := ih _ (fun g => (ξ g).snd) _ L₂ a s n' s1.snd ok₂ p2
      refine ⟨(.inl x, fun g => (ξ g).fst) :: L', ζ, j + j', List.forall_mem_cons.2 ⟨s1.fst, h1⟩, ⟨_, _, rfl, h2⟩, h3, h4,
        by omega, (q1.and q2).mono le_rfl fun g' y p' a' hp => ?_⟩
      rw [show Lines.at (L₁ ++ L₂) g' = _ from List.map_append]
      exact serve_cons (H := handle F) (x := .inl x) (s := (τ g', n)) (path_map.2 ⟨(ξ g', m), y.1, rfl⟩) (fun p'' => y.2 p'' a') hp
    · obtain ⟨u, _, e, rfl, rfl⟩ := p1
      obtain ⟨y, L₀, rfl, e1, e2⟩ := List.map_eq_cons_iff.1 e
      obtain rfl : L₀ = [] := List.map_eq_nil_iff.1 e2
      obtain ⟨y1, y2⟩ := y; cases e1
      obtain ⟨L', ζ, j', h1, h2, h3, h4, h5, q2⟩ := ih _ τ n L₂ a s n' h ok₂ p2
      refine ⟨(.inr z, y2) :: L', ζ, j', List.forall_mem_cons.2 ⟨ok₁ _ (by simp), h1⟩, ⟨_, _, rfl, h2⟩, h3, h4, h5,
        q2.mono le_rfl fun g' y p' a' hp => ?_⟩
      exact serve_cons (H := handle F) (x := .inr z) (l₁ := [(.inr z, y2 g')]) (by exact ⟨_, _, rfl, rfl, rfl⟩)
        (fun p'' => y p'' a') hp
/-- A law and its fee read no more held bits than twice the price of the draw. -/
def Library.Local (E : Library) : Prop := ∀ (N : ℕ) (g : Fin N → Bool) τ, Shaped τ → ∀ j,
  Pins g (2 * (E.fee j (τ g) + 1)) fun g' => E.law j (τ g') = E.law j (τ g) ∧ E.fee j (τ g') = E.fee j (τ g)
theorem run_near (E : Library) (hE : E.Local) (c : Code) (hc : c.NoBox) : ∀ τ, Shaped τ → Near g (fun g' => run E c (τ g')) 0 := by
  induction c with
  | id | fst | snd | num _ | op _ => exact fun τ h => near_reads (run_reads E _ trivial h)
  | pair f f' ih ih' =>
    exact fun τ h => near_then (h := fun g' _ => run E f' (τ g')) (ih hc.1 τ h) (fun _ _ => ih' hc.2 τ h) (by omega) fun _ _ => .pair
  | comp f f' ih ih' =>
    exact fun τ h => near_then (h := fun _ => run E f) (out := fun _ b => b) (ih' hc.2 τ h) (ih hc.1) (by omega) fun _ _ _ b => b
  | ite c t e ihc iht ihe =>
    exact fun τ h => near_then (h := fun g' a => if a = num 0 then run E e (τ g') else run E t (τ g')) (out := fun _ b => b)
      (ihc hc.1 τ h) (fun _ s => near_if s (ihe hc.2.2 τ h) (iht hc.2.1 τ h)) (by omega) fun _ _ _ b => b
  | loop b ih =>
    exact fun τ h => (near_again _ (ih hc) (τ g).fst.rounds _ h.snd).congr
      (h.fst.rounds.mono le_rfl fun _ x => by rw [run, x]) (by omega)
  | ask => exact fun τ h => near_call h Sum.inl Val.size fun _ => le_rfl
  | keep j => exact fun τ h => near_call h (fun v => .inr (j, v)) (fun v => E.fee j v + 2 * v.size) fun _ => by omega
  | draw j =>
    rintro τ h L - w m ⟨x, hx, e, p⟩; cases p
    obtain rfl : L = [] := List.map_eq_nil_iff.1 e
    exact ⟨_, _, .fixed _, by push_cast; omega, rfl, (hE N g τ h j).mono le_rfl fun g' y =>
      ⟨_, y.1 ▸ hx, rfl, by rw [y.2]⟩⟩
  | box _ => exact hc.elim
  | serve e h ihe ihh =>
    intro τ s L hL w m p
    obtain ⟨⟨⟨a, n⟩, t, n'⟩, p', e'⟩ := path_map.1 p; cases e'
    obtain ⟨L', ζ, k, h1, h2, h3, rfl, h5, q⟩ := near_serve _ (ihh hc.2) _ _ 0 L (a, n) t n' s.snd hL p'
    obtain ⟨ξ, k', s1, k1, rfl, q'⟩ := ihe hc.1 _ s.fst L' h1 a n h2
    exact ⟨_, k + k', s1.pair h3, by push_cast; omega, rfl, (q.and q').mono le_rfl fun g' y => path_map.2 ⟨_, y.1 _ _ y.2, rfl⟩⟩
/-- Code that gives 0 exactly when no bit is set, on each path under the replies G, takes (N - 1)/2 steps on each such
path when none is set. -/
theorem quantifier_costs' (E : Library) (hE : E.Local) (c : Code) (hc : c.NoBox) (h : Shaped τ) (G : Val ⊕ ℕ × Val → Val)
    (right : ∀ g l w m, (∀ y ∈ l, y.2 = G y.1) → Path (run E c (τ g)) l (w, m) → (w = num 0 ↔ ¬ ∃ i, g i)) (l w m)
    (hl : ∀ y ∈ l, y.2 = G y.1) (p : Path (run E c (τ fun _ => false)) l (w, m)) : N ≤ 2 * m + 1 := by
  let L : Lines N := l.map fun y => (y.1, fun _ => y.2)
  have same (g) : L.at g = l := by simp [L, Lines.at, Function.comp_def]
  obtain ⟨a, k, ha, hk, rfl, pin⟩ := run_near (g := fun _ => false) E hE c hc τ h L
    (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact .fixed _) w m (same _ ▸ p)
  have z := (right _ _ _ _ hl p).2 (by simp)
  obtain ⟨S, hS, pin'⟩ := pin.and ha.zero
  by_contra hN
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card fun i (_ : i ∈ Finset.univ) => hall i
    simp at this; omega
  obtain ⟨e1, e2⟩ := pin' (fun l => l = i) fun l hl => by simpa using fun z : l = i => hi (z ▸ hl)
  exact (right _ _ _ _ hl (same _ ▸ e1)).1 (e2.2 z) ⟨i, by simp⟩
end Cost
