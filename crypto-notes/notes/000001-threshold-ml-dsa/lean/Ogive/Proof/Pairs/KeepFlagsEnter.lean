import Ogive.Proof.Pairs.KeepFlagsDead
import Ogive.Proof.Pairs.BaseRealB
/-! # Flags at a party of B: the value of the real step, and the chain at the start -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ ℓ' : Trace slots Γ}
  {σ : State slots Γ} {t₀ t : Shadow (.pairs slots) Γ} {O : Hd slots Γ → Prop}
  {d d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} {coin : Fin 2 → Key} {lv : List Bool}
section
variable {A : Mat} {u : Vec 6 Fq} {s' : Fin 2 → Pair} {k : Pairs.Keeper slots Γ} {start n : ℕ} {told : Option (Fin 2 → Key)}
/-- (R0). -/
abbrev InTurn {Y : Type} (slots : Bool) (L : Listed Y) (c : Option Chain) (start n : ℕ) : Prop :=
  start = c.elim 0 (·.done) ∧ 1 ≤ n ∧ start + n ≤ L.places.length ∧ (slots → n = L.places.length)
theorem eval_flags_none (h : ∀ L P, k.lists d₁ = some L → k.pools L.pid = some P → InTurn slots L L.more.chain start n →
    eval g (enter L.pid P.S P.p (P.more.string.getD 0) d₁ L.more.chain told).run = none) : eval g (flags A u s' k d₁ start n told) = (none, k.setList d₁ none) := by
  simp only [flags, eval_orElse, eval_optionBind, eval_need, eval_test]
  rcases e : k.lists d₁ with _ | L
  · rfl
  rcases e' : k.pools L.pid with _ | P <;> simp only [Option.bind_some, e']
  · rfl
  split_ifs with c
  · rw [Option.bind_some, h L P e e' c]; rfl
  · rfl
theorem eval_flags_some {L P first c} (e : k.lists d₁ = some L) (e' : k.pools L.pid = some P) (z : InTurn slots L L.more.chain start n)
    (h : eval g (enter L.pid P.S P.p (P.more.string.getD 0) d₁ L.more.chain told).run = some (first, c)) {ps fill out c'}
    (h₁ : eval g (picks A u d₁ L c.coin start n) = ps) (h₂ : eval g (filled L.pid P.S P.p (P.more.string.getD 0) c.d ps.length L.more.w) = fill)
    (h₃ : eval g (bodies L.pid P.S P.p (P.more.string.getD 0) L.more.w (fun y => tested P.S A s' (groupOf P.p) y.2.1 y.2.2.c) ps 0 0 fill c) = (out, c')) :
    eval g (flags A u s' k d₁ start n told) = (some (first, out), k.setList d₁ (some { L with more.chain := some { c' with done := start + n } })) := by
  simp only [flags, eval_orElse, eval_optionBind, eval_need, eval_test, e, e', Option.bind_some, if_pos z, h, eval_up, eval_bind, h₁, h₂, h₃, eval_pure,
    Option.elim_some]
end
theorem picks_eq {Y : Type} {L : Listed Y} (mu : L.mu = muOf a s rest g r.msg) (start n) : eval g (picks a.2 (sumOf a s rest) d₁ L coin start n) =
    (List.range' start n).filterMap fun k => (pickAt a s rest g d₁ r L.places coin k).map (k, ·) := by
  rw [eval_picks]; simp only [pickAt, eval_pick, mu]
/-- A use of the digest d speaks of the list that d comes from. -/
theorem Used.here {i Q L} (h : Used g ℓ₀ σ i d Q) (e : (σ.keepers i).lists d₁ = some L) (C : Coined a s rest g ℓ d d₁ r l coin) (sub : ℓ₀ ⊆ ℓ) (c : Clean ℓ g v) :
    ∃ x, L.more.chain = some x ∧ Q L x := by
  obtain ⟨_, _, _, -, m, n, k⟩ := h
  obtain ⟨rfl, -⟩ := c.opened (sub m) C.2.1 (n.trans C.2.2.symm)
  exact let ⟨x, h₁, _, h₂⟩ := k L e; ⟨x, h₁, h₂⟩
theorem Chained.done {n m c node sym gone} (h : Chained a s rest g v ℓ d₁ r l lv n c node sym gone) :
    Chained a s rest g v ℓ d₁ r l lv n { c with done := m } node sym gone := ⟨h.piece, h.open, h.shut, h.kept, h.gone⟩
variable (a s rest g v ℓ₀ ℓ d₁ r lv) in
/-- What holds when the chain c with the name node is entered at the place start. -/
structure Begun (i : Γ.Party) (L : Listed (After slots Γ)) (start : ℕ) (c : Chain) (node : Option Node) : Prop where
  (coined : Coined a s rest g ℓ c.d d₁ r L.places c.coin) (home : Has ℓ (.home c.d r.pid r.S))
  (chain : Chained a s rest g v ℓ d₁ r L.places lv start c node L.more.sym L.more.gone) (early : Earlier ℓ₀ i c.d (node.elim 0 Node.size))
  (fill : ∀ pid S x, .once (.str pid S (.fill c.d i x)) ∉ ℓ₀) (old : ∀ c₀, L.more.chain = some c₀ → c = c₀ ∧ node = L.more.node)
theorem Trail.begun (sol : Solves g v) (I : Inv a s rest g v ℓ₀ σ t₀) {i L p x start n told} (b : InB i) (e : (σ.keepers i).lists d₁ = some L)
    (j : ⟨i, d₁, r⟩ ∈ σ.log) (live : σ.live d₁ = some lv) (z : InTurn slots L L.more.chain start n) (hp : groupOf p = hidden Γ)
    (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) (K : Listing a s rest g ℓ d₁ r L.places) :
    Firm a s g v ((Sym.enterB r.pid r.S p x d₁ L.more.node L.more.chain told).run t) ℓ fun y ℓ' => Trail a s rest g v ℓ₀ σ t₀ O ℓ' y.2 ∧
      (∀ f c node, y.1 = some (f, c, node) → ℓ ⊆ ℓ' ∧ Begun a s rest g v ℓ₀ ℓ' d₁ r lv i L start c node) ∧
      y.1.map (fun y => (y.1, readChain v r.pid r.S y.2.2 L.more.sym L.more.gone y.2.1)) =
        eval g (enter r.pid r.S p x d₁ (L.more.chain.map (readChain v r.pid r.S L.more.node L.more.sym L.more.gone)) told).run := by
  have blank (c : L.more.chain = none) := I.chains.blank i d₁ L e (.inl c)
  have early {ℓ' c} (h' : Trail a s rest g v ℓ₀ σ t₀ O ℓ' c) {d coin N} (C : Coined a s rest g ℓ' d d₁ r L.places coin)
      (q : L.more.chain.isSome → ∀ e', L.more.node = some e' → e'.size ≤ N) : Earlier ℓ₀ i d N ∧ ∀ pid S x, .once (.str pid S (.fill d i x)) ∉ ℓ₀ := by
    refine ⟨⟨fun _ _ _ _ _ m w => ?_, fun _ _ _ _ _ _ m w => ?_⟩, fun _ _ _ m => ?_⟩
    · obtain ⟨c, w₁, e', w₂, w₃⟩ := (w ▸ I.chains.body _ _ _ _ _ _ m).here e C h'.sub h'.clean
      exact w₃.trans_le (q (by rw [w₁]; rfl) e' w₂)
    · obtain ⟨c, w₁, e', w₂, w₃⟩ := (w ▸ I.chains.slot _ _ _ _ _ _ _ m).here e C h'.sub h'.clean
      exact w₃.trans_le (q (by rw [w₁]; rfl) e' w₂)
    · obtain ⟨c, w₁, w₂⟩ := (I.chains.fill _ _ _ _ _ m).here e C h'.sub h'.clean
      obtain ⟨z₁, z₂, z₃, -⟩ := z
      rw [w₁, Option.elim_some] at z₁; omega
  refine (Tri.add (P := fun y ℓ' => Trail a s rest g v ℓ₀ σ t₀ O ℓ' y.2 ∧ ∀ f c node, y.1 = some (f, c, node) → ℓ ⊆ ℓ' ∧
      Begun a s rest g v ℓ₀ ℓ' d₁ r lv i L start c node) ?_
    (Tri.exact (((reach_noCommit r.S).enterB (ans := answers a.2 s g v) (G := g) (fun _ => rfl) ..).1 t))).mono fun y ℓ' k => ⟨k.1.1, k.1.2, ?_⟩
  swap
  · rw [k.2.1]; exact (sol.agrees a.2 s).enterB _ _ _ _ hp _ _ _ _ _ _ (fun _ => sol _) fun c => (blank c).2.2
  rcases ec : L.more.chain with _ | c <;> rcases told with _ | coin
  · exact ⟨h, nofun⟩
  · obtain ⟨-, -, -, home, -⟩ := I.lists.entry _ j
    have z₁ : start = 0 := by have := z.1; rwa [ec] at this
    refine h.enterB (lv := lv) (sym := L.more.sym) I K (h.sub home) (h.sub (I.lists.live _ _ live).1) hp (blank ec).2.2 (fun _ _ h' => ⟨h', nofun⟩)
      fun f c node t' ℓ' h' i' C m _ _ ch => ⟨h', fun _ _ _ y => ?_⟩
    cases y
    have q := early h' C (N := node.elim 0 Node.size) (by rw [ec]; nofun)
    exact ⟨i', C, m, z₁ ▸ ch, q.1, q.2, fun _ y => by rw [ec] at y; cases y⟩
  · refine ⟨h, fun _ _ _ y => ?_⟩
    cases y
    obtain ⟨C, m, -, k⟩ := I.chains.chain i d₁ L c r e ec j
    obtain ⟨lv', k₁, k₂⟩ := k b
    cases live.symm.trans k₁
    have z₁ : start = c.done := by have := z.1; rwa [ec] at this
    have q := early h (C.mono h.sub) (N := L.more.node.elim 0 Node.size) fun _ _ y => by rw [y]; exact le_rfl
    exact ⟨List.Subset.refl _, C.mono h.sub, h.sub m, z₁ ▸ k₂.mono h.sub, q.1, q.2, fun _ y => by rw [ec] at y; cases y; exact ⟨rfl, rfl⟩⟩
  · exact ⟨h, nofun⟩
end Ogive.Pairs.Sym
