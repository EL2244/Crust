import Ogive.Proof.Three.CoreScore
/-! # The called attempt of a release has passed in the core -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}
variable {g : Table Γ} {A : Mat} {x : Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {T : Lazy Γ} {σ : CoreState Γ}
variable {i : Γ.Party} {d : Hash} {l : Listed (Ask .three Γ)} {P : Pool Γ}

theorem seat_at {pid} (h : β.seat i pid = some P) (s : ∃ p, P.S p = i) : P.S P.p = i := by
  obtain ⟨P', -, rfl⟩ := Option.map_eq_some_iff.1 h
  have s' : ∃ p, P'.S p = i := s
  show P'.S (if h : ∃ p, P'.S p = i then h.choose else 0) = i
  rw [dif_pos s']; exact s'.choose_spec
theorem at_seated {v : Way} (t : Tidy v β e) (h : β.at i d = some (l, P)) : l.more.S = P.S ∧ P.S P.p = i ∧ i ≠ Γ.u := by
  obtain ⟨hl, hs⟩ := at_parts h
  obtain ⟨P₀, hP, ⟨u, s⟩, -, S, -⟩ := t.lists.lists i d l hl
  obtain ⟨P', e', k⟩ := seat_pool hs
  cases (show β.pools l.pid = some P₀ from hP).symm.trans e'
  have : P.S = P₀.S := by rw [k]
  exact ⟨S.trans this.symm, seat_at hs (this ▸ s), u⟩
/-- Each group has an honest holder. -/
theorem honest_holder {S : Seats Γ} (s : Seated .three S) (c : Fin 3) : ∃ q, c ≠ q + 1 ∧ S q ≠ Γ.u := by
  have inj : Injective S := StrictMono.injective s
  by_cases h : S c = Γ.u
  · exact ⟨c + 1, (by decide : ∀ c : Fin 3, c ≠ c + 1 + 1) c, fun k => (by decide : ∀ c : Fin 3, c + 1 ≠ c) c (inj (k.trans h.symm))⟩
  · exact ⟨c, (by decide : ∀ c : Fin 3, c ≠ c + 1) c, h⟩
/-- On a list with a closed stage the coin of an honest party is the true one. -/
theorem true_coin (t : Tidy (direct 3) β e) (rel : Tied g A x β e w T σ) (h : β.at i d = some (l, P)) (cl : β.closed d ≠ []) {c}
    (hc : e.coined (i, d) = some c) : c = coinOf g w d l := by
  obtain ⟨hl, hs⟩ := at_parts h
  obtain ⟨hS, -, -⟩ := at_seated t h
  have s := seat_seated t hs
  obtain ⟨c₀, h₀⟩ : ∃ c₀, (β.closed d)[0]? = some c₀ := by cases k : β.closed d; exacts [(cl k).elim, ⟨_, rfl⟩]
  funext c'
  obtain ⟨q, hq, hu⟩ := honest_holder s c'
  obtain ⟨y, hy, -, -, -, y₀, hy₀, rq⟩ := (t.closed rfl).closed i d l 0 c₀ hl h₀ q (hS ▸ hu)
  have e₀ : y₀.coin = c := Option.some.inj ((t.lists.stage i d l 0 y₀ hl hy₀).2.2.2.2.1.symm.trans hc)
  have e₁ : y.coin = c := by
    rw [t.lists.first _ y hy, t.lists.first _ y₀ hy₀] at rq
    exact (Request.first.inj rq).2.2.trans e₀
  obtain ⟨l', hl'⟩ : ∃ l', β.lists (l.more.S q, d) = some l' := by
    cases k : β.lists (l.more.S q, d) with
    | none => rw [(t.lists.empty _ k).1] at hy; cases hy
    | some l' => exact ⟨l', rfl⟩
  cases t.lists.same _ _ d l' l hl' hl
  obtain ⟨P₀, e', k⟩ := seat_pool hs
  obtain ⟨P', hP'⟩ : ∃ P', β.seat (l.more.S q) l.pid = some P' := ⟨_, by unfold Books.seat; rw [e']; rfl⟩
  have ha : β.at (l.more.S q) d = some (l, P') := by simp only [Books.at, hl', Option.bind_eq_bind, Option.bind_some, hP']; rfl
  obtain ⟨hS', hp, -⟩ := at_seated t ha
  have hp : P'.p = q := StrictMono.injective s (by rw [← hS, hS']; exact hp.trans (by rw [hS']))
  have := congrFun (rel.coined _ d c l P' (e₁ ▸ (t.lists.stage _ d l 0 y hl' hy).2.2.2.2.1) ha) c'
  rw [hp, update_of_ne hq, own, eval_each] at this
  simp only [if_neg hq] at this
  rw [this, coinOf, eval_each, hS']
/-- The cells of the hidden nonces of a listed attempt were read. -/
theorem coins_read (t : Tidy (direct 3) β e) (rel : Tied g A x β e w T σ) (hl : β.lists (i, d) = some l) {z : Attempt} (hz : z ∈ l.places) (c : Fin 3)
    (h : Hidden l.more.S c) : (T (.coins A (z.pid, l.more.S.group c, z.toss, z.j))).isSome := by
  obtain ⟨P₀, -, -, -, S, -, -, -, -, -, all⟩ := t.lists.lists i d l hl
  obtain ⟨⟨a, o, v, P', k, -, ho, hp, hP', hk, ez⟩, P'', hP'', S'⟩ := all z hz
  cases (show β.pools z.pid = some P'' from hP'').symm.trans hP'
  obtain ⟨y, _, hs, -⟩ := t.blocks.opens _ _ _ _ ho
  obtain ⟨P₁, hP₁, -, -, -, J, -⟩ := t.blocks.sent _ _ _ _ _ hs
  cases (show β.pools z.pid = some P₁ from hP₁).symm.trans hP'
  have ej : z.j = a + k := by rw [ez]
  have et : z.toss = P'.toss := by rw [ez]
  obtain ⟨_, _, st, -, -, -, hst⟩ := rel.tossed z.pid P' z.j hP' (by omega)
  rw [S, ← S', et]; exact (hst a o.K v k hp hk ej).1 c (by rw [S', ← S]; exact h)
theorem called_passed (t : Tidy (direct 3) β e) (rel : Tied g A x β e w T σ) (h : β.at i d = some (l, P)) {key} (hk : β.key = some key) {c : Closed Γ} {n k z pk}
    (hc : (β.closed d).getLast? = some c) (hf : c.first = some n) (hz : c.st.places[n]? = some (k, z, pk)) :
    (∀ c, Hidden P.S c → (T (.coins A (z.pid, P.S.group c, z.toss, z.j))).isSome) ∧ ∃ kd kn,
      σ.attempts[β.base z.pid + z.j]? = some (kd, kn, .passed ((∑ c, nonces A T P.S z.pid z.toss z.j c).1 + scale pk.c x.1)) := by
  obtain ⟨hl, -⟩ := at_parts h
  obtain ⟨hS, hp, hu⟩ := at_seated t h
  have cl : β.closed d ≠ [] := fun k => by rw [k] at hc; cases hc
  have mem := List.mem_of_getLast? hc
  obtain ⟨m, hm⟩ := List.getElem?_of_mem mem
  obtain ⟨y, hy, pl, -⟩ := (t.closed rfl).closed i d l m c hl hm P.p (by rw [hS, hp]; exact hu)
  rw [hS, hp] at hy
  have zm : (k, z, pk) ∈ y.st.places := pl ▸ List.mem_of_getElem? hz
  obtain ⟨-, -, -, -, co, -, pla, -⟩ := t.lists.stage i d l m y hl hy
  refine ⟨hS ▸ coins_read t rel hl (List.mem_of_getElem? (pla _ zm).2.2), ?_⟩
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.1 ((t.closed rfl).listed d cl)
  have f := ((t.closed rfl).first rfl d c mem).symm.trans hf
  rw [hlv, Option.getD_some, firstOf, List.findIdx?_eq_some_iff_getElem] at f
  obtain ⟨lt, f, -⟩ := f
  rw [show c.st.places[n] = (k, z, pk) from by rw [List.getElem?_eq_getElem lt] at hz; exact Option.some.inj hz] at f
  obtain ⟨z', pk', kd, kn, e₁, e₂⟩ := rel.passed i d l key lv k hl hk hlv (of_decide_eq_true f)
  have e₃ := rel.picked i d l key hl hk y (List.mem_of_getElem? hy) _ zm
  rw [true_coin t rel h cl co, e₁] at e₃
  cases e₃
  exact ⟨kd, kn, hS ▸ e₂⟩
end Ogive.Three.Proof.CoreTie
