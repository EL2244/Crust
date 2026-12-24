import Ogive.Proof.Three.MarksHop
/-! # Lemma 3 (f): an attempt has one live place -/
noncomputable section
namespace Ogive.Three.Proof.MarksStep
open Classical Function Common Three.Front
variable {Γ : Setting} {v : Way} {β β' : Books Γ} {e e' : Extra Γ}

/-- A placed attempt stands at a live place of an opened list. -/
def Placed (β : Books Γ) (e : Extra Γ) : Prop := ∀ y ∈ e.placed, ∃ i d l ys, ∃ k : ℕ, β.lists (i, d) = some l ∧ l.more.places[k]? = some y ∧
  β.live d = some ys ∧ ∀ m < k, ys[m]? ≠ some true
theorem chain_live {live : Bool} {y : List (Bool × Bool)} (h : Chain live y) {k : ℕ} {z} (hz : y[k]? = some z) (lit : z.1) :
    live ∧ ∀ m < k, (y.map (·.2))[m]? ≠ some true := by
  induction y generalizing live k with
  | nil => simp at hz
  | cons b y ih =>
    cases k with
    | zero => obtain rfl : b = z := by simpa using hz
              exact ⟨h.1 ▸ lit, fun _ c => absurd c (Nat.not_lt_zero _)⟩
    | succ k =>
      obtain ⟨l, r⟩ := ih h.2.2 (by simpa using hz)
      rw [Bool.and_eq_true, Bool.not_eq_true'] at l
      refine ⟨l.1, fun m c => ?_⟩
      cases m with
      | zero => simp [l.2]
      | succ m => simpa using r m (by omega)
theorem seat_pool {i pid P} (h : β.seat i pid = some P) : ∃ P' ∈ β.pools pid, P'.S = P.S := by
  obtain ⟨P', a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨P', a, rfl⟩
theorem Placed.next {a x₀ x r} (dir : v.direct) (h : Placed β e) (t : Tidy v β e) (p : Pre β e x) (n : Next v a x₀ β e x r β' e') (fine : e'.Fine) :
    Placed β' e' := by
  have still {β' : Books Γ} {e' : Extra Γ} (l : β'.lists = β.lists) (g : β'.live = β.live) (c : e'.placed = e.placed) : Placed β' e' := by
    unfold Placed; rw [l, g, c]; exact h
  have keep {i d₁ l j d x} (new : β.lists (i, d₁) = none) (a : β.lists (j, d) = some x) : update β.lists (i, d₁) (some l) (j, d) = some x := by
    rw [update_of_ne (fun q => by rw [q, new] at a; cases a), a]
  cases n with
  | dead d => exact absurd fine d
  | list mu d₁ mine _ _ _ same _ =>
    intro y hy
    obtain ⟨j, d, l, ys, k, a, b⟩ := h y hy
    exact ⟨j, d, l, ys, k, keep same.1 a, b⟩
  | @opening i r places P mu d₁ mine y _ seat _ same _ ch =>
    rw [if_pos dir] at ch
    obtain ⟨P', hP', sits, hS, -, -, names, -⟩ := p
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨hw, lit⟩ := List.mem_filter.1 hw
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
      rw [List.getElem?_zip_eq_some] at hk
      refine ⟨i, d₁, ⟨r.pid, mu, places, r⟩, _, k, by simp only [noteList, update_self], ?_, by simp only [update_self], (chain_live ch.2 hk.2 lit).2⟩
      show r.places[k]? = _
      rw [← names, List.getElem?_map, hk.1]; rfl
    · obtain ⟨j, d, l, ys, k, a, b, c, f⟩ := h z hz
      refine ⟨j, d, l, ys, k, keep same.1 a, b, ?_, f⟩
      have ne : d ≠ d₁ := by
        rintro rfl
        obtain ⟨j', l', a', o⟩ := (t.lists.live d).1 (by rw [c]; rfl)
        obtain rfl := same.2 _ _ a'
        obtain ⟨q, hq⟩ := sits.2
        have := o q (by show r.S q ≠ _; rw [hS, hq]; exact sits.1)
        rw [show (⟨r.pid, mu, places, r⟩ : Listed (Ask .three Γ)).more.S q = i by show r.S q = i; rw [hS, hq], same.1] at this
        cases this
      simp only [update_of_ne ne, c]
  | _ => exact still rfl rfl rfl
theorem unplaced_of (named : v.named) (dir : v.direct) (h : Placed β e) (t : Tidy v β e) (o : Once β e) {x : Op Γ} (p : Pre β e x) : Unplaced β e x := by
  cases x with
  | list i r places =>
    obtain ⟨P, hP, sits, hS, -, -, -, -, all⟩ := p
    intro x hx
    obtain ⟨mk, P', hP', s'⟩ := all x hx
    refine ⟨fun c => ?_, ?_⟩
    · obtain ⟨j, d, l, ys, k, a, b, live, f⟩ := h _ c
      obtain ⟨Q, -, -, -, lS, -, -, -, names, -, held⟩ := t.lists.lists _ _ _ a
      have S : l.more.S = P.S := by
        rw [← names, List.getElem?_map, Option.map_eq_some_iff] at b
        obtain ⟨z, hz, ez⟩ := b
        obtain ⟨-, Q', hQ', s⟩ := held z (List.mem_of_getElem? hz)
        rw [show z.pid = x.pid from congrArg Prod.fst ez] at hQ'
        obtain rfl : Q' = P' := Option.some.inj (Eq.trans (Eq.symm hQ') hP')
        rw [lS, ← s, s']
      obtain ⟨q, hq⟩ := sits.2
      have at' : l.more.S q = i := by rw [S, hq]
      have hon : l.more.S q ≠ Γ.u := at' ▸ sits.1
      obtain ⟨j', l', a', opens⟩ := (t.lists.live d).1 (by rw [live]; rfl)
      obtain rfl := t.lists.same _ _ _ _ _ a a'
      obtain ⟨l₂, mine⟩ := Option.isSome_iff_exists.1 (opens q hon)
      rw [at'] at mine
      obtain rfl := t.lists.same _ _ _ _ _ a mine
      obtain ⟨-, sealed, lt⟩ := o.marked i _ d l k (by rw [mk]; rfl) mine b
      obtain ⟨n, c, ⟨last, first, each⟩, -⟩ := ((t.closed named).sealed _ _ _ mine).1 sealed
      obtain ⟨len, y, hy, yn, -⟩ := each q hon
      rw [at'] at len hy
      rw [List.getLast?_eq_getElem?] at last
      obtain ⟨z, hz, zp, -⟩ := (t.closed named).closed i d l _ c mine last q hon
      rw [at', ← len, ← List.getLast?_eq_getElem?] at hz
      rw [(t.closed named).first dir d c (List.mem_of_getElem? last), live] at first
      obtain ⟨lt', pass, -⟩ := List.findIdx?_eq_some_iff_getElem.1 first
      have : called β i d = (c.st.places[n - 1]).1 := by
        unfold called; rw [show β.gave (i, d) = some y from hy, show (β.stages (i, d)).getLast? = some z from hz]
        simp [zp, yn, List.getElem?_eq_getElem lt']
      exact f _ (this ▸ lt) (by simpa using pass)
    · obtain ⟨-, a, o', w, Q, s, -, -, pl, hQ, lt, eq⟩ := t.blocks.mark _ _ _ mk
      exact ⟨a, o'.K, w, s, pl, lt, congrArg Attempt.j eq, congrArg Attempt.w eq, Q, hQ, (congrArg Attempt.toss eq).symm⟩
  | _ => trivial
theorem _root_.Ogive.Three.Proof.marks (td : Tidies) : Marks := fun Γ B =>
  (hop_next (v := direct 2) (l := 3) td (by decide) Placed (fun _ h => absurd h List.not_mem_nil)
    (fun _ _ _ _ _ _ _ _ j t _ p n f => j.next rfl t p n f)
    (fun _ _ _ j t o => ⟨fun k => ⟨fun _ => k.1 (by decide), fun _ => k.2.1 (by decide), fun _ => unplaced_of rfl rfl j t o (k.1 (by decide))⟩,
      fun k => ⟨fun _ => k.1 (by decide), fun _ => k.2.1 (by decide), fun c => absurd c (by decide)⟩⟩) B).le
end Ogive.Three.Proof.MarksStep
