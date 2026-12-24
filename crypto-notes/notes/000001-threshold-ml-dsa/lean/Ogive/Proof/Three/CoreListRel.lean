import Ogive.Proof.Three.CoreListLoop
import Ogive.Proof.Three.CoreScoreCalled
import Ogive.Proof.Three.TidyGrow
/-! # The relation at a List and at the opening -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {g : Table Γ} {A : Mat} {x : Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {T T₁ T₂ : Lazy Γ} {σ σ₂ : CoreState Γ}
variable {i : Γ.Party} {d : Hash} {l : Listed (Ask .three Γ)} {P : Pool Γ}

theorem lists_note {y l'} (h : (noteList β i d l).lists y = some l') : y = (i, d) ∧ l' = l ∨ β.lists y = some l' := by
  by_cases k : y = (i, d)
  · subst k; simp only [noteList, update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr ((update_of_ne k ..).symm.trans h)
theorem signed_note (same : SameList β i d l) {mu} (h : Signed β mu) : Signed (noteList β i d l) mu := by
  obtain ⟨i', d', l', a, b⟩ := h
  exact ⟨i', d', l', (update_of_ne (fun k => by rw [k, same.1] at a; cases a) ..).trans a, b⟩
theorem tied_list (t : Tidy (direct 3) β e) (h : Tied g A x β e w T σ) (same : SameList β i d l) (nl : β.live d = none) (m) :
    Tied g A x (noteList β i d l) (e.unmark i m) w T σ := by
  have em := t.lists.empty _ same.1
  refine ⟨h.1, h.2, h.3, fun z n => by have := h.4 z n; cases z <;> exact this, h.5, fun mu k => signed_note same (h.6 mu k), h.7, fun i' d' c l' P' hc ha => ?_,
    fun i' d' l' k hl hk y hy => ?_, fun i' d' l' k y n hl hk hy => ?_⟩
  · obtain ⟨a, b⟩ := at_parts ha
    rcases lists_note a with ⟨k, -⟩ | a
    · cases k; cases em.2.2.2.1.symm.trans hc
    · exact h.coined i' d' c l' P' hc (at_iff.2 ⟨a, b⟩)
  · rcases lists_note hl with ⟨k', -⟩ | a
    · cases k'; rw [show (noteList β i d l).stages (i, d) = [] from em.1] at hy; cases hy
    · exact h.picked i' d' l' k a hk y hy
  · rcases lists_note hl with ⟨k', -⟩ | a
    · cases k'; rw [show (noteList β i d l).live d = none from nl] at hy; cases hy
    · exact h.passed i' d' l' k y n a hk hy
/-- A planned attempt lies in the range of its pool, and no known draw of it fails. -/
theorem planned_sent (t : TidyBlocks β e) {pid a K v P'} (hp : e.plan (pid, a) = some (K, v)) (hP : β.pools pid = some P') {q} (hq : P'.S q ≠ Γ.u) :
    a + K ≤ P'.J ∧ ∃ y P'', β.sent (P'.S q, pid, a) = some (K, y) ∧ β.seat (P'.S q) pid = some P'' ∧ P''.p = q ∧ P''.S = P'.S ∧ P''.toss = P'.toss := by
  obtain ⟨-, P₀, m, cm, sum, c⟩ := t.plan pid a K v hp
  cases (show β.pools pid = some P₀ from m).symm.trans hP
  obtain ⟨o, ho, rfl, -⟩ := c q hq
  obtain ⟨y, P'', hs, st, -⟩ := t.opens _ _ _ o ho
  obtain ⟨P₁, m₁, -, -, -, j, -⟩ := t.sent _ _ _ _ _ hs
  cases (show β.pools pid = some P₁ from m₁).symm.trans hP
  have e' := seat_eq st hP
  exact ⟨j, y, P'', hs, st, StrictMono.injective (t.pools _ _ hP).1 (by rw [← e'.1]; exact (seat_at st ⟨q, by rw [e'.1]⟩).trans (by rw [e'.1])), e'.1, e'.2.1⟩
theorem planned_lt (t : TidyBlocks β e) {z P'} (h : Planned β e z) (hP : β.pools z.pid = some P') : z.j < P'.J := by
  obtain ⟨a, K, v, k, hp, lt, j, -⟩ := h
  obtain ⟨q, -, hq⟩ := honest_holder (t.pools _ _ hP).1 0
  have := (planned_sent t hp hP hq).1; omega
theorem planned_in {z} (h : Planned β e z) : InPlan e z.pid z.j := by
  obtain ⟨a, K, v, k, hp, lt, j, -⟩ := h; exact ⟨a, K, v, hp, by omega, by omega⟩
theorem number_inj (t : TidyBlocks β e) {pid pid' j j' P₁ P₂} (a : β.pools pid = some P₁) (b : β.pools pid' = some P₂) (c : j < P₁.J) (c' : j' < P₂.J)
    (h : β.base pid + j = β.base pid' + j') : (pid, j) = (pid', j') := by
  by_cases k : pid = pid'
  · subst k; rw [Nat.add_left_cancel h]
  · have := t.bases _ _ _ _ a b k; omega
theorem ready_of (t : TidyBlocks β e) (h : Tied g A x β e w T σ) (s : Seated .three P.S) {z : Attempt} (pl : Planned β e z) (un : (z.pid, z.j) ∉ e.placed)
    (hS : ∃ P' ∈ β.pools z.pid, P'.S = P.S) : Ready g A β w s T σ z := by
  obtain ⟨P', hP, eS⟩ := hS
  have lt := planned_lt t pl hP
  obtain ⟨a, K, v, k, hp, hk, j, ew, P₀, m, et⟩ := pl
  cases (show β.pools z.pid = some P₀ from m).symm.trans hP
  obtain ⟨s', kn, st, at', kw, sg⟩ := h.tossed _ _ _ hP lt
  obtain ⟨full, stage⟩ := sg.2 a K v k hp hk j
  rw [et, eS] at kw full; rw [stage un, et, ← ew] at at'
  refine ⟨⟨kn, at'.trans (by simp only [eS]), kw, fun c hc => ?_⟩, full, fun y ⟨G, ey⟩ => by_contra fun n => un (by have := h.read y n; rwa [ey] at this)⟩
  obtain ⟨q, hq, hu⟩ := honest_holder s c
  obtain ⟨-, y, P'', hs, st, ep, eS', et'⟩ := planned_sent t hp hP (q := q) (eS ▸ hu)
  have := h.sound _ _ _ _ y P'' hs st k hk c (ep ▸ hq) (by rw [eS', eS]; exact hc)
  rw [eS', eS, et', et, ← j, eval_drawn, eval_nonce, (kw c hc).1, (kw c hc).2] at this
  cases h₁ : Γ.D.nonce A (kn c).1 <;> cases h₂ : (kn c).2 <;> simp_all
theorem mem_live {l : List Attempt} {y z} (m : z ∈ liveOf l y) : z ∈ l := by
  obtain ⟨⟨p, q⟩, m', rfl⟩ := List.mem_map.1 m; exact (List.of_mem_zip (List.mem_filter.1 m').1).1
theorem seat_live (v i pid) : ({ β with live := v } : Books Γ).seat i pid = β.seat i pid := rfl
theorem at_live (v i d) : ({ β with live := v } : Books Γ).at i d = β.at i d := rfl
theorem tied_open {r y y' us} (t : TidyBlocks β e) (h : Tied g A x β e w T σ) (s : Seated .three P.S) (key : ∃ k, β.key = some (r, k)) (hl : β.lists (i, d) = some l)
    (same : ∀ i' l', β.lists (i', d) = some l' → l' = l) (eS : l.more.S = P.S) (pl : ∀ z ∈ l.places, Planned β e z) (rd : ∀ z ∈ l.places, Ready g A β w s T₁ σ z)
    (o : Off (fun c => ∃ pid S k, c = .shf pid S d k) T T₁) (lp : Looped g A x β l.mu r d P.S l.places us T₁ σ y T₂ y' σ₂)
    (wr : ∀ (n : ℕ) u, us[n]? = some u → view g w (pt (.shift (coinOf g w d l) d n)) = u) {lv₀ pc} (here : lv₀ d = some (y.map (·.2)))
    (off : ∀ d', d' ≠ d → lv₀ d' = β.live d') (pm : ∀ p, p ∈ pc ↔ (∃ z ∈ liveOf l.places y, (z.pid, z.j) = p) ∨ p ∈ e.placed) :
    Tied g A x { β with live := lv₀ } { e with placed := pc } w T₂ σ₂ := by
  have co : ∀ A y, T₂ (.coins A y) = T (.coins A y) := fun A y =>
    (lp.frame _ (by rintro (⟨_, -, _, h⟩ | ⟨_, h⟩) <;> cases h)).trans (o _ (by rintro ⟨_, _, _, h⟩; cases h))
  have nn : ∀ S pid toss j, nonces A T₂ S pid toss j = nonces A T S pid toss j := fun S pid toss j => funext fun c => by simp only [nonces, co]
  have n₁ : ∀ S pid toss j, nonces A T₁ S pid toss j = nonces A T S pid toss j := fun S => nonces_frame o fun _ _ ⟨_, _, _, h⟩ => by cases h
  have lv' : (lv₀ d).isSome := by rw [here]; rfl
  have lv : ∀ d', (β.live d').isSome → (lv₀ d').isSome := fun d' k => by
    by_cases e : d' = d
    · subst e; exact lv'
    · rwa [off _ e]
  refine ⟨⟨lp.key.trans h.key.1, h.key.2⟩, lp.length.trans h.count, fun pid P' j hP hj => ?_, fun c n => ?_, fun p m => ?_, fun mu m => ?_,
    fun i pid a K y P hs hP => h.7 i pid a K y P hs ((seat_live ..).symm.trans hP), fun i d c l P hc ha => h.8 i d c l P hc ((at_live ..).symm.trans ha), h.9,
    fun i' d' l' k y₀ n hl' hk hy hn => ?_⟩
  · obtain ⟨s', kn, st, a, kw, sg⟩ := h.tossed pid P' j hP hj
    by_cases k : ∃ z ∈ liveOf l.places y, number β z = β.base pid + j
    · obtain ⟨z, m, ez⟩ := k
      have p := pl z (mem_live m)
      obtain ⟨-, -, -, -, -, -, -, -, P₀, m₀, -⟩ := id p
      have ej := number_inj t m₀ hP (planned_lt t p m₀) hj ez
      obtain ⟨st', a'⟩ := lp.kinds _ _ _ _ a
      refine ⟨s', kn, st', a', kw, fun n => (n (by cases ej; exact planned_in p)).elim, fun a K v k hp lt j' => ⟨fun c hc => ?_, fun n => (n ?_).elim⟩⟩
      · rw [co]; exact (sg.2 a K v k hp lt j').1 c hc
      · exact (pm _).2 (.inl ⟨z, m, ej⟩)
    · refine ⟨s', kn, st, (lp.others _ fun z m e => k ⟨z, m, e⟩).trans a, kw, sg.1, fun a K v k hp lt j' => ⟨fun c hc => ?_, fun n => ?_⟩⟩
      · rw [co]; exact (sg.2 a K v k hp lt j').1 c hc
      · rw [nn]; exact (sg.2 a K v k hp lt j').2 fun m => n ((pm _).2 (.inr m))
  · by_cases f : (∃ z ∈ liveOf l.places y, NoiseOf z c) ∨ ∃ n, c = .num d n
    · rcases f with ⟨z, m, G, rfl⟩ | ⟨_, rfl⟩
      exacts [(pm _).2 (.inl ⟨z, m, rfl⟩), lv']
    by_cases f' : ∃ pid S k, c = .shf pid S d k
    · obtain ⟨_, _, _, rfl⟩ := f'; exact lv'
    have := h.read c (by rwa [lp.frame c f, o c f'] at n)
    cases c <;> first | exact lv _ this | exact (pm _).2 (.inr this) | exact this
  · rcases (pm _).1 m with ⟨z, m', rfl⟩ | m
    · exact planned_in (pl z (mem_live m'))
    · exact h.inPlan p m
  · rcases lp.placed mu m with rfl | m
    · exact ⟨i, d, l, hl, lv', rfl⟩
    · obtain ⟨i', d', l', a, b, c⟩ := h.placed mu m; exact ⟨i', d', l', a, lv _ b, c⟩
  · by_cases e : d' = d
    · subst e
      cases same _ _ hl'
      cases here.symm.trans hy
      obtain ⟨z, u, pk, kd, kn, a, b, c, f⟩ := lp.passed n hn
      obtain ⟨k', hk'⟩ := key
      cases hk'.symm.trans hk
      refine ⟨z, pk, kd, kn, ?_, by rw [eS, nn, ← n₁]; exact f⟩
      rw [eval_pick, a, Option.bind_some, wr n u b]
      cases u with
      | none => cases c
      | some u => rw [Option.bind_some, ← eval_overt g w (only_steer (fun _ => trivial) ..), steer_eq, h.key.2 _ hk']; exact congrArg (Option.map _) c
    · obtain ⟨z, pk, kd, kn, a, b⟩ := h.passed i' d' l' k y₀ n hl' hk ((off _ e).symm.trans hy) hn
      refine ⟨z, pk, kd, kn, a, (lp.others _ fun z' m e' => ?_).trans (by rw [nn]; exact b)⟩
      obtain ⟨_, st, -⟩ := (rd z' (mem_live m)).stage
      rw [e', b] at st; cases st
end Ogive.Three.Proof.CoreTie
