import Gyre.Party.Proof.SeedGuessState
/-! # Guess: the right side reads a secret only once it is shown -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids : Fin p.N → Seed} {a : ℕ}

abbrev Ix (p : Setup) (a : ℕ) := Fin a × (Bool ⊕ Slot p.N)
def toEarly : (Ix p a → Seed32) ≃ Early p a where
  toFun c m := (glue (c (m, .inl false)) (c (m, .inl true)), fun j => c (m, .inr j))
  invFun k y := match y.2 with | .inl false => lo (k y.1).1 | .inl true => hi (k y.1).1 | .inr j => (k y.1).2 j
  left_inv c := funext fun ⟨m, y⟩ => by rcases y with (_ | _) | j <;> simp [lo_glue, hi_glue]
  right_inv k := funext fun m => Prod.ext (halves.right_inv _) rfl
def seedAt (c : Ix p a → Seed32) (m : ℕ) : Seed32 := (timed (toEarly c) m 0).2 .session
theorem timed_at (c : Ix p a → Seed32) {m} (h : m < a) (w j) : (timed (toEarly c) m w).2 j = c (⟨m, h⟩, .inr j) := by simp [timed, h, toEarly]
def next (x : Move) (u : Right p) (e : Draw p) : Right p :=
  { u with st := reseed 0 (apply κ g H E Ends wide ids x u.st e).2, m := u.m + 1, dealt := match x with
    | .deliver n _ => if ∃ y ∈ u.st.procs[n]?, Waits y.member then update u.dealt n u.m else u.dealt | _ => u.dealt }
structure Steady (a n : ℕ) (u : Right p) : Prop where
  room : u.m + n ≤ a
  kept : ∀ (n : ℕ) y, u.st.procs[n]? = some y → Kept y
  past : ∀ (n : ℕ) y, u.st.procs[n]? = some y → ¬ Waits y.member → u.dealt n < u.m
  apart : ∀ (n n' : ℕ) y y', u.st.procs[n]? = some y → u.st.procs[n']? = some y' → ¬ Waits y.member → ¬ Waits y'.member →
    u.dealt n = u.dealt n' → n = n'
/-- Processes that have dealt stay as they are. -/
def Grows (u v : Right p) : Prop := ∀ (n : ℕ) y, u.st.procs[n]? = some y → ¬ Waits y.member →
  ∃ y', v.st.procs[n]? = some y' ∧ Later y y' ∧ v.dealt n = u.dealt n
theorem next_sound (hN : p.N ≤ 128) {n} {u : Right p} (h : Steady a (n + 1) u) (x : Move) (e : Draw p) :
    Steady a n (next (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x u e) ∧
      Grows u (next (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x u e) := by
  generalize hv : next x u e = v
  have hm : v.m = u.m + 1 := hv ▸ rfl
  have hd (k) : v.dealt k = u.dealt k ∨ v.dealt k = u.m ∧ (∃ b, x = .deliver k b) ∧ ∃ y ∈ u.st.procs[k]?, Waits y.member := by
    subst hv; cases x <;> try exact .inl rfl
    rename_i j b; simp only [next]; split
    · by_cases c : k = j
      · subst c; exact .inr ⟨update_self .., ⟨b, rfl⟩, ‹_›⟩
      · exact .inl (update_of_ne c ..)
    · exact .inl rfl
  have hd' (k b) (y) (c : x = .deliver k b) (hy : u.st.procs[k]? = some y) (w : Waits y.member) : v.dealt k = u.m := by
    subst hv c; simp only [next]; rw [if_pos ⟨y, hy, w⟩, update_self]
  have same (k y) (hy : u.st.procs[k]? = some y) (w : ¬ Waits y.member) : v.dealt k = u.dealt k :=
    (hd k).elim id fun ⟨_, _, y', h1, h2⟩ => by rw [hy] at h1; cases h1; exact absurd h2 w
  have hp (k : ℕ) : v.st.procs[k]? = ((apply κ g H E Ends wide ids x u.st e).2.procs[k]?).map fun y => { y with wallet.seed := 0 } := hv ▸ reseed_at ..
  have back (k : ℕ) (y') (hy : v.st.procs[k]? = some y') : Kept y' ∧ (¬ Waits y'.member →
      (∃ y, u.st.procs[k]? = some y ∧ ¬ Waits y.member) ∨ v.dealt k = u.m ∧ ∃ b, x = .deliver k b) := by
    rw [hp] at hy; obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    rcases apply_procs hN x h.kept e with c | ⟨y, c, c1, c2⟩ | ⟨j, y, z', c0, c, c1, -, c3⟩ <;> rw [c] at hz
    · exact ⟨h.kept k z hz, fun w => .inl ⟨z, hz, w⟩⟩
    · by_cases l : k < u.st.procs.length
      · rw [List.getElem?_append_left l] at hz; exact ⟨h.kept k z hz, fun w => .inl ⟨z, hz, w⟩⟩
      · rw [List.getElem?_append_right (by omega)] at hz
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hz); exact ⟨c1, fun w => absurd c2 w⟩
    · by_cases l : j = k
      · subst l; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 c0).1] at hz; cases hz
        refine ⟨c1, fun w => ?_⟩
        by_cases w' : Waits y.member
        · obtain ⟨b, hb⟩ := (c3 w').resolve_left w; exact .inr ⟨hd' _ b y hb c0 w', b, hb⟩
        · exact .inl ⟨y, c0, w'⟩
      · rw [List.getElem?_set_ne l] at hz; exact ⟨h.kept k z hz, fun w => .inl ⟨z, hz, w⟩⟩
  refine ⟨⟨by have := h.room; omega, fun k y hy => (back k y hy).1, fun k y hy w => ?_, fun k k' y y' hy hy' w w' c => ?_⟩, fun k y hy w => ?_⟩
  · rcases (back k y hy).2 w with ⟨z, hz, wz⟩ | ⟨c, -⟩
    · have := h.past k z hz wz; rw [same k z hz wz]; omega
    · omega
  · rcases (back k y hy).2 w with ⟨z, hz, wz⟩ | ⟨d, b, e1⟩ <;> rcases (back k' y' hy').2 w' with ⟨z', hz', wz'⟩ | ⟨d', b', e2⟩
    · exact h.apart k k' z z' hz hz' wz wz' (by rw [← same k z hz wz, c, same k' z' hz' wz'])
    · have := h.past k z hz wz; rw [same k z hz wz] at c; omega
    · have := h.past k' z' hz' wz'; rw [same k' z' hz' wz'] at c; omega
    · rw [e1] at e2; cases e2; rfl
  · have lt := (List.getElem?_eq_some_iff.1 hy).1
    rw [hp]
    rcases apply_procs hN x h.kept e with c | ⟨z, c, -⟩ | ⟨j, z, z', c0, c, -, c2, -⟩ <;> rw [c]
    · exact ⟨{ y with wallet.seed := 0 }, by rw [hy]; rfl, ⟨rfl, fun w => ⟨w, rfl⟩, id⟩, same k y hy w⟩
    · exact ⟨{ y with wallet.seed := 0 }, by rw [List.getElem?_append_left lt, hy]; rfl, ⟨rfl, fun w => ⟨w, rfl⟩, id⟩, same k y hy w⟩
    · by_cases l : j = k
      · subst l; rw [hy] at c0; cases c0; exact ⟨{ z' with wallet.seed := 0 }, by rw [List.getElem?_set_self lt]; rfl, c2, same j y hy w⟩
      · exact ⟨{ y with wallet.seed := 0 }, by rw [List.getElem?_set_ne l, hy]; rfl, ⟨rfl, fun w => ⟨w, rfl⟩, id⟩, same k y hy w⟩
/-- The draws that the run has read: the open slots of past moves, and the session seeds that were shown. -/
def Read (u : Right p) : Set (Ix p a) :=
  {y | (y.1.val < u.m ∧ ∃ j, y.2 = .inr j ∧ ¬ j.hid) ∨ (y.2 = .inr .session ∧ ∃ n ∈ u.shown, u.dealt n = y.1)}
theorem Grows.shown {u v : Right p} (h : Grows u v) {n} (hn : n ∈ u.shown) : n ∈ v.shown ∧ v.dealt n = u.dealt n := by
  obtain ⟨y, hy, s⟩ := hn; obtain ⟨y', a, b, c⟩ := h n y hy s.dealt; exact ⟨⟨y', a, b.2.2 s⟩, c⟩
theorem read_mono {u v : Right p} (h : Grows u v) (m : u.m ≤ v.m) : Read (a := a) u ⊆ Read v := fun _ hy =>
  hy.imp (fun c => ⟨c.1.trans_le m, c.2⟩) fun ⟨c, n, hn, e⟩ => ⟨c, n, (h.shown hn).1, (h.shown hn).2.trans e⟩
theorem seed_eq {n} {u : Right p} (h : Steady a n u) {c c' : Ix p a → Seed32} (e : ∀ i ∈ Read u, c i = c' i) {k} (hk : k ∈ u.shown) :
    seedAt c (u.dealt k) = seedAt c' (u.dealt k) := by
  obtain ⟨y, hy, s⟩ := id hk
  have lt : u.dealt k < a := by have := h.past k y hy s.dealt; have := h.room; omega
  simp only [seedAt, timed_at _ lt]; exact e _ (.inr ⟨rfl, k, hk, rfl⟩)
theorem findSome_congr {α β : Type} {l l' : List α} {F : α → Option β} (h : l.map F = l'.map F) : l.findSome? F = l'.findSome? F := by
  have e (l : List α) : l.findSome? F = (l.map F).findSome? id := by rw [List.findSome?_map]; rfl
  rw [e, e, h]
theorem reply_same (G : Table) (s : Drawn.State p) (f f' : ℕ → Seed32) (h : ∀ (n : ℕ) y, s.procs[n]? = some y → Shown y.member → f n = f' n) (x) :
    reply G (reseed f s) x = reply G (reseed f' s) x := by
  have o (l b) : opened (reseed f s) l b = opened (reseed f' s) l b := by
    unfold opened; congr 1
    refine findSome_congr (List.ext_getElem? fun n => ?_)
    rw [List.getElem?_map, List.getElem?_map, reseed_at, reseed_at]
    cases hy : s.procs[n]? with
    | none => rfl
    | some y =>
      simp only [Option.map_some]; split
      · rename_i r hr
        by_cases v : r.vote = .disclosed
        · rw [h n y hy ⟨r, hr, v⟩]
        · simp [v]
      · rfl
  obtain ⟨l, b⟩ := x; cases l <;> simp only [reply, o]
def drawAt (c : Ix p a → Seed32) (m : Fin a) : Draw p := fun j => c (m, .inr j)
/-- A move other than a read, among the first `a`. -/
theorem right_move (x : Move) (hx : ∀ y, x ≠ .hash y) (u : Right p) (h : u.m < a) :
    ∃ cast : Except Abort Bytes → x.Reply, ∀ c : Ix p a → Seed32, right κ g H E Ends wide ids (toEarly c) x u = .pure
      (cast (apply κ g H E Ends wide ids x (u.full (toEarly c)) (drawAt c ⟨_, h⟩)).1,
        next (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x u (drawAt c ⟨_, h⟩)) := by
  have e (c : Ix p a → Seed32) (w) : (timed (toEarly c) u.m w).2 = drawAt c ⟨_, h⟩ := funext fun j => timed_at c h w j
  cases x <;> first | exact absurd rfl (hx _) | exact ⟨id, fun c => by simp only [right, both, e]; exact PMF.map_const ..⟩
theorem next_eq (x : Move) (u : Right p) {e e' : Draw p} (h : ∀ j, ¬ j.hid → e' j = e j) :
    next (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x u e' =
      next (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x u e := by
  unfold next; rw [mend_eq h, state_eq]
abbrev isHash : Move → Bool := (· matches .hash _)
theorem kinds (x : Move) : (∃ y, x = .hash y) ∨ (∀ y, x ≠ .hash y) ∧ isHash x = false := by cases x <;> simp [isHash]
theorem right_keep (hN : p.N ≤ 128) (c : Ix p a → Seed32) (x u m) (h : Steady a m u) (hm : (!isHash x).toNat ≤ m) :
    ∀ r ∈ (right κ g H E Ends wide ids (toEarly c) x u).support, Steady a (m - (!isHash x).toNat) r.2 ∧ Read (a := a) u ⊆ Read r.2 := by
  intro r hr
  rcases kinds x with ⟨y, rfl⟩ | ⟨hx, e⟩
  · obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨{ h with }, fun _ h => h⟩
  · rw [e] at hm ⊢; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨cast, hc⟩ := right_move (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x hx u
      (show u.m < a by have := h.room; omega)
    rw [hc] at hr; cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨(next_sound hN h ..).1, read_mono (next_sound hN h ..).2 (Nat.le_succ _)⟩
theorem right_reads (hN : p.N ≤ 128) (c c' : Ix p a → Seed32) (x u m r) (h : Steady a m u) (hm : (!isHash x).toNat ≤ m)
    (sub : Read (a := a) u ⊆ Read r.2) (e : ∀ i ∈ Read r.2, c i = c' i) :
    right κ g H E Ends wide ids (toEarly c) x u r = right κ g H E Ends wide ids (toEarly c') x u r := by
  rcases kinds x with ⟨y, rfl⟩ | ⟨hx, k⟩
  · have (G : Table) : reply G (u.full (toEarly c)) y = reply G (u.full (toEarly c')) y :=
      reply_same G u.st _ _ (fun n z hz s => seed_eq h (fun i hi => e i (sub hi)) ⟨z, hz, s⟩) y
    simp only [right, both, this]
  rw [k] at hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
  have lt : u.m < a := by have := h.room; omega
  obtain ⟨cast, hc⟩ := right_move (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x hx u lt
  rw [hc, hc, PMF.pure_apply, PMF.pure_apply]
  by_cases q : r.2.m = u.m + 1
  swap
  · rw [if_neg fun e => q (by rw [e]; rfl), if_neg fun e => q (by rw [e]; rfl)]
  have pub (j) (hj : ¬ Slot.hid j) : drawAt c' ⟨_, lt⟩ j = drawAt c ⟨_, lt⟩ j := (e _ (.inl ⟨by simp [q], j, rfl, hj⟩)).symm
  rw [next_eq x u pub]
  by_cases q' : r.2 = next (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x u (drawAt c ⟨_, lt⟩)
  swap
  · rw [if_neg fun e => q' (by rw [e]), if_neg fun e => q' (by rw [e])]
  obtain ⟨s1, s2⟩ := next_sound (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) hN h x (drawAt c ⟨_, lt⟩)
  rw [← q'] at s1 s2
  have := reply_eq (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x h.kept (drawAt c ⟨_, lt⟩)
    (drawAt c ⟨_, lt⟩) (drawAt c' ⟨_, lt⟩) (fun n => seedAt c (u.dealt n)) (fun n => seedAt c' (u.dealt n)) fun n b y hx hy ⟨y', h1, h2⟩ => by
      have sh : n ∈ r.2.shown := ⟨{ y' with wallet.seed := 0 }, by rw [q']; exact (reseed_at ..).trans (by rw [h1]; rfl), h2⟩
      have := seed_eq s1 e sh
      split <;> rename_i w
      · have d : r.2.dealt n = u.m := by rw [q', hx]; simp only [next]; rw [if_pos ⟨y, hy, w⟩, update_self]
        simpa only [d, seedAt, timed_at _ lt, drawAt] using this
      · obtain ⟨_, _, _, d⟩ := s2 n y hy w; rwa [d] at this
  rw [← mend_eq fun _ _ => rfl, ← mend_eq pub] at this
  have this : (apply κ g H E Ends wide ids x (u.full (toEarly c)) (drawAt c ⟨_, lt⟩)).1 =
    (apply κ g H E Ends wide ids x (u.full (toEarly c')) (drawAt c' ⟨_, lt⟩)).1 := this
  rw [this]
end Gyre.Party.Seeds
