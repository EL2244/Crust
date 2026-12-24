import Gyre.Party.Quantum.Proof.SeedHideLow
import Gyre.Keyed.Proof.SplitTools
import Gyre.Party.Proof.SeedProject
/-! # Hidden: coins of identity keys, and session seeds until they are disclosed -/
noncomputable section
namespace Gyre.Party.Seeds.Lifted
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids links : Fin p.N → Seed} {a : ℕ}
  {A : Input → Seed32} {s t : Tbl}

/-- Each process is fit, and while the run is alive each that has dealt meets `V`. -/
def Holds (a : ℕ) (V : Drawn.Proc p → Prop) (u : St p) : Prop := u.m ≤ a ∧ (∀ y ∈ u.st.procs, Fit y.member ∧ y.member.calls ≤ u.m) ∧
  (¬ u.dead → ∀ y ∈ u.st.procs, ¬ Waits y.member → V y)
theorem Holds.step {V} (ha : a < 2 ^ 64) (keep : ∀ y z : Drawn.Proc p, z.party = y.party → z.member.batch = y.member.batch → z.wallet = y.wallet → V y → V z)
    {x u w} (h : Holds a V u) (new : ¬ (step κ g H E Ends wide ids links a x u w).2.dead → ¬ a ≤ u.m → ∀ n b y B z, x = .deliver n b → ¬ 2 ^ 62 ≤ b.length →
      u.st.procs[n]? = some y → opens (base κ g) y.member b = some B → z.party = y.party → z.member.batch = B → z.wallet.seed = w.2 .session →
      (∀ l, z.wallet.keys l = w.2 (.key l) ∧ z.wallet.coins l = w.2 (.coin l)) → V z) : Holds a V (step κ g H E Ends wide ids links a x u w).2 := by
  by_cases c : a ≤ u.m
  · simpa only [Lifted.step, if_pos c] using h
  obtain ⟨-, -, e⟩ := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x w.2 fun y hy => (h.2.1 y hy).1
  have nd : ¬ (Lifted.step κ g H E Ends wide ids links a x u w).2.dead → ¬ u.dead := fun n d => n (step_dead x u w d)
  have es : (Lifted.step κ g H E Ends wide ids links a x u w).2.st = (apply κ g H E Ends wide ids x u.st w.2).2 := by simp only [Lifted.step, if_neg c]
  have em : (Lifted.step κ g H E Ends wide ids links a x u w).2.m = u.m + 1 := by simp only [Lifted.step, if_neg c]
  suffices ∀ z ∈ (apply κ g H E Ends wide ids x u.st w.2).2.procs, z ∈ u.st.procs ∨ (Fit z.member ∧ z.member.calls ≤ u.m + 1) ∧
      (¬ (Lifted.step κ g H E Ends wide ids links a x u w).2.dead → ¬ Waits z.member → V z) from
    ⟨by omega, fun z hz => em ▸ (this z (es ▸ hz)).elim (fun m => (h.2.1 z m).imp_right Nat.le_succ_of_le) (·.1),
      fun n z hz => (this z (es ▸ hz)).elim (h.2.2 (nd n) z) (·.2 n)⟩
  intro z hz
  rcases e with ⟨e, -⟩ | ⟨_, _, y, -, -, -, -, e, -, f, wt, cl⟩ | ⟨n, _, _, y, z', -, hy, e, G, cl, ph⟩ | ⟨n, b, y, z', hx, hb, hy, e, G, Wt, -⟩
  · exact .inl (e ▸ hz)
  · rw [e] at hz
    exact (List.mem_append.1 hz).imp_right fun m => by rw [List.mem_singleton.1 m]; exact ⟨⟨f, by omega⟩, fun _ n => absurd wt n⟩
  · rw [e] at hz
    refine (List.mem_or_eq_of_mem_set hz).imp_right ?_
    rintro rfl
    have m := List.mem_of_getElem? hy
    refine ⟨⟨G.fit, by have := (h.2.1 y m).2; omega⟩, fun n wz => ?_⟩
    have wy : ¬ Waits y.member := fun c => wz (by unfold Waits; rw [ph]; exact c)
    exact keep y z G.party (G.dealt wy).2.1 (G.dealt wy).2.2 (h.2.2 (nd n) y m wy)
  · rw [e] at hz
    refine (List.mem_or_eq_of_mem_set hz).imp_right ?_
    rintro rfl
    have m := List.mem_of_getElem? hy
    have cl := (h.2.1 y m).2
    obtain ⟨G, cl'⟩ := G (by omega)
    refine ⟨⟨G.fit, by omega⟩, fun nn wz => ?_⟩
    by_cases wy : Waits y.member
    · have := Wt wy
      cases hB : opens (base κ g) y.member b with
      | none => rw [hB] at this; exact absurd this wz
      | some B => rw [hB] at this; exact new nn c n b y B z hx hb hy hB G.party this.2.1 this.2.2.1 this.2.2.2
    · exact keep y z G.party (G.dealt wy).2.1 (G.dealt wy).2.2 (h.2.2 (nd nn) y m wy)
theorem celled_session {x : Move} {u : St p} {w w' : Fresh p} (nd : ¬ (step κ g H E Ends wide ids links a x u w').2.dead) (c : ¬ a ≤ u.m) :
    (celled κ g A x u w).2 .session = (dealing κ g x u.st).elim (w.2 .session) (A ∘ inp) := by
  simp only [step, if_neg c, not_or] at nd
  simp only [celled]
  cases e : dealing κ g x u.st with
  | none => rfl
  | some y => rw [Option.filter_some, if_pos (by simpa using fun m => nd.2.2.1 ⟨y, e, m⟩)]
theorem dealing_of {n b y B} {st : Drawn.State p} (hb : ¬ 2 ^ 62 ≤ b.length) (hy : st.procs[n]? = some y) (hB : opens (base κ g) y.member b = some B) :
    dealing κ g (.deliver n b) st = some (B.sid ++ word y.party) := by simp only [dealing, if_neg hb, hy, Option.bind_some, hB, Option.map_some]
def Seeded (A : Input → Seed32) (y : Drawn.Proc p) : Prop := y.wallet.seed = A (inp (cellBy y))
def Laid (A : Input → Seed32) (t : Tbl) (y : Drawn.Proc p) : Prop := Seeded A y ∧
  ∀ l, y.wallet.keys l = t (.key, inp (cellOf y l), false) ∧ y.wallet.coins l = t (.coin, inp (cellOf y l), false)
theorem holds_start (V) (kem) : Holds a V (start links kem : St p) := ⟨Nat.zero_le _, by simp [start, blank], by simp [start, blank]⟩
theorem laid_step (ha : a < 2 ^ 64) (x u w) (h : Holds a (Laid A t) u) : Holds a (Laid A t) (step κ g H E Ends wide ids links a x u
    (above κ g wide ids links 3 s x u (pullNew κ g wide ids links 3 t x u (celled κ g A x u w)))).2 := by
  refine h.step ha (fun y z e₁ e₂ e₃ v => by simpa only [Laid, Seeded, cellBy, cellOf, e₁, e₂, e₃] using v) ?_
  rintro nd c n b y B z rfl hb hy hB e₁ e₂ e₃ e₄
  have ss := celled_session (A := A) (w := w) nd c
  rw [dealing_of hb hy hB] at ss
  simp only [above, show ¬ 3 < 1 by decide, show ¬ 3 < 2 by decide, lt_irrefl, if_false] at nd e₃ e₄
  by_cases G : New u.τ (only 3 (at' κ g wide ids links (.deliver n b) u (celled κ g A (.deliver n b) u w)))
  · rw [pullNew, if_pos G] at e₃ e₄
    have sd : z.wallet.seed = (celled κ g A (.deliver n b) u w).2 .session := e₃
    refine ⟨by rw [Seeded, sd, ss, cellBy, e₁, e₂]; rfl, fun l => ?_⟩
    simpa only [pull, only, level, if_true, at', place, if_neg hb, hy, Option.bind_some, hB, Option.map_some, Option.elim_some, cellOf, sd, e₁, e₂] using e₄ l
  · rw [pullNew, if_neg G] at nd
    simp only [step, if_neg c, not_or, not_not] at nd
    have sub {j y} : y ∈ only 3 (at' κ g wide ids links (.deliver n b) u (celled κ g A (.deliver n b) u w)) j →
        y ∈ at' κ g wide ids links (.deliver n b) u (celled κ g A (.deliver n b) u w) j := by unfold only; split; exacts [id, by simp]
    exact (G ⟨fun j y h => nd.2.1.1 j y (sub h), fun j j' y h h' => nd.2.1.2 j j' y (sub h) (sub h')⟩).elim
/-- The point lies under the session seed of a cell that has not disclosed. -/
def Aims (A : Input → Seed32) (st : Drawn.State p) (x : Label × Input) : Prop := ∃ c ∉ Told st, Touch (Keyed p A c) x
theorem inp_self (b : Input) : inp b.1 = b := by unfold inp; rw [dif_pos b.2]
theorem differ_top (hN : p.N ≤ 128) {k : Early p a} {u : St p} {x} (h : Holds a (Laid A t) u) (d : Differ g 3 (P₃ k A) s t u x) :
    ¬ u.dead ∧ (Touch (Hedged k) x ∨ Aims A u.st x) := by
  have nd : ¬ u.dead := fun c => by simp [Differ, seenW, c] at d
  refine ⟨nd, by_contra fun c => ?_⟩
  simp only [Differ, seenW, nd, seen, lt_irrefl, not_false_eq_true, and_self, if_true, if_false, Bool.false_eq_true, false_and] at d
  obtain ⟨c₁, c₂⟩ := not_or.1 c
  obtain ⟨l, b⟩ := x
  have len {y} (m : y ∈ u.st.procs) (sh : Shown y.member) : y.member.batch.sid.length = 64 := ((h.2.1 y m).1.dealt (not_waits.1 (shown_dealt sh))).2.2
  have keyed {tg} (hl : l = .dealtKey ∧ tg = .key ∨ l = .spareCoins ∧ tg = .coin) : whole ((P₃ k A).piecewise t s) tg b =
      (Drawn.opened u.st l b.1).elim (whole s tg b) (inset (whole s tg b)) := by
    have tgs : tg = .key ∨ tg = .coin := hl.imp (·.2) (·.2)
    have ns (v) : (tg, b, v) ∉ Hedged k := fun m => by rcases tgs with rfl | rfl <;> cases m.1
    have hi : (tg, b, true) ∉ P₃ k A := fun m => m.elim (ns _) fun m => by obtain ⟨_, m⟩ := Set.mem_iUnion.1 m; cases m.2.1
    rw [whole, Set.piecewise_eq_of_notMem _ _ _ hi]
    cases e : Drawn.opened u.st l b.1 with
    | some v =>
      obtain ⟨n, y, j, hy, sh, eb, ev⟩ := opened_some e
      have m := List.mem_of_getElem? hy
      obtain ⟨sd, ks⟩ := h.2.2 nd y m (shown_dealt sh)
      have lo : (tg, b, false) ∈ P₃ k A := .inr (Set.mem_iUnion.2 ⟨cellBy y, tgs, rfl, by simp [cellBy, len m sh, word_len], j, by
        rw [← sd]; exact eb⟩)
      rw [Set.piecewise_eq_of_mem _ _ _ lo, Option.elim_some, whole, inset_glue, ev]
      have := ks j; rw [← eb, inp_self] at this
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [by rw [if_pos rfl, this.1], by rw [if_neg (by simp), this.2]]
    | none =>
      rw [Set.piecewise_eq_of_notMem]; · rfl
      rintro (m | m); · exact ns _ m
      obtain ⟨c, m⟩ := Set.mem_iUnion.1 m
      obtain ⟨y, my, sh, rfl⟩ : c ∈ Told u.st := by_contra fun n => c₂ ⟨c, n, tg, false, by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, m⟩
      obtain ⟨-, -, -, j, eb⟩ := m
      obtain ⟨n, hy⟩ := List.getElem?_of_mem my
      exact opened_none hN (hl.imp (·.1) (·.1)) hy sh (len my sh) (by rw [cellOf, (h.2.2 nd y my (shown_dealt sh)).1]; exact eb ▸ e)
  have other (n₁ : l ≠ .dealtKey) (n₂ : l ≠ .spareCoins) : merge g ((P₃ k A).piecewise t s) (l, b) = merge g s (l, b) := by_contra fun ne => by
    obtain ⟨tg, v, e, m | m⟩ := touch_of ne
    · exact c₁ ⟨tg, v, e, m⟩
    · obtain ⟨_, m⟩ := Set.mem_iUnion.1 m; exact (tag_key e m.1).elim n₁ n₂
  cases l
  case dealtKey => exact d (keyed (.inl ⟨rfl, rfl⟩))
  case spareCoins => exact d (keyed (.inr ⟨rfl, rfl⟩))
  all_goals exact d (other (by simp) (by simp))

/-! ## The game that holds no session seed -/
def full (A : Input → Seed32) (st : Drawn.State p) : Drawn.State p := reseed (fun n => (st.procs[n]?).elim 0 fun y => A (inp (cellBy y))) st
def blindStep (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids : Fin p.N → Seed) (a : ℕ) (A : Input → Seed32)
    (x : Move) (u : Drawn.State p × ℕ) (w : Fresh p) : Except Abort Bytes × Drawn.State p × ℕ := if a ≤ u.2 then (throw .outOfTurn, u) else
  ((apply κ g H E Ends wide ids x (full A u.1) (mend w.2 fun _ => (dealing κ g x u.1).elim (w.2 .session) (A ∘ inp))).1,
    reseed 0 (apply κ g H E Ends wide ids x u.1 w.2).2, u.2 + 1)
def blind (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids : Fin p.N → Seed) (a : ℕ) (s : Tbl) (A : Input → Seed32) :=
  both (σ := Drawn.State p × ℕ) (fun x u => .pure (reply (merge g s) (full A u.1) x, u)) fun x u => (unif (Fresh p)).map (blindStep κ g H E Ends wide ids a A x u)
theorem told_reseed (f) (st : Drawn.State p) : Told (reseed f st) = Told st := Set.ext fun c => by
  simp only [Told, Set.mem_setOf_eq, List.mem_iff_getElem?, reseed_get, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, ⟨n, y, h, rfl⟩, r⟩ => ⟨y, ⟨n, h⟩, r⟩, fun ⟨y, ⟨n, h⟩, r⟩ => ⟨_, ⟨n, y, h, rfl⟩, r⟩⟩
theorem full_reseed (st : Drawn.State p) : full A (reseed 0 st) = full A st := by
  rw [full, reseed_reseed, full]; congr 1; funext n; rw [reseed_get]; cases st.procs[n]? <;> rfl
theorem dealing_reseed (f) (x : Move) (st : Drawn.State p) : dealing κ g x (reseed f st) = dealing κ g x st := by
  cases x <;> simp only [dealing, reseed_get]
  rename_i n b; cases st.procs[n]? <;> rfl
theorem to_blind (ha : a < 2 ^ 64) (k : Early p a) {α : Type} (𝒩 : Run α) (kem) (φ : α → Drawn.State p → Prop) (hφ : ∀ y st, φ y st → φ y (reseed 0 st)) :
    mean (lawWith (D κ g H E Ends wide ids links a 3 (hedged κ g k A) s) 𝒩 (start links kem)) (fun r => ind (¬ r.2.dead ∧ φ r.1 r.2.st)) ≤
      mean (lawWith (blind κ g H E Ends wide ids a s A) 𝒩 (blank kem, 0)) fun r => ind (φ r.1 r.2.1) := by
  refine until_bad (Bad := (·.dead)) (Inv := fun u v => v = (reseed 0 u.st, u.m) ∧ Holds a (Seeded A) u) (host_keeps fun _ _ _ => step_dead _ _ _)
    (fun x u v h nd => ?_) 𝒩 (.inr ⟨rfl, holds_start _ _⟩) (fun _ => ind_le_one _) (fun _ d => ind_neg fun c => c.1 d)
    fun _ _ _ h => ind_mono fun c => h.1 ▸ hφ _ _ c.2
  obtain ⟨rfl, h⟩ := h
  have sd (n : ℕ) (y) (hy : u.st.procs[n]? = some y) (w : ¬ Waits y.member) : (u.st.procs[n]?).elim 0 (fun y => A (inp (cellBy y))) = y.wallet.seed := by
    rw [hy]; exact (h.2.2 nd y (List.mem_of_getElem? hy) w).symm
  refine both_coupled (f := fun x u => (seen g 3 s u x, u)) (f' := fun x (v : Drawn.State p × ℕ) => (reply (merge g s) (full A v.1) x, v))
    (B := fun u : St p => u.dead) (R := fun u v => v = (reseed 0 u.st, u.m) ∧ Holds a (Seeded A) u)
    (h := fun x u w => step κ g H E Ends wide ids links a x u (above κ g wide ids links 3 s x u (hedged κ g k A x u w)))
    (h' := blindStep κ g H E Ends wide ids a A)
    (fun x => .inr ⟨by simp only [seen, lt_irrefl, if_false, full_reseed]; exact (reply_reseed sd _ x).symm, rfl, h⟩) (fun x w => or_iff_not_imp_left.2 fun nd' => ?_) x
  have hs := h.step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (links := links) (x := x)
    (w := hedged κ g k A x u w) ha (fun y z e₁ e₂ e₃ v => by simpa only [Seeded, cellBy, e₁, e₂, e₃] using v) fun nd c n b y B z hx hb hy hB e₁ e₂ e₃ _ => by
      subst hx; rw [Seeded, e₃, hedged, celled_session nd c, dealing_of hb hy hB, cellBy, e₁, e₂]; rfl
  simp only [above, show ¬ 3 < 1 by decide, show ¬ 3 < 2 by decide, lt_irrefl, if_false] at nd' ⊢
  refine ⟨?_, ?_, hs⟩
  all_goals by_cases c : a ≤ u.m
  all_goals simp only [step, blindStep, c, if_true, if_false, full_reseed, dealing_reseed]
  · rw [full, (apply_reseed x _).2 sd]
    exact congrArg Prod.fst (apply_congr _ _ fun j => by
      cases j <;> first | exact .inl rfl | exact .inr rfl | exact .inr (celled_session (w := late k x u w) nd' c))
  · rw [apply_congr (d := (hedged κ g k A x u w).2) (d' := (celled κ g A x u w).2) x u.st fun j => by cases j <;> first | exact .inl rfl | exact .inr rfl,
      (apply_reseed x _).1, mend_eq (e := w.2) (e' := (celled κ g A x u w).2) fun j hj => by cases j <;> first | rfl | exact (hj trivial).elim, state_eq]
theorem reply_shown {f f' : ℕ → Seed32} {st : Drawn.State p} (h : ∀ (n : ℕ) y, st.procs[n]? = some y → Shown y.member → f n = f' n) (G : Table) (x) :
    reply G (reseed f st) x = reply G (reseed f' st) x := by
  have o (l b) : opened (reseed f (reseed f' st)) l b = opened (reseed f' st) l b := by
    generalize hs : reseed f' st = s'
    unfold opened reseed
    congr 1
    refine findSome_mapIdx _ _ _ _ fun n y hy => ?_
    dsimp only
    split <;> rename_i r hr
    · by_cases v : r.vote = .disclosed
      · rw [← hs, reseed_get, Option.map_eq_some_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [h n z hz ⟨r, hr, v⟩]
      · simp only [v, false_and, if_false]
    · rfl
  rw [reseed_reseed] at o
  obtain ⟨l, b⟩ := x; cases l <;> simp only [reply, o]
def Shows (u : Drawn.State p × ℕ) : Set Input := {i | ∃ c ∈ Told u.1, i = inp c}
theorem blind_aims (hN : p.N ≤ 128) (𝒩 : Run (Option (Label × Input))) (kem) : mean (unif (Input → Seed32)) (fun A =>
    mean (lawWith (blind κ g H E Ends wide ids a s A) 𝒩 (blank kem, 0)) fun r => ind (∃ x ∈ r.1, Aims A r.2.1 x)) ≤ μ₁ := by
  let Inv (u : Drawn.State p × ℕ) : Prop := ∀ (n : ℕ) y, u.1.procs[n]? = some y → Kept y
  have next (x : Move) (u) (hu : Inv u) (e : Draw p) : Inv (reseed 0 (apply κ g H E Ends wide ids x u.1 e).2, u.2 + 1) ∧
      Told u.1 ⊆ Told (apply κ g H E Ends wide ids x u.1 e).2 := by
    have := apply_procs (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) hN x hu e
    suffices (∀ y ∈ (apply κ g H E Ends wide ids x u.1 e).2.procs, Kept y) ∧ Told u.1 ⊆ Told (apply κ g H E Ends wide ids x u.1 e).2 from
      ⟨fun n y hy => by
        rw [reseed_get, Option.map_eq_some_iff] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact this.1 z (List.mem_of_getElem? hz), this.2⟩
    have old (y) (m : y ∈ u.1.procs) : Kept y := let ⟨n, h⟩ := List.getElem?_of_mem m; hu n y h
    rcases this with e | ⟨y, e, k, -⟩ | ⟨n, y, y', hy, e, k, L, -⟩
    · exact ⟨e ▸ old, fun c ⟨y, m, r⟩ => ⟨y, e ▸ m, r⟩⟩
    · exact ⟨fun z m => (List.mem_append.1 (e ▸ m)).elim (old z) fun m => List.mem_singleton.1 m ▸ k, fun c ⟨y, m, r⟩ => ⟨y, e ▸ List.mem_append_left _ m, r⟩⟩
    · refine ⟨fun z m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (old z) fun m => m ▸ k, fun c ⟨z, m, sh, r⟩ => ?_⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem m
      by_cases c : n = j
      · subst c; cases hy.symm.trans hj
        exact ⟨y', e ▸ List.mem_set (List.getElem?_eq_some_iff.1 hy).1 _, L.2.2 sh, by rw [← r, cellBy, L.1, (L.2.1 (shown_dealt sh)).2]; rfl⟩
      · exact ⟨z, List.mem_of_getElem? (i := j) (by rw [e, List.getElem?_set_ne c, hj]), sh, r⟩
  have one (A A' : Input → Seed32) (x : Move) (u) (hu : Inv u) (w : Fresh p) (h : ∀ i ∈ Shows (blindStep κ g H E Ends wide ids a A x u w).2, A i = A' i) :
      blindStep κ g H E Ends wide ids a A x u w = blindStep κ g H E Ends wide ids a A' x u w := by
    by_cases c : a ≤ u.2
    · simp only [blindStep, if_pos c]
    simp only [blindStep, if_neg c, Shows, told_reseed] at h ⊢
    refine Prod.ext (reply_eq x hu w.2 _ _ _ _ ?_) rfl
    rintro n b y rfl hy ⟨z, hz, sh⟩
    have tz := h _ ⟨_, ⟨z, List.mem_of_getElem? hz, sh, rfl⟩, rfl⟩
    obtain ⟨-, -, e⟩ := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (.deliver n b) w.2
      fun y m => let ⟨n, h⟩ := List.getElem?_of_mem m; (hu n y h).1
    have lt := (List.getElem?_eq_some_iff.1 hy).1
    have L : Later y z := by
      rcases apply_procs (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) hN (.deliver n b) hu w.2 with
        e | ⟨_, e, -⟩ | ⟨n', y₀, y', hy₀, e, -, L, -⟩ <;> rw [Option.mem_def, e] at hz
      · cases hy.symm.trans hz; exact ⟨rfl, fun h => ⟨h, rfl⟩, id⟩
      · rw [List.getElem?_append_left lt] at hz; cases hy.symm.trans hz; exact ⟨rfl, fun h => ⟨h, rfl⟩, id⟩
      · by_cases c : n' = n
        · subst c; rw [List.getElem?_set_self lt] at hz; cases hz; cases hy.symm.trans hy₀; exact L
        · rw [List.getElem?_set_ne c] at hz; cases hy.symm.trans hz; exact ⟨rfl, fun h => ⟨h, rfl⟩, id⟩
    split <;> rename_i wt
    · by_cases hb : 2 ^ 62 ≤ b.length
      · simp only [dealing, if_pos hb, Option.elim]
      cases hB : opens (base κ g) y.member b with
      | none => simp only [dealing, if_neg hb, hy, Option.bind_some, hB, Option.map_none, Option.elim]
      | some B =>
        rcases e with ⟨-, e⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, z', e, -, h', e', -, Wt, -⟩
        · exact absurd (e n b y rfl hy) hb
        · cases e
        · cases e
        cases e; cases h'.symm.trans hy
        rw [Option.mem_def, e', List.getElem?_set_self lt] at hz; cases hz
        have := Wt wt; rw [hB] at this
        rw [dealing_of hb hy hB]
        simpa only [cellBy, this.2.1, L.1, Option.elim, comp] using tz
    · rw [hy]; simpa only [cellBy, (L.2.1 wt).2, L.1, Option.elim] using tz
  have := Gyre.Keyed.secrets_le (blind κ g H E Ends wide ids a s) Shows Inv (fun A x u hu r hr => ?_) (fun A A' x u r hu _ h => ?_)
    (fun A r => ind (∃ x ∈ r.1, Aims A r.2.1 x)) μ₁ (fun o u A₀ hu => named_le _ (fun A x => Aims ((Shows u).piecewise A₀ A) u.1 x) (fun x => ?_) o)
    𝒩 (blank kem, 0) (fun n y h => by simp [blank] at h) 0
  · have e (A : Input → Seed32) : (Shows (blank kem, 0)).piecewise 0 A = A := funext fun i =>
      Set.piecewise_eq_of_notMem _ _ _ fun ⟨_, ⟨y, m, _⟩, _⟩ => by simp [blank] at m
    simpa only [e] using this
  · have mv (x : Move) (w : Fresh p) : Inv (blindStep κ g H E Ends wide ids a A x u w).2 ∧ Shows u ⊆ Shows (blindStep κ g H E Ends wide ids a A x u w).2 := by
      unfold blindStep; split
      · exact ⟨hu, subset_rfl⟩
      · exact ⟨(next x u hu w.2).1, fun i ⟨c, m, e⟩ => ⟨c, by rw [told_reseed]; exact (next x u hu w.2).2 m, e⟩⟩
    cases x <;> first | (rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨hu, subset_rfl⟩) | (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact mv _ w)
  · have mv (x : Move) (r : Except Abort Bytes × Drawn.State p × ℕ) (h : ∀ i ∈ Shows r.2, A i = A' i) :
        (unif (Fresh p)).map (blindStep κ g H E Ends wide ids a A x u) r = (unif (Fresh p)).map (blindStep κ g H E Ends wide ids a A' x u) r :=
      map_agree _ (fun w e => (one A A' x u hu w (e ▸ h)).symm.trans e) fun w e => (one A' A x u hu w (e ▸ fun i m => (h i m).symm)).symm.trans e
    cases x
    case hash y =>
      simp only [blind, both, PMF.pure_apply]
      by_cases c : r.2 = u
      · rw [full, reply_shown (f' := fun n => (u.1.procs[n]?).elim 0 fun y => A' (inp (cellBy y))) fun n z hz sh => by
          rw [hz]; exact h _ (c ▸ ⟨_, ⟨z, List.mem_of_getElem? hz, sh, rfl⟩, rfl⟩)]; rfl
      · rw [if_neg fun e => c (congrArg Prod.snd e), if_neg fun e => c (congrArg Prod.snd e)]
    all_goals exact mv _ r h
  · refine coord_le (i := inp ((x.2.1.drop 32).take 68)) fun A => le_trans (mean_ind_mono _ fun v _ ⟨c, nc, tg, b, _, _, _, lc, l, e⟩ => ?_)
      (one32 (fun v => x.2.1.take 32 = List.ofFn v) fun _ _ h h' => List.ofFn_injective (h.symm.trans h'))
    have ec : (x.2.1.drop 32).take 68 = c := by
      rw [show x.2.1 = _ from e, List.append_assoc, List.drop_left' (by simp), List.take_left' lc]
    have off : inp c ∉ Shows u := fun ⟨c', ⟨y, m, sh, e'⟩, e⟩ => nc ⟨y, m, sh, e'.trans (inp_inj (by omega) (by
      obtain ⟨n, hy⟩ := List.getElem?_of_mem m
      have := ((hu n y hy).1.dealt (not_waits.1 (shown_dealt sh))).2.2
      rw [← e', cellBy, List.length_append, this, word_len]; norm_num) e).symm⟩
    rw [show x.2.1 = _ from e, List.append_assoc, List.take_left' (by simp), Set.piecewise_eq_of_notMem _ _ _ off, ec, update_self]
theorem bound_hedged (x : Label × Input) : mean (unif (Early p a)) (fun k => ind (Touch (Hedged k) x)) ≤ 2 * a / 2 ^ 512 := by
  have one : mean (unif (Early p a)) (fun k => ind (∃ m, (x.2.1.drop 96).take 64 = List.ofFn (k m).1)) ≤ a * μ₂ :=
    some_le _ _ fun m => coord_le (i := m) fun f => by
      simp only [update_self]; rw [mean_unif_prod, mean_comm]
      exact mean_le _ fun _ _ => one64 (_ = List.ofFn ·) fun _ _ h h' => List.ofFn_injective (h.symm.trans h')
  have two : mean (unif (Early p a)) (fun k => ind (∃ m, (x.2.1.drop 96).take 64 = List.ofFn (hdg (k m).2))) ≤ a * μ₂ :=
    some_le _ _ fun m => coord_le (i := m) fun f => by simp only [update_self]; exact two_slots (j := .hedge false) (j' := .hedge true) (by simp) _
  refine ((mean_ind_mono _ fun k _ ⟨_, _, _, h⟩ => exists_or.1 h.2).trans (mean_ind_or_le ..)).trans ((add_le_add one two).trans_eq ?_)
  rw [← two_mul, div_eq_mul_inv, mul_assoc]
theorem hidden_of (hD : Draws) : Hidden := fun p κ g H E Ends wide a 𝒩 hN ha => by
  refine ⟨fun ids s => hidden_one hD hN ha 𝒩 s, fun ids links kem s => hidden_two hD hN ha 𝒩 kem s, fun ids links kem s => ?_⟩
  let run (A) := lawWith (blind κ g H E Ends wide ids a s A) 𝒩 (blank kem, 0)
  calc _ ≤ mean (unif (Early p a)) fun k => mean (unif (Input → Seed32)) fun A =>
        mean (run A) (fun r => ind (∃ x ∈ r.1, Touch (Hedged k) x)) + mean (run A) fun r => ind (∃ x ∈ r.1, Aims A r.2.1 x) := by
        refine mean_mono _ fun k _ => mean_mono _ fun A _ => ?_
        let φ (o : Option (Label × Input)) (st : Drawn.State p) : Prop := ∃ x ∈ o, Touch (Hedged k) x ∨ Aims A st x
        have dr := (hD p κ g H E Ends wide ids links a hN ha 3 (hedged κ g k A) (P₃ k A) s _ 𝒩
          (fun r => ind (¬ r.2.dead ∧ φ r.1 r.2.st)) (hedged_off κ g k A) fun _ _ _ j hj => by cases j <;> first | (cases hj; done) | rfl).1 (start links kem)
        refine le_trans (mean_mono _ fun t _ => mean_ind_mono _ fun r hr c => ?_) (dr.trans_le
          ((to_blind ha k 𝒩 kem φ fun o st h => by simpa only [φ, Aims, told_reseed] using h).trans
            ((mean_ind_mono _ fun r _ ⟨x, hx, h⟩ => h.imp (⟨x, hx, ·⟩) (⟨x, hx, ·⟩)).trans (mean_ind_or_le ..))))
        obtain ⟨x, hx, h⟩ := c
        have := differ_top hN (lawWith_inv (host_keeps (I := Holds a (Laid A t)) fun x u w => laid_step ha x u (late k x u w)) 𝒩 (holds_start _ _) r hr) h
        exact ⟨this.1, x, hx, this.2⟩
    _ ≤ 2 * a / 2 ^ 512 + μ₁ := by
        simp only [mean_add, mean_const]
        refine add_le_add ?_ (blind_aims hN 𝒩 kem)
        rw [mean_comm]; refine mean_le _ fun A _ => ?_
        rw [mean_comm]; exact mean_le _ fun r _ => named_le _ _ bound_hedged r.1
    _ = _ := by rw [one_div]
end Gyre.Party.Seeds.Lifted
