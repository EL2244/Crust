import Glaze.Game.Proof.Generated.PlantHidesDefs
/-! # Hidden seeds and keys: changes that keep the levels tied -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ α β : Type}

section Core
variable {C : Finset (Party ρ)} {R₀ : ℕ} {c c' : Core ρ} {p : Side ρ} {ω ω' : Names ρ} {A : Set (Entries ρ × Slot ρ)} {K K' : Set (Slot ρ × B32)}
  {T T' : Tab (Ora₅.Ans (ρ := ρ))} {v v' : Entries ρ} {i d : Party ρ} {U : PieceSet ρ} {G : Finset (Party ρ)} {s : SeedList ρ} {z : Ora₅ ρ}

/-! ## Dealers and keys -/
theorem dealer_not_mem (h : Deals d U) : d ∉ U.1 := mem_compl.1 (mem_of_min h)
theorem dealer_unique (h : Deals d U) (h' : Deals i U) : d = i := WithTop.coe_injective (h.symm.trans h')
theorem exists_dealer (h : i ∉ U.1) : ∃ d, Deals d U := min_of_mem (mem_compl.2 h)
theorem pick_spec (h : pick C G = some U) : C ⊆ U.1 ∧ Disjoint U.1 G := by
  unfold pick anyOf at h; split at h
  · next e => exact Option.some.inj h ▸ e.choose_spec
  · cases h
theorem pick_some (h : ∃ U : PieceSet ρ, C ⊆ U.1 ∧ Disjoint U.1 G) : ∃ U, pick C G = some U := ⟨_, dif_pos h⟩
theorem pick_none (h : ¬ Disjoint C G) : pick C G = none := dif_neg fun ⟨_, a, b⟩ => h (b.mono_left a)
/-- A group that meets `C` shares no hidden seed. -/
theorem among_reseed (h : ¬ Disjoint C G) (s₀ v) (s : SeedList ρ) : among (reseed C s₀ v s) G = among s G := funext fun U => by
  simp only [among, reseed]; split
  · next o => simp only [if_neg fun a : C ⊆ U.1 => h (o.mono_left a), Option.map_id']
  · rfl
theorem reseed_eq_none {s₀} : reseed C s₀ v s U = none ↔ s U = none := Option.map_eq_none_iff
theorem not_named (h : key C z = none) (v) : ¬ Named C ω A v z := fun ⟨_, _, e⟩ => by simp [h] at e
theorem Tabs.unique (h : Tabs C ω A c T) (a : Named C ω A v z) (b : Named C ω A v' z) : v = v' := by
  obtain ⟨s, a, e⟩ := a; obtain ⟨s', b, e'⟩ := b
  obtain ⟨rfl, e⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  exact h.inj _ _ _ a b e
theorem Salted.unique {salt salt'} (a : Salted c v salt) (b : Salted c v salt') : salt = salt' := by
  obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).1

/-! ## What the invariant gives -/
theorem Good.act_seed (g : Good C R₀ c) (h : c.got (v, i) = some s) (a : C ⊆ U.1) (b : i ∉ U.1) : (v, .inl U) ∈ act C c :=
  let ⟨d, e⟩ := exists_dealer b; ⟨a, d, e, (g.got v i s h).2.2.1 d fun x => dealer_not_mem e (a x)⟩
theorem Good.agreed (g : Good C R₀ c) (h : c.numbered v) (hi : i ∉ C) : Agreed C c v i := g.opened v i (g.numbered v h i hi)
/-- A view on which an honest party has not read its seeds has no number. -/
theorem Good.unripe (g : Good C R₀ c) (hi : i ∉ C) (h : c.got (v, i) = none) : ¬ Ripe c v := fun r => by
  obtain ⟨s, e, -⟩ := g.agreed r.1 hi
  simp [h] at e
theorem owned_le {tosses : Party ρ → ℕ} {sent : Party ρ × ℕ → Option Dig} {owner : Entries ρ × Party ρ → Option ℕ}
    (a : ∀ i, tosses i ≤ R₀ ∧ {run | sent (i, run) ≠ none}.encard ≤ tosses i)
    (b : ∀ v i run, owner (v, i) = some run → sent (i, run) ≠ none ∧ ∀ v', owner (v', i) = some run → v' = v) (d : Party ρ) :
    {v | owner (v, d) ≠ none}.encard ≤ R₀ := by
  refine le_trans (Set.encard_le_encard_of_injOn (f := fun v => (owner (v, d)).getD 0) (fun v h => ?_) fun v h w h' e => ?_)
    ((a d).2.trans (Nat.cast_le.2 (a d).1))
  · obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 h
    simpa [e] using (b v d r e).1
  · obtain ⟨r, x⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨r', y⟩ := Option.ne_none_iff_exists'.1 h'
    simp only [x, y, Option.getD_some] at e
    exact (b w d r' y).2 v (e ▸ x)
theorem Good.owned (g : Good C R₀ c) (h : c.numbered v) (hi : i ∉ C) : c.owner (v, i) ≠ none :=
  let ⟨s, e, _⟩ := g.agreed h hi; (g.got v i s e).2.2.1 i hi
theorem Good.views_le (g : Good C R₀ c) (s : Slot ρ) : views (act C c) s ≤ R₀ := by
  by_cases e : ∃ v, (v, s) ∈ act C c; swap
  · rw [views, Set.eq_empty_of_forall_notMem (s := {v | (v, s) ∈ act C c}) fun v h => e ⟨v, h⟩]; simp
  obtain ⟨v, e⟩ := e
  rcases s with U | G
  · obtain ⟨-, d, e, -⟩ := e
    refine le_trans (Set.encard_le_encard ?_) (owned_le g.tosses g.owner d)
    exact fun w ⟨_, d', a, b⟩ => dealer_unique a e ▸ b
  · obtain ⟨-, a, b⟩ := g.noises v G e
    obtain ⟨j, b⟩ := nonempty_iff_ne_empty.2 b
    exact (Set.encard_le_encard fun w h => g.owned (g.noises w G h).1.1 (disjoint_right.1 a b)).trans (owned_le g.tosses g.owner j)
/-- Honest parties of a group hash the same seeds. -/
theorem Good.among_eq (g : Good C R₀ c) (h : c.numbered v) (a : Disjoint C G) {l s'} (hi : i ∈ G) (hl : l ∈ G) (e : c.got (v, i) = some s)
    (e' : c.got (v, l) = some s') (s₀) : among (reseed C s₀ v s') G = among (reseed C s₀ v s) G := funext fun U => by
  obtain ⟨s₁, x, y⟩ := g.agreed h (disjoint_right.1 a hi)
  obtain rfl := Option.some.inj (e.symm.trans x)
  simp only [among]; split
  · next o =>
    have := y l (disjoint_right.1 a hl) U (disjoint_right.1 o hi) (disjoint_right.1 o hl)
    simp only [e', Option.map_some, Option.some.injEq] at this
    simp only [reseed, this]
  · rfl
/-- The key of a point that hashes the common seeds of a group apart from `C`. -/
theorem Good.key_among (g : Good C R₀ c) (e : c.got (v, i) = some s) (hi : i ∈ G) (h : ∃ U : PieceSet ρ, C ⊆ U.1 ∧ Disjoint U.1 G) :
    ∃ x, (v, x) ∈ act C c ∧ ((pick C G).bind fun U => (among (reseed C (front ω) v s) G U).map (Sum.inl U, ·)) = some (x, ω (v, x)) := by
  obtain ⟨U, k⟩ := pick_some h
  obtain ⟨a, b⟩ := pick_spec k
  have o := disjoint_right.1 b hi
  obtain ⟨x, w⟩ := Option.ne_none_iff_exists'.1 (mt ((g.got v i s e).2.1 U).1 o)
  exact ⟨.inl U, g.act_seed e a o, by simp [k, among, reseed, b, w, a, front]⟩

/-! ## The public table -/
/-- Points that are written when a coin or a commitment opens. -/
def Late : Ora₅ ρ → Prop | .coin .. | .commit .. => True | _ => False
theorem Good.table (g : Good C R₀ c) (keep : ∀ v x y, c.table (.salt v x) = some y → T (.salt v x) = some y) : Good C R₀ { c with table := T } :=
  have r {v} (h : Ripe c v) : Ripe { c with table := T } v := let ⟨a, salt, rho, b⟩ := h; ⟨a, salt, rho, keep _ _ _ b⟩
  ⟨g.tosses, g.owner, g.got, g.mail, g.opened, g.numbered, g.hidden, fun v U h => ⟨r (g.pieces v U h).1, (g.pieces v U h).2⟩,
    fun v G h => ⟨r (g.noises v G h).1, (g.noises v G h).2⟩, fun v a b h => r (g.pairs v a b h)⟩
/-- What is owed reads salts on ripe views alone. -/
theorem Owes.salted (g : Good C R₀ c) {coins} {a} (keep : ∀ v salt, Ripe c v → Salted { c with table := T, coins } v salt → Salted c v salt)
    (h : Owes C ω { c with table := T, coins } z a) : Owes C ω c z a := by
  cases z with
  | piece s salt U => obtain ⟨v, x, y, w⟩ := h; exact ⟨v, x, y, keep v salt (g.pieces v U (by simp [show c.pieces (v, U) = _ from x])).1 w⟩
  | noise s salt G => obtain ⟨v, x, y, w⟩ := h; exact ⟨v, x, y, keep v salt (g.noises v G (by simp [show c.noises (v, G) = _ from x])).1 w⟩
  | pairKey i l s salt => obtain ⟨v, x, y, w⟩ := h; exact ⟨v, x, keep v salt (g.pairs v i l (by simp [show c.pairs (v, i, l) = _ from x])) y, w⟩
  | _ => exact h
theorem keeps_salts (free : c.table z = none ∨ Late z) (a) (v x y) (e : c.table (.salt v x) = some y) : update c.table z a (.salt v x) = some y := by
  rw [update_of_ne, e]
  rintro rfl
  exact free.elim (by simp [e]) id
/-- Both levels write the same value at a point that names no secret. -/
theorem Tie.set (h : Tie C R₀ ω A K c p) (un : ∀ v, ¬ Named C ω A v z) (free : c.table z = none ∨ Late z) (k : ∀ x, key C z = some x → x ∈ K) (a) :
    Tie C R₀ ω A K { c with table := update c.table z (some a) } { p with table := update p.table z (some a) } := by
  have keep := keeps_salts free (some a)
  refine ⟨⟨fun w n => ?_, h.tabs.inj, fun v w n b => ?_, fun w b o => ?_⟩, ⟨h.holds.1, h.holds.2, h.holds.3, h.holds.4⟩, h.good.table keep, h.act,
    fun x ⟨w, e, e'⟩ => ?_⟩
  · show update p.table z (some a) w = update c.table z (some a) w
    by_cases e : w = z
    · subst e; simp only [update_self]
    · simp only [update_of_ne e, h.tabs.pub w n]
  · exact (update_of_ne (by rintro rfl; exact un v n) ..).trans (h.tabs.blank v w n (by cases w <;> exact b))
  · have o' := Owes.salted (T := update c.table z (some a)) (coins := c.coins) h.good
      (fun v salt ⟨_, salt', rho, r⟩ x => (Salted.unique x ⟨rho, keep _ _ _ r⟩) ▸ ⟨rho, r⟩) o
    have e := h.tabs.full w b o'
    refine (update_of_ne ?_ ..).trans e
    rintro rfl
    rcases free with f | f
    · simp [h.tabs.pub w un, f] at e
    · cases w <;> first | exact f | exact o'
  · by_cases c : w = z
    · exact k x (c ▸ e')
    · exact h.asked ⟨w, fun n => e ((update_of_ne c ..).trans n), e'⟩
theorem Tie.mono (h : Tie C R₀ ω A K c p) (k : K ⊆ K') : Tie C R₀ ω A K' c p := ⟨h.tabs, h.holds, h.good, h.act, h.asked.trans k⟩

/-! ## Cells apart -/
/-- Level 3 fills cells of the view `v`, and level 2 writes the points that stand for them. -/
theorem Tabs.write (h : Tabs C ω A c T) (v) (tab : c'.table = c.table)
    (hT : ∀ z, T' z = T z ∨ T z = none ∧ Named C ω A v z ∧ ¬ Blank c' v z) (hB : ∀ v z, Blank c' v z → Blank c v z)
    (hO : ∀ z a, Owes C ω c' z a → Owes C ω c z a ∨ T' z = some a) : Tabs C ω A c' T' := by
  refine ⟨fun z n => ?_, h.inj, fun w z n b => ?_, fun z a o => (hO z a o).elim (fun o => ?_) id⟩
  · exact ((hT z).resolve_right fun x => n v x.2.1).trans (tab ▸ h.pub z n)
  · exact ((hT z).resolve_right fun x => x.2.2 (h.unique n x.2.1 ▸ b)).trans (h.blank w z n (hB w z b))
  · have e := h.full z a o
    exact ((hT z).resolve_right fun x => by simp [e] at x).trans e
theorem Tabs.frame (h : Tabs C ω A c T) (tab : c'.table = c.table) (hB : ∀ v z, Blank c' v z → Blank c v z)
    (hO : ∀ z a, Owes C ω c' z a → Owes C ω c z a) : Tabs C ω A c' T :=
  h.write (fun _ => {}) tab (fun _ => .inl rfl) hB fun z a o => .inl (hO z a o)

/-! ## New secrets -/
theorem reseed_congr (g : Good C R₀ c) (e : ∀ x ∈ act C c, ω' x = ω x) (h : c.got (v, i) = some s) :
    reseed C (front ω') v s = reseed C (front ω) v s := funext fun U => by
  rcases w : s U with _ | x
  · simp only [reseed, w, Option.map_none]
  · simp only [reseed, w, Option.map_some]; split
    · next a => exact congrArg some (e _ (g.act_seed h a (mt ((g.got v i s h).2.1 U).2 (by simp [w]))))
    · rfl
theorem Holds.congr (h : Holds C (front ω) c p) (g : Good C R₀ c) (e : ∀ x ∈ act C c, ω' x = ω x) : Holds C (front ω') c p := by
  refine ⟨fun v U l => (h.mail v U l).trans ?_, fun v i => (h.got v i).trans ?_, h.opened,
    fun v i run s a b => (h.seeds v i run s a b).trans (reseed_congr g e b).symm⟩
  · rcases w : c.mail (v, U, l) with _ | x
    · rfl
    · simp only [Option.map_some]; split
      · next a => exact congrArg some (e _ (g.mail v U l x a w).2.1).symm
      · rfl
  · rcases w : c.got (v, i) with _ | s
    · rfl
    · exact congrArg some (reseed_congr g e w).symm
theorem Owes.congr (g : Good C R₀ c) (e : ∀ x ∈ act C c, ω' x = ω x) {a} (h : Owes C ω' c z a) : Owes C ω c z a := by
  cases z with
  | digest v U s => exact ⟨h.1, h.2.trans (e _ (g.hidden v U (by simp [h.1])))⟩
  | piece s salt U => obtain ⟨v, x, y, w⟩ := h; exact ⟨v, x, y.trans (e _ (g.pieces v U (by simp [x])).2), w⟩
  | noiseKey G s => obtain ⟨v, x, y, i, hi, s', w, rfl⟩ := h; exact ⟨v, x, y.trans (e (v, .inr G) x), i, hi, s', w, by rw [reseed_congr g e w]⟩
  | noise s salt G => obtain ⟨v, x, y, w⟩ := h; exact ⟨v, x, y.trans (e (v, .inr G) (show c.noises (v, G) ≠ none by simp [x])), w⟩
  | pairKey i l s salt => obtain ⟨v, x, y, i, hi, s', w, rfl⟩ := h; exact ⟨v, x, y, i, hi, s', w, by rw [reseed_congr g e w]⟩
  | _ => exact h
variable {N : Finset (Slot ρ)} {x : Slot ρ → B32}
theorem fresh_old (free : ∀ s ∈ N, (v, s) ∉ A) (y) (hy : y ∈ A) : fresh ω v N x y = ω y :=
  if_neg fun ⟨a, b⟩ => free _ b (a ▸ hy)
theorem fresh_new {s} (h : s ∈ N) : fresh ω v N x (v, s) = x s := if_pos ⟨rfl, h⟩
/-- New secrets that meet no string that was asked and no earlier secret. -/
theorem Tabs.fresh (h : Tabs C ω (act C c) c T) (g : Good C R₀ c) (free : ∀ s ∈ N, (v, s) ∉ act C c)
    (ok : ¬ Meets (act C c) (asked C c) ω N x) : Tabs C (fresh ω v N x) (act C c ∪ {y | y.1 = v ∧ y.2 ∈ N}) c T := by
  have old := fresh_old (ω := ω) (x := x) free
  refine ⟨fun z n => h.pub z fun w ⟨s, a, e⟩ => n w ⟨s, .inl a, by rw [old _ a, e]⟩, fun w w' s a b e => ?_, fun w z ⟨s, a, e⟩ b => ?_,
    fun z a o => h.full z a (o.congr g old)⟩
  · rcases a with a | ⟨rfl, a⟩ <;> rcases b with b | ⟨rfl, b⟩
    · exact h.inj _ _ s a b (by rwa [old _ a, old _ b] at e)
    · exact (ok ⟨s, b, .inr ⟨w, a, by rwa [old _ a, fresh_new b] at e⟩⟩).elim
    · exact (ok ⟨s, a, .inr ⟨w', b, by rw [old _ b, fresh_new a] at e; exact e.symm⟩⟩).elim
    · rfl
  · rcases a with a | ⟨rfl, a⟩
    · exact h.blank w z ⟨s, a, by rwa [old _ a] at e⟩ b
    · rw [fresh_new a] at e
      rw [h.pub z fun w' ⟨s', a', e'⟩ => ?_]
      · exact by_contra fun n => ok ⟨s, a, .inl ⟨z, n, e⟩⟩
      · obtain ⟨rfl, e⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
        exact ok ⟨s, a, .inr ⟨w', a', e.symm⟩⟩
end Core

/-! ## Reads and resources -/
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {ω : Names Γ.ρ} {A : Set (Entries Γ.ρ × Slot Γ.ρ)}
  {K : Set (Slot Γ.ρ × B32)} {m u : Mach Γ R} {p : Side Γ.ρ}
/-- A read at a point that names no secret. -/
theorem Close.read (h : Close C R₀ ω A K m u) {z} (un : ∀ v, ¬ Named C ω A v z) (k : ∀ x, key C z = some x → x ∈ K) :
    Tracks (Both (Close C R₀ ω A K)) (m.read z) (u.read z) := by
  obtain ⟨p, rfl, t⟩ := id h
  unfold Mach.read
  rw [show (lower u p).table z = u.table z from t.tabs.pub z un]
  rcases e : u.table z with _ | a
  · exact .both _ fun a => ⟨rfl, _, rfl, t.set un (.inl e) k a⟩
  · exact .pure ⟨rfl, h⟩
theorem Close.read' (h : Close C R₀ ω A K m u) {z} (k : key C z = none) : Tracks (Both (Close C R₀ ω A K)) (m.read z) (u.read z) :=
  h.read (not_named k) (by simp [k])
theorem read_leaves (u : Mach Γ R) (z) : Leaves (fun r => ∃ T, r.2 = { u with table := T } ∧ T z = some r.1 ∧
    ∀ w a, u.table w = some a → T w = some a) (u.read z) := by
  unfold Mach.read
  rcases e : u.table z with _ | a
  · exact fun a => ⟨_, rfl, update_self .., fun w b x => (update_of_ne (by rintro rfl; simp [e] at x) ..).trans x⟩
  · exact ⟨_, rfl, e, fun _ _ => id⟩
/-- The calls of resources that do not touch seeds. -/
def Calm : Ask₅ Γ → Prop | .send .. | .read .. => False | _ => True
theorem ask_lower (u : Mach Γ R) (p c) {x} (hx : Calm x) :
    Tracks (fun r r' => r.1 = r'.1 ∧ r.2 = lower r'.2 p ∧ core r'.2 = core u) ((lower u p).ask C c x) (u.ask C c x) := by
  unfold Mach.ask
  cases x with
  | send | read => exact hx.elim
  | sign x => cases c <;> exact .pure ⟨rfl, rfl, rfl⟩
  | check => exact .pure ⟨rfl, rfl, rfl⟩
  | mask v l =>
    cases c
    · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [board, Option.elim_some, Functor.map_map]; exact .both _ fun _ => ⟨rfl, rfl, rfl⟩
  | coins x y =>
    simp only [board, show (lower u p).board.Certified x = u.board.Certified x from rfl]
    split <;> simp only [Functor.map_map] <;> exact .both _ fun _ => ⟨rfl, rfl, rfl⟩
/-- The state of level 2 after the code of a party has run. -/
theorem lower_secrets (u : Mach Γ R) (p : Side Γ.ρ) (x) (s : Secrets Γ.ρ) (S L) :
    { lower u p with secrets := update (lower u p).secrets x { s with seeds := S }, keys := L } =
      lower { u with secrets := update u.secrets x s, keys := L } { p with seeds := update p.seeds x S } := by
  have : update (lower u p).secrets x { s with seeds := S } = fun y => { update u.secrets x s y with seeds := update p.seeds x S y } :=
    funext fun y => by
      by_cases e : y = x
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; rfl
  rw [this]; rfl
theorem core_secrets (u : Mach Γ R) (x) (s : Secrets Γ.ρ) (L) :
    core { u with secrets := update u.secrets x s, keys := L } = { core u with seeds := update (core u).seeds x s.seeds } := by
  have : (fun y => (update u.secrets x s y).seeds) = update (core u).seeds x s.seeds := comp_update Secrets.seeds ..
  simp only [core, this]

end Glaze.Game.Generated.Plant.Hiding
