import Seed.Witness.PhaseRun
/-! # The posts of a batch in step -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

/-- A decoder finds the polynomials on which all of 2f + 1 or more senders lie. -/
def Finds {M : Type} [AddCommGroup M] [Module F M] (f : ℕ) (dec : (F → Option M) → Option (F → M)) : Prop :=
  ∀ W (J : Finset F), Low f W → 2 * f < #J → (dec fun j => if j ∈ J then some (W j) else none).isSome
theorem decode_eq {M : Type} [AddCommGroup M] [Module F M] {dec : (F → Option M) → Option (F → M)} (h1 : Sound f dec)
    (h2 : Finds f dec) {W : F → M} (hW : Low f W) {J : Finset F} (hJ : 2 * f < #J) {u : F → Option M}
    (hu : ∀ j, u j = if j ∈ J then some (W j) else none) : dec u = some W := by
  obtain rfl := funext hu
  obtain ⟨W', e⟩ := Option.isSome_iff_exists.1 (h2 W J hW hJ)
  obtain ⟨lo, J', c, hJ'⟩ := h1 _ _ e
  rw [e, lo.ext hW (J := J') (by omega) fun j hj => ?_]
  have := hJ' j hj
  split_ifs at this
  exact (Option.some.inj this).symm
variable (w) in
/-- A game that can make progress, whatever its limit. -/
structure Live : Prop where
  sizes : 3 * f + 1 ≤ #w.base.committee ∧ 0 < w.base.T ∧ 0 ∉ w.base.committee
  streamed : ∀ M d, ∀ i ∈ M, d < #M → #(w.base.streamed M d i) = d
  kem : ∀ r i j, w.Opens r i j (w.seed r.1 i) (w.seed r.1 j)
  sound : Sound f w.base.decDigits ∧ ∀ y, Sound f (w.base.decCol y)
  tail : Low f w.tail
  digits : Finds f w.base.decDigits
  cols : ∀ y, Finds f (w.base.decCol y)

section Honest
variable (z) (n : w.τ.Name)
def on {β : Type} (g : F → β) (i : F) : Option β := if i ∈ w.act n then some (g i) else none
def runN : w.τ.Run := (n, on n (w.keyOf n))
def countedN : w.τ.Counted := (runN n, on n fun i => (runN n, i, tdeal z (runN n) i (w.seed n i)))
def sharesN (j : F) : F → Option (Shares F w.τ) := on n fun i κ => tshare z (runN n) i (w.seed n i) κ j
def valuesN (j : F) : V → F := valuesOf w.plan (w.act n) (sharesN z n j)
def maskedN (j : F) : Slot w.τ → F := maskedOf w.plan (w.act n) (sharesN z n j)
def digitsN (l : Dg) : F := valuesN z n 0 (w.base.digit l)
def keysN (y : Slot w.τ → F) (j : F) : Slot w.τ → F :=
  w.base.lin y (digitsN z n) (valuesN z n j, tail0 z j) + w.base.const y (digitsN z n)
def lone (c : Ctx w.τ) (b : Body F w.τ) : Post F w.τ := (c, b, fun _ => none, fun _ => none)
def sliced (c : Ctx w.τ) (b : (F → w.τ.SliceD) → Body F w.τ) (u : Slot w.τ → F) : Post F w.τ :=
  (c, b (slices (w.act n) u), fun _ => none, slices (w.act n) u)
def pJoin (j : F) : Post F w.τ := lone (.name n) (.join (w.keyOf n j))
def pDeal (j : F) : Post F w.τ := (.run (runN n), .deal (tdeal z (runN n) j (w.seed n j)),
  parts w.plan (raw z) (w.frameR (runN n)) j (w.seed n j), fun _ => none)
def pState (_ : F) : Post F w.τ := lone (.run (runN n))
    (.state (on n fun i => (true, runN n, i, tdeal z (runN n) i (w.seed n i))))
def pSpread (Y : F → Slot w.τ → F) (j : F) : Post F w.τ := sliced n (.counted (countedN z n)) .spread (Y j)
def pGather (Y : F → Slot w.τ → F) (Y0 : Slot w.τ → F) (j : F) : Post F w.τ := lone (.counted (countedN z n))
  (.gather (some ((countedN z n, on n fun i => slices (w.act n) (Y i)), some (colAt Y0 j))))
def pDecide (g : Option (Slot w.τ → F)) (_ : F) : Post F w.τ := lone (.name n) (.decide (g.map (countedN z n, ·)))
variable (y : Slot w.τ → F)
def pDigits (j : F) : Post F w.τ := lone (.go (countedN z n, y)) (.digits fun l => valuesN z n j (w.base.digit l))
def pKeys (j : F) : Post F w.τ := sliced n (.go (countedN z n, y)) (fun s => .spreadKeys (some s)) (keysN z n y j)
def pResult (j : F) : Post F w.τ := lone (.go (countedN z n, y)) (.gatherKeys (some (colAt (keysN z n y 0) j)))
def rootN : Root := w.base.root y (digitsN z n) (listOf (colAt (keysN z n y 0)))
def pShow (_ : F) : Post F w.τ := lone .sid (.show (rootN z n y))

/-- The state of party j after its post of the step s. -/
structure Has (s : Step) (j : F) (m : Member F w.τ) : Prop where
  batch : m.batch = n.1
  out : m.out = n.2
  last : m.last = some s
  joins : 2 ≤ s.rank → m.joins = some (on n (w.keyOf n))
  held : 3 ≤ s.rank → m.held = on n fun i => tdeal z (runN n) i (w.seed n i)
  shares : s.rank = 3 → m.shares = sharesN z n j
  values : 4 ≤ s.rank → m.values = some (valuesN z n j)
  squares : 6 ≤ s.rank → m.squares = some y
  digits : 8 ≤ s.rank → m.digits = some (digitsN z n)
  went : m.went = true ↔ 7 ≤ s.rank
  idle : s.rank ≤ 4 → m.squares = none
end Honest

variable {n : w.τ.Name} {y : Slot w.τ → F} {j : F} {m : Member F w.τ} {s : Step}
theorem on_pos {β : Type} (g : F → β) {i : F} (h : i ∈ w.act n) : on n g i = some (g i) := if_pos h
theorem on_neg {β : Type} (g : F → β) {i : F} (h : i ∉ w.act n) : on n g i = none := if_neg h
theorem Has.name (h : Has z n y s j m) : nameOf w.plan m = n := Prod.ext h.batch h.out
theorem Has.act (h : Has z n y s j m) : active w.plan m = w.act n := congrArg w.act h.name
theorem Has.run (h : Has z n y s j m) (hs : 2 ≤ s.rank) : runOf w.plan m = runN n :=
  Prod.ext h.name (congrArg (·.getD fun _ => none) (h.joins hs))
theorem Has.counted (h : Has z n y s j m) (hs : 3 ≤ s.rank) : countedOf w.plan m = countedN z n := by
  rw [countedOf, h.run (by omega), h.held hs]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases c : i ∈ w.act n
  · exact (congrArg (Option.map _) (on_pos _ c)).trans (if_pos c).symm
  · exact (congrArg (Option.map _) (on_neg _ c)).trans (if_neg c).symm

theorem Live.card (hl : w.Live) (hn : #n.2 ≤ f) : 2 * f < #(w.act n) := by
  have a := le_card_sdiff n.2 w.base.committee
  have b := hl.sizes.1
  unfold act
  omega
theorem part_true (hl : w.Live) {i : F} (hj : j ∈ w.act n) (κ : Bool) (c : K)
    (hc : streamTo w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) κ j = z.stream (runN n) κ i j c) :
    z.stream (runN n) κ i j c + (if j ∈ nodes w.plan (w.frameR (runN n)) κ i then none else
        some (sharing w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) κ j -
          streamTo w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) κ j)).getD 0 =
      sharing w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) κ j := by
  have h0 : j ≠ 0 := fun e => hl.sizes.2.2 (e ▸ (mem_sdiff.1 hj).1)
  split_ifs with c
  · rw [sharing, Uq.through_node c, if_neg h0, hc, Option.getD_none, add_zero]
  · rw [Option.getD_some, hc, add_sub_cancel]
theorem acc_true (hl : w.Live) {i : F} (hi : i ≠ j) (hj : j ∈ w.act n) :
    (parts w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) j).bind (checked w.plan (raw z) (w.frameR (runN n)) i
      (tdeal z (runN n) i (w.seed n i)) j (w.seed n j)) = some fun κ => tshare z (runN n) i (w.seed n i) κ j := by
  let c := w.base.kem.encaps (w.keyOf n j) (w.coins (runN n) i (w.seed n i) j)
  have hc : capsule w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) j = some c := congrArg (Option.map _)
      (on_pos _ hj)
  have hs : ∀ κ, streamTo w.plan (raw z) (w.frameR (runN n)) i (w.seed n i) κ j =
      z.stream (runN n) κ i j (w.base.kem.decaps (w.pair n j (w.seed n j)).2 c.1) := fun κ => by
    rw [streamTo, hc]; exact congrArg _ ((hl.kem (runN n) i j).resolve_left hi).symm
  have pt := fun κ => part_true hl hj κ _ (hs κ)
  rw [parts, if_pos (by exact mem_erase.2 ⟨hi.symm, hj⟩), hc, Option.map_some, Option.bind_some, checked]
  refine (if_pos fun κ => ⟨by simp, ?_⟩).trans ?_
  · exact congrArg some (funext fun κ => congrArg Prod.fst (pt κ))
  · let g : Point F w.τ →ₗ[F] Blind F w.τ := LinearMap.snd F _ _ + w.base.check (w.act n) κ
      (z.weigh (runN n) κ i (tdeal z (runN n) i (w.seed n i)).1) ∘ₗ LinearMap.fst F _ _
    refine Eq.trans ?_ (congrArg g (pt κ)).symm
    rw [sharing, ← Uq.through_map]
    refine Uq.through_congr (fun x hx => ?_) j
    split_ifs with c1 c2 c3
    · exact (map_zero g).symm
    · exact absurd c1.1 c3
    · exact absurd c1.2 c2
    all_goals
      refine (if_pos hx).trans (congrArg g ?_)
      rw [sharing, Uq.through_node hx]
      simp_all

section Low
variable (hw : w.Live) (hn : #n.2 ≤ f)
include hw hn
theorem low_share {i : F} (hi : i ∈ w.act n) (κ : Bool) : Low (degree w.τ κ) (tshare z (runN n) i (w.seed n i) κ) := by
  refine Uq.Poly.map (LinearMap.fst F (I → F) (Fin k → F)) (low_through ((card_insert_le _ _).trans
    (Nat.succ_le_succ (hw.streamed _ _ i hi ?_).le)) _)
  have := hw.card hn
  unfold degree
  split_ifs
  · exact this
  · exact lt_of_le_of_lt (show f ≤ 2 * f by omega) this
theorem low_extract (κ pl) : Low (degree w.τ κ) fun x => extract (w.act n) (sharesN z n x) κ pl := by
  refine Uq.Poly.sum _ fun i hi => ?_
  simp only [sharesN, on_pos _ hi, Option.map_some, Option.getD_some]
  exact ((low_share (z := z) hw hn hi κ).apply pl.1).poly.smul (i ^ pl.2)
theorem low_values : Low f (valuesN z n) := low_pi fun _ => low_extract hw hn false _
theorem low_masked : Low (2 * f) (maskedN z n) := low_pi fun s => by
  unfold maskedN maskedOf
  cases w.plan.square s with
  | none => exact low_const _
  | some v => exact Uq.Poly.add ((low_values hw hn).apply v).sq (low_extract hw hn true _)
theorem low_keys : Low f (keysN z n y) := Uq.Poly.add (Uq.Poly.map (w.base.lin y (digitsN z n)) (Uq.Poly.add
  (Uq.Poly.map (LinearMap.inl F _ _) (low_values hw hn))
      (Uq.Poly.map (LinearMap.inr F _ _) (show Low f (tail0 z) from hw.tail))) |>.mono le_rfl |>
    fun h => by simpa using h) (low_const _)
omit hw hn
theorem masked_zero : maskedN z n 0 = w.squaresOf (valuesN z n 0) := funext fun s => by
  unfold maskedN maskedOf squaresOf
  change ((w.base.square s).map _).getD 0 = _
  cases w.base.square s with
  | none => rfl
  | some v =>
    refine add_eq_left.2 (sum_eq_zero fun i hi => ?_)
    have : tshare z (runN n) i (w.seed n i) true 0 = 0 := by
      unfold tshare sharing
      rw [Uq.through_node (show (0 : F) ∈ nodes w.plan (w.frameR (runN n)) true i from mem_insert_self _ _)]
      simp
    simp [sharesN, on_pos _ hi, this]
end Low

end Seed.Phase.Game

namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} {q : Plan F τ} {H : Tables F τ} {e : Env F τ} {m : Member F τ} {x : Inbox F τ}
  {y : Step → F → Option (Got F τ)} (hv : (view q m x).1 = y)
variable (q m x) in
abbrev noteAt (s : Step) : Member F τ := note q m x (context q m s) s
include hv
theorem round_of {s : Step} (h : m.last = some s) (ht : s.early → q.timely ∨ ¬ Lacking q e m y s) {o} (ho : (match s
    with
    | .join => deal q H e (noteAt q m x .join) y | .deal => state q H e (noteAt q m x .deal) y
    | .state => spread q (noteAt q m x .state) y | .spread => gather q e (noteAt q m x .spread) y
    | .gather => decide q e (noteAt q m x .gather) y | .decide => follow q e (noteAt q m x .decide) y
    | .reveal => blame q H m x | .digits => spreadKeys q e m y | .spreadKeys => gatherKeys q e m y
    | .gatherKeys => «show» q m y | .show => none : Out F τ) = o) : round q H e m x = o := by
  unfold round
  simp only [h, hv]
  rw [if_neg fun a => (ht a.2.1).elim a.1 fun b => b (by cases s <;> exact a.2.2)]
  cases s <;> exact ho
/-- With no deadline a member that lacks a post runs follow. -/
theorem round_wait {s : Step} (h : m.last = some s) (hs : s.early) (ht : ¬ q.timely) (hl : Lacking q e m y s) :
    round q H e m x = follow q e (noteAt q m x s) y := by
  unfold round
  simp only [h, hv]
  cases s <;> first | exact if_pos ⟨ht, rfl, hl⟩ | cases hs
theorem round_void (h : m.last = some .join) (ht : q.timely ∨ ¬ Lacking q e m y .join)
    (d : ∃ j ∈ active q m, joinsIn q m y j = none) : round q H e m x = post q (noteAt q m x .join) .decide (.decide
        none) :=
  round_of hv h (fun _ => ht) (by unfold deal; exact if_pos d)
theorem round_deal (h : m.last = some .join) (ht : q.timely ∨ ¬ Lacking q e m y .join)
    (d1 : ¬ ∃ j ∈ active q m, joinsIn q m y j = none) (d2 : joinsIn q m y e.me = some (myKey q H e m)) {n}
    (hn : n = { noteAt q m x .join with joins := some (joinsIn q m y) }) :
    round q H e m x = post q n .deal (.deal (dealing q H (frameOf q n) e.me (seedOf q e m)))
      (parts q H (frameOf q n) e.me (seedOf q e m)) :=
  round_of hv h (fun _ => ht) (by subst hn; unfold deal; exact (if_neg d1).trans (if_neg (not_not.2 d2)))
theorem round_state (h : m.last = some .deal) (ht : q.timely ∨ ¬ Lacking q e m y .deal) : round q H e m x =
    post q (received q H e (noteAt q m x .deal) y) .state (.state (statement q H e m y)) :=
  round_of hv h (fun _ => ht) rfl
theorem round_spread (h : m.last = some .state) (d : AllSaid q m y) : round q H e m x =
    post q { noteAt q m x .state with values := some (valuesOf q (active q m) m.shares) } .spread
      (.spread fun j => q.slice (slices (active q m) (maskedOf q (active q m) m.shares) j)) (fun _ => none)
      (slices (active q m) (maskedOf q (active q m) m.shares)) :=
  round_of hv h (fun _ => .inr fun ⟨j, hj, a⟩ => by
    obtain ⟨-, _, -, b⟩ := d j hj
    obtain ⟨_, _, c, -⟩ := b j hj
    rw [c] at a
    exact a) (by unfold spread; exact if_pos d)
theorem round_gather (h : m.last = some .spread) (d : AllCame q e m y) : round q H e m x =
    post q (noteAt q m x .spread) .gather (.gather (some (q.read (countedOf q m) (headsIn q m y),
      result (active q m) fun j => (y .spread j).bind (·.2.2)))) :=
  round_of hv h (fun _ => .inr fun ⟨j, hj, a⟩ => by
    obtain ⟨_, _, _, c, b⟩ := d j hj
    rw [c] at a
    exact a b) (by unfold gather; exact congrArg (fun b => post q _ .gather (.gather b)) (if_pos d))
theorem round_go (h : m.last = some .gather) {W} (d : q.decCol none (resultsIn q m y) = some W) : round q H e m x =
    post q { noteAt q m x .gather with squares := some (trim q W) } .decide
      (.decide (some (q.go (countedOf q m) (trim q W)))) := round_of hv h nofun (by
  have : decoded q (noteAt q m x .gather) y = some (trim q W) := congrArg (Option.map _) d
  unfold decide
  rw [this]
  rfl)
theorem round_gap (ht : q.timely = true) (h : m.last = some .gather) (d : q.decCol none (resultsIn q m y) = none) :
    round q H e m x = post q (noteAt q m x .gather) .decide (.decide none) := round_of hv h nofun (by
  have : decoded q (noteAt q m x .gather) y = none := congrArg (Option.map _) d
  unfold decide
  rw [this]
  exact if_neg (by simp [ht]))
theorem round_reveal (h : m.last = some .decide) (d : q.T ≤ votes q m y none) : round q H e m x =
    post q (noteAt q m x .decide) .reveal (.reveal (seedOf q e m)) :=
  round_of hv h nofun (by unfold follow; exact if_pos d)
omit hv in
theorem follow_digits (d : ¬ q.T ≤ votes q m y none) {a s} (ha : m.values = some a)
    (hy : (m.squares <|> decoded q m y) = some s) (d' : q.T ≤ votes q m y (some (q.go (countedOf q m) s))) :
    follow q e m y = post q { m with squares := some s, went := true } .digits (.digits fun l => a (q.digit l)) := by
  unfold follow
  rw [if_neg d, ha, hy]
  exact if_pos d'
theorem round_digits (h : m.last = some .decide) (d : ¬ q.T ≤ votes q m y none) {a s} (ha : m.values = some a)
    (hy : m.squares = some s) (d' : q.T ≤ votes q m y (some (q.go (countedOf q m) s))) : round q H e m x =
    post q { noteAt q m x .decide with squares := some s, went := true } .digits (.digits fun l => a (q.digit l)) :=
  round_of hv h nofun (follow_digits (m := noteAt q m x .decide) d ha
    (show (m.squares <|> _) = _ by rw [hy]; rfl) d')
theorem round_keys (h : m.last = some .digits) {W a s} (d : q.decDigits (digitsIn q m y) = some W)
    (ha : m.values = some a) (hy : m.squares = some s) : round q H e m x =
    post q { m with digits := some (W 0) } .spreadKeys (.spreadKeys (e.tails.map fun _ j =>
      q.slice (keyList q e m s (W 0) a j))) (fun _ => none) (keyList q e m s (W 0) a) := round_of hv h nofun (by
  unfold spreadKeys
  refine (congrArg (Option.bind · _) d).trans ?_
  exact (congrArg (Option.bind · _) ha).trans (congrArg (Option.bind · _) hy))
theorem round_result (h : m.last = some .spreadKeys) {W} (d : q.decCol m.squares (keySlicesIn q e m y) = some W) :
    round q H e m x = post q m .gatherKeys (.gatherKeys (some (W 0))) := round_of hv h nofun (by
  unfold gatherKeys
  exact (if_neg fun a => by cases d.symm.trans a.2).trans
    (congrArg (fun u => post q m .gatherKeys (.gatherKeys (Option.map (· 0) u))) d))
theorem round_show (h : m.last = some .gatherKeys) {W s w} (d : q.decCol m.squares (keyResultsIn q m y) = some W)
    (hy : m.squares = some s) (hw : m.digits = some w) : round q H e m x =
    post q { m with opened := some (listOf W) } .show (.show (q.root s w (listOf W))) := round_of hv h nofun (by
  unfold «show»
  refine (congrArg (Option.bind · _) d).trans ?_
  exact (congrArg (Option.bind · _) hy).trans (congrArg (Option.bind · _) hw))
omit hv
theorem round_blame (h : m.last = some .reveal)
    (ht : q.timely ∨ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1) :
    round q H e m x = some (next q m (verdictOf q H m x), none) :=
  round_of rfl h nofun (by unfold blame; exact if_neg fun a => ht.elim a.1 a.2)
theorem round_stays (h : m.last = some .reveal) (ht : ¬ q.timely)
    (hy : ¬ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1) : round q H e m x = some (catchUp q m x, none) :=
  round_of rfl h nofun (by unfold blame; exact if_pos ⟨ht, hy⟩)
end Seed.Phase
