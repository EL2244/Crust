import Seed.Statement.PhaseReal
import Seed.Proof.PhaseMove
import Seed.Proof.PhasePoly
import Seed.Witness.Run
/-! # The first batch in step, over any host: each honest round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Host
open Classical Finset Common Seed.Witness
variable {F : Type} [Field F] {τ : Types} (g : Host F τ) (tl : F → τ.Tl → F) {α : Type}

def act : Finset F := g.plan.committee \ g.first
def on {β : Type} (u : F → β) (i : F) : Option β := if i ∈ g.act then some (u i) else none
def name : τ.Name := g.plan.name 0 g.first
def sd (j : F) : τ.Bs := (g.env j).seed g.name
def key (j : F) : τ.EK := (keyPair g.plan (g.tables g.name fun _ => none) g.name j (g.sd j)).1
def tab : Tables F τ := g.tables g.name (g.on g.key)
def fr : Frame F τ := ⟨g.name, g.act, g.on g.key⟩
def dl (i : F) : Dealing F τ := dealing g.plan g.tab g.fr i (g.sd i)
def pt (i : F) (κ : Bool) (j : F) : τ.I → F := (sharing g.plan g.tab g.fr i (g.sd i) κ j).1
def sh (j : F) : F → Option (Shares F τ) := g.on fun i κ => g.pt i κ j
def cnt : τ.Counted := g.plan.counted (g.fr.run g.plan) (g.on fun i => g.plan.id (g.fr.run g.plan) i (g.dl i))
def vals (j : F) : τ.V → F := valuesOf g.plan g.act (g.sh j)
def masked (j : F) : Slot τ → F := maskedOf g.plan g.act (g.sh j)
def sq : Slot τ → F := trim g.plan (colAt (g.masked 0))
def dgt (l : τ.Dg) : F := g.vals 0 (g.plan.digit l)
def keys (j : F) : Slot τ → F := g.plan.lin g.sq g.dgt (g.vals j, tl j) + g.plan.const g.sq g.dgt
def bare (c : Ctx τ) (b : Body F τ) : Post F τ := (c, b, fun _ => none, fun _ => none)
def sliced (c : Ctx τ) (b : (F → τ.SliceD) → Body F τ) (u : Slot τ → F) : Post F τ :=
  (c, b fun l => g.plan.slice (slices g.act u l), fun _ => none, slices g.act u)
/-- The post of party j in each step. -/
def posts : Step → F → Post F τ
  | .join, j => bare (.name g.name) (.join (g.key j))
  | .deal, j => (.run (g.fr.run g.plan), .deal (g.dl j), parts g.plan g.tab g.fr j (g.sd j), fun _ => none)
  | .state, _ => bare (.run (g.fr.run g.plan)) (.state (g.on fun i => (true, g.plan.id (g.fr.run g.plan) i (g.dl i))))
  | .spread, j => g.sliced (.counted g.cnt) .spread (g.masked j)
  | .gather, j => bare (.counted g.cnt) (.gather (some (g.plan.read g.cnt
      (g.on fun i l => g.plan.slice (slices g.act (g.masked i) l)), some (colAt (g.masked 0) j))))
  | .decide, _ => bare (.name g.name) (.decide (some (g.plan.go g.cnt g.sq)))
  | .digits, j => bare (.go (g.plan.go g.cnt g.sq)) (.digits fun l => g.vals j (g.plan.digit l))
  | .spreadKeys, j => g.sliced (.go (g.plan.go g.cnt g.sq)) (fun u => .spreadKeys (some u)) (g.keys tl j)
  | .gatherKeys, j => bare (.go (g.plan.go g.cnt g.sq)) (.gatherKeys (some (colAt (g.keys tl 0) j)))
  | _, _ => bare .sid (.show (g.plan.root g.sq g.dgt (listOf (colAt (g.keys tl 0)))))
def rank : Step → ℕ
  | .join => 1 | .deal => 2 | .state => 3 | .spread => 4 | .gather => 5 | .decide => 6 | .digits => 7
  | .spreadKeys => 8 | .gatherKeys => 9 | .show => 10 | .reveal => 11

/-- The decoder gives the polynomial on which more than 2f senders lie, if no other sender speaks. -/
def Reads {M : Type} [AddCommGroup M] [Module F M] (f : ℕ) (dec : (F → Option M) → Option (F → M)) : Prop :=
  ∀ W (J : Finset F), Low f W → 2 * f < #J → (dec fun j => if j ∈ J then some (W j) else none) = some W
/-- A host that can make progress. -/
structure Live : Prop where
  timely : g.plan.timely = true
  sizes : 2 * τ.f < #g.act ∧ #g.first ≤ τ.f ∧ 0 < g.plan.T ∧ g.plan.T ≤ #g.act ∧ 0 ∉ g.plan.committee
  me : ∀ j, (g.env j).me = j
  seeds : g.tab.kemSeed = (g.tables g.name fun _ => none).kemSeed
  streamed : ∀ d, ∀ i ∈ g.act, d < #g.act → #(g.plan.streamed g.act d i) = d
  kem : ∀ i j, let c := g.plan.kem.encaps (g.key j) (g.tab.coins (g.fr.run g.plan) i (g.sd i) j)
    g.plan.kem.decaps (keyPair g.plan g.tab g.name j (g.sd j)).2 c.1 = c.2
  digits : Reads τ.f g.plan.decDigits
  cols : ∀ y, Reads τ.f (g.plan.decCol y)
  tails : Low τ.f tl ∧ ∀ j ∈ g.act, (g.env j).tails = some (tl j)
  parses : ∀ s j, g.parses (g.posts tl s j).2.1
/-- The state of party j after its post of the step s. -/
structure Has (s : Step) (j : F) (m : Member F τ) : Prop where
  batch : m.batch = 0
  out : m.out = g.first
  last : m.last = some s
  joins : 2 ≤ rank s → m.joins = some (g.on g.key)
  held : 3 ≤ rank s → m.held = g.on g.dl
  shares : rank s = 3 → m.shares = g.sh j
  values : 4 ≤ rank s → m.values = some (g.vals j)
  squares : 6 ≤ rank s → m.squares = some g.sq
  digits : 8 ≤ rank s → m.digits = some g.dgt
abbrev Board (F : Type) [Field F] (τ : Types) := F → Option (Post F τ)
/-- The delivery to j of the posts P as posts of the step s. -/
def give (s : Step) (P : Board F τ) (j : F) : Inbox F τ := (fun s' i =>
  if s' = s then (P i).map fun y => (y.1, y.2.1, y.2.2.1 j, y.2.2.2 j) else none, fun _ _ => none)

variable {g tl} {j : F} {m : Member F τ} {s : Step}
theorem on_pos {β : Type} (u : F → β) {i : F} (h : i ∈ g.act) : g.on u i = some (u i) := if_pos h
theorem on_neg {β : Type} (u : F → β) {i : F} (h : i ∉ g.act) : g.on u i = none := if_neg h
theorem Has.name (h : g.Has s j m) : nameOf g.plan m = g.name := by rw [nameOf, h.batch, h.out]; rfl
theorem Has.act (h : g.Has s j m) : active g.plan m = g.act := by rw [active, h.out]; rfl
theorem Has.frame (h : g.Has s j m) (hs : 2 ≤ rank s) : frameOf g.plan m = g.fr := by
  rw [frameOf, h.name, h.act, h.joins hs]; rfl
theorem Has.run (h : g.Has s j m) (hs : 2 ≤ rank s) : runOf g.plan m = g.fr.run g.plan := by rw [runOf, h.frame hs]
theorem Has.counted (h : g.Has s j m) (hs : 3 ≤ rank s) : countedOf g.plan m = g.cnt := by
  rw [countedOf, h.run (by omega), h.held hs]
  exact congrArg _ (funext fun i => by unfold on; split_ifs <;> rfl)
theorem Has.seed (h : g.Has s j m) : seedOf g.plan (g.env j) m = g.sd j := by rw [seedOf, h.name]; rfl
theorem Has.noted (h : g.Has s j m) (x) : g.Has s j (noted g.plan m x) := by
  unfold Phase.noted
  rw [h.last]
  dsimp only
  split_ifs
  · exact { h with }
  · exact h
theorem Has.ctx (h : g.Has s j m) (hs : s ≠ .reveal) (i : F) : context g.plan m s = (g.posts tl s i).1 := by
  cases s
  case reveal => exact absurd rfl hs
  case join | decide => exact congrArg _ h.name
  case deal | state => exact congrArg _ (h.run (by decide))
  case spread | gather => exact congrArg _ (h.counted (by decide))
  case «show» => rfl
  all_goals rw [context, h.counted (by decide), h.squares (by decide)]; rfl
theorem round_of {q : Plan F τ} {H e x} (ht : q.timely = true) (h : m.last = some s) : round q H e m x =
    match s with
    | .join => deal q H e (noted q m x) (view q m x).1 | .deal => state q H e (noted q m x) (view q m x).1
    | .state => spread q (noted q m x) (view q m x).1 | .spread => gather q e (noted q m x) (view q m x).1
    | .gather => decide q e (noted q m x) (view q m x).1 | .decide => follow q e (noted q m x) (view q m x).1
    | .reveal => blame q H (noted q m x) x | .digits => spreadKeys q e (noted q m x) (view q m x).1
    | .spreadKeys => gatherKeys q e (noted q m x) (view q m x).1 | .gatherKeys => «show» q (noted q m x) (view q m x).1
    | .show => none := by
  simp only [round, noted, h, ht, not_true, false_and, if_false]
  cases s <;> rfl
theorem posts_as {q : Plan F τ} {b ps sl o} {Q : Member F τ → Prop} (e : (context q m s, b, ps, sl) = o)
    (h : Q { m with last := some s }) : ∃ m', post q m s b ps sl = some (m', some o) ∧ Q m' := ⟨_, by rw [← e]; rfl, h⟩
theorem view_give {P : Board F τ} (h : ∀ i y, P i = some y → y.1 = context g.plan m s) (i : F) :
    (view g.plan m (give s P j)).1 s i = (P i).map fun y => (y.2.1, y.2.2.1 j, y.2.2.2 j) := by
  simp only [view, under, give, if_true]
  cases e : P i with
  | none => rfl
  | some y => simp [Option.filter, h i y e]

variable (hl : g.Live tl)
include hl
theorem acc_true {i : F} (hi : i ≠ j) (hj : j ∈ g.act) : (parts g.plan g.tab g.fr i (g.sd i) j).bind
    (checked g.plan g.tab g.fr i (g.dl i) j (g.sd j)) = some fun κ => g.pt i κ j := by
  have h0 : j ≠ 0 := fun e => hl.sizes.2.2.2.2 (e ▸ (mem_sdiff.1 hj).1)
  let c := g.plan.kem.encaps (g.key j) (g.tab.coins (g.fr.run g.plan) i (g.sd i) j)
  have hc : capsule g.plan g.tab g.fr i (g.sd i) j = some c := congrArg (Option.map _) (on_pos _ hj)
  have pt : ∀ κ, g.tab.stream (g.fr.run g.plan) κ i j
      (g.plan.kem.decaps (keyPair g.plan g.tab g.fr.name j (g.sd j)).2 c.1) +
      (if j ∈ nodes g.plan g.fr κ i then none else some (sharing g.plan g.tab g.fr i (g.sd i) κ j -
        streamTo g.plan g.tab g.fr i (g.sd i) κ j)).getD 0 = sharing g.plan g.tab g.fr i (g.sd i) κ j := fun κ => by
    have hs : streamTo g.plan g.tab g.fr i (g.sd i) κ j = g.tab.stream (g.fr.run g.plan) κ i j
        (g.plan.kem.decaps (keyPair g.plan g.tab g.fr.name j (g.sd j)).2 c.1) := by
      rw [streamTo, hc]; exact congrArg _ (hl.kem i j).symm
    split_ifs with c
    · rw [sharing, Uq.through_node c, if_neg h0, hs, Option.getD_none, add_zero]
    · rw [Option.getD_some, hs, add_sub_cancel]
  rw [parts, if_pos (by exact mem_erase.2 ⟨hi.symm, hj⟩), hc, Option.map_some, Option.bind_some, checked]
  refine (if_pos fun κ => ⟨by simp, ?_⟩).trans ?_
  · exact congrArg some (funext fun κ => congrArg Prod.fst (pt κ))
  · let u : Point F τ →ₗ[F] Blind F τ := LinearMap.snd F _ _ + g.plan.check g.act κ
      (g.tab.weigh (g.fr.run g.plan) κ i (g.dl i).1) ∘ₗ LinearMap.fst F _ _
    refine Eq.trans ?_ (congrArg u (pt κ)).symm
    rw [sharing, ← Uq.through_map]
    refine Uq.through_congr (fun x hx => ?_) j
    split_ifs with c1 c2 c3
    · exact (map_zero u).symm
    · exact absurd c1.1 c3
    · exact absurd c1.2 c2
    all_goals
      refine (if_pos hx).trans (congrArg u ?_)
      rw [sharing, Uq.through_node hx]
      simp_all
theorem low_extract (κ pl) : Low (degree τ κ) fun x => extract g.act (g.sh x) κ pl := by
  refine Uq.Poly.sum _ fun i hi => ?_
  simp only [sh, on_pos _ hi, Option.map_some, Option.getD_some]
  refine (Low.apply (W := g.pt i κ) (Uq.Poly.map (LinearMap.fst F (τ.I → F) (Blind F τ)) (low_through
    ((card_insert_le _ _).trans (Nat.succ_le_succ (hl.streamed _ i hi ?_).le)) _)) pl.1).poly.smul (i ^ pl.2)
  have := hl.sizes.1
  unfold degree
  split_ifs <;> omega
theorem low_vals : Low τ.f g.vals := low_pi fun _ => low_extract hl false _
theorem low_masked : Low (2 * τ.f) g.masked := low_pi fun s => by
  unfold masked maskedOf
  cases g.plan.square s with
  | none => exact low_const _
  | some v => exact Uq.Poly.add ((low_vals hl).apply v).sq (low_extract hl true _)
theorem low_keys : Low τ.f (g.keys tl) := Uq.Poly.add (Uq.Poly.map (g.plan.lin g.sq g.dgt) (Uq.Poly.add
  (Uq.Poly.map (LinearMap.inl F _ _) (low_vals hl)) (Uq.Poly.map (LinearMap.inr F _ _) hl.tails.1)) |>.mono le_rfl |>
    fun h => by simpa using h) (low_const _)

/-- Each active party answers the posts of a step with its post of the next step. -/
theorem goes {s' : Step} (hs : rank s' = rank s + 1) (h10 : s' ≠ .reveal) (hj : j ∈ g.act) (h : g.Has s j m) :
    ∃ m', round g.plan (g.tablesOf m (give s (g.on (g.posts tl s)) j)) (g.env j) m (give s (g.on (g.posts tl s)) j) =
      some (m', some (g.posts tl s' j)) ∧ g.Has s' j m' := by
  have ne : s ≠ .reveal := by rintro rfl; cases s' <;> simp [rank] at hs
  generalize hx : give s (g.on (g.posts tl s)) j = x
  have v : ∀ i ∈ g.act, (view g.plan m x).1 s i = some ((g.posts tl s i).2.1, (g.posts tl s i).2.2.1 j,
      (g.posts tl s i).2.2.2 j) := fun i hi => by
    rw [← hx, view_give fun l y e => ?_, on_pos _ hi]; rfl
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e
    exact (h.ctx ne l).symm
  have ji : s = .join → ∀ {m'}, active g.plan m' = g.act → joinsIn g.plan m' (view g.plan m x).1 = g.on g.key := by
    rintro rfl m' e
    funext i
    rw [joinsIn, e, on]
    split_ifs with hi
    · rw [v i hi]; rfl
    · rfl
  have tb : g.tablesOf m x = g.tab := by
    rw [tablesOf, listed, h.name, h.last]
    split_ifs with c c'
    · rw [ji (Option.some.inj c) h.act]; rfl
    · exact absurd (Option.some.inj c') ne
    · rw [h.frame (by cases s <;> first | decide | exact absurd rfl c)]; rfl
  have n := h.noted x
  rw [tb, round_of hl.timely h.last]
  generalize noted g.plan m x = m₁ at n
  generalize (view g.plan m x).1 = y at v ji
  have inn : ∀ {β : Type} {u : F → Option β} {p : F → β}, (∀ i ∈ g.act, u i = some (p i)) →
      (fun i => if i ∈ active g.plan m₁ then u i else none) = fun i => if i ∈ g.act then some (p i) else none :=
    fun e => funext fun i => by
      rw [n.act]
      split_ifs with c
      · exact e i c
      · rfl
  have sl : ∀ u : Slot τ → F, slices g.act u j = some (colAt u j) := fun u => if_pos hj
  cases s <;> cases s' <;> simp only [rank, Nat.reduceAdd, Nat.reduceEqDiff, ne_eq, not_true] at hs h10 <;> dsimp only
  · have k : g.Has .deal j { m₁ with joins := some (g.on g.key), last := some .deal } :=
      ⟨n.batch, n.out, rfl, fun _ => rfl, nofun, nofun, nofun, nofun, nofun⟩
    rw [deal, ji rfl n.act, n.act, if_neg fun ⟨i, hi, a⟩ => by simp [on_pos _ hi] at a, hl.me, on_pos _ hj, n.name,
      n.seed, if_neg (not_not.2 (by rw [key, keyPair, keyPair, hl.seeds]))]
    refine ⟨_, ?_, k⟩
    have f := k.frame le_rfl
    have sd := k.seed
    simp only [post, context, runOf, posts, dl, ← f, ← sd]
    rfl
  · have e : receive g.plan g.tab (g.env j) m₁ y = g.on fun i => (g.dl i, some fun κ => g.pt i κ j, true) :=
      funext fun i => by
        unfold receive
        rw [n.act, n.frame le_rfl, n.seed, hl.me]
        by_cases hi : i ∈ g.act
        · rw [if_neg (not_not.2 hi), on_pos _ hi, v i hi]
          simp only [posts]
          by_cases c : i = j
          · rw [if_pos c, c]; rfl
          · rw [if_neg c, if_pos (by rfl)]
            exact congrArg (fun u => some (_, u, true)) (acc_true hl c hj)
        · rw [if_pos hi, on_neg _ hi]
    rw [state, e, n.run le_rfl]
    refine posts_as (Prod.ext (congrArg Ctx.run (n.run le_rfl))
      (Prod.ext (congrArg Body.state (funext fun i => ?_)) rfl)) ⟨n.batch, n.out, rfl, fun _ => n.joins le_rfl,
      fun _ => funext fun i => ?_, fun _ => funext fun i => ?_, nofun, nofun, nofun⟩
    all_goals simp only [sh, on]; split_ifs <;> rfl
  · rw [spread, if_pos fun i hi => ?_, n.act, n.shares rfl]
    · exact posts_as (Prod.ext (congrArg Ctx.counted (n.counted le_rfl)) rfl) ⟨n.batch,
        n.out, rfl, fun _ => n.joins (by decide), fun _ => n.held le_rfl, nofun, fun _ => rfl, nofun, nofun⟩
    · rw [n.act] at hi ⊢
      rw [n.shares rfl, n.held le_rfl, n.run (by decide), sh, on_pos _ hi, on_pos _ hi]
      exact ⟨rfl, _, rfl, fun l hl => ⟨_, _, v l hl, on_pos _ hi⟩⟩
  · rw [gather, if_pos fun i hi => ⟨_, _, _, v i (n.act ▸ hi), .inl (by rw [hl.me]; rfl)⟩,
      inn (p := fun i l => g.plan.slice (slices g.act (g.masked i) l)) fun i hi => by rw [v i hi]; rfl, n.act,
      result_eq hl.sizes.1 ((low_masked hl).colAt j) fun i hi => by rw [v i hi]; exact sl _, n.counted (by decide)]
    exact posts_as (Prod.ext (congrArg Ctx.counted (n.counted (by decide))) rfl)
      ⟨n.batch, n.out, rfl, fun _ => n.joins (by decide), fun _ => n.held (by decide), nofun, fun _ => n.values le_rfl,
      nofun, nofun⟩
  · have e : decoded g.plan m₁ y = some g.sq := by
      rw [decoded, inn (p := colAt (g.masked 0)) fun i hi => by rw [v i hi]; rfl,
        hl.cols none _ _ (low_colAt _) hl.sizes.1]
      rfl
    rw [decide, e, n.counted (by decide)]
    exact posts_as (Prod.ext (congrArg Ctx.name n.name) rfl) ⟨n.batch, n.out, rfl,
      fun _ => n.joins (by decide), fun _ => n.held (by decide), nofun, fun _ => n.values (by decide), fun _ => rfl,
      nofun⟩
  · have e0 : votes g.plan m₁ y none = 0 := card_eq_zero.2 (filter_false_of_mem fun i hi ⟨a, e⟩ => by
      rw [v i (n.act ▸ hi)] at e; cases e)
    have e1 : votes g.plan m₁ y (some (g.plan.go g.cnt g.sq)) = #g.act := by
      rw [votes, n.act]; exact congrArg card (filter_true_of_mem fun i hi => ⟨_, v i hi⟩)
    have k : g.Has .digits j { m₁ with squares := some g.sq, went := true, last := some .digits } :=
      ⟨n.batch, n.out, rfl, fun _ => n.joins (by decide), fun _ => n.held (by decide), nofun,
        fun _ => n.values (by decide), fun _ => rfl, nofun⟩
    rw [follow, e0, if_neg (not_le.2 hl.sizes.2.2.1), n.values (by decide), n.squares le_rfl]
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, n.counted (by decide), e1,
      if_pos hl.sizes.2.2.2.1]
    rw [← n.values (by decide)]
    exact posts_as (Prod.ext (k.ctx (tl := tl) nofun j) rfl) k
  · have k : g.Has .spreadKeys j { m₁ with digits := some g.dgt, last := some .spreadKeys } :=
      ⟨n.batch, n.out, rfl, fun _ => n.joins (by decide), fun _ => n.held (by decide), nofun,
        fun _ => n.values (by decide), fun _ => n.squares (by decide), fun _ => rfl⟩
    rw [spreadKeys, inn (p := fun x l => g.vals x (g.plan.digit l)) fun i hi => by rw [v i hi]; rfl,
      hl.digits _ _ (low_pi fun l => (low_vals hl).apply _) hl.sizes.1, Option.bind_some, n.values (by decide),
      Option.bind_some, n.squares (by decide), Option.bind_some, hl.tails.2 j hj, n.act, ← n.values (by decide),
      ← n.squares (by decide)]
    exact posts_as (Prod.ext (k.ctx (tl := tl) nofun j) rfl) k
  · have k : g.Has .gatherKeys j { m₁ with last := some .gatherKeys } :=
      ⟨n.batch, n.out, rfl, fun _ => n.joins (by decide), fun _ => n.held (by decide), nofun,
        fun _ => n.values (by decide), fun _ => n.squares (by decide), fun _ => n.digits le_rfl⟩
    rw [gatherKeys, inn (p := fun i => colAt (g.keys tl i) j) fun i hi => by
      rw [v i hi]
      simp only [posts, sliced, sl, hl.me]
      exact Option.filter_eq_some_iff.2 ⟨rfl, @decide_eq_true _ (propDecidable _) rfl⟩,
      hl.cols _ _ _ ((low_keys hl).colAt j) hl.sizes.1, if_neg (by simp [hl.timely])]
    exact posts_as (Prod.ext (k.ctx (tl := tl) nofun j) rfl) k
  · rw [«show», inn (p := colAt (g.keys tl 0)) fun i hi => by rw [v i hi]; rfl,
      hl.cols _ _ _ (low_colAt _) hl.sizes.1, Option.bind_some, n.squares (by decide), Option.bind_some,
      n.digits (by decide), Option.bind_some]
    exact ⟨_, rfl, n.batch, n.out, rfl, fun _ => n.joins (by decide), fun _ => n.held (by decide), nofun,
      fun _ => n.values (by decide), fun _ => rfl, fun _ => rfl⟩
end Seed.Phase.Host
