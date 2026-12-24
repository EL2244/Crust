import Seed.Proof.EpochSeed
/-! # The true tails stay as they were at the start -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}

section Tree
variable {Ω Q α St : Type} {Rp : Q → Type} [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → Rp x × St) (init : St)
def run (ω : Ω) (xs : List Q) : St := xs.foldr (fun x s => (h ω x s).2) init
theorem chance_tree (𝒜 : Prog Q Rp α) (E : α → Ω → St → Prop) : chance h init 𝒜 E =
    (Tree.prob (fun ω xs x => (h ω x (run h init ω xs)).1) 𝒜 fun a ω xs => E a ω (run h init ω xs)).toReal := by
  unfold chance Tree.prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact Game.law_both (fun x s => (h ω x s).2) init (fun s x => (h ω x s).1) (fun a s => E a ω s) 𝒜 []
/-- Two hosts that agree on each path that ends well differ by the chance of a bad end at most. -/
theorem close_until (h' : Ω → (x : Q) → St → Rp x × St) (good : St → Prop)
    (same : ∀ ω xs, good (run h init ω xs) → ∀ x ys, x :: ys <:+ xs → h' ω x (run h init ω ys) = h ω x (run h init ω
        ys))
    (𝒜 : Prog Q Rp α) (E : α → Ω → Prop) :
    |chance h' init 𝒜 (fun a ω _ => E a ω) - chance h init 𝒜 fun a ω _ => E a ω| ≤
      chance h init 𝒜 fun _ _ s => ¬ good s := by
  have st : ∀ ω xs, good (run h init ω xs) → ∀ ys, ys <:+ xs → run h' init ω ys = run h init ω ys := fun ω xs g ys => by
    induction ys with
    | nil => exact fun _ => rfl
    | cons y ys ih =>
      intro s
      change (h' ω y (run h' init ω ys)).2 = (h ω y (run h init ω ys)).2
      rw [ih ((List.suffix_cons _ _).trans s), same ω xs g y ys s]
  have key := fun E : α → Ω → Prop => ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.good_le
    (rep := fun ω xs x => (h' ω x (run h' init ω xs)).1) (ideal := fun ω xs x => (h ω x (run h init ω xs)).1)
    (good := fun ω xs => good (run h init ω xs)) (fun _ ω => ω) (fun _ => Set.injOn_id _)
    (fun xs ω g x ys s => by rw [st ω xs g ys ((List.suffix_cons _ _).trans s), same ω xs g x ys s])
    (E₁ := fun a ω _ => E a ω) (E₂ := fun a ω _ => E a ω) (fun _ _ _ _ e => e) 𝒜)
  have h1 := key E
  have h2 := key fun a ω => ¬ E a ω
  rw [Tree.toReal_not _ 𝒜 fun a ω _ => E a ω] at h2
  have sp : ∀ E : α → Ω → Prop, (Tree.prob (fun ω xs x => (h ω x (run h init ω xs)).1) 𝒜 fun a ω _ => E a ω).toReal ≤
      (Tree.prob (fun ω xs x => (h ω x (run h init ω xs)).1) 𝒜 fun a ω xs => E a ω ∧ good (run h init ω xs)).toReal +
      (Tree.prob (fun ω xs x => (h ω x (run h init ω xs)).1) 𝒜 fun _ ω xs => ¬ good (run h init ω xs)).toReal :=
    fun E => by
      rw [← ENNReal.toReal_add (Tree.prob_ne_top _ _ _) (Tree.prob_ne_top _ _ _)]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, Tree.prob_ne_top _ _ _⟩)
        ((Tree.prob_mono _ 𝒜 fun a ω xs e => ?_).trans (Tree.prob_or_le _ 𝒜 _ _))
      by_cases g : good (run h init ω xs)
      exacts [.inl ⟨e, g⟩, .inr g]
  have h3 := sp E
  have h4 := sp fun a ω => ¬ E a ω
  rw [Tree.toReal_not _ 𝒜 fun a ω _ => E a ω] at h4
  rw [chance_tree, chance_tree, chance_tree, abs_le]
  constructor <;> linarith
end Tree

open Session.Frame in
/-- The session's state is that of a path, and the named run was started on an earlier state with a record. -/
structure Known (z : w.seed.Draws Y) (σ : w.State Lb) : Prop where
  path : ∃ xs, σ.seed = after Safe z xs
  named : ∀ r u θ, σ.named = some (r, u, θ) → Calm σ.keys ∧ ∃ ys D, (after Safe z ys).Le σ.seed ∧
    θ = left z (after Safe z ys) r ∧ (after Safe z ys).record r = some D ∧ #((after Safe z ys).C r) ≤ p.f r.1

open Session.Frame in
theorem marks_path (z : w.seed.Draws Y) (r : w.seed.τ.Run) (L : List R) (xs : List w.seed.Call) :
    L.foldr (fun u s => step z s Safe (.tail r (w.row u))) (after Safe z xs) =
      after Safe z (L.map (fun u => .tail r (w.row u)) ++ xs) := by
  induction L with
  | nil => rfl
  | cons u L ih => rw [List.foldr_cons, ih]; rfl

open Session.Frame in
theorem Known.step (hw : w.Ok N B B' ε η η') {s : Bool} {d : w.Draws Y Lb} {σ : w.State Lb} (h : Known d.1 σ)
    (x : w.Call Lb) : Known d.1 (hostNow s false d x σ).2 ∧ σ.seed.Le (hostNow s false d x σ).2.seed := by
  obtain ⟨xs, hx⟩ := h.path
  cases x with
  | seed y =>
    simp only [hostNow, onSeed]
    split_ifs
    · exact ⟨h, .refl _⟩
    · refine ⟨⟨⟨y :: xs, by rw [after_cons, ← hx]⟩, fun r u θ e => ?_⟩, le_step y⟩
      obtain ⟨c, ys, D, a, b⟩ := h.named r u θ e
      exact ⟨c, ys, D, a.trans (le_step y), b⟩
  | start r u =>
    simp only [hostNow, host, start]
    split_ifs with c
    · have e : (univ.erase u).toList.foldr (fun u s => Session.Frame.step d.1 s Safe (.tail r (w.row u)))
          (Session.Frame.step d.1 σ.seed Safe (.testTail r (w.row u))) = after Safe d.1
            ((univ.erase u).toList.map (fun u => .tail r (w.row u)) ++ .testTail r (w.row u) :: xs) := by
        rw [← marks_path, after_cons, ← hx]
      have le : σ.seed.Le (after Safe d.1
          ((univ.erase u).toList.map (fun u => .tail r (w.row u)) ++ .testTail r (w.row u) :: xs)) :=
        hx ▸ le_after ((List.suffix_cons _ _).trans (List.suffix_append _ _))
      refine ⟨⟨⟨_, e⟩, fun r' u' θ n => ?_⟩, e ▸ le⟩
      cases n
      obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 c.2.2.2.1
      refine ⟨calm_init _, xs, D, by rw [← hx]; exact e ▸ le, by rw [← hx], hx ▸ hD, ?_⟩
      have hi : Inv d.1 (after Safe d.1 (.testTail r (w.row u) :: xs)) := inv_after hw.seed
      have ht := c.2.2.2.2
      rw [hx, ← after_cons, book_after] at ht
      have := (safe_after.2 _ ht.1).1
      rw [if_pos rfl, ← book_after (z := d.1)] at this
      have l : (after Safe d.1 xs).Le (after Safe d.1 (.testTail r (w.row u) :: xs)) := le_after (List.suffix_cons _ _)
      exact (card_le_card (exposedIn_mono (l.exposed.trans hi.book.tail))).trans this
    · exact ⟨h, .refl _⟩
  | keys y =>
    simp only [hostNow]
    split
    · rename_i r u θ n
      split_ifs
      · refine ⟨⟨h.path, fun r' u' θ' e => ?_⟩, .refl _⟩
        obtain ⟨c, b⟩ := h.named r' u' θ' e
        exact ⟨c.step y, b⟩
      · exact ⟨h, .refl _⟩
    · exact ⟨h, .refl _⟩
  | «seal» y => cases y <;> simp only [hostNow, host] <;> exact ⟨⟨h.path, h.named⟩, .refl _⟩
theorem known_run (hw : w.Ok N B B' ε η η') (s : Bool) (d : w.Draws Y Lb) (xs : List (w.Call Lb)) :
    Known d.1 (run (hostNow s false) {} d xs) := by
  induction xs with
  | nil => exact ⟨⟨[], rfl⟩, nofun⟩
  | cons x xs ih => exact (ih.step hw x).1
theorem le_run (hw : w.Ok N B B' ε η η') (s : Bool) (d : w.Draws Y Lb) {xs ys : List (w.Call Lb)} (h : ys <:+ xs) :
    (run (hostNow s false) {} d ys).seed.Le (run (hostNow s false) {} d xs).seed := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact .refl _
  | cons x t ih => exact ih.trans ((known_run hw s d _).step hw x).2

open Session.Frame in
/-- Outside Split, what the session left at the start are the true tails of each later state. -/
theorem left_true (hw : w.Ok N B B' ε η η') {z : w.seed.Draws Y} {ys} {s : w.seed.State} {r D}
    (hle : (after Safe z ys).Le s) (hD : (after Safe z ys).record r = some D) (hc : #((after Safe z ys).C r) ≤ p.f r.1)
    (hf : Fit s) : (left z (after Safe z ys) r).2.1 = trueTails s r := by
  have hi : Inv z (after Safe z ys) := inv_after hw.seed
  have hs := settled hw.seed hi hc hD
  have e : trueTails s r = trueTails (after Safe z ys) r := by
    funext x
    rw [trueTails, trueTails, hle.record r D hD, hD, Option.map_some, Option.map_some, column_stable hi hle hf hs]
  rw [e]
  funext j
  dsimp only [left]
  cases hk : kept z (after Safe z ys) r j with
  | none => rfl
  | some y =>
    obtain ⟨π, e1, e2, e3, hk⟩ := kept_some hk
    have er : (w.seed.attempt π, ((after Safe z ys).mem π).joins) = r := Prod.ext e1 e3
    obtain ⟨D', h1, h2⟩ := not_not.1 fun n => not_falseCarry hw.seed (Fit.of_le hi hle hf)
      ⟨_, y, hk, by rw [er, e1]; exact hc, n⟩
    rw [er] at h1 h2
    rw [e2] at h2
    rw [trueTails, Option.mem_def.1 h1, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some,
      funext h2]

theorem drift_close (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (s : Bool) (E) (l : ℕ)
    (hl : 𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l) :
    |play false s 𝒜 E - playNow s false 𝒜 E| ≤ Session.Frame.split (Pr := Pr) N B η l := by
  refine (close_until (hostNow s false) {} (host false s) (fun σ => Session.Frame.Fit σ.seed) (fun d xs g x ys hs => ?_)
    𝒜 fun b d => E b d.2.2.2.1).trans (unfit_le hw 𝒜 s l hl)
  have hk := known_run hw s d ys
  have hle := le_run hw s d ((List.suffix_cons x ys).trans hs)
  generalize run (hostNow s false) {} d ys = σ at hk hle
  cases x with
  | keys y =>
    simp only [host, hostNow]
    split
    · rename_i r u θ n
      obtain ⟨c, zs, D, a1, rfl, a2, a3⟩ := hk.named r u θ n
      obtain ⟨t, ht⟩ := hk.path
      have hf : Session.Frame.Fit σ.seed := Session.Frame.Fit.of_le (ht ▸ Session.Frame.inv_after hw.seed) hle g
      have : now false d.1 σ.seed r u (left d.1 (Session.Frame.after Session.Frame.Safe d.1 zs) r) =
          left d.1 (Session.Frame.after Session.Frame.Safe d.1 zs) r :=
        Prod.ext rfl (Prod.ext (by rw [left_true hw a1 a2 a3 hf]; funext x q; simp [now]) rfl)
      rw [n]
      dsimp only
      rw [this]
    · rename_i n
      rw [n]
  | _ => rfl
end Seed.Epoch.Frame
