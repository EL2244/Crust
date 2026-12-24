import Seed.Statement.LazyPhaseDigests
import Seed.Proof.LazyPhaseKem
import Seed.Proof.PhaseDigests
/-! # The phase's translation from digests to objects is local -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.Ph
open Classical Common Function Finset Seed.Phase Seed.Phase.Real
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} {Hs : Type} [Fintype Hs] [Nonempty Hs]
  (c : Code w.toCore Hs) {D : Type} {cells : Cells D}

theorem k_opt {α β : Type} {n : ℕ} (o : Option α) {g : D → α → β} (h : ∀ a, Knows cells n (g · a)) :
    Knows cells n fun d => o.map (g d) := by
  cases o with
  | none => exact knows_const none
  | some a => exact (h a).map some
theorem wide_sq : 1 ≤ wide F ∧ wide F ≤ wide F * wide F := ⟨one_le, Nat.le_mul_self _⟩

section
variable {w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (c : Code w Hs)
def ofCtx (h : In w Hs → Hs) : Ctx w.τ → Finset (In w Hs)
  | .run r => {.run r} | .counted a => {inCounted h c a} | .go a => {inGo h c a} | _ => ∅
def ofBody (h : In w Hs → Hs) (y : Inbox F (τ w Hs)) (x : Ctx w.τ) (b : Body F w.τ) : Finset (In w Hs) := match x, b with
  | .run r, .state _ => w.base.committee.biUnion fun i => match y.1 .deal i with
    | some (_, .deal d, _) => {.id (h (.run r), i, d)} | _ => ∅
  | _, .gather (some a) => {inRead h c a.1} | _, .decide (some a) => {inGo h c a} | _, _ => ∅
theorem shown_eq (h : In w Hs → Hs) (y x b u) : Real.shown h c y (x, b, u) = w.base.committee.image (.part <| u.1 ·) ∪
    w.base.committee.image (.slice <| u.2 ·) ∪ ofCtx c h x ∪ ofBody c h y x b := by
  cases x <;> rcases b with _ | _ | _ | _ | (_ | _) | (_ | _) | _ | _ | _ | _ | _ | _ <;> try rfl
  unfold Real.shown ofBody
  refine congrArg₂ (· ∪ ·) rfl (congrArg (Finset.biUnion _) (funext fun i => ?_))
  generalize y.1 .deal i = o
  rcases o with _ | ⟨_, b, _⟩
  · rfl
  cases b <;> rfl
end

section Down
variable {h : D → In w.toCore Hs → Hs} (hz : ∀ a, Knows cells 1 (h · a))
include hz
theorem k_at {n : ℕ} {g : D → In w.toCore Hs} (hg : Knows cells n g) : Knows cells (n + 1) fun d => h d (g d) :=
  hg.bind (f := fun a d => h d a) hz
theorem k_list {β : Type} (t : Option β → In w.toCore Hs) (rd : β → Hs) (y : F → Option β) :
    Knows cells (1 * wide F) fun d => dgList (h d) c t rd y :=
  allF fun j => knows_ite _ ((hz _).map fun v => ((y (c.free j)).map rd).getD v) (hz _)
theorem k_dgD (a) : Knows cells (1 * wide F) fun d => dgD (h d) c a := (k_list c hz .part c.read a.1).map (·, a.2)
theorem k_dgId (a) : Knows cells (3 * wide F) fun d => dgId (h d) c a :=
  ((k_at hz (((hz (.run a.1)).pair (k_dgD c hz a.2.2)).map fun u => .id (u.1, a.2.1, u.2))).map
    fun v => ((a.2.2.1 0).map c.read).getD v).mono (by have := one_le (F := F); omega)
theorem k_inCounted (a) : Knows cells (4 * (wide F * wide F)) fun d => inCounted (h d) c a :=
  (((hz (.run a.1)).pair (allFF fun i => k_opt (a.2 i) (k_dgId c hz))).map In.counted).mono
    (by have := wide_sq (F := F); omega)
theorem k_inRead (a) : Knows cells (6 * (wide F * wide F)) fun d => inRead (h d) c a :=
  (((k_at hz (k_inCounted c hz a.1)).pair (allFF fun j => k_opt (a.2 j) (k_list c hz .slice c.read'))).map In.read).mono
    (by have := wide_sq (F := F); omega)
theorem k_inGo (a) : Knows cells (5 * (wide F * wide F)) fun d => inGo (h d) c a :=
  ((k_at hz (k_inCounted c hz a.1)).map fun v => In.go (v, a.2)).mono (by have := wide_sq (F := F); omega)
theorem k_dgRead (a) : Knows cells (10 * (wide F * wide F)) fun d => dgRead (h d) c a :=
  (((k_opt (a.1.2 0) (k_dgId c hz)).pair (k_at hz (k_inRead c hz a))).map fun u => u.1.getD u.2).mono
    (by have := wide_sq (F := F); omega)
theorem k_dgGo (a) : Knows cells (10 * (wide F * wide F)) fun d => dgGo (h d) c a :=
  (((k_opt (a.1.2 0) (k_dgId c hz)).pair (k_at hz (k_inGo c hz a))).map fun u => u.1.getD u.2).mono
    (by have := wide_sq (F := F); omega)
theorem k_dgCtx (a) : Knows cells (10 * (wide F * wide F)) fun d => dgCtx (h d) c a := by
  have := wide_sq (F := F)
  cases a with
  | name n => exact knows_const _
  | sid => exact knows_const _
  | run r => exact ((hz _).map (Ctx.run (τ := τ w.toCore Hs))).mono (by omega)
  | go a => exact (k_dgGo c hz a).map (Ctx.go (τ := τ w.toCore Hs))
  | counted a =>
    simp only [dgCtx]
    rcases a.2 0 with _ | y
    · exact ((k_at hz (k_inCounted c hz a)).map (Ctx.counted (τ := τ w.toCore Hs))).mono (by omega)
    · exact ((k_dgId c hz y).map fun v => if y.2.1 = 0 then Ctx.counted (τ := τ w.toCore Hs) v else .run v).mono (by omega)
theorem k_dgB (b) : Knows cells (10 * (wide F * wide F)) fun d => dgB (h d) c b := by
  have := wide_sq (F := F)
  cases b with
  | deal a => exact ((k_dgD c hz a).map
        (Body.deal (τ := τ w.toCore Hs))).mono (by omega)
  | state y => exact ((allFF fun i => k_opt (y i) (g := fun d => Prod.map id (dgId (h d) c)) fun a =>
      (k_dgId c hz a.2).map (a.1, ·)).map
        (Body.state (τ := τ w.toCore Hs))).mono (by omega)
  | spread y => exact ((k_list c hz .slice c.read' y).map
        (Body.spread (τ := τ w.toCore Hs))).mono (by omega)
  | gather y =>
    exact (k_opt y (g := fun d => Prod.map (dgRead (h d) c) id) fun a =>
      (k_dgRead c hz a.1).map (·, a.2)).map
        (Body.gather (τ := τ w.toCore Hs))
  | decide y =>
    exact (k_opt y (k_dgGo c hz)).map
        (Body.decide (τ := τ w.toCore Hs))
  | spreadKeys y => exact ((k_opt y (k_list c hz .slice c.read')).map
        (Body.spreadKeys (τ := τ w.toCore Hs))).mono (by omega)
  | _ => exact knows_const _
theorem k_shown (y o) : Knows cells (11 * (wide F * wide F)) fun d => Real.shown (h d) c y o := by
  have := wide_sq (F := F)
  obtain ⟨x, b, u⟩ := o
  have one : Knows cells (5 * (wide F * wide F)) fun d => ofCtx c (h d) x := by
    cases x with
    | counted a => exact ((k_inCounted c hz a).of_fixes fun _ _ e => by simp only [ofCtx, e]).mono (by omega)
    | go a => exact (k_inGo c hz a).of_fixes fun _ _ e => by simp only [ofCtx, e]
    | _ => exact knows_const _
  have two : Knows cells (6 * (wide F * wide F)) fun d => ofBody c (h d) y x b := by
    unfold ofBody
    split
    · next r _ => exact ((hz (.run r)).of_fixes fun d d' e => by rw [e]).mono (by omega)
    · next a => exact (k_inRead c hz a.1).of_fixes fun _ _ e => by rw [e]
    · next a => exact ((k_inGo c hz a).of_fixes fun _ _ e => by rw [e]).mono (by omega)
    · exact knows_const _
  refine ((one.pair two).of_fixes fun d d' e => ?_).mono (by omega)
  rw [shown_eq, shown_eq, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
end Down

theorem shown_card (h : In w.toCore Hs → Hs) (y o) : #(Real.shown h c y o) ≤ 4 * wide F := by
  have hN : #w.base.committee < wide F := (card_le_univ _).trans_lt (Nat.lt_succ_self _)
  unfold Real.shown
  refine (card_union_le _ _).trans ((add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
    (add_le_add card_image_le card_image_le)) (?_ : _ ≤ 1))) (?_ : _ ≤ #w.base.committee + 1)).trans (by omega))
  · split <;> simp
  · split
    · refine (card_biUnion_le_card_mul _ _ 1 fun i _ => ?_).trans (by omega)
      split <;> simp
    all_goals simp

section Up
variable {h h' : In w.toCore Hs → Hs} {L : Finset (In w.toCore Hs)} (ag : ∀ a ∈ L, h' a = h a)
include ag
theorem upList_same {β : Type} (t : Option β → In w.toCore Hs) (lb) : upList h' c L t lb = upList h c L t lb := by
  funext y j
  simp only [upList, pick_same ag]
theorem upWeigh_same (δ d) : upWeigh h' c L δ d = upWeigh h c L δ d := by
  simp only [upWeigh, pick_same ag, upList_same c ag]
theorem upX_same (e1 : h' (.part none) = h (.part none)) (e2 : h' (.slice none) = h (.slice none)) (j y) :
    upX h' c L j y = upX h c L j y := by
  have p : Parses h' = Parses h := funext fun b => by
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ | _ <;> simp only [Parses, e1, e2]
  have a1 : upId h' c L = upId h c L := funext fun δ => by simp only [upId, pick_same ag, upList_same c ag, p]
  have a2 : upCounted h' c L = upCounted h c L := funext fun δ => by simp only [upCounted, pick_same ag, a1]
  have a3 : upRead h' c L = upRead h c L := funext fun δ => by
    simp only [upRead, pick_same ag, a2, upList_same c ag, p]
  have a4 : upGo h' c L = upGo h c L := funext fun δ => by simp only [upGo, pick_same ag, a2]
  have a5 : upCtx h' c L = upCtx h c L := funext fun x => by cases x <;> simp only [upCtx, pick_same ag, a2, a4]
  have a6 : upB h' c L = upB h c L := funext fun b => by cases b <;> simp only [upB, upList_same c ag, a1, a3, a4]
  have a7 : upGot h' c L j = upGot h c L j := funext fun ⟨b, u⟩ => by
    cases b <;> simp only [upGot, pick_same ag, a6]
  simp only [upX, p, a5, a6, a7]
end Up

/-- The inputs hashed so far, with their digests. -/
abbrev Kept (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type) :=
  Finset (In w.toCore Hs) × (In w.toCore Hs → Option Hs)
def keep (h : In w.toCore Hs → Hs) (L : Finset (In w.toCore Hs)) : Kept w Hs := (L, fun a => if a ∈ L then some (h a) else none)
def patch (s : Kept w Hs) (e : Hashes w.toCore Hs) : Hashes w.toCore Hs :=
  (fun a => if a ∈ s.1 then (s.2 a).getD (Classical.arbitrary _) else e.1 a, e.2)
theorem patch_keep (e : Hashes w.toCore Hs) (L) : patch (keep e.1 L) e = e :=
  Prod.ext (funext fun a => by by_cases m : a ∈ L <;> simp [patch, keep, m]) rfl
def keeper (e : Hashes w.toCore Hs) (u : DCall w.toCore Hs) (s : Kept w Hs) :
    Prog (KCall w.toCore) (KCall.Reply Sd Cn) (u.Reply Sd Cn × Kept w Hs) :=
  (fun r => (r.1, keep (patch s e).1 r.2)) <$> handle c (patch s e) u s.1
variable (s : Kept w Hs)
theorem c_hash (a) : Knows (hashCells w Hs) 1 fun e => e.1 a := ((knows_one Hs).row a).fst
theorem c_patch (a) : Knows (hashCells w Hs) 1 fun e => (patch s e).1 a := knows_ite _ (knows_const _) (c_hash a)
theorem patch_agree (e e' : Hashes w.toCore Hs) : ∀ a ∈ s.1, (patch s e).1 a = (patch s e').1 a := fun a m => by
  simp only [patch, m, if_true]
theorem k_keep (A : Finset (In w.toCore Hs)) : Knows (hashCells w Hs) (#A) fun e => keep (patch s e).1 (s.1 ∪ A) :=
  ((knows_on A fun a _ => c_patch s a).of_fixes fun e e' q => Prod.ext rfl (funext fun a => ite_congr rfl (fun m => by
    rcases mem_union.1 m with m | m
    · rw [patch_agree s e e' a m]
    · simpa only [m, if_true] using congrFun q a) fun _ => rfl)).mono (by simp)
theorem keep_same (e e' : Hashes w.toCore Hs) : keep (patch s e).1 s.1 = keep (patch s e').1 s.1 :=
  Prod.ext rfl (funext fun a => ite_congr rfl (fun m => by rw [patch_agree s e e' a m]) fun _ => rfl)
theorem reads_pass (v : KCall w.toCore) {β : Type} (g : v.Reply Sd Cn → β) : Reads (hashCells w Hs) 2 fun e =>
    (fun r => (r.1, keep (patch s e).1 r.2)) <$> (fun a => (g a, s.1)) <$> askK Sd Cn v := by
  simp only [Functor.map_map, fun e => keep_same s e (Classical.arbitrary _)]
  exact reads_const (brief_ask _ _)

theorem reads_keeper (u : DCall w.toCore Hs) : Reads (hashCells w Hs)
    (cost (· matches .act (.round ..)) (40 * (Fintype.card F + 1) ^ 2) 2 u) (keeper (Sd := Sd) (Cn := Cn) c · u s) := by
  let e₀ : Hashes w.toCore Hs := Classical.arbitrary _
  rcases u with (j | j | ⟨j, y⟩ | t) | a | a | ⟨δ, b, i, j, v⟩ | ⟨δ, b, i, v⟩
  · exact reads_pass s _ id
  · exact reads_pass s _ id
  · have := wide_sq (F := F)
    have e : (Fintype.card F + 1) ^ 2 = wide F * wide F := sq _
    have up : Knows (hashCells w Hs) (1 + 1) fun e => upX (patch s e).1 c s.1 j y :=
      ((c_patch s (.part none)).pair (c_patch s (.slice none))).of_fixes fun e e' q =>
        upX_same c (patch_agree s e e') (congrArg Prod.fst q) (congrArg Prod.snd q) j y
    simp only [keeper, handle, Functor.map_map]
    refine Reads.mono (up.use (b := 1 + (20 * (wide F * wide F) + (11 * (wide F * wide F) + 4 * wide F)))
      (f := fun x e => (fun o : Option (Option (Post F w.τ)) => (o.map (·.map fun u => (dgCtx (patch s e).1 c u.1,
        dgB (patch s e).1 c u.2.1, u.2.2)), keep (patch s e).1 (s.1 ∪ (o.join.map (Real.shown (patch s e).1 c y)).getD ∅)))
        <$> askK Sd Cn (.act (.round j x))) fun x => Reads.mapKnows (reads_call _) fun o => Knows.pair ?_ ?_)
      (by simp only [cost, if_true, e]; omega)
    · exact k_opt o fun o => k_opt o fun u => (((k_dgCtx c (c_patch s) u.1).pair (k_dgB c (c_patch s) u.2.1)).map
        fun r => (r.1, r.2, u.2.2)).mono (by omega)
    · rcases o.join with _ | u
      · exact (k_keep s ∅).mono (by simp)
      · refine ((k_shown c (c_patch s) y u).bind (b := 4 * wide F) (f := fun A e => if #A ≤ 4 * wide F then
          some (keep (patch s e).1 (s.1 ∪ A)) else none) fun A => ?_).of_fixes fun e e' q => ?_
        · by_cases l : #A ≤ 4 * wide F
          · simpa only [l, if_true] using ((k_keep s A).map some).mono l
          · simpa only [l, if_false] using knows_const none
        · simpa only [shown_card, if_true, Option.some.injEq, Option.map_some, Option.getD_some] using q
  · exact reads_pass s _ id
  · exact reads_pass s _ id
  · have := ((c_patch s a).pair (k_keep s {a})).map fun r => r
    simp only [keeper, handle, map_pure, insert_eq, union_comm {a}]
    exact this _ _
  · simp only [keeper, handle, fun e => pick_same (t := In.run) (patch_agree s e e₀)]
    rcases pick (patch s e₀).1 s.1 .run δ with _ | r
    · simp only [map_pure, fun e => keep_same s e e₀]
      exact ((((((((knows_one (Point F w.τ)).row v).row j).row i).row b).row δ).fst.snd.map (·, _)).mono
        one_le_two) _ _
    · exact reads_pass s _ id
  · simp only [keeper, handle, fun e => upWeigh_same c (patch_agree s e e₀)]
    rcases upWeigh (patch s e₀).1 c s.1 δ v with _ | r
    · simp only [map_pure, fun e => keep_same s e e₀]
      exact (((((((knows_one G).row v).row i).row b).row δ).snd.snd.map (·, _)).mono one_le_two) _ _
    · exact reads_pass s _ id

theorem phaseDigests (kem : Kem Sd Cn EK DK Ct K) : DigestsLazy kem c := fun α => by
  refine ⟨local_of ⟨Kept w Hs, fun e => pure (keep e.1 {.part none, .slice none}), keeper c, fun _ o => pure o.1,
    fun _ => True, fun 𝒜 => congrArg (sample _ >>= ·) (funext fun e => ?_), ⟨(∅, fun _ => none), trivial⟩,
    fun _ => trivial, fun _ _ _ _ => leaves_true _, ?_, fun u s _ => reads_keeper c s u, fun _ => reads_pure _⟩,
    fun 𝒜 n q hn hq => ?_⟩
  · have := serve_abs (keep e.1) (h := handle (Sd := Sd) (Cn := Cn) c e) (h' := keeper c e)
      (fun u L => by simp only [keeper, patch_keep]; rfl) 𝒜 {.part none, .slice none}
    rw [pure_bind, ← this, bind_map_left, bind_pure_comp]
  · exact ((knows_on {.part none, .slice none} fun a _ => c_hash (w := w) (Hs := Hs) a).map fun κ =>
      (({.part none, .slice none} : Finset (In w.toCore Hs)), κ)).mono (b := 2) ((mul_one _).trans_le card_le_two) _ _
  · have r : (toObjects c 𝒜).Calls (· matches .act (.round ..)) n := by apply sim_calls hn <;> simp
    exact ⟨r, by apply sim_calls hq <;> simp, fun l ek y => (phaseKem kem α l ek y).2 _ n r⟩
end Seed.Lz.Ph
