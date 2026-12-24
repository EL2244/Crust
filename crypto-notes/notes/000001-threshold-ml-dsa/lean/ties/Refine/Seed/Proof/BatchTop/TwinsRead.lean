import Refine.Seed.Proof.BatchTop.Base

/-! # Each post that the machine reads from bytes is well formed, and its joins hold keys that pass ML-KEM's check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Twins

open Aeneas Aeneas.Std varve Classical Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk ofBlock toBlock Block)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes ofBlock_toBlock inbox_bytes)
open _root_.Refine.Seed.Session (parties)
open _root_.Seed.Phase (Member Body Step Ctx Scene Plan joinsIn view under active)
open _root_.Seed.Phase.Real (In Parses)

variable {st : setup.Setup} {G : Given st} {h : In (frame G).toCore Dig → Dig} {T : Posts} {Nm : Names st}
  {vk : Holder → Vk} {known : List (_root_.Seed.Phase.Part F (τ G))} {m : Member F (τ G)} {t : Trail} {j : F}
  {b : List ℕ} {y : Y G}

theorem bodyOf_step (H : Calls) (π m s i x) : (bodyOf H st π m s i x).1.step = s := by
  cases s <;> simp only [bodyOf] <;> (try split) <;> (try split) <;> first | rfl | skip
  all_goals cases Session.unpackF x.body (keys st * 44) <;> rfl
theorem bodyUp_step (d i) (u : Body F (types st)) : (bodyUp h d i u).step = u.step := by cases u <;> rfl
theorem gotUp_fst (s i x) : (gotUp h T known m j s i x).1 =
    bodyUp h x.id i (bodyOf (reading h T known m) st (proc G j) (bare m) s i x).1 := by
  unfold gotUp
  dsimp only
  split
  · rfl
  · split <;> rfl
theorem part_nil : (reading h T known m).S.part [] = h (.part none) := by
  show h (partIn known m []) = _
  rw [partIn, if_pos (.inl rfl), partUp, if_pos rfl]
theorem bodyUp_parses (d s i x) :
    Parses h (bodyUp h d i (bodyOf (reading h T known m) st (proc G j) (bare m) s i x).1) := by
  cases s <;> simp only [bodyOf]
  case deal =>
    split
    · intro l hl
      exact (if_neg fun k => hl (List.mem_toFinset.2 k)).trans part_nil
    · trivial
  case state => exact fun l hl => if_neg fun k => hl (Finset.mem_sdiff.1 k.2.1).1
  case spread =>
    split
    · trivial
    · split <;> exact fun l hl => if_pos hl
  case spreadKeys =>
    split
    · trivial
    · exact fun l hl => if_pos hl
  case digits => cases Session.unpackF x.body (keys st * 44) <;> trivial
  all_goals (try split) <;> (try split) <;> trivial

theorem filter_all {α : Type} {p : α → Bool} {o : Option α} (e : ∀ a ∈ o, p a = true) : o.filter p = o := by
  cases o with
  | none => rfl
  | some a => exact if_pos (e a rfl)

/-- With all parties exposed, the game's filter drops no post that the machine reads from bytes. -/
theorem filtered_inboxAt (σ : Scene F (τ G)) (k) :
    (host y).filtered (unfiltered σ) (inboxAt y.2.2.1 T Nm vk known m t j b k) = inboxAt y.2.2.1 T Nm vk known m t j b k := by
  refine Prod.ext (funext₂ fun s i => filter_all fun a ha => decide_eq_true ?_)
    (funext₂ fun s i => filter_all fun a ha => decide_eq_true ?_)
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ha
    refine ⟨?_, ?_, .inl (Finset.mem_univ _)⟩
    · dsimp only; rw [gotUp_fst, bodyUp_step, bodyOf_step]
    · show Parses _ (gotUp _ _ _ _ _ _ _ _).1
      rw [gotUp_fst]; exact bodyUp_parses ..
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ha
    refine ⟨?_, ?_, .inl (Finset.mem_univ _)⟩ <;> dsimp only <;> split <;> first | rfl | trivial
theorem filtered_inbox (σ : Scene F (τ G)) :
    (host y).filtered (unfiltered σ) (inbox T Nm vk known m t j b y) = inbox T Nm vk known m t j b y :=
  filtered_inboxAt σ _

/-- Joins of parties, each with a key that passes the check. -/
def Valid (G : Given st) (J : F → Option (Block 1568)) : Prop :=
  ∀ l, ∀ ek ∈ J l, l ∈ parties st ∧ G.base.S.kemValid (ofBlock ek)

theorem valid_joins (hb : Bytes b) {n : Member F (τ G)} (k) :
    Valid G (joinsIn (host y).plan n (view (host y).plan n (inboxAt h T Nm vk known m t j b k)).1) := by
  intro l ek e
  unfold joinsIn at e
  split_ifs at e with a
  swap
  · cases e
  refine ⟨List.mem_toFinset.1 (SessionTop.Proof.Machine.in_sdiff.1 a).1, ?_⟩
  split at e
  swap
  · cases e
  rename_i u w hw
  obtain rfl := Option.some.inj e
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 hp).1
  replace e := congrArg Prod.fst e
  dsimp only at e
  rw [gotUp_fst] at e
  have bx : Bytes x.body := by
    unfold postAt postOf at hx
    split_ifs at hx
    obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨ps, -, h1⟩ := Option.bind_eq_some_iff.1 h0
    split
    · exact nofun
    · exact (inbox_bytes hb h1).1
  simp only [bodyOf] at e
  split_ifs at e with d
  · obtain rfl := Body.join.inj e
    rw [ofBlock_toBlock bx d.1]
    exact d.2
  all_goals cases e

end Refine.Seed.BatchTop.Proof.Twins
