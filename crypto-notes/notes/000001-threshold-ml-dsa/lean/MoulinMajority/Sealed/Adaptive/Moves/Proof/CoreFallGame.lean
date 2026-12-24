import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGame
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallGame
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown shows)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {F : List (Party G)} {z : GameState G} {d : Dict G} {j : Party G} {g : Fix G} {K : Lens G} {o : Origin G}
open OnBytes.Core (left' mem_at mem_at_snoc gone_run gone_length gone_length' gone_led gone_early gone_late Other)

/-! ## The game after the fall of j -/
theorem gone_leaders (k) : leaders (OnBytes.Core.gone F z j).1 k = leaders z.1 k := by simp only [leaders, gone_led]
theorem gone_each {a : OnlineRun G} {c : ℕ} (h : (OnBytes.Core.gone F z j).2.runs[c]? = some a) : ∃ b, z.2.runs[c]? = some b ∧
    a = if b.party = j then { b with wait := none, result := none } else b := by
  obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans h); exact ⟨b, e, rfl⟩
theorem Tidy.gone (h : @Tidy (OnBytes.Core.at' F) G d z) (j : Party G) : @Tidy (OnBytes.Core.at' (F ++ [j])) G d (OnBytes.Core.gone F z j) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := h
  have late {a : OnlineRun G} (m : a ∈ (OnBytes.Core.gone F z j).2.runs) : ∃ b ∈ z.2.runs, a = if b.party = j then { b with wait := none, result := none } else b :=
    let ⟨b, mb, e⟩ := List.mem_map.1 m; ⟨b, mb, e.symm⟩
  refine @Tidy.mk (OnBytes.Core.at' (F ++ [j])) G _ _ (fun a m c k ck => ?_) (fun a m => ?_) (fun x m => by rw [gone_length]; exact h₃ x m) h₄ (fun c a e => ?_) h₆ ?_ ?_ (fun a m c => ?_) h₁₀
    (fun c e => h₁₁ c (by rwa [gone_length] at e)) (fun a m => ?_) (fun a m => ?_) fun c => ⟨fun e => (h₁₄ c).1 (by rwa [gone_length'] at e), fun a e => ?_⟩
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rw [mem_at_snoc, not_or] at c ck
    exact (if_neg fun v => v.2.elim ck.2 c.2).trans (h₁ b mb c.1 k ck.1)
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rw [gone_length]; exact h₂ b mb
  · rw [gone_run] at e
    obtain ⟨b, eb, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h₅ c b eb
  · have := congrArg (List.map Prod.fst) (gone_early (F := F) (z := z) (j := j))
    simp only [Approvals.early, List.map_map] at this; exact h₇.trans this.symm
  · have := congrArg (List.map Prod.fst) (gone_late (F := F) (z := z) (j := j))
    simp only [Approvals.late, List.map_map] at this; exact h₈.trans this.symm
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    dsimp only at c ⊢
    split_ifs with e
    exacts [rfl, h₉ b mb ((mem_at_snoc.1 c).resolve_right e)]
  · obtain ⟨b, mb, rfl⟩ := late m
    obtain ⟨r₁, r₂, r₃⟩ := h₁₂ b mb
    let _ := OnBytes.Core.at' (F ++ [j])
    split_ifs with e
    exacts [⟨nofun, nofun, fun _ => ⟨rfl, rfl⟩⟩, ⟨r₁, r₂, fun c => r₃ ((mem_at_snoc.1 c).resolve_right e)⟩]
  · obtain ⟨b, mb, rfl⟩ := late m
    split_ifs
    exacts [nofun, h₁₃ b mb]
  · obtain ⟨b, eb, rfl⟩ := gone_each e
    split_ifs
    exacts [⟨((h₁₄ c).2 b eb).1, fun _ _ => nofun⟩, (h₁₄ c).2 b eb]
theorem Mirror.gone {r₁ spent p} {m : Memory G} (h : @Mirror (OnBytes.Core.at' F) G z r₁ spent p m) (n : Other m j) :
    @Mirror (OnBytes.Core.at' (F ++ [j])) G (OnBytes.Core.gone F z j) r₁ spent p m := OnBytes.Core.Mirror.gone h n
theorem Dealt.gone {root p} (h : @Dealt (OnBytes.Core.at' F) G g K o z root p) (n : o.x.i ≠ j) : @Dealt (OnBytes.Core.at' (F ++ [j])) G g K o (OnBytes.Core.gone F z j) root p := by
  refine Mirror.gone h ?_
  let _ := OnBytes.Core.at' F
  simp only [keyRun, eval_dealt]
  exact ⟨fun a e => by cases e; rw [OnBytes.Core.sendP, (OnBytes.Core.next_keeps ..).1]; exact n, nofun⟩
theorem Laid.gone {u u' : Shelf G} {t root rid} (h : Laid g u F z t root rid) (l : u'.listed = u.listed) : Laid g u' (F ++ [j]) (OnBytes.Core.gone F z j) t root rid := by
  obtain ⟨T, e, h⟩ := h
  refine ⟨T, e, fun a b m => ?_⟩
  have := h a b (by rwa [Shelf.Listed, l] at m)
  split_ifs at this ⊢
  exacts [this, fun n => this fun c => n (c.imp (List.mem_append_left _) (List.mem_append_left _))]
/-- What the fall of j shows of a session in which j has a place, in the words of the scheme. -/
theorem held_rows {rid t root T} (e : d.sids.lookup rid = some (t, root)) (m : j ∈ everyone t) (tb : z.1.tables.lookup (sidOf t root rid) = some T) :
    (d.held true j (shows z j)).rows rid = some fun k => (T j k, T k j) := by
  have : d.task true t = t := by cases t <;> rfl
  simp only [Dict.held, e, Option.bind_some, this]
  rw [OnBytes.Core.shows_row (by exact m), tb]; rfl
/-- The share that the fall shows under a key is one that the game has stored for j. -/
theorem held_share {key x} (st : d.stored = z.2.stored.map (·.2.1)) (m : (j, key, x) ∈ z.2.stored) (one : ∀ y, (j, key, y) ∈ z.2.stored → y = x) : (d.held true j (shows z j)).share key = x := by
  have (c : BEq KeyInfo) [LawfulBEq KeyInfo] : ((z.2.stored.filter (·.1 = j)).map (·.2)).lookup key = some x := by
    clear st
    generalize z.2.stored = l at *
    induction l with
    | nil => cases m
    | cons y l ih =>
      obtain ⟨i, k, v⟩ := y
      by_cases c : i = j ∧ k = key
      · obtain ⟨rfl, rfl⟩ := c; cases one v (.head _); simp
      have := ih ((List.mem_cons.1 m).resolve_left fun e => c (by cases e; exact ⟨rfl, rfl⟩)) fun y my => one y (.tail _ my)
      by_cases e : i = j
      · rw [List.filter_cons_of_pos (by simpa using e), List.map_cons, List.lookup_cons, beq_false_of_ne fun v : key = k => c ⟨e, v.symm⟩]; exact this
      · rw [List.filter_cons_of_neg (by simpa using e)]; exact this
  simp only [Dict.held, Dict.key, if_true, shows, Stand.history]
  rw [this, if_pos (st ▸ List.mem_map.2 ⟨_, m, rfl⟩)]; rfl
theorem held_none {rid} (e : d.sids.lookup rid = none) : (d.held true j (shows z j)).rows rid = none := by simp only [Dict.held, e, Option.bind_none]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
