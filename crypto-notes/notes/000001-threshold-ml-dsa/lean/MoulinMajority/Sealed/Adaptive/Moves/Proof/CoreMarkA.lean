import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMark
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (mem_others mem_honest lookup_at lookup_ne lookup_mem)
variable {g : Fix G} {K : Lens G} {b : Books W} {w : Both W} {i j : Party G} {κ : Ring G} {l : Label} {v : Dig} {S : Finset (Party G)} {m : Bytes} {x : Formed G}

/-- The books hold the chest of a state that the lens fits. -/
def Shows (g : Fix G) (b : Books W) (K : Lens G) : Prop := ∃ s : Mid G, b.chest = s.toChest ∧ Fits W g s K
/-- All names of κ are in use. -/
abbrev Uses (c : Chest G) (i : Party G) (κ : Ring G) : Prop := ∀ j, Entered c i j (κ j)
theorem Shows.lit (h : Shows g b K) : Lit g b K := let ⟨_, e, f⟩ := h; f.lit e
theorem Both.Static.shown {m} (h : w.Static m) : Shows w.g w.B w.K := ⟨w.s, h.chest, h.fits⟩
theorem Both.At.uses {o v H} (a : w.At i o v H) : Uses w.s.toChest i o.ring := fun j => a.1 ▸ (a.2.2.2.2.2 j).1
theorem Both.Static.uses {m} (h : w.Static m) (u : Uses w.s.toChest i κ) : Uses w.B.chest i κ := h.chest ▸ u
theorem closed_chest (s : Mid G) : (s.closed W g true i κ l v S m).toChest = s.toChest := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_rks (s : Mid G) : (s.closed W g true i κ l v S m).rks = s.rks := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_kinds (s : Mid G) : (s.closed W g true i κ l v S m).kinds = s.kinds := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_clean (s : Mid G) : (s.closed W g true i κ l v S m).Clean ↔ s.Clean := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_fits {s : Mid G} : Fits W g (s.closed W g true i κ l v S m) K ↔ Fits W g s K := by
  unfold Mid.closed; split_ifs
  exacts [Iff.rfl, ⟨fun h => h.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ => id, fun _ => id⟩,
    fun h => h.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ => id, fun _ => id⟩⟩]
theorem closed_seen (s : Mid G) : (s.closed W g true i κ l v S m).seen = s.seen := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_made (s : Mid G) : (s.closed W g true i κ l v S m).made = s.made := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_apart (s : Mid G) : (s.closed W g true i κ l v S m).Good ↔ s.Good := by unfold Mid.closed; split_ifs <;> rfl
theorem acts_mapM {f : α → Deeds G β} {v : α → β} {σ} (b : Books W) (l : List α) (h : ∀ a ∈ l, rights g (f a) σ = .pure (v a, σ)) :
    acts g (l.mapM fun a => (liftM (f a) : Work W β)) b σ = .pure ((l.map v, b), σ) := by
  induction l with
  | nil => exact acts_pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (acts_then _ (acts_lift _ (h a (.head _)))).trans ((acts_then _ (ih fun c u => h c (.tail _ u))).trans (acts_pure ..))
section
variable (shown : Shows g b K)
include shown
theorem rights_mark (e : Entered b.chest i j (κ j)) (l out v σ) : rights g (b.mark i κ l j out v) σ = .pure (mark g K i κ l j out v, σ) :=
  shown.lit i j _ _ _ e (by cases out; exacts [pair_swap .., rfl]) (by simp) σ
theorem rights_echo (e : Entered b.chest i j (κ j)) (out v x σ) : rights g (b.echo i κ j out v x) σ = .pure (echo g K i κ j out v x, σ) :=
  shown.lit i j _ _ _ e (by cases out; exacts [pair_swap .., rfl]) (by simp) σ
theorem rights_sum (e : Uses b.chest i κ) (l v S σ) : rights g (b.sum i κ l v S) σ = .pure (sum g K i κ l v S, σ) :=
  rights_map _ (rights_mapM _ fun k _ => rights_mark shown (e k) l false v σ)
theorem acts_opening (e : Uses b.chest j κ) (l v S m σ) : acts g (opening l v S j κ m) b σ = .pure ((⟨⟩,
    { b with pads := ((l, sum g K j κ l v S, v, j), shifted (cellAt g (.cover l v j)) (List.replicate 48 0 ++ m)) :: b.pads }), σ) :=
  (acts_then _ (acts_get ..)).trans <| (acts_then _ (acts_lift _ (rights_sum shown e ..))).trans <|
    (acts_then _ (acts_lift _ (rights_cell ..))).trans (acts_set ..)
theorem rights_cover (e : Uses b.chest j κ) (l v S σ) : rights g (b.pad l v S j κ) σ =
    .pure ((b.pads.lookup (l, sum g K j κ l v S, v, j)).getD (base g (.cover l (sum g K j κ l v S) v (number κ.new j))), σ) := by
  refine (rights_then _ (rights_sum shown e ..)).trans ?_
  cases b.pads.lookup (l, sum g K j κ l v S, v, j)
  exacts [rights_cell .., rights_pure ..]
end

/-- The books after party i has sent its tags on v. -/
def marks (b : Books W) (g : Fix G) (K : Lens G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (x : Formed G) : Books W :=
  if b.Gave l v i then b else let κ := x.seat.ring; { b with
    formed := ((l, v, i), x) :: b.formed
    fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ b.Met l v j i (κ j)).map (v, ·, i) ++ b.fresh
    left := (((others S i).zip ((others S i).map fun j => mark g K i κ l j true v)).filter
      fun y => y.1 ∉ G.corrupt ∧ (v, i, y.1) ∈ b.fresh ∧ b.Met l v y.1 i (κ y.1)).map (fun y => (v, i, y.1, y.2)) ++ b.left }
theorem marks_chest : (marks b g K i l v S x).chest = b.chest := by unfold marks; split_ifs <;> rfl
/-- The hashes in a last message. -/
abbrev hashesOf (g : Fix G) (K : Lens G) (fresh : List (Dig × Party G × Party G)) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G))
    (last : Bool) : List Dig :=
  if last then (others S i).map fun j => if (v, j, i) ∈ fresh then cellAt g (.markHash v j i) else base g (.markHash v (number κ.new j) (number κ.new i) (mark g K i κ l j false v)) else []
theorem acts_marking (shown : Shows g b K) (us : Uses b.chest i x.seat.ring) (last σ) : acts g (marking i l v S last x) b σ = .pure ((((others S i).map fun j => mark g K i x.seat.ring l j true v,
      hashesOf g K (marks b g K i l v S x).fresh i x.seat.ring l v S last), marks b g K i l v S x), σ) := by
  have tail (give : List Mark) (c : Books W) (e : c.chest = b.chest) : acts g (do
      let b ← get
      let hashes ← if last then (others S i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v (number x.seat.ring.new j) (number x.seat.ring.new i) (← b.mark i x.seat.ring l j false v))) : Deeds G _) else pure []
      pure (give, hashes) : Work W _) c σ = .pure (((give, hashesOf g K c.fresh i x.seat.ring l v S last), c), σ) := by
    refine (acts_then _ (acts_get ..)).trans ?_
    cases last
    · exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
    · refine (acts_then _ (acts_mapM _ _ fun j _ => ?_)).trans (acts_pure ..)
      split_ifs
      · exact rights_cell ..
      · exact (rights_then _ (rights_mark (K := K) (let ⟨s, a, f⟩ := shown; ⟨s, e.trans a, f⟩) (e ▸ us j) ..)).trans (rights_cell ..)
  unfold marking
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_mapM _ _ fun j _ => rights_mark shown (us j) l true v σ)).trans ?_)
  by_cases c : b.Gave l v i
  · rw [if_neg (not_not.2 c), show marks b g K i l v S x = b from if_pos c]; exact tail _ _ rfl
  · rw [if_pos c, show marks b g K i l v S x = _ from if_neg c]
    exact (acts_then _ (acts_set ..)).trans (tail _ _ rfl)

theorem gave_cons {C : Type} {L : List ((Label × Dig × Party G) × C)} {y : C} {k k'} : (((k, y) :: L).lookup k').isSome ↔ k' = k ∨ (L.lookup k').isSome := by
  by_cases c : k' = k
  · simp [c]
  · rw [lookup_ne c]; simp [c]
theorem marks_gave {l' v' j} : (marks b g K i l v S x).Gave l' v' j ↔ (l', v', j) = (l, v, i) ∨ b.Gave l' v' j := by
  unfold marks; split_ifs with c
  · exact ⟨.inr, fun u => u.elim (fun e => by cases e; exact c) id⟩
  · exact gave_cons
theorem closed_gave {s : Mid G} {l' v' j} : (s.closed W g true i κ l v S m).Gave l' v' j ↔ (l', v', j) = (l, v, i) ∨ s.Gave l' v' j := by
  unfold Mid.closed; split_ifs with c
  · exact ⟨.inr, fun u => u.elim (fun e => by cases e; exact c) id⟩
  · exact gave_cons
theorem closed_formed {s : Mid G} {k} (h : k ≠ (l, v, i) ∨ s.Gave l v i) : (s.closed W g true i κ l v S m).formed.lookup k = s.formed.lookup k := by
  unfold Mid.closed; split_ifs with c
  · rfl
  · exact lookup_ne (h.resolve_right c)
theorem closed_held {s : Mid G} {k} (h : k ≠ (l, v, i) ∨ s.Gave l v i) : (s.closed W g true i κ l v S m).held.lookup k = s.held.lookup k := by
  unfold Mid.closed; split_ifs with c
  · rfl
  · dsimp only; split_ifs
    exacts [lookup_ne (h.resolve_right c), rfl]
theorem marks_formed {k} (h : k ≠ (l, v, i) ∨ b.Gave l v i) : (marks b g K i l v S x).formed.lookup k = b.formed.lookup k := by
  unfold marks; split_ifs with c
  · rfl
  · exact lookup_ne (h.resolve_right c)
theorem marks_new (c : ¬ b.Gave l v i) : (marks b g K i l v S x).formed.lookup (l, v, i) = some x := by rw [marks, if_neg c]; exact lookup_at
/-- Whether a key is out changes on the hash v alone, and not for party i. -/
theorem closed_out {s : Mid G} {l' v' S' j κ'} (h : (l', v') ≠ (l, v) ∨ j = i) : (s.closed W g true i κ l v S m).Out l' v' S' j κ' ↔ s.Out l' v' S' j κ' :=
  forall₂_congr fun k mk => by
    have : (l', v', k) ≠ (l, v, i) := fun e => by
      cases e; exact h.elim (fun u => u rfl) fun u => (mem_erase.1 (mem_sdiff.1 mk).1).1 u.symm
    unfold Mid.Met; rw [closed_formed (.inl this)]
/-- The first seal of i on v holds m, unless its key is out. -/
theorem closed_new {s : Mid G} (f : Fits W g s K) (us : Uses s.toChest i κ) (old : s.held.lookup (l, v, i) = none) (c : ¬ s.Gave l v i) : let s' := s.closed W g true i κ l v S m
    s'.formed.lookup (l, v, i) = some (S, κ) ∧ (¬ s.Out l v S i κ ∧ s'.held.lookup (l, v, i) =
      some (sum g K i κ l v S, shifted (cellAt g (.cover l v i)) (List.replicate 48 0 ++ m)) ∨ s.Out l v S i κ ∧ s'.held.lookup (l, v, i) = none) := by
  have new : ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i) ≠ [] ↔ ¬ s.Out l v S i κ := by
    simp only [ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff, mem_others, Mid.Out, mem_sdiff, mem_erase, decide_eq_true_eq, not_and, not_not]
    exact not_congr ⟨fun u j a => u j ⟨a.1.2, a.1.1⟩ a.2, fun u j a b => u j ⟨⟨a.2, a.1⟩, b⟩⟩
  simp only [Mid.closed, if_neg c]
  refine ⟨lookup_at, ?_⟩
  by_cases o : s.Out l v S i κ
  · exact .inr ⟨o, by rw [if_neg fun u => new.1 u.2 o]; exact old⟩
  · refine .inl ⟨o, ?_⟩
    rw [if_pos ⟨trivial, new.2 o⟩]
    simp only [fun j => f.mark (us j)]; exact lookup_at
/-- The sealed message in the words of the books. -/
theorem sealed_at {s : Mid G} (f : Fits W g s K) (us : Uses s.toChest i κ) (last m') : s.sealedAt W g true i κ l v S last m' = ((others S i).map fun j => mark g K i κ l j true v,
      hashesOf g K s.fresh i κ l v S last,
      under ((s.held.lookup (l, v, i)).elim (base g (.cover l (sum g K i κ l v S) v (number κ.new i))) (·.2)) (List.replicate 48 0 ++ m')) := by
  have mk (out) : (fun j => s.markAt W g i κ l j out v) = fun j => mark g K i κ l j out v := funext fun j => f.mark (us j) ..
  unfold Mid.sealedAt
  rw [mk, mk]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  cases last
  · rfl
  · exact List.map_congr_left fun j _ => by rw [f.mark (us j)]; simp only [true_and]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
