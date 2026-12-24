import Graupel.Flat.Proof.False.PeekTell
/-! # Flat Graupel: a false key shows a uniform value -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Held Cover Yields values yields_digest drawing val_aside fixed_nest val_eq_rel lazy_same)
open Graupel.Proof.Hops
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood rankedPoints nonce exponentialNoise maskBits logRatio mask pickOf
variable (C : Caps) (real : Bool) (k : Holder) (g : (z : Inner) → z.Ans)

abbrev Spots := List (ℕ × Fin 7)
/-- The attempt τ holds a used position of the block number no, which the box has not shown. -/
def Pending (w : Below) (used : Spots) (owner : ℕ × Fin 7 → Name) (τ : Name) (d : Try) (no : ℕ) : Prop :=
  w.1[no]? = some d.block ∧ (no, d.k) ∈ used ∧ (no, d.k) ∉ w.2 ∧ owner (no, d.k) = τ
def Kept (P : Try → ℕ → Prop) (d : Try) (e : Seen) : Prop := e.1 = blank d ∧ e.2.2.1 = nonce d.block d.k ∧ P d e.2.1
abbrev Stages (P : Try → ℕ → Prop) : Stage Try → Stage Seen → Prop :=
  Both (Kept P) (fun d e => Kept P d e ∧ d.held = e.2.2.2.map (heldOf k d)) fun d e => Like d e.1
theorem Stages.move {k P P' a a'} (h : Stages k P a a') (m : ∀ d no, P d no → P' d no) : Stages k P' a a' :=
  h.mono (fun _ _ u => ⟨u.1, u.2.1, m _ _ u.2.2⟩) (fun _ _ u => ⟨⟨u.1.1, u.1.2.1, m _ _ u.1.2.2⟩, u.2⟩) fun _ _ => id
structure Joined (s : Tries PlainBlock Try × Cover × Unit) (u : (Tries (Fin 7 → Pair) Seen × Cover × Unit) × Below) : Prop where
  (blocks : s.1.blocks = u.2.1) (nonces : u.1.1.blocks = u.2.1.map nonce) (used : s.1.used = u.1.1.used)
  (freed : s.1.freed = u.1.1.freed) (set : s.2 = u.1.2) (nodup : u.2.2.Nodup) (sub : u.2.2 ⊆ s.1.used)
  (room : s.1.used.length ≤ C.tries)
  (stage : ∃ owner, ∀ τ, Stages k (Pending u.2 s.1.used owner τ) (s.1.stage τ) (u.1.1.stage τ))
theorem joined_step (x s u F F') (h : Joined C k s u) (e : ∀ r s' u', Joined C k s' u' → F (r, s') = F' (r, u')) :
    avg (fixed g ((peeked C real k).serve C k.pk x s)) F =
      avg ((under C real g u.2 ((peeking C k).serve C k.pk x u.1)).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  obtain ⟨t, set⟩ := s; obtain ⟨⟨t', _⟩, w⟩ := u; obtain ⟨hb, hn, hu, hf, rfl, nd, sub, room, owner, hs⟩ := h
  dsimp only at hb hn hu hf nd sub room hs
  have same (set) : Joined C k (t, set) ((t', set), w) := ⟨hb, hn, hu, hf, rfl, nd, sub, room, owner, hs⟩
  have len : t.blocks.length = t'.blocks.length := by rw [hb, hn, List.length_map]
  rw [Core.avg_map]
  rcases x with z | nb | x
  · rw [serve_ora, serve_ora, fixed_map, under_map, Core.avg_map, Core.avg_map]
    refine Eq.trans ?_ (congrArg (avg · _) (under_lift ..)).symm
    rw [Core.avg_map]
    exact congrArg _ (funext fun r => e _ _ _ (same _))
  · rw [serve_more, serve_more, fixed_map, under_map, Core.avg_map, Core.avg_map, ← len]
    by_cases more : t.blocks.length + nb < C.blocks
    · refine (congrArg (fun p => avg (fixed g p) _) (if_pos more)).trans
        (Eq.trans ?_ (congrArg (fun p => avg (under C real g w p) _) (if_pos more)).symm)
      refine (Core.avg_bind' ..).trans (Eq.trans (congrArg _ (funext fun ids => ?_)) (Core.avg_bind' ..).symm)
      refine (Core.avg_map ..).trans (Eq.trans ?_ (congrArg (avg · _) (under_ask ..)).symm)
      rw [Core.avg_map, answers_more C real (hb ▸ more), Core.avg_map]
      refine congrArg _ (funext fun b => e _ _ _ ⟨congrArg (· ++ _) hb, ?_, hu, hf, rfl, nd, sub, room, owner, fun τ =>
        (hs τ).move fun d no p => ⟨?_, p.2⟩⟩)
      · rw [List.map_append, List.map_ofFn]; exact congrArg (· ++ _) hn
      · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 p.1).1).trans p.1
    · refine (congrArg (fun p => avg (fixed g p) _) (if_neg more)).trans
        (Eq.trans ?_ (congrArg (fun p => avg (under C real g w p) _) (if_neg more)).symm)
      refine (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm); exact e _ _ _ (same _)
  rcases use_cases C t x with no | ⟨x, b, rfl, r⟩ | ⟨τ, m, W, d, rfl, r⟩ | ⟨τ, y, μ, d, rfl, f, r⟩ | ⟨x, μ, d, rfl, r⟩
  · rw [serve_refused _ _ _ _ no, serve_refused _ _ _ _ (no.across len hu hs)]
    refine (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm); exact e _ _ _ (same _)
  · have r' : Ready C x t' (nonce b) :=
      ⟨by rw [hn, List.getElem?_map, ← hb, r.1]; rfl, (hs _).new_iff.1 r.2.1, hu ▸ r.2.2⟩
    rw [serve_fix _ _ _ _ r, serve_fix _ _ _ _ r', fixed_map, under_map, Core.avg_map, Core.avg_map]
    refine Eq.trans ?_ (congrArg (avg · _) (under_lift ..)).symm
    rw [Core.avg_map]
    refine (Core.avg_bind' ..).trans (Eq.trans (congrArg _ (funext fun gk => ?_)) (Core.avg_bind' ..).symm)
    refine (Core.avg_map ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (Core.avg_map ..).symm)
    refine e _ _ _ ⟨hb, hn, congrArg (_ :: ·) hu, hf, rfl, nd, List.subset_cons_of_subset _ sub, r.2.2.2,
      update owner (x.no, x.k) x.τ, fun τ => ?_⟩
    by_cases same : τ = x.τ
    · subst same
      simp only [fixedAt, Tries.put, update_self]
      exact .fixed ⟨rfl, rfl, hb ▸ r.1, List.mem_cons_self, fun c => r.2.2.1 (sub c), update_self ..⟩
    · simp only [fixedAt, Tries.put, update_of_ne same]
      exact (hs τ).move fun d no p => ⟨p.1, List.mem_cons_of_mem _ p.2.1, p.2.2.1,
        (update_of_ne (fun c : (no, d.k) = (x.no, x.k) => r.2.2.1 (c ▸ p.2.1)) _ _).trans p.2.2.2⟩
  · obtain ⟨⟨_, no, _, c⟩, r', rfl, rfl, p⟩ := (hs τ).of_fixed r
    rw [serve_opens _ _ _ _ r, serve_opens _ _ _ _ r']
    refine (congrArg (avg · F) ((yields_digest (fixed_read g set.1) _ _ _).trans (fixed_map ..))).trans (Eq.trans ?_
      (congrArg (avg · _) ((yields_digest (fun y => yields_lift C real g w (fixed_read g set.1 y)) _ _ _).trans
        (under_map ..))).symm)
    rw [Core.avg_map, Core.avg_map]
    refine Eq.trans ?_ (congrArg (avg · _) (under_lift ..)).symm
    rw [Core.avg_map]
    refine (Core.avg_bind' ..).trans (Eq.trans (congrArg _ (funext fun o => ?_)) (Core.avg_bind' ..).symm)
    refine (congrArg (avg · _) (((yields_picked (fixed_read g set.1) k _ o).map _).map _).fixed).trans
      (Eq.trans ?_ (congrArg (avg · _) ((yields_firstPick (fixed_read g set.1) o).map _).fixed).symm)
    rw [avg_pure, avg_pure]
    refine e _ _ _ ⟨hb, hn, hu, hf, rfl, nd, sub, room, owner, fun τ' => ?_⟩
    by_cases same : τ' = τ
    · subst same
      simp only [Tries.put, update_self]
      exact .opened _ ⟨⟨rfl, rfl, p⟩, rfl⟩
    · simpa only [Tries.put, update_of_ne same] using hs τ'
  · obtain ⟨⟨_, no, _, c⟩, r', ⟨rfl, rfl, p⟩, held⟩ := (hs τ).of_opened r
    have nd' : ((no, d.k) :: w.2).Nodup := List.nodup_cons.2 ⟨p.2.2.1, nd⟩
    have sub' : (no, d.k) :: w.2 ⊆ t.used := List.cons_subset.2 ⟨p.2.1, sub⟩
    rw [serve_tell _ _ _ _ r f, serve_tell _ _ _ _ r' f, fixed_map, under_map, Core.avg_map, Core.avg_map]
    refine tells_eq C real k g p.1 ⟨p.2.2.1, (List.subperm_of_subset nd' sub').length_le.trans room⟩ held y set
      (e _ _ _ ⟨hb, hn, hu, hf, rfl, nd, sub, room, owner, fun τ' => ?_⟩)
      fun v d' e' like => e _ _ _ ⟨hb, hn, hu, hf, rfl, nd', sub', room, owner, fun τ' => ?_⟩
    all_goals by_cases same : τ' = τ
    · subst same; simp only [toldAt, Tries.put, update_self]; exact .over
    · simpa only [toldAt, Tries.put, update_of_ne same] using hs τ'
    · subst same; simp only [toldAt, Tries.put, update_self]; exact .told _ like
    · simp only [toldAt, Tries.put, update_of_ne same]
      exact (hs τ').move fun d' no' p' => ⟨p'.1, p'.2.1, fun c => (List.mem_cons.1 c).elim
        (fun c => same (p'.2.2.2.symm.trans ((congrArg owner c).trans p.2.2.2))) p'.2.2.1, p'.2.2.2⟩
  · obtain ⟨d', r', like⟩ := (hs x.τ).of_told r
    rw [serve_close _ _ _ _ r, serve_close _ _ _ _ r', fixed_map, under_map, Core.avg_map, Core.avg_map]
    refine Eq.trans ?_ (congrArg (avg · _) (under_lift ..)).symm
    rw [Core.avg_map]
    refine (congrArg (fun p => avg (fixed g (_ <$> p)) _) (like.unlocked C k.zMatrix x set.2)).trans
      (congrArg _ (funext fun v => e _ _ _ ⟨hb, hn, hu, ?_, rfl, nd, sub, room, owner, fun τ' => ?_⟩))
    · exact congrArg₂ (fun (P : Prop) l => if P then μ :: l else l) (propext (like.released x)) hf
    · by_cases same : τ' = x.τ
      · subst same; simp only [closedAt, Tries.put, update_self]; exact .over
      · simpa only [closedAt, Tries.put, update_of_ne same] using hs τ'
variable (B : Given → Prog (Call Inner (Fin 8)) InReply Output)
/-- The caller of the box: it draws the holder and runs B against the steps. -/
def peeker (_ : Unit) : Prog Peek Peek.Reply Bool :=
  aside Inner.dist (sample holders >>= fun k => run (peeking C k) C k.pk (B k.toGiven) (fun _ => none, ()))
theorem peeked_eq : (tried C (peeked C real) (fun _ => none, ())).chance B = (peeks C real).chance (peeker C B) := by
  rw [tried_eq, peeks_eq, peeker, val_aside]
  refine congrArg _ (Eq.trans (congrArg _ (funext fun k => ?_)) (bind_true ..).symm)
  refine lazy_same _ fun g => ?_
  refine Eq.trans ?_ (fixed_nest ..).symm
  rw [run, fixed_run]
  refine val_eq_rel (Joined C k) (fun o s u h => ?_) (joined_step C real k g) _ _ _
    ⟨rfl, rfl, rfl, rfl, rfl, List.nodup_nil, List.nil_subset _, Nat.zero_le _, fun _ => (0, 0), fun _ => .new⟩
  have a := (yields_forges (fixed_read g s.2.1) k.pk s.1.freed o).fixed
  have b := yields_forges (fun y => yields_lift (β := Bool) C real g u.2 (fixed_read g u.1.2.1 y)) k.pk u.1.1.freed o pure
  rw [bind_pure] at b
  refine (congrArg (· true) a).trans ?_
  rw [fixed_map, h.set, h.freed]
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) b).trans (PMF.pure_map ..)).symm
end Swap
theorem falseHop : False := fun h C B s =>
  (Swap.peeked_eq C true B).trans_le ((h C _ s).trans_eq (by rw [← Swap.peeked_eq C false B]; rfl))
end Graupel.Flat.Signer
