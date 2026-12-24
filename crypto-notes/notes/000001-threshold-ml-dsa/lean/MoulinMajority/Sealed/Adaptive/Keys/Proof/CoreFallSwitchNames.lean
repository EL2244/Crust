import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreFallSwitchRel
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreLens
/-! # A fall: names, references and the whole relation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows lookup_of_mem)
variable [Bad] {G : Setup} {W : Gear G} {w : Both W} {m : ℕ} {j : Party G}
variable {fd : List ((Dig × Party G) × Streams G)} {V : World G} {u : Shelf G} {E R : Dig → Party G → Prop}
theorem pair_ends {a b c d : Party G} (e : pairOf a b = pairOf c d) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  unfold pairOf at e; rcases le_total a b with p | p <;> rcases le_total c d with q | q <;> simp_all
theorem pair_self (a b : Party G) : pairOf (pairOf a b).1 (pairOf a b).2 = pairOf a b := by
  unfold pairOf; rcases le_total a b with p | p <;> simp [p]
theorem mate_some {s : Chest G} {p k} (e : s.mate j p = some k) : ¬ Opened s.vault.fallen p ∧ pairOf j k = pairOf p.1 p.2 := by
  unfold Chest.mate at e; split_ifs at e with a b c <;> cases e
  exacts [⟨a, by rw [b]⟩, ⟨a, by rw [c, pair_comm]⟩]
theorem mate_of {s : Chest G} {a b} (n : ¬ Opened s.vault.fallen (pairOf a b)) (e : a = j ∨ b = j) : ∃ k, s.mate j (pairOf a b) = some k := by
  unfold Chest.mate; rw [if_neg n]; split_ifs with p q
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · unfold pairOf at p q; rcases le_total a b with c | c <;> rcases e with rfl | rfl <;> simp_all
theorem lookup_some {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {y} (h : y ∈ l) : (l.lookup y.1).isSome := by
  rw [List.lookup_isSome_iff]; exact ⟨y, h, BEq.rfl⟩
namespace Both
theorem Names.flowing (n : w.Names) {x} (mx : x ∈ w.s.toChest.flowing j) :
    Kind w.s.seen x.1 true ∧ ¬ Opened w.F (pairOf j x.2.1) ∧ Marked w.s.toChest x.1 (pairOf j x.2.1) := by
  rcases List.mem_append.1 mx with mx | mx <;> obtain ⟨z, mz, e⟩ := List.mem_filterMap.1 mx <;> obtain ⟨k, ek, rfl⟩ := Option.map_eq_some_iff.1 e <;>
    obtain ⟨p, q⟩ := mate_some ek
  · obtain ⟨a, b⟩ := n.truth z mz
    obtain ⟨i, i', o, -, -, -, rfl, -⟩ := b p
    rw [pair_self] at q
    dsimp only; rw [q]; exact ⟨a, p, .inl (lookup_some mz)⟩
  · obtain ⟨a, b⟩ := n.offs z mz
    obtain ⟨i, i', o, -, -, -, rfl, -⟩ := b p
    rw [pair_self] at q
    dsimp only; rw [q]; exact ⟨a, p, .inr ⟨_, mz⟩⟩
theorem flowing_of {rid a b} (mk : Marked w.s.toChest rid (pairOf a b)) (n : ¬ Opened w.F (pairOf a b)) (e : a = j ∨ b = j) :
    ∃ x ∈ w.s.toChest.flowing j, x.1 = rid ∧ pairOf j x.2.1 = pairOf a b := by
  obtain ⟨k, ek⟩ := mate_of n e
  have q := (mate_some ek).2
  rw [pair_self] at q
  rcases mk with mk | ⟨h, mk⟩
  · obtain ⟨h, mk⟩ := Option.isSome_iff_exists.1 mk
    exact ⟨(rid, k, h, true), List.mem_append_left _ (List.mem_filterMap.2 ⟨_, Sealed.Core.lookup_mem mk, by rw [ek]; rfl⟩), rfl, q⟩
  · exact ⟨(rid, k, h, false), List.mem_append_right _ (List.mem_filterMap.2 ⟨_, mk, by rw [ek]; rfl⟩), rfl, q⟩
theorem mem_refs {y} : y ∈ w.refs j ↔ y.2 = extraAt w.g (.flow y.1.1 y.1.2.1 y.1.2.2) ∧
    ∃ x ∈ w.s.toChest.flowing j, y.1.1 = x.1 ∧ pairOf y.1.2.1 y.1.2.2 = pairOf j x.2.1 := by
  unfold refs; rw [List.mem_flatten]
  constructor
  · rintro ⟨_, ml, my⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ml
    simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl
    exacts [⟨rfl, x, mx, rfl, rfl⟩, ⟨rfl, x, mx, rfl, pair_comm ..⟩]
  · obtain ⟨⟨rid, a, b⟩, y⟩ := y
    rintro ⟨p, x, mx, q, e⟩
    dsimp only at p q e
    subst p q
    refine ⟨_, List.mem_map.2 ⟨x, mx, rfl⟩, ?_⟩
    rcases pair_ends e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.head _, .tail _ (.head _)]
variable (c : w.Across j fd V u E R) (h : w.Inv m)
include c h
theorem Across.refs (rid a b) : ((w.B.refs ++ w.refs j).lookup (rid, a, b)).getD 0 = if Opened (w.F ++ [j]) (pairOf a b) then w.K.ref rid a b else 0 := by
  have n := h.names
  have none' (q : ∀ x ∈ w.s.toChest.flowing j, rid = x.1 → pairOf a b ≠ pairOf j x.2.1) : (w.refs j).lookup (rid, a, b) = none :=
    Option.eq_none_iff_forall_ne_some.2 fun y e => let ⟨_, x, mx, p, p'⟩ := mem_refs.1 (Sealed.Core.lookup_mem e); q x mx p p'
  rw [List.lookup_append]
  by_cases o : Opened w.F (pairOf a b)
  · rw [none' fun x mx _ e => (n.flowing mx).2.1 (e ▸ o), Option.or_none, n.refs, if_pos o, if_pos (opened_snoc o)]
  rw [show w.B.refs.lookup (rid, a, b) = none from Option.eq_none_iff_forall_ne_some.2 fun y e => o (n.unref _ (Sealed.Core.lookup_mem e)), Option.none_or]
  split_ifs with o'
  swap
  · rw [none' fun x _ _ e => o' (e ▸ opened_iff.2 (.inl (by simp)))]; rfl
  by_cases mk : Marked w.s.toChest rid (pairOf a b)
  · obtain ⟨x, mx, p, p'⟩ := flowing_of (j := j) mk o (by
      rw [opened_iff] at o o'; simp only [List.mem_append, List.mem_singleton] at o'; tauto)
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (lookup_some (mem_refs.2 ⟨rfl, x, mx, p.symm, p'.symm⟩ : ((rid, a, b), extraAt w.g (.flow rid a b)) ∈ w.refs j))
    rw [show (w.refs j).lookup (rid, a, b) = some y from e, c.fits.ref rid a b mk]
    exact (mem_refs.1 (Sealed.Core.lookup_mem e)).1
  · rw [none' fun x mx p e => mk (p ▸ e ▸ (n.flowing mx).2.2), c.fits.zero rid a b o' mk]; rfl
theorem Across.names : @Names (w.next j) G W (w.fell j fd V u) := by
  have n := h.names
  have ends {a b} (q : ¬ Opened (w.F ++ [j]) (pairOf a b)) : a ∉ w.past j ∧ b ∉ w.past j := by
    rw [opened_iff, not_or] at q; exact ⟨mt Sealed.Core.corrupt_at.1 q.1, mt Sealed.Core.corrupt_at.1 q.2⟩
  refine @Names.mk (w.next j) G W (w.fell j fd V u) (fun y my => ⟨(n.sends y my).1, (n.sends y my).2.1, fun q => (n.sends y my).2.2 (c.out q)⟩) n.whole n.single
    (fun z mz => ⟨fun q => opened_snoc ((n.named z mz).1 q), (n.named z mz).2⟩) (fun y my => ?_) n.kinds (fun y my => ?_) (c.refs h)
    (fun y my => ⟨(n.names y my).1, fun q => ?_⟩) (fun y my => ⟨(n.truth y my).1, fun q => ?_⟩) (fun y my => ⟨(n.offs y my).1, fun q => ?_⟩) n.used fun y my => ?_
  · rcases List.mem_append.1 my with my | my
    · exact opened_snoc (n.opened y my)
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 my
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true (List.mem_filter.1 mz).2).2
    have := (mate_some e).2
    rw [pair_self] at this
    exact this ▸ opened_iff.2 (.inl (List.mem_append_right _ (.head _)))
  · rcases List.mem_append.1 my with my | my
    · exact let ⟨p, rid, q, q'⟩ := n.flows y my; ⟨opened_snoc p, rid, List.mem_append_right _ q, q'⟩
    obtain ⟨_, ml, my⟩ := List.mem_flatten.1 my
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ml
    have mj : j ∈ w.F ++ [j] := List.mem_append_right _ (.head _)
    simp only [Tbl.flows, List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl
    exacts [⟨opened_iff.2 (.inl mj), x.1, List.mem_append_left _ (List.mem_map.2 ⟨x, mx, rfl⟩), (n.flowing mx).1⟩,
      ⟨opened_iff.2 (.inr mj), x.1, List.mem_append_left _ (List.mem_map.2 ⟨x, mx, rfl⟩), (n.flowing mx).1⟩]
  · obtain ⟨i, k, o, a, b, rfl⟩ := (n.names y my).2 fun p => q (opened_snoc p)
    exact ⟨i, k, o, c.up a (ends q).1, b, rfl⟩
  · obtain ⟨i, k, o, a, b, -, rfl, p⟩ := (n.truth y my).2 fun p => q (opened_snoc p)
    exact ⟨i, k, o, c.up a (ends q).1, b, (ends q).2, rfl, p⟩
  · obtain ⟨i, k, o, a, b, -, rfl, p⟩ := (n.offs y my).2 fun p => q (opened_snoc p)
    exact ⟨i, k, o, c.up a (ends q).1, b, (ends q).2, rfl, p⟩
  · rcases List.mem_append.1 my with my | my
    · exact opened_snoc (n.unref y my)
    obtain ⟨-, x, -, -, e⟩ := mem_refs.1 my
    exact e ▸ opened_iff.2 (.inl (List.mem_append_right _ (.head _)))
/-- The views of one session that open at the fall and follow no write lie on one hash. -/
theorem Across.one {v k o H v' k' o' H'} (e : E v k) (e' : E v' k') (a : w.At k o v H) (a' : w.At k' o' v' H') (r : o'.x.rid = o.x.rid)
    (nw : w.wrote o H = none) (nw' : w.wrote o' H' = none) (le : H.length ≤ H'.length) : v' = v := by
  have A := c.apart.1
  obtain ⟨f, ef, n, shut, q⟩ := (c.view ..).1 e
  obtain ⟨f', ef', n', -, q'⟩ := (c.view ..).1 e'
  rw [(h.among_view A a ef).1, (h.among_view A a ef).2] at shut q
  rw [(h.among_view A a' ef').1, (h.among_view A a' ef').2] at q'
  have gk : w.B.Gave .view v k := by rw [Books.Gave, ef]; rfl
  have gk' : w.B.Gave .view v' k' := by rw [Books.Gave, ef']; rfl
  obtain ⟨o₁, x, H₁, a₁, ps, kn, st, -⟩ := h.stands A a a.2.1 gk
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₁
  obtain ⟨o₂, x', H₂, a₂, -, -, st', -⟩ := h.stands A a' a'.2.1 gk'
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a' a₂
  obtain ⟨-, root, rt⟩ := h.rooted_at A c.ahead a ps kn gk q
  obtain ⟨g, hg, ln⟩ := c.ahead.good _ _ _ rt
  obtain ⟨sg, out⟩ := mem_sdiff.1 hg
  have et : o'.t = o.t := (a'.rid A a r).1
  have d := a.unwritten st nw
  have d' := et ▸ a'.unwritten st' nw'
  have gv := q.gave gk (g := g) (mem_sdiff.2 ⟨guard_tags d sg, out⟩)
  have gv' := q'.gave gk' (g := g) (mem_sdiff.2 ⟨et ▸ guard_tags d' sg, out⟩)
  rcases le.eq_or_lt with l | l
  · exact h.level A (c.out out) ln a a' r l.symm gv gv'
  by_contra ne
  by_cases b : isBatch o.t
  · obtain ⟨o₃, x₃, H₃, a₃, -, -, -, t₃, r₃, l₃⟩ := h.stands A a' (c.out out) gv'
    obtain ⟨v₄, H₄, a₄, l₄, op, -⟩ := h.descent A (n := (x :: H₁).length) (Nat.succ_pos _) ((x₃ :: H₃).length - ((x :: H₁).length + 1)) a₃ gv'
      (by simp only [List.length_cons] at *; omega)
    have ne₄ : H₄ ≠ [] := fun e => by rw [e] at l₄; cases l₄
    cases h.level A (c.out out) ln a a₄ (r₃.trans r) l₄ gv (op.resolve_left ne₄).1
    refine shut fun i mi => ?_
    obtain ⟨mi, si⟩ := mem_sdiff.1 mi
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (op.gave ne₄ (g := i) (mem_sdiff.2 ⟨by rw [t₃, et, l₄]; exact mem_of_mem_erase mi, si⟩))
    obtain ⟨o₅, _, _, a₅, -, -, -, -, -, fo, -⟩ := h.records.view _ i y si ey
    exact ⟨y, ey, by rw [fo.2.2]; exact (h.ring_batch A a a₅ (a₅.across A a).2.1 b (mem_erase.1 mi).1.symm).symm⟩
  have gk₂ := q'.gave gk' (g := k) (mem_sdiff.2 ⟨et ▸ guard_tags d' (by rw [guards, if_neg b]; exact a.2.2.2.1), n⟩)
  obtain ⟨o₃, x₃, H₃, a₃, -, -, -, -, r₃, l₃⟩ := h.stands A a' a.2.1 gk₂
  have := (h.beside A (mem_sdiff.2 ⟨sg, c.out out⟩) ln a gk gv d shut a₃ (r₃.trans r) ne nofun gk₂ fun _ => gv').1.length_le
  simp only [List.length_cons, List.tail_cons] at *; omega
theorem Across.wide : @Wide (w.next j) G W (w.fell j fd V u) m (fun _ _ => False) E := by
  have sl := h.seals; have rn := h.runs
  have gave {v k} (e : E v k) : w.B.Gave .view v k := by obtain ⟨f, ef, -⟩ := (c.view ..).1 e; rw [Books.Gave, ef]; rfl
  exact @Wide.mk (w.next j) G W (w.fell j fd V u) m (fun _ _ => False) E (c.static h) (c.names h) (c.stores h) (c.tagged h) (c.phases h) c.apart c.clean
    (fun pads hp => @Seals.mk (w.next j) G W _ sl.gave sl.fresh sl.ring (fun _ _ _ _ => c.left h) hp sl.held sl.formed sl.inside sl.born sl.once)
    (fun _ _ _ _ _ => forall₂_congr fun _ _ => h.met ..) sl.gave (fun v k f n e => c.views h n e) (fun rid k f n e => c.fails h n e)
    (fun k v o H v' o' H' l g g' a a' => h.records.line k v o H v' o' H' l g g' (c.down h a g) (c.down h a' g'))
    (fun rid k κ e => c.failed h e) (fun v k f o H e a => h.records.hist v k f o H e (c.down h a (by rw [Books.Gave]; exact Option.isSome_iff_exists.2 ⟨f, e⟩)))
    h.records.shape (fun rid k p n e => c.bases h n e) rn.dealt (fun rid t root e => c.rooted h e) rn.sids rn.once rn.based
    (fun rid e => c.listed ▸ rn.unlisted rid e) rn.single
    (fun v k o H v' k' o' H' e e' a a' r nw nw' => (le_total H.length H'.length).elim (c.one h e e' (c.down h a (gave e)) (c.down h a' (gave e')) r nw nw')
      fun le => (c.one h e' e (c.down h a' (gave e')) (c.down h a (gave e)) r.symm nw' nw le).symm)
    fun i n p => (h.procs i (c.out n) p).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, c.proc n p₃⟩
end Both
end MoulinMajority.Adaptive.Sealed.Keys.Core
