import Refine.MoulinHelpedSealed.ChosenMoves.WitnessAfter
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Stores
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Top
/-! # The run on bytes that signs after a move is a run on the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen (seed one Board rule start code_one)
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (fixed_through)
open MoulinHelped.Sealed.OnBytes.RunSix (two partsB)
open MoulinHelped.Sessions (types)
open MoulinHelped.ByteMove.Hand (Tri Sit)
open Refine.Helped (Tables)
namespace Six

theorem move_short {key} {feed : ℕ → Sit → Sealed.OnBytes.Feed} (h : ∀ n j, Sealed.OnBytes.RunSix.Small (feed n j)) (n) (j : Sit) : Short (moveAt key feed n j) := by
  unfold moveAt
  split_ifs
  · exact ⟨lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)), nofun, by decide, by decide⟩
  · trivial
  · have := h (ageAt n) j
    generalize feed (ageAt n) j = y at this
    cases y <;> exact this
variable (o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z)
abbrev tablesAt : Tables := ⟨fun f => o (.inr (.inl f)), fun z => o (.inl z), Seen.kem, 0, fun _ => Classical.arbitrary _, 0, 0⟩
def spareAt : (z : Spare Tri) → Spare.Ans Tri z | .inl x => o (.inr (.inr (.inl x))) | .inr x => o (.inr (.inr (.inr x)))
theorem tab_at : tab (tablesAt o) (spareAt o) = o := funext fun z => by rcases z with _ | _ | _ | _ <;> rfl
variable {o}
theorem follows_told {At Mv} (wp : WishPart) (l₁ : ∀ i, Lasts (At i)) (l₂ : ∀ i, Lasts (Mv i))
    (hO : ∀ i ∉ Tri.corrupt, ∀ k ∈ [0, 1, 3], (at' (tablesAt o) (spareAt o) seed 0 0 i).Opens (At i) (Mv i) k) (hF : ∀ i ∉ Tri.corrupt, ∀ k ∈ [0, 1, 3], (at' (tablesAt o) (spareAt o) seed 0 0 i).Feeds (At i) (Mv i) k)
    (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, Short x.2) :
    ∀ (w : World Seen.kem Tri) (c : Board), Rel (tablesAt o) (spareAt o) seed 0 0 At Mv w c → ¬ Doubled (X := tablesAt o) (told o l c) →
      ∃ w', ((), w') ∈ (lawWith (fun x w => .pure (World.move (tablesAt o) x w)) (calling l) w).support ∧ Rel (tablesAt o) (spareAt o) seed 0 0 At Mv w' (told o l c) := by
  have step (x : Sit × (Command (types Tri Unit) ⊕ Bid)) (s : Short x.2) (c : Board) (b : Base (tablesAt o) (spareAt o) seed 0 0 c) :
      (Hop.eval o (rule.answer (.step x.1 0 x.2) c)).2 = (next (tablesAt o) (spareAt o) seed 0 0 (.step x.1 0 x.2) c).2 := by
    have m := Sealed.OnBytes.Run.eval_mem o ((passed Seen.kem (.step x.1 0 x.2)).serve rule.answer c)
    have e := fixed_next b (.step x.1 0 x.2)
    rw [tab_at] at e
    erw [e] at m
    rw [← (PMF.mem_support_pure_iff ..).1 m, passed, if_pos s]
    exact (congrArg Prod.snd (Hop.eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => .ret (r.1.map (·.1), r.2))).symm
  have keeps (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, Short x.2) : ∀ c : Board, Base (tablesAt o) (spareAt o) seed 0 0 c →
      Doubled (X := tablesAt o) c → Doubled (X := tablesAt o) (told o l c) := by
    induction l with
    | nil => exact fun _ _ t => t
    | cons x l ih =>
      intro c b t
      rw [told_cons, step x (hl x (.head _)) c b]
      exact ih (fun y m => hl y (.tail _ m)) _ (next_base wp b _).1 ((next_base wp b _).2 t)
  induction l with
  | nil => exact fun w c h _ => ⟨w, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | cons x l ih =>
    intro w c h n
    obtain ⟨-, h'⟩ := moved wp l₁ l₂ hO hF (.step x.1 0 x.2) h fun t => n (by
      rw [told_cons, step x (hl x (.head _)) c h.base]; exact keeps _ (fun y m => hl y (.tail _ m)) _ (next_base wp h.base _).1 t)
    rw [told_cons, step x (hl x (.head _)) c h.base] at n ⊢
    obtain ⟨w', u, v⟩ := ih (fun y m => hl y (.tail _ m)) _ _ h' n
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, u⟩, v⟩
theorem signs_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : SignsAfterMove := fun wide => by
  obtain ⟨T₀, l₀, key, d, home, pl, s₀, h₀⟩ := moved_at (P := fun x => Short (G := Tri) (.inr x.2)) (fun _ => open_short) fun t b n j p => feed_short t b n j p
  obtain ⟨T, feed, St, w₁, w₄, σ, ok, small, sg, sh, valid⟩ := path key d
  obtain ⟨l, s', h⟩ := runs_at ok pl (h₀ T)
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tbl Chain.table T₀ T 0
  have s (x) (m : x ∈ l) : Short x.2 := (s' x m).elim (fun ⟨y, u, v⟩ => v ▸ s₀ y u) fun ⟨n, _, v⟩ => v ▸ move_short small n x.1
  replace h := h 0
  obtain ⟨e₁, e₂, e₄, e₀, e₅, e₆, e₇⟩ := h.ends sg sh
  have len (x : Dig) : (Seen.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits Tri (tablesAt o).K := ⟨tri_laid, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
  obtain ⟨At, Mv, l₁, l₂, hp⟩ := parts_at us mk mv hT (spareAt o) seed 0 0
  obtain ⟨w, mw, rel⟩ := follows_told wp l₁ l₂ (fun i n k m => (hp i n k m).1) (fun i n k m => (hp i n k m).2) l s
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun t => t.elim e₄ e₀
  have lg : w.log = Seen.seen (told o l start) := rel.log
  refine ⟨Tri, tablesAt o, l, key, 1, one, two, [], σ, seed, 0, hT, by rw [home]; decide, rfl, rfl, by rw [home]; decide, by decide, ?_⟩
  rw [code_one]
  refine ⟨((), w), mw, fun i k u => let ⟨a, b, c, n, v, z⟩ := h.took i k u; ⟨a, b, c, n, lg ▸ v, home ▸ z⟩, lg ▸ h.none, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ h.old, lg ▸ home ▸ h.ran, lg ▸ h.new, fun i u => ?_, lg ▸ e₅, lg ▸ e₇, valid _, [0], ?_⟩
  · obtain ⟨r, e⟩ := (h.desk i u).named
    have m := (rel.desks i).shares
    erw [e] at m
    obtain ⟨x, l', u, -, v⟩ := List.forall₂_cons_right_iff.1 m
    exact ⟨x, v ▸ List.mem_cons_self, u.key.symm⟩
  · show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, fixed_through _ Chain.table _ fun _ => rfl]
    erw [valid [0]]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, ?_⟩)
    show Stored w.log (Seen.After.moved key) ∧ ¬ Excused w.log (Seen.After.moved key) [0] ∧ Budget w.log ∧ Capped w.log
    rw [lg]
    exact ⟨h.new, e₆, e₁, e₂⟩
end Six
theorem signs_after_move : SignsAfterMove := Six.signs_of wishes using_holds making_holds moving_holds
end Refine.MoulinHelpedSealed.ChosenMoves
