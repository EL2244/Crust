import Refine.MoulinHelpedSealed.ChosenMoves.WitnessRun
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Transfer
import Refine.MoulinHelpedSealed.Keys.Witness.Run
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Top
/-! # The run on bytes is a run on the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (seed one plot ageAt pk fixed_through)
open MoulinHelped.Sessions (types)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros trio_on0)
open Refine.Helped (Tables)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel)
namespace Three

theorem move_short (wide : System.Platform.numBits = 64) {key : KeyInfo} {U : Sequel} (hk : key.committee = 0) {n} (hn : n < 25) (j) : Short (moveAt key U n j) := by
  have h := Keys.move_short wide (U := U) hk hn j
  unfold moveAt; unfold Sealed.OnBytes.Keys.Making.Seen.moveAt at h
  split_ifs at h ⊢
  exacts [⟨h, nofun, by decide, by decide⟩, trivial, h]
theorem bid_short (S n j) (hn : n < 32) : Short (G := Tri) (.inr (bid S n j)) := by
  have h := Keys.bid_short S n j hn
  unfold bid; unfold Sealed.OnBytes.Keys.Making.Seen.bid at h
  split_ifs at h ⊢
  · refine ⟨h, nofun, ?_, by decide⟩
    rw [lists_roster.2.1, trio_on0]; decide
  · exact h
variable (o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z)
abbrev tablesAt : Tables := ⟨fun f => o (.inr (.inl f)), fun z => o (.inl z), kem, 0, fun _ => Classical.arbitrary _, 0, 0⟩
def spareAt : (z : Spare Tri) → Spare.Ans Tri z | .inl x => o (.inr (.inr (.inl x))) | .inr x => o (.inr (.inr (.inr x)))
theorem tab_at : tab (tablesAt o) (spareAt o) = o := funext fun z => by rcases z with _ | _ | _ | _ <;> rfl
variable {o}
theorem follows_told {At Mv} (wp : WishPart) (l₁ : ∀ i, Lasts (At i)) (l₂ : ∀ i, Lasts (Mv i))
    (hO : ∀ i ∉ Tri.corrupt, ∀ k ∈ [0, 1, 3], (at' (tablesAt o) (spareAt o) seed 0 0 i).Opens (At i) (Mv i) k) (hF : ∀ i ∉ Tri.corrupt, ∀ k ∈ [0, 1, 3], (at' (tablesAt o) (spareAt o) seed 0 0 i).Feeds (At i) (Mv i) k)
    (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, Short x.2) :
    ∀ (w : World kem Tri) (c : Board), Rel (tablesAt o) (spareAt o) seed 0 0 At Mv w c → ¬ Doubled (X := tablesAt o) (told o l c) →
      ∃ w', ((), w') ∈ (lawWith (fun x w => .pure (World.move (tablesAt o) x w)) (calling l) w).support ∧ Rel (tablesAt o) (spareAt o) seed 0 0 At Mv w' (told o l c) := by
  have step (x : Sit × (Command (types Tri Unit) ⊕ Bid)) (s : Short x.2) (c : Board) (b : Base (tablesAt o) (spareAt o) seed 0 0 c) :
      (Hop.eval o (rule.answer (.step x.1 0 x.2) c)).2 = (next (tablesAt o) (spareAt o) seed 0 0 (.step x.1 0 x.2) c).2 := by
    have m := Sealed.OnBytes.Run.eval_mem o ((passed kem (.step x.1 0 x.2)).serve rule.answer c)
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
theorem signs_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : SignsOnCode := fun wide => by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Sealed.OnBytes.Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T U.T S.key
  obtain ⟨l, s', h⟩ := runs_at ok ok' (o := tableAt S.g f e) fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tableAt S.g f e 0
  have s (x) (m : x ∈ l) : Short x.2 := (s' x m).elim (fun ⟨n, u, v⟩ => v ▸ bid_short S n x.1 u) fun ⟨n, u, v⟩ => v ▸ move_short wide ok.home u x.1
  replace h := h 0
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₆, e₇⟩ := h.ends ok' ok.home
  have valid (m) : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Box.Ora.a S.key.rho))) m (Sealed.OnBytes.Run.Later.signature S.key)) = .pure True :=
    ok.table ▸ Sealed.OnBytes.Run.Later.valid S.key m
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits Tri (tablesAt o).K := ⟨Keys.tri_laid, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  obtain ⟨At, Mv, l₁, l₂, hp⟩ := parts_at us mk mv hT (spareAt o) seed 0 0
  obtain ⟨w, mw, rel⟩ := follows_told wp l₁ l₂ (fun i n k m => (hp i n k m).1) (fun i n k m => (hp i n k m).2) l s
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun t => t.elim e₄ e₀
  have lg : w.log = viewed (told (tableAt S.g f e 0) l start) := rel.log
  refine ⟨Tri, tablesAt o, l, S.key, [], one, Sealed.OnBytes.Run.Later.signature S.key, seed, 0, hT, tri_fits, ok.home ▸ trio_on0, rfl, rfl, rfl, ((), w), mw, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ e₃,
    fun i => ?_, lg ▸ e₅, ?_, valid _, [0], ?_⟩
  · obtain ⟨r, e⟩ := (h.desk i).named
    have m := (rel.desks i).shares
    erw [e] at m
    obtain ⟨x, l', u, -, v⟩ := List.forall₂_cons_right_iff.1 m
    exact ⟨x, v ▸ List.mem_cons_self, u.key.symm⟩
  · show Yields S.g w.log _ _ _ _ _
    rw [lg]; exact (congrArg (Yields · _ _ _ _ _ _) ok.table).mpr e₇
  · show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, fixed_through _ S.g _ fun _ => rfl]
    erw [valid [0]]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, ?_⟩)
    show Stored w.log S.key ∧ ¬ Excused w.log S.key [0] ∧ Budget w.log ∧ Capped w.log
    rw [lg]
    exact ⟨e₃, e₆, e₁, e₂⟩
theorem secret_of_run (h : SignsOnCode) : SecretWon := fun wide => by
  obtain ⟨G, X, l, key, msg, rid, σ, seed, hedge, s, f, -, -, -, nc, e, m, b, bu, ca, -, sh, -, y, -⟩ := h wide
  obtain ⟨⟨j, hj⟩, _, _, _, hy, -⟩ := y
  obtain ⟨⟨run, x, z, n, ev, mk, -⟩, -⟩ := hy j hj
  obtain ⟨g, -, hg, -⟩ := bu _ _ ⟨j, run, x, z, _, n, ev, mk⟩
  obtain ⟨v, hv, -⟩ := sh g
  exact ⟨G, X, l, seed, hedge, s, f, nc, e, m, b, g, v.1, fun c => (Keys.pointsOf v.2 c).2, congrArg PMF.pure (eq_true
    ⟨⟨hg, (v.1, Keys.pointsOf v.2, ⟨fun _ => none, ∅⟩), List.mem_map.2 ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, rfl⟩, rfl, fun _ => rfl⟩, bu, ca⟩)⟩
end Three
end Refine.MoulinHelpedSealed.ChosenMoves
