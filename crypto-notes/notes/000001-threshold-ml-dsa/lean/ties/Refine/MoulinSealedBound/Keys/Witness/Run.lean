import Refine.MoulinSealedBound.Keys.WitnessRun
import Refine.MoulinSealedBound.Keys.Proof.Transfer
import Refine.MoulinSealedBound.Witness.Run
import MoulinMajority.Sealed.OnBytes.Keys.Witness.SignsRun
/-! # The run on bytes is a run on the code -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes (Bid)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making MoulinMajority.Sealed.OnBytes.Keys.Making.Seen
open MoulinMajority.Sessions (types)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf lvl all_rounds lvl_out lvl_next)
open Refine.Moulin (Tables Sound RoundOk)
open MoulinMajority.Sealed.OnBytes.Run (common_le rd_facts wf_facts)

theorem handed_le {l : Link Tri} (ok : RoundOk l) (b j) : (privateOf l.task l.fields b (fun _ _ => zeros 1568) j).length ≤ 8 * (256 * (2 ^ 32 + 32)) := by
  have one {γ : Type} (L : List γ) (u : γ → Bytes) (n : ℕ) (h : ∀ a ∈ L, (u a).length ≤ n) : (L.flatMap u).length ≤ L.length * n := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := h a (.head _); have := ih fun a m => h a (.tail _ m); omega
  refine (one _ _ (256 * (2 ^ 32 + 32)) fun f m => (one _ _ (2 ^ 32 + 32) fun i _ => ?_).trans (Nat.mul_le_mul_right _ ?_)).trans (Nat.mul_le_mul_right _ ok.few)
  · have := (ok.small f m i).2.2.2
    cases f <;> simp only [List.length_nil, List.length_append, zeros, List.length_replicate, Field.pieceAt, Field.piece] at this ⊢ <;>
      first | omega | (rw [Byte.pack_length]; omega)
  · have := (ok.senders f m).1.length_le_card
    have three : Fintype.card (Party Tri) = 3 := rfl
    unfold Field.sources; split
    · simp
    · exact (List.length_filter_le ..).trans (by omega)
theorem bid_fits (wide : System.Platform.numBits = 64) (S : Plot) {n} (hn : n < 28) (j) : MoulinSealedBound.Short (G := Tri) (V := Unit) (.inr (bid S n j)) := by
  unfold bid; split_ifs with c
  · show List.length _ < _
    simp only [Seen.parts, Site.making, encode_form, List.flatMap_cons, List.flatMap_nil, List.length_append, MoulinMajority.Witness.trio_on_zero, show (univ : Finset Sit).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]
    decide +kernel
  · have so : Sound tK := ⟨MoulinMajority.Witness.trio_ok 1, MoulinMajority.Witness.mk0_ok, wide⟩
    let l : Link Tri := { party := ⟨0, by decide⟩, task := tK, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n - 1 }
    have a : (privateOf tK (F (n - 1)) (S.B (n - 1)) (fun _ _ => zeros 1568) j).length ≤ _ := handed_le (l := l) (Refine.Moulin.roundOk_session so rfl) _ j
    have b := short (S.B (n - 1)) (fun _ => zeros 64) (fun _ => List.length_replicate) (n := n - 1) (by omega)
    show List.length _ < _
    simp only [replyTo, List.length_append, Byte.le_length, zeros, List.length_replicate] at a b ⊢
    split <;> simp only [List.length_nil, List.length_replicate] <;> omega
theorem move_short (wide : System.Platform.numBits = 64) {S : Plot} {U : Sequel} (hk : S.key.committee = 0) {n} (hn : n < 55) (j) : MoulinSealedBound.Short (moveAt S U n j) := by
  have so : Sound (Witness.tb S.key) := ⟨Witness.trio_ok 1, Witness.tb_ok S.key hk, wide⟩
  let link (n m : ℕ) : Link Tri :=
    { party := ⟨0, by decide⟩, task := Witness.tb S.key, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := m, live := 1, taken := 1 }
  unfold moveAt; split_ifs with c₁ c₂ c₃
  · exact bid_fits wide S c₁ j
  · show List.length _ < _; decide +kernel
  · trivial
  have ag : ageAt n < 25 := by unfold ageAt; split_ifs <;> omega
  generalize ageAt n = k at ag
  unfold feedB; split_ifs with d₁ d₂
  · have f := rd_facts hk k d₁
    have := framed_short (l := link k 0) (Refine.Moulin.roundOk_session so rfl) (U.B k) j ((common_le (.inr ⟨S.key, hk, rfl⟩) f.2.1).trans_lt f.1)
    show List.length (Sealed.OnBytes.framed (Witness.tb S.key) ((Witness.tb S.key).rounds.getD k []) (U.B k) j ++ _ ++ _) < _
    simp only [List.length_append, zeros, List.length_replicate]
    replace : (Sealed.OnBytes.framed (Witness.tb S.key) ((Witness.tb S.key).rounds.getD k []) (U.B k) j).length < 2 ^ 50 := this
    split <;> simp only [List.length_nil, List.length_replicate] <;> omega
  · show List.length _ < _; decide +kernel
  · have f := wf_facts S.key (k - 20) (by omega)
    have := framed_short (l := link (k - 20) 1) (Refine.Moulin.roundOk_online so rfl rfl nofun ⟨by show 1 ≤ 255; omega, by show 1 ≤ 255; omega, by show 1 ≤ 255; omega⟩) (U.BW (k - 20)) j
      ((common_le (.inr ⟨S.key, hk, rfl⟩) f.2.1).trans_lt f.1)
    have e : commonOf (tB S.key) (FW S.key (k - 20)) (U.BW (k - 20)) (fun _ => []) = commonOf (tB S.key) (FW S.key (k - 20)) (U.BW (k - 20)) fun _ => zeros 64 :=
      List.flatMap_congr fun x m => by cases x <;> first | rfl | exact (f.2.2.2 m).elim
    show List.length _ < _
    rw [replyW, e]
    exact this.trans (by norm_num)
variable (o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z)
abbrev tablesAt : Tables := ⟨fun f => o (.inl (.inr (.inl f))), fun z => o (.inl (.inl z)), kem, 0, fun _ => Classical.arbitrary _, 0, 0⟩
def spareAt : (z : Spare Tri) → Spare.Ans Tri z | .inl x => o (.inl (.inr (.inr x))) | .inr x => o (.inr x)
theorem tab_at : tab (tablesAt o) (spareAt o) = o := funext fun z => by rcases z with (_ | _ | _) | _ <;> rfl
variable {o}
theorem follows_told {At} (wp : WishPart) (hO : ∀ i k, (at' site (tablesAt o) (spareAt o) seed 0 0 i).Opens (At i) k) (hF : ∀ i k, (at' site (tablesAt o) (spareAt o) seed 0 0 i).Feeds (At i) k)
    (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, MoulinSealedBound.Short x.2) :
    ∀ (w : World site Tri) (c : Board), Rel site (tablesAt o) (spareAt o) seed 0 0 At w c → ¬ Doubled (X := tablesAt o) (told o l c) →
      ∃ w', ((), w') ∈ (lawWith (fun x w => .pure (World.move (tablesAt o) x w)) (calling l) w).support ∧ Rel site (tablesAt o) (spareAt o) seed 0 0 At w' (told o l c) := by
  have step (x : Sit × (Command (types Tri Unit) ⊕ Bid)) (s : MoulinSealedBound.Short x.2) (c : Board) (b : Base site (tablesAt o) (spareAt o) seed 0 0 c) :
      (Hop.eval o (rule.answer (.step x.1 0 x.2) c)).2 = (next site (tablesAt o) (spareAt o) seed 0 0 (.step x.1 0 x.2) c).2 := by
    have m := eval_mem o ((passed site kem (.step x.1 0 x.2)).serve rule.answer c)
    have e := fixed_next b (.step x.1 0 x.2)
    rw [tab_at] at e
    erw [e] at m
    rw [← (PMF.mem_support_pure_iff ..).1 m, passed, if_pos s]
    exact (congrArg Prod.snd (Hop.eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => .ret (r.1.map (·.1), r.2))).symm
  have keeps (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, MoulinSealedBound.Short x.2) : ∀ c : Board, Base site (tablesAt o) (spareAt o) seed 0 0 c →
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
    obtain ⟨-, h'⟩ := moved wp hO hF (.step x.1 0 x.2) h fun t => n (keeps _ hl c h.base t)
    rw [told_cons, step x (hl x (.head _)) c h.base] at n ⊢
    obtain ⟨w', u, v⟩ := ih (fun y m => hl y (.tail _ m)) _ _ h' n
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, u⟩, v⟩
theorem signs_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) : SignsOnCode := fun wide => by
  obtain ⟨S, U, ok, ok'⟩ := scriptPart
  obtain ⟨f, tb⟩ := tableNext S.g S.T U.T S.key ok.plain ok'.plain
  obtain ⟨a, q, -, st⟩ := tb 0
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tableWith S.g f U.T 0
  have all := all_rounds (N := 55) (X := fun n D => ∃ l, (∀ x ∈ l, MoulinSealedBound.Short (Prod.snd x)) ∧ Runs S U n D (told (tableWith S.g f U.T 0) l start))
    (fun n hn D j hj ⟨l, s, h⟩ => ⟨l ++ [(j, moveAt S U n j)], fun x m => (List.mem_append.1 m).elim (s x) fun m => List.mem_singleton.1 m ▸ move_short wide ok'.home hn j, by
      rw [told_snoc]
      generalize told (tableWith S.g f U.T 0) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (moveAt S U n j) h.clear (h.may hj)
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := Seen.moves ok ok' formPart formNext (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃ d₄ d₅⟩)
    (fun n _ ⟨l, s, h⟩ => ⟨l, s, h.next⟩) ⟨[], nofun, runs_start⟩ 55 le_rfl
  obtain ⟨l, s, h⟩ := all
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.ends ok'
  have lv (j) : lvl 55 ∅ j = 55 := lvl_out (notMem_empty j)
  choose z hz using fun j => h.second j (by rw [lv]; omega)
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits site Tri (tablesAt o).K := ⟨tri_laid, List.length_replicate, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  choose At _ hO hF using fun i => mk Tri (at' site (tablesAt o) (spareAt o) seed 0 0 i) hT
  have hU (i) := us Tri (at' site (tablesAt o) (spareAt o) seed 0 0 i) hT (At i)
  obtain ⟨w, mw, rel⟩ := follows_told (At := At) wp (fun i k => by cases k; exacts [(hU i).1, hO i]) (fun i k => by cases k; exacts [(hU i).2, hF i]) l s
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, rfl, fun _ => .none⟩⟩ e₄
  have lg : w.log = Seen.seen (told (tableWith S.g f U.T 0) l start) := rel.log
  refine ⟨Tri, site, tablesAt o, l, S.key, [], one, U.σ, seed, 0, hT, MoulinMajority.Witness.trio_on_zero, by decide, rfl, ((), w), mw, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ e₃, fun i => ?_, lg ▸ e₅,
    ⟨_, _, fun i => ⟨lg ▸ hz i, lg ▸ h.sixth i (by rw [lv]; omega)⟩, ok'.signed _ _ (fun j => ⟨_, rfl⟩) fun _ => rfl⟩, ok'.valid _, [0], ?_⟩
  · obtain ⟨r, e⟩ := (if_neg (by rw [lv]; omega)).mp (h.desk i).named
    have m := (rel.desks i).shares
    erw [e] at m
    obtain ⟨x, l', u, -, v⟩ := List.forall₂_cons_right_iff.1 m
    exact ⟨x, v ▸ List.mem_cons_self, u.key.symm⟩
  · show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, fixed_through _ S.g _ fun _ => rfl]
    erw [ok'.valid [0]]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, ?_⟩)
    show Stored w.log S.key ∧ ¬ ExcusedHere w.log S.key [0] ∧ Budget w.log ∧ Capped w.log
    rw [lg]
    exact ⟨e₃, fun ⟨k, P, ts, v₁, v₂, _, v₃⟩ => e₆ ⟨k, P, ts, v₁, v₂, v₃⟩, e₁, e₂⟩
end Refine.MoulinSealedBound.Keys
