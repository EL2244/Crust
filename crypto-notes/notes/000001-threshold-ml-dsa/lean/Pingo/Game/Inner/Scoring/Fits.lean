import Pingo.Game.Inner.Scoring.Unread
import Pingo.Game.Inner.Scoring.Among
import Pingo.Game.Inner.Ledger.Backed

/-! # Pingo: the unseen values that fit a ledger

The fair bits and the table fit a state if the table has the cells that were read and, at stage 12, if they give the coins and scores
that were shown. Each call adds at most one condition. -/
noncomputable section
namespace Pingo.Game.Scoring
open Classical Finset Function
open Common Coin Relation Ledger
variable {Γ : Family} {n : ℕ} {C : Finset (Party Γ)} {l : Ledger Γ} {s s' : St Γ} {ω : Unseen Γ} {pid : Dig} {L : Layout Γ}

/-- The fair bits of the coins of a pool. -/
abbrev Fairs (Γ : Family) := Serial → Serial → CoinBits Γ.row.nE
variable (C L) in
def coinsOf (T : Tapes Γ) (pid : Dig) (e : Fairs Γ) (v : Bits Γ) : Coins := fun b k =>
  masked (Γ.row.coin (e b k)) (Γ.actives b) fun p => maskOf C L T pid b k p (v b k p)
def cutTo (L : Layout Γ) (d : Coins) : Coins := fun b k => if b < L.blocks ∧ k < L.size then d b k else 0
variable (C l s pid L) in
/-- The bits give the coins and the scores of the pool that were shown. -/
def Shown (e : Fairs Γ) (v : Bits Γ) : Prop := (∀ d ∈ l.got (.coins pid), cutTo L (coinsOf C L s.tapes pid e v) = d) ∧
  ∀ b k p, ∀ y ∈ l.scored pid b k p, shown (scoreAt s pid b k p) (maskOf C L s.tapes pid b k p (v b k p)) = y.2
variable (n C l s) in
def Fits (ω : Unseen Γ) : Prop :=
  Matches C l s.hid ω.2 ∧ (n = 12 → ∀ pid, ∀ L ∈ l.layout pid, Shown C l s pid L (ω.1 pid) (bitsOf ω.2 pid))

theorem even_of {V : Type} (pid : Dig) (g : Fairs Γ → Bits Γ → V) (h : ∀ v v', ∃ (ε : Fairs Γ → Fairs Γ) (τ : Bits Γ → Bits Γ),
    Injective ε ∧ Injective τ ∧ ∀ e w, (∀ b k p m u, τ w b k p m u ≠ w b k p m u → ∀ L ∈ l.layout pid, Kept C L p u) ∧
      (g e w = v → g (ε e) (τ w) = v' ∧ ∀ L ∈ l.layout pid, Shown C l s pid L e w → Shown C l s pid L (ε e) (τ w))) :
    EvenFibres (Fits n C l s) fun ω => g (ω.1 pid) (bitsOf ω.2 pid) := fun v v' => by
  obtain ⟨ε, τ, iε, iτ, h⟩ := h v v'
  refine ⟨fun ω => (update ω.1 pid (ε (ω.1 pid)), written ω.2 pid (τ (bitsOf ω.2 pid))), fun ω ω' e => ?_, fun ω f e => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · refine Prod.ext (funext fun p => ?_) (written_injective iτ (congrArg Prod.snd e))
    have := congrFun (congrArg Prod.fst e) p
    by_cases q : p = pid
    · subst q; exact iε (by simpa using this)
    · simpa [q] using this
  · intro c u free
    rcases written_apply (H := ω.2) (pid := pid) (τ (bitsOf ω.2 pid)) c u with q | ⟨b, k, p, m, rfl, q⟩
    · exact q.trans (f.1 c u free)
    · exact (free ((h (ω.1 pid) _).1 b k p m u q)).elim
  · intro hn p L hL
    by_cases q : p = pid
    · subst q; simp only [update_self, bitsOf_written]; exact ((h _ _).2 e).2 L hL (f.2 hn p L hL)
    · simp only [update_of_ne q, bitsOf_written_ne q]; exact f.2 hn p L hL
  · simp only [update_self, bitsOf_written]; exact ((h _ _).2 e).1

theorem matches_congr {l' : Ledger Γ} (h : ∀ p, l'.layout p = l.layout p) : Matches C l' = Matches C l := by
  have : Free C l' = Free C l := by funext c u; cases c <;> simp only [Free, h]
  unfold Matches; rw [this]
/-- What a score stands on. -/
theorem before_score (h : Legal C l) {b k j w} (e : l.twist pid b k j = some w) :
    l.Has (.leaf pid b k j) ∧ l.Acts C pid b j (k < ·.size) := by
  obtain ⟨-, c, L, hL, u⟩ := h.backed (twist_mem e)
  obtain ⟨L', hL', -, -, -, v⟩ := h.backed c
  cases hL.symm.trans hL'
  exact ⟨v k u.2.2.2, L, hL, u⟩
theorem of_scored (h : Legal C l) {b k j y} (e : l.scored pid b k j = some y) : l.Has (.coins pid) ∧ l.Has (.leaf pid b k j) :=
  let ⟨c, _, _, _, w, _⟩ := h.backed (Has.of_mem (scored_mem (c := y.1) (o := y.2) e)); ⟨c, (before_score h w).1⟩

theorem fits_other {x : Inner Γ} {a : x.Ans} {T pick} (h : Legal C l) (ok : l.Allows C T pick x) (st : Stays x s s')
    (hp : ∀ {p L}, x ≠ .pool p L) (hc : n = 12 → ∀ p, got (⟨x, a⟩ :: l) (.coins p) = l.got (.coins p))
    (hs : n = 12 → ∀ {p b k j c}, x ≠ .score p b k j c) : Fits n C (⟨x, a⟩ :: l) s' = Fits n C l s := by
  funext ω
  simp only [Fits, matches_congr fun p => layout_skip (a := a) p hp, st.hid, layout_skip _ hp]
  refine propext (and_congr_right' (imp_congr_right fun hn => forall₃_congr fun p L _ => ?_))
  simp only [Shown, hc hn, scored_skip _ _ _ _ (hs hn), st.tapes]
  refine and_congr_right' (forall₅_congr fun b k j y e => ?_)
  rw [st.score p b k j (by rintro rfl; exact ok.1 (of_scored h e).2) fun _ => hs hn]

variable (C L) in
/-- The bits of a pool without the kept ones. -/
def strip (v : Bits Γ) : Bits Γ := fun b k p m u => if Kept C L p u then false else v b k p m u
theorem fits_pool (h : Legal C l) (e : l.layout pid = none) (v : Bits Γ) :
    Fits n C (⟨.pool pid L, ()⟩ :: l) { s with hid := written s.hid pid v } =
      fun ω => Fits n C l s ω ∧ strip C L (bitsOf ω.2 pid) = strip C L v := by
  funext ω
  have c : l.got (.coins pid) = none := got_eq_none.2 fun m => h.backed m e
  have m : Matches C (⟨.pool pid L, ()⟩ :: l) (written s.hid pid v) ω.2 ↔
      Matches C l s.hid ω.2 ∧ strip C L (bitsOf ω.2 pid) = strip C L v := by
    refine ⟨fun f => ⟨fun c u free => ?_, ?_⟩, fun f c u free => ?_⟩
    · cases c with
      | bit p b k j m =>
        have q : p ≠ pid := by rintro rfl; exact free (by simp [Free, e])
        simpa [written, q] using f (.bit p b k j m) u (by simpa [Free, q.symm] using free)
      | _ => exact f _ u id
    · funext b k p m u
      unfold strip; split_ifs with q
      · rfl
      · have := f (.bit pid b k p m) u (by simpa [Free] using q)
        rwa [written, if_pos rfl] at this
    · cases c with
      | bit p b k j m =>
        by_cases q : p = pid
        · subst q
          have := congrFun (congrFun (congrFun (congrFun (congrFun f.2 b) k) j) m) u
          rw [written, if_pos rfl]
          simp only [strip, if_neg (by simpa [Free] using free : ¬ Kept C L j u)] at this; exact this
        · rw [written, if_neg q]; exact f.1 _ u (by simpa [Free, Ne.symm q] using free)
      | _ => exact f.1 _ u id
  simp only [Fits, m, and_right_comm (b := _ = _)]
  refine propext (and_congr_left' (and_congr_right' (imp_congr_right fun _ => forall_congr' fun p => ?_)))
  have sh L' : Shown C (⟨.pool pid L, ()⟩ :: l) { s with hid := written s.hid pid v } p L' = Shown C l s p L' := by
    unfold Shown; simp only [got_skip (x := .pool pid L) (y := .coins p) nofun]; rfl
  simp only [sh, layout_hit]
  split_ifs with q
  · subst q
    refine iff_of_true (fun L' _ => ⟨by simp [c], fun b k j y u => ?_⟩) (by simp [e])
    exact (got_eq_none.1 c (of_scored h u).1).elim
  · rfl
theorem fits_coins (hL : l.layout pid = some L) (c : l.got (.coins pid) = none) (d : Coins) :
    Fits 12 C (⟨.coins pid, d⟩ :: l) s = fun ω => Fits 12 C l s ω ∧
      cutTo L (coinsOf C L s.tapes pid (ω.1 pid) (bitsOf ω.2 pid)) = d := by
  funext ω
  simp only [Fits, matches_congr (l' := ⟨.coins pid, d⟩ :: l) (l := l) fun _ => rfl, and_assoc, forall_true_left]
  refine propext (and_congr_right' ⟨fun f => ⟨fun p L' u => ⟨fun d' v => ?_, (f p L' u).2⟩, (f pid L hL).1 d got_hit⟩,
    fun f p L' u => ⟨fun d' v => ?_, (f.1 p L' u).2⟩⟩)
  · have q : p ≠ pid := by rintro rfl; simp [c] at v
    exact (f p L' u).1 d' (by rwa [got_skip (by simpa using q)])
  · by_cases q : p = pid
    · subst q; cases hL.symm.trans u; cases got_hit.symm.trans v; exact f.2
    · exact (f.1 p L' u).1 d' (by rwa [got_skip (by simpa using q)] at v)
theorem fits_score {b k j c} (hL : l.layout pid = some L) (e : l.scored pid b k j = none) (o : Score) (y : Late Γ) :
    Fits 12 C (⟨.score pid b k j c, o⟩ :: l) (s.keep pid b k j y) = fun ω => Fits 12 C l s ω ∧
      shown y.score (maskOf C L s.tapes pid b k j (bitsOf ω.2 pid b k j)) = o := by
  funext ω
  have sc p b' k' j' : scoreAt (s.keep pid b k j y) p b' k' j' =
      if (pid, b, k, j) = (p, b', k', j') then y.score else scoreAt s p b' k' j' := by
    simp only [scoreAt, St.keep, eq_comm (a := (pid, b, k, j))]; split_ifs <;> rfl
  have co p : got (⟨.score pid b k j c, o⟩ :: l) (.coins p) = l.got (.coins p) := got_skip nofun
  simp only [Fits, matches_congr (l' := ⟨.score pid b k j c, o⟩ :: l) (l := l) fun _ => rfl, and_assoc, forall_true_left, Shown, co,
    sc, scored_hit, show (s.keep pid b k j y).tapes = s.tapes from rfl]
  refine propext (and_congr_right' ⟨fun f => ⟨fun p L' u => ⟨(f p L' u).1, fun b' k' j' z v => ?_⟩, ?_⟩,
    fun f p L' u => ⟨(f.1 p L' u).1, fun b' k' j' z v => ?_⟩⟩)
  · have q : (pid, b, k, j) ≠ (p, b', k', j') := by intro q; cases q; simp [e] at v
    simpa only [if_neg q] using (f p L' u).2 b' k' j' z (by rwa [if_neg q])
  · simpa only [if_true] using (f pid L hL).2 b k j (c, o) (by simp)
  · split_ifs at v ⊢ with q
    · cases q; cases hL.symm.trans u; cases v; exact f.2
    · exact (f.1 p L' u).2 b' k' j' z v
end Pingo.Game.Scoring
