import Refine.Yedoma.Proof.Batch.Ops
/-! # The steps on digits return -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

variable {E : Sight} {x : Seen} {b : Mind} {U : U32} {carried : List New}

omit X in
theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
omit X in
theorem shape_bits (k : profile.Kind) (i : ℕ) : 4 ≤ (if i = 0 then (shape k).inner else (shape k).outer) ∧
    (if i = 0 then (shape k).inner else (shape k).outer) ≤ 6 := by
  cases k <;> simp only [shape] <;> split <;> omega
omit X in
/-- Entry j of the lines that the lots have picked. -/
theorem picked_at {l : Slot} {P : List (List (List ℕ))} (h : List.Forall₂ (fun (z : Lot) rows =>
    rows.length = 2 ∧ ∀ row ∈ rows, row.length = z.lanes ∧ Within l.digits row) l.lots P) {j : ℕ} (hj : j < 2 * l.lots.length) :
    ∃ (h1 : j / 2 < l.lots.length) (h2 : j / 2 < P.length) (h3 : j % 2 < P[j / 2].length),
      P[j / 2][j % 2].length = l.lots[j / 2].lanes ∧ Within l.digits P[j / 2][j % 2] := by
  have hl := h.length_eq
  have h1 : j / 2 < l.lots.length := by omega
  obtain ⟨a, c⟩ := List.Forall₂.get h h1 (hl ▸ h1)
  simp only [List.get_eq_getElem] at a c
  exact ⟨h1, hl ▸ h1, by omega, c _ (List.getElem_mem _)⟩

variable (G : Ground E x b U carried)
include G
theorem picks_stays (now : x.stage = .ready) (hd : x.done = b.layout.rounds[2]!) : Stays E x b.picks fun _ => True := by
  have S := G.laws.serves
  have joined : x.stage ≠ .joined := by simp [now]
  obtain ⟨-, counts, H, -⟩ := G.stands.slots
  refine Stays.forM fun ⟨s, l⟩ hl => (Stays.shown S joined).bind fun y hy => ?_
  have H : b.layout.Holds x.net _ counts s l := H _ hl
  refine (Stays.may (((G.below.replies _ _ _ _ y _ G.stands hy).1 _ hl).2 hd.ge)).bind fun P hP => Stays.forM fun j hj => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := picked_at (l := l) hP (List.mem_range.1 hj)
  obtain ⟨-, -, d2, F⟩ := H.lots.2 _ (List.getElem_mem h1)
  obtain ⟨⟨-, a1, a2, -⟩, -⟩ := F (j % 2) (by omega)
  have h6 : j % 2 < l.lots[j / 2].digits.length := by rw [d2]; omega
  rw [bang h6] at a1 a2
  refine (Stays.entry h1).bind fun _ e => ?_
  subst e
  refine (Stays.entry h6).bind fun _ e => ?_
  subst e
  refine (Stays.entry h2).bind fun _ e => ?_
  subst e
  refine (Stays.entry h3).bind fun _ e => ?_
  subst e
  refine (Stays.of ((S.shows x _ _ a2.1 rfl a2.2 ⟨now, hd.le⟩).1 _ rfl (by rw [having_length, h4]; simp [upTo]))).bind fun _ _ =>
    Stays.of ((S.shows x _ _ a1.1 rfl a1.2 ⟨now, hd.le⟩).2 _ rfl h4 ⟨h4 ▸ a1.2, fun k hk => ?_⟩)
  have := H.lines.2.1.2.2.1
  rcases h5 k hk with rfl | h
  · simp [noLane]
  · simp only [lanes] at this; omega

theorem digits_stays (now : x.stage = .ready) (hd : x.done = b.layout.rounds[3]!) : Stays E x b.digits fun _ => True := by
  have S := G.laws.serves
  have joined : x.stage ≠ .joined := by simp [now]
  obtain ⟨-, counts, H, hpl, W⟩ := G.stands.slots
  have r3 := G.stands.rounds.2.2.1
  have V := G.stands.formed.1.1
  have pos : 0 < b.p.slots := by have := V.packs; simp only [Mind.p]; omega
  have powers : ∀ {i}, i < 3 * b.p.slots → ∃ (h1 : i / 3 < b.layout.powers.length) (h2 : i % 3 < b.layout.powers[i / 3].length),
      PowersStand x.net (i % 3 + 4) (counts (i / 3) (i % 3)) b.layout.rounds[3]! b.layout.powers[i / 3][i % 3] := fun {i} hi => by
    have h1 : i / 3 < b.layout.powers.length := by rw [hpl]; simp only [Mind.p] at hi; omega
    obtain ⟨a, c⟩ := W (i / 3) (hpl ▸ h1)
    rw [bang h1] at a c
    have h2 : i % 3 < b.layout.powers[i / 3].length := by omega
    exact ⟨h1, h2, bang h2 ▸ c _ (by omega)⟩
  have head : ∀ {bits c l}, PowersStand x.net (bits + 4) c b.layout.rounds[3]! l → c ≠ 0 →
      ∃ w rest, l = w :: rest ∧ x.net.Is .Short c b.layout.rounds[3]! .given w := fun {bits c l} h hc => by
    rw [PowersStand, if_neg hc] at h
    rcases l with _ | ⟨w, rest⟩
    · have := h.1
      have : 2 ^ 4 ≤ 2 ^ (bits + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [List.length_nil] at *; omega
    · exact ⟨w, rest, rfl, h.2.2.1 w rfl⟩
  let Good (all : List (List ℕ)) := all.length = 3 * b.p.slots ∧ ∀ k (h : k < all.length), Residues 1021 (counts (k / 3) (k % 3)) all[k]
  refine (Stays.shown S joined).bind fun y hy => Stays.bind (mid := Good) ?_ fun room hroom => Stays.bind (mid := Good) ?_ fun all hall => ?_
  · refine (Stays.mapM (fun i row => Residues 1021 (counts (i / 3) (i % 3)) row) fun i hi => ?_).mono fun l hl => ?_
    · obtain ⟨h1, h2, h3⟩ := powers (List.mem_range.1 hi)
      refine Stays.bind (mid := fun a => a.2 = counts (i / 3) (i % 3)) ?_ fun a ha => Stays.pure ⟨by simp [ha], by simp⟩
      refine (Stays.entry h1).bind fun _ e => ?_
      subst e
      refine (Stays.entry h2).bind fun _ e => ?_
      subst e
      refine Stays.bind (mid := (· = counts (i / 3) (i % 3))) ?_ fun _ h => Stays.pure h
      by_cases hc : counts (i / 3) (i % 3) = 0
      · rw [PowersStand, if_pos hc] at h3
        rw [h3]; exact Stays.pure hc.symm
      · obtain ⟨w, rest, e, hw⟩ := head h3 hc
        rw [e]; exact Stays.counts S hw
    · have := hl.length_eq
      rw [List.length_range] at this
      exact ⟨this.symm, fun k h => by simpa using List.Forall₂.get hl (by simpa using this ▸ h) h⟩
  · refine Stays.foldlM (fun _ => Good) hroom fun i hi all hall => ?_
    have hl := List.getElem_mem hi
    generalize b.layout.slots[i] = sl at hl
    obtain ⟨s, l⟩ := sl
    have H : b.layout.Holds x.net _ counts s l := H _ hl
    refine (Stays.may (((G.below.replies _ _ _ _ y _ G.stands hy).1 _ hl).2 (by omega))).bind fun P hP => ?_
    refine (Stays.look fun r hr => ((G.below.deal E S _ x G.stands.dealing.1 joined).1 _ r hr H.lines.2.1).2).bind fun mixed hm => ?_
    refine Stays.foldlM (fun _ => Good) hall fun j hj all hall => ?_
    simp only [List.length_range, List.getElem_range, ← hP.length_eq] at hj ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := picked_at (l := l) hP hj
    obtain ⟨-, -, d2, F⟩ := H.lots.2 _ (List.getElem_mem h1)
    obtain ⟨⟨a0, a1, -, a3, a4⟩, -, -, a5, a6⟩ := F (j % 2) (by omega)
    have h6 : j % 2 < l.lots[j / 2].digits.length := by rw [d2]; omega
    rw [bang h6] at a0 a1 a3 a4 a5 a6
    obtain ⟨b1, b2⟩ := a0 ▸ shape_bits l.lots[j / 2].kind (j % 2)
    rw [← a0] at a3
    refine (Stays.entry h2).bind fun _ e => ?_
    subst e
    refine (Stays.entry h3).bind fun _ e => ?_
    subst e
    refine Stays.foldlM (fun _ => Good) hall fun k hk all hall => ?_
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add] at hk ⊢
    split
    · exact Stays.pure hall
    · next hz =>
      have hline := (h5 _ (List.getElem_mem hk)).resolve_left hz
      generalize P[j / 2][j % 2][k] = line at hline
      rw [h4] at hk
      obtain ⟨u, eu, -⟩ := Pieces.number_returns (lane := line) hy (by rw [H.digits.2.1]; omega) fun p hp => by
        obtain ⟨z, e, c1, c2, c3, c4, c5⟩ := H.digits.2.2 p hp
        exact ⟨z, e, c1, c4, by omega, c2 ▸ hline, c2 ▸ c3⟩
      obtain ⟨v, ev, -⟩ := Pieces.number_returns (lane := k) hy (show l.lots[j / 2].digits[j % 2].rest.length ≤ 32 by omega) fun p hp => by
        obtain ⟨z, e, c1, c2, c3, c4, c5⟩ := (a4 p hp).1
        exact ⟨z, e, c1, c4, by omega, c2 ▸ hk, c2 ▸ c3⟩
      have hs : l.lots[j / 2].shortSlot b.p b.o k < b.p.slots := Nat.mod_lt _ pos
      have a6 := a6 k hk
      generalize hz : l.lots[j / 2].digits[j % 2] = z at *
      have hK : b.vectorOf l.lots[j / 2] z k < all.length := by rw [hall.1, Mind.vectorOf]; omega
      have hR := hall.2 _ hK
      rw [show b.vectorOf l.lots[j / 2] z k / 3 = l.lots[j / 2].shortSlot b.p b.o k by rw [Mind.vectorOf]; omega,
        show b.vectorOf l.lots[j / 2] z k % 3 = z.bits - 4 by rw [Mind.vectorOf]; omega] at hR
      have hp : k < z.place.length := a5 ▸ hk
      have hmx : line < mixed.length := hm.1 ▸ hline
      rw [bang hp] at a6
      refine Stays.may ?_
      simp only [Option.mem_def, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h6, hz, Option.bind_eq_bind, Option.bind_some,
        Option.mem_def.1 eu, Option.mem_def.1 ev, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hmx, List.getElem?_eq_getElem hK]
      refine ⟨_, given_eq.2 ⟨⟨H.digits.2.1.le, b1, by omega, hk.trans a1.2, ?_, hR.1 ▸ a6⟩, rfl⟩, ?_⟩
      · simpa [Deal.modulusOf, H.lines.2.2.2.2.1] using hm.2 _ (List.getElem_mem hmx)
      · refine ⟨by simp [hall.1], fun n hn => ?_⟩
        rw [List.length_modify] at hn
        have := hall.2 n hn
        rw [List.getElem_modify]
        split
        · exact ⟨by simp [this.1], fun a ha => (List.mem_or_eq_of_mem_set ha).elim (this.2 a) fun e => e ▸ Nat.mod_lt _ (by decide)⟩
        · exact this
  · refine Stays.forM fun ⟨points, i⟩ hi => ?_
    obtain ⟨hi, e⟩ := List.mem_zipIdx' (List.mem_reverse.1 hi)
    have R : Residues 1021 (counts (i / 3) (i % 3)) points := by rw [e]; exact hall.2 i hi
    dsimp only
    split
    · exact Stays.pure trivial
    · next hne =>
      obtain ⟨h1, h2, h3⟩ := powers (hall.1 ▸ hi)
      obtain ⟨w, rest, e, hw⟩ := head h3 fun hc => hne (List.length_eq_zero_iff.1 (R.1.trans hc))
      refine (Stays.entry h1).bind fun _ e => ?_
      subst e
      refine (Stays.entry h2).bind fun _ e => ?_
      subst e
      rw [e]
      exact (Stays.entry (by simp)).bind fun _ e => e ▸ Stays.gives S hw (.inr rfl) ⟨now, hd.le⟩ R

end Refine.Yedoma.Proof.Batch
