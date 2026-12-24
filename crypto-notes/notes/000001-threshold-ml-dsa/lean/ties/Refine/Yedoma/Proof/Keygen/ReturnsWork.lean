import Refine.Yedoma.Proof.Keygen.ReturnsRules
/-! # The work of each round returns -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Play
open _root_.seed_engine.program (Wire Public Ring)
open Common (q Bytes)
variable [X : Engine] {E : Sight} {x : Seen} {h : Holder}

/-- h' differs from h in its notes only. -/
def Holder.Like (h h' : Holder) : Prop := h' = { h with drawn := h'.drawn, kept := h'.kept, long := h'.long, short := h'.short }
omit X in
theorem Layout.Laid.count {L : Layout} {p n} (H : L.Laid p n) : L.slots.length = p.slots ∧ 1 ≤ p.slots ∧ p.slots ≤ 13 ∧
    ∀ i (hi : i < L.slots.length), 2816 * i / p.slots + L.slots[i].count = 2816 * (i + 1) / p.slots := by
  have len : L.slots.length = p.slots := by simpa using congrArg List.length H.slots.1
  have := H.profile.1.sizes
  have := H.profile.1.packs
  refine ⟨len, by omega, by omega, fun i hi => ?_⟩
  have e := congrArg (·[i]?) H.slots.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (len ▸ hi), Option.map_some, Option.some.injEq] at e
  have := Pieces.cut_le 2816 p.slots i
  rw [e, Pieces.size]; omega

variable (D : DealPlayed) (S : Serves E) (H : h.layout.Laid h.profile x.net) (hx : x.stage = .ready)
include D S H hx
theorem mixed_stays {L} (c : Covers h.layout.dealing L) : Stays E x (h.layout.dealing.mixed L) (Residues (modulusOf L.long) L.count) :=
  .read fun r hr => ((D E S _ x H.dealing.2.1 (by simp [hx])).1 L r hr c).2

theorem candidates_stays (hd : x.done = 2) {y : Slot} (m : y ∈ h.layout.slots) :
    Stays E x (h.candidates y) fun o => ∀ all ∈ o.toOption, Residues q y.short.count all := by
  have j : x.stage ≠ .joined := by simp [hx]
  obtain ⟨⟨⟨c1, c2, l1, l2, five⟩, -, ⟨ta, tb, tc⟩, op⟩, -⟩ := H.slots.2 y m
  refine (stays_residues S j ta (.inl rfl) (.inl rfl)).bind fun a ha => ?_
  refine (stays_residues S j tb (.inl rfl) (.inr ⟨by omega, rfl⟩)).bind fun b hb => ?_
  refine (stays_shown S j).bind fun z hz => (Stays.lift ((hz.1 _ _ tc rfl (by simp [hd]) ta.1).2 (.inl rfl))).bind fun c hc => ?_
  refine (Stays.need ⟨ha.1.trans hc.symm, hb.1.trans hc.symm, by simp only at hc; omega⟩).bind fun _ _ => ?_
  split
  · exact .pure nofun
  · refine (mixed_stays D S H hx c1).bind fun l hl => ?_
    simp only [l1, modulusOf, if_true] at hl
    refine (Stays.need ⟨by rw [hl.1, five], hl.2⟩).bind fun _ _ => ?_
    have red (all) : Residues q l.length (spread h.layout.code l all) := residues_map fun _ => ZMod.val_lt _
    refine (Stays.gives (Pieces.give_returns S op ⟨hx, hd.le⟩ ((red _).1.trans hl.1) (red _).2)).bind fun _ _ => .pure ?_
    rintro _ ⟨⟩
    exact residues_map fun _ => ZMod.val_lt _

theorem absorb_stays (hd : x.done = 3) (me : x.me = h.me) : Stays E x h.absorb fun _ => True := by
  have j : x.stage ≠ .joined := by simp [hx]
  have P := D E S _ x H.dealing.2.1 j
  have code := H.dealing.1
  refine (Stays.foldlM (fun i (all : List (List ℕ)) => all.length = h.layout.dealing.entries.length ∧ ∀ y ∈ h.layout.slots.take i,
    ∀ e ∈ y.long.words[h.layout.code.leadersOf]!.map (·.1), h.layout.dealing.entries[e]!.Knows x.me →
      all[e]!.length = h.layout.dealing.entries[e]!.count) ⟨by simp [Dealing.blank], by simp⟩ ?_).bind fun all ha => ?_
  · intro i hi all ⟨len, ha⟩
    obtain ⟨⟨⟨c1, -, l1, -⟩, late, -, op⟩, -⟩ := H.slots.2 _ (List.getElem_mem hi)
    refine stays_opened S j op (by omega) fun v hv => fun r hr => ?_
    obtain ⟨all', r', e, hr', len', k⟩ := P.2.2 _ 4 v all c1 l1 H.dealing.2.2.2 ⟨hx, hd.le⟩ hv.1 hv.2 len
      (fun y m => ⟨(late y m).1, (late y m).2.1⟩) r hr
    refine ⟨all', r', me ▸ e, ⟨len'.trans len, fun y m a ma kn => ?_⟩, hr'⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at m
    have lt : a < all.length := by
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 ma
      have c := (H.slots.2 y (m.elim List.mem_of_mem_take fun e => e ▸ List.getElem_mem hi)).1.lines.1
      by_cases w : h.layout.code.leadersOf < y.long.words.length
      · rw [getElem!_pos y.long.words _ w] at mz
        exact len ▸ ((c.2.2.2 _ (List.getElem_mem w)).2.2 z mz).1
      · rw [getElem!_neg y.long.words _ w] at mz; cases mz
    have := k a lt
    split at this
    · exact this
    · rename_i no
      rcases m with m | rfl
      · rw [this]; exact ha y m a ma kn
      · obtain ⟨z, mz, rfl⟩ := List.mem_map.1 ma
        exact (no ⟨code ▸ ma, (late z (code ▸ mz)).2.2, kn⟩).elim
  · refine .gives (me ▸ P.2.1 true 4 all H.dealing.2.2.2 ⟨hx, hd.le⟩ fun i hi late _ kn => ⟨ha.1 ▸ hi, ?_⟩)
    obtain ⟨y, m, mi⟩ := H.late i hi late
    exact ha.2 y (by simpa using m) i mi kn

omit D in
theorem kept_stays (hd : h.layout.tops ≤ x.done) {y : Slot} (m : y ∈ h.layout.slots) :
    Stays E x (Holder.keptLanes y) fun l => l.length ≤ y.count ∧ ∀ a ∈ l, a < y.short.count := by
  obtain ⟨⟨⟨-, c2, -⟩, -⟩, -, ⟨len, -, top⟩, -⟩ := H.slots.2 y m
  refine (Stays.need ⟨by omega, c2.2.2.1⟩).bind fun _ _ => Stays.foldlM (fun _ (l : List ℕ) => l.length ≤ y.count ∧ ∀ a ∈ l, a < y.short.count)
    (by simp) fun i hi out ho => ?_
  simp only [List.getElem_range, List.length_range] at hi ⊢
  split
  · refine stays_number S (by simp [hx]) (by simp; omega) top hd hi fun k => .pure ?_
    split
    · exact ⟨by simp; omega, fun a m => (List.mem_append.1 m).elim (ho.2 a) fun m => by cases List.mem_singleton.1 m; exact hi⟩
    · exact ho
  · exact .pure ho

/-- The notes before slot i is picked. -/
def Picked (h : Holder) (i : ℕ) (a : Bool × Holder) : Prop := h.Like a.2 ∧ a.2.drawn = h.drawn ∧ a.2.short = h.short ∧ (a.1 →
  List.Forall₂ (fun l y => l.length = y.count ∧ ∀ a ∈ l, a < y.short.count) a.2.kept (h.layout.slots.take i) ∧
    Residues q (if 1 < h.profile.slots then 0 else 2816 * i / h.profile.slots) a.2.long)
omit D in
theorem pick_stays (hd : x.done = h.layout.tops) (drawn : List.Forall₂ (fun l (y : Slot) => Residues q y.short.count l) h.drawn h.layout.slots)
    {i} (hi : i < h.layout.slots.length) {g : Holder} (hg : Picked h i (true, g)) :
    Stays E x (g.pick h.layout.slots[i] i) (Picked h (i + 1)) := by
  obtain ⟨like, e1, e2, k⟩ := hg
  obtain ⟨k1, k2⟩ := k rfl
  simp only at like e1 e2 k1 k2
  obtain ⟨len, s1, s2, sum⟩ := H.count
  obtain ⟨⟨⟨-, c2, -⟩, -⟩, ⟨lt, pk⟩, -, again⟩ := H.slots.2 _ (List.getElem_mem hi)
  have hl : lanes = 2 ^ 24 := rfl
  have u : x.Until h.layout.tops := ⟨hx, hd.le⟩
  refine (kept_stays S H hx hd.ge (List.getElem_mem hi)).bind fun kept hk => ?_
  split
  · exact .pure ⟨like, e1, e2, nofun⟩
  have full : kept.length = h.layout.slots[i].count := by omega
  obtain ⟨hd', dr⟩ := forall_get drawn hi
  refine (Stays.entry (e1 ▸ hd')).bind fun all ea => ?_
  simp only [e1] at ea
  subst ea
  refine (Stays.mapM (fun _ a => a < q) fun j hj => (Stays.entry (dr.1 ▸ hk.2 _ (List.getElem_mem hj))).imp fun a ea =>
    ea ▸ dr.2 _ (List.getElem_mem _)).bind fun points hp => ?_
  have red : Residues q h.layout.slots[i].count points := ⟨hp.1.trans full, fun a m => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m; exact hp.2 j hj⟩
  refine (Stays.gives ((S.shows x _ _ pk rfl lt u).2 kept rfl full ⟨full ▸ lt, fun a m => by
    have := hk.2 a m; have := c2.2.2.1; omega⟩)).bind fun _ _ => ?_
  have := Pieces.cut_top (count := 2816) (show i ≤ h.profile.slots by omega)
  refine (Stays.need ⟨by rw [k2.1]; split <;> omega, by rw [k1.length_eq]; simp; omega⟩).bind fun _ _ => ?_
  have snoc := forall_snoc hi k1 ⟨full, hk.2⟩
  split at again
  · rename_i two
    obtain ⟨a, ea, -, -, na, -⟩ := again
    rw [Option.mem_def.1 ea]
    refine (stays_give S na (.inl rfl) u red).bind fun _ _ => .pure ⟨by rw [like]; rfl, e1, e2, fun _ => ⟨snoc, by simpa [two] using k2⟩⟩
  · rename_i one
    rw [again.1]
    refine .pure ⟨by rw [like]; rfl, e1, e2, fun _ => ⟨snoc, ?_⟩⟩
    simp only [one, if_false] at k2 ⊢
    exact sum i hi ▸ Residues.append k2 red

/-- The notes before slot i gives its points. -/
def Pointed (h : Holder) (i : ℕ) (g : Holder) : Prop := h.Like g ∧ g.drawn = h.drawn ∧ g.kept = h.kept ∧
  Residues q (if 1 < h.profile.slots then 2816 * i / h.profile.slots else 2816) g.long ∧
  Residues 1021 (if 1 < h.profile.slots then 0 else 2816 * i / h.profile.slots) g.short
theorem points_stays (hd : x.done = h.layout.tops + 1)
    (kept : List.Forall₂ (fun l (y : Slot) => l.length = y.count ∧ ∀ a ∈ l, a < y.short.count) h.kept h.layout.slots)
    {i} (hi : i < h.layout.slots.length) {g : Holder} (hg : Pointed h i g) : Stays E x (g.points h.layout.slots[i] i) (Pointed h (i + 1)) := by
  obtain ⟨like, e1, e2, k1, k2⟩ := hg
  obtain ⟨len, s1, s2, sum⟩ := H.count
  obtain ⟨⟨⟨-, c2, -, l2, -⟩, -⟩, ⟨lt, -⟩, ⟨ten, low, top⟩, again⟩ := H.slots.2 _ (List.getElem_mem hi)
  have hl : lanes = 2 ^ 24 := rfl
  have j : x.stage ≠ .joined := by simp [hx]
  have lay : g.layout = h.layout := by rw [like]
  have := Pieces.cut_top (count := 2816) (show i ≤ h.profile.slots by omega)
  unfold Holder.points
  rw [lay]
  refine (mixed_stays D S H hx c2).bind fun sums hs => ?_
  simp only [l2, modulusOf, Bool.false_eq_true, if_false] at hs
  obtain ⟨hk, kp⟩ := forall_get kept hi
  refine (Stays.entry (e2 ▸ hk)).bind fun l el => ?_
  simp only [e2] at el
  subst el
  refine (Stays.need ⟨ten, lt, by rw [k1.1]; split <;> omega, by rw [k2.1]; split <;> omega, hs.2⟩).bind fun _ _ => ?_
  refine (Stays.mapM (fun _ a => a < 1021) fun c hc => ?_).bind fun out ho => ?_
  · simp only [List.getElem_range, List.length_range] at hc ⊢
    refine (Stays.entry (kp.1 ▸ hc)).bind fun l el => ?_
    have hl := kp.2 l (el ▸ List.getElem_mem _)
    refine stays_number S j (by simp) low hd.ge hc fun a => stays_number S j (by simp; omega) top (by omega) hl fun b => ?_
    exact (Stays.entry (hs.1 ▸ hl)).bind fun _ _ => .pure (ZMod.val_lt _)
  have red : Residues 1021 h.layout.slots[i].count out := ⟨by simpa using ho.1, fun a m => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m; exact ho.2 j hj⟩
  split at again
  · rename_i two
    obtain ⟨a, ea, b, eb, -, na, nb, -⟩ := again
    rw [Option.mem_def.1 ea, Option.mem_def.1 eb]
    refine (stays_residues S j na (.inl rfl) (.inr ⟨hd.ge, rfl⟩)).bind fun moved hm => ?_
    refine (stays_give S nb (.inr rfl) ⟨hx, hd.le⟩ red).bind fun _ _ => .pure ⟨by rw [like]; rfl, e1, e2, ?_, by simpa [two] using k2⟩
    simp only [two, if_true] at k1 ⊢
    exact sum i hi ▸ Residues.append k1 hm
  · rename_i one
    rw [again.1]
    refine .pure ⟨by rw [like]; rfl, e1, e2, by simpa [one] using k1, ?_⟩
    simp only [one, if_false] at k2 ⊢
    exact sum i hi ▸ Residues.append k2 red

omit D in
theorem side_stays (hd : x.done = h.layout.tops + 2) (long : Residues q 2816 h.long) : Stays E x h.side fun _ => True := by
  refine stays_words S (by simp [hx]) H.last.2.2.1 hd.ge fun words hw => (Stays.need hw.ge).bind fun _ _ => ?_
  split
  · refine (Stays.need ⟨long.1.ge, long.2⟩).bind fun _ _ => .map (.gives ?_)
    have : Residues q 1536 (image (seed words) h.long) := by
      unfold image
      exact residues_map fun _ => Nat.mod_lt _ (by decide)
    exact Pieces.give_returns S H.last.2.2.2 ⟨hx, hd.le⟩ this.1 this.2
  · exact .pure trivial

end Refine.Yedoma.Keygen
