import Rime.Estimates.Repair.Proof.KeyGeneration.PrfBase
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfRead
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} (C' : PieceSet G) (ld : Party G)
theorem via_call1 {Z' : Type} {V' : Z' → Type} (r : (z : Ora T ⊕ Cell G) → Prog Z' V' (Below T z)) (z : Ora T ⊕ Cell G) :
    (call z : Low T _).via r = r z := bind_pure (r z)
theorem via_cell1 {Z' : Type} {V' : Z' → Type} (r : (z : Ora T ⊕ Cell G) → Prog Z' V' (Below T z)) (c : Cell G) :
    (cell c : Low T _).via r = r (.inr c) := via_call1 r (.inr c)
theorem via_base1 {Z' : Type} {V' : Z' → Type} (r : (z : Ora T ⊕ Cell G) → Prog Z' V' (Below T z)) (z : Ora T) :
    (base z : Low T _).via r = r (.inl z) := via_call1 r (.inl z)
theorem marks_shown {s : Box' T} {st : Stem G} {x : List Key} {m : ℕ} (h : .inr m ∈ marks s st x) : m ∈ s.shown.map (·.1) := by
  obtain ⟨k, hk, e⟩ := List.mem_mapIdx.1 h
  split at e
  · rename_i z hz; cases e; exact List.mem_map_of_mem (List.mem_of_find?_eq_some hz)
  · cases e
theorem mem_parts' (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (Finset.univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem keyOf_ready (cov : Cov C' ld) {s : Box' T} (v : Valid s) (hr : Ready s) {a j : Party G} (ha : Honest a) (hj : Honest j) :
    ∃ sid L, keyOf C' 9 s a j = up (cell (.hid (.key sid {a, j}) L)) ∧ KeyCanon C' s sid {a, j} L := by
  obtain ⟨⟨hseen, ms, hms, hmade⟩, hld⟩ := hr
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hseen
  have fin : Final s := ⟨⟨hseen, ms, hms, hmade⟩, hld.elim (fun q => v.2.2 q) id⟩
  obtain ⟨C, hC, haC, hjC⟩ := cov.pair a j ha hj
  have place : C ∈ (Stem.key y.2.2.1 {a, j} : Stem G).places := List.mem_filter.2 ⟨mem_parts' C, by simp [haC, hjC]⟩
  have lead_of (C) (hC : C ∈ cover C') : ∃ b, dealer C = some b ∧ Honest b ∧ ((dealer C).map ms).getD 0 = ms b := by
    obtain ⟨b, e, hb⟩ := cov.leads C hC; exact ⟨b, e, hb, by simp [e]⟩
  refine ⟨y.2.2.1, keyList C' s ms y.2.2.1 {a, j}, ?_, fin, ?_, ⟨y, hy, rfl⟩, ⟨a, j, ha, hj, rfl⟩, ⟨ms, hms, rfl⟩, ?_⟩
  · have hg {β : Type} (x : β) : (got (some x) : Act T β) = pure x := rfl
    have mk : ∀ C ∈ (Stem.key y.2.2.1 {a, j} : Stem G).places, C ∈ cover C' → (s.made (((dealer C).map ms).getD 0)).isSome := by
      intro C _ hC; obtain ⟨b, -, hb, e⟩ := lead_of C hC; rw [e]; exact hmade b hb
    have hms' : s.star = some ms := hms
    simp only [keyOf, hms', hy, hg, pure_bind, hidAt]
    rw [if_pos (show 8 ≤ 9 ∧ ∃ C ∈ (Stem.key y.2.2.1 {a, j} : Stem G).places, C ∈ cover C' from ⟨by decide, C, place, hC⟩)]
    simp only [must]; rw [if_pos mk, pure_bind]; rfl
  · exact ⟨_, List.mem_map.2 ⟨C, place, if_pos hC⟩⟩
  · intro m hm
    simp only [keyList, List.mem_map] at hm
    obtain ⟨C, -, e⟩ := hm
    by_cases hc : C ∈ cover C'
    · rw [if_pos hc] at e; obtain ⟨b, -, hb, e'⟩ := lead_of C hc; cases e; exact ⟨ms, hms, b, hb, e'.symm⟩
    · rw [if_neg hc] at e; cases e
theorem starOf_ready {s : Box' T} (hr : Ready s) {a : Party G} (ha : Honest a) : ∃ m, starOf s a = pure m := by
  obtain ⟨⟨-, ms, hms, hmade⟩, -⟩ := hr
  refine ⟨ms a, ?_⟩
  have e : Option.filter (fun m => (s.made m).isSome) (some (ms a)) = some (ms a) := by unfold Option.filter; simp [hmade a ha]
  rw [starOf_eq]; unfold starAt; rw [if_pos ha, hms]; simp only [Option.map_some]; rw [e]; rfl
theorem loc (cov : Cov C' ld) {s : Box' T} (v : Valid s) {U U' : Tab (Below T)} (r : TabRel C' ld s U U') {z} (h : Moved C' ld s z) :
    Cpl (lazyT (lawBelow T) (call z) U) (lazyT (lawBelow T) (spare C' ld s z) U') fun a b => a.1 = b.1 ∧ TabRel C' ld s a.2 b.2 := by
  rcases z with z | c
  · exact h.elim
  cases c with
  | hid st x =>
    cases st with
    | key sid P => exact loc_key C' ld v r h
    | piece sid C => obtain ⟨hC, pc⟩ := h; subst hC; exact loc_piece C ld v r pc
    | dealt => exact h.elim
  | _ => exact h.elim
theorem avoid (cov : Cov C' ld) {s : Box' T} (v : Valid s) (x : Op T) :
    Avoids (fun z => Dead C' s z ∧ ¬ Moved C' ld s z) (answer C' ld 9 x s) := by
  have off {z : Ora T ⊕ Cell G} (h : Moved C' ld s z ∨ ¬ Dead C' s z) :
      call z = blank (fun z => Dead C' s z ∧ ¬ Moved C' ld s z) some' z :=
    blank_off fun u => h.elim u.2 fun d => d u.1
  have n : Near' C' call (blank (fun z => Dead C' s z ∧ ¬ Moved C' ld s z) some') 9 9 s := by
    refine ⟨fun z => off (.inr id), fun c h => off (.inr fun d => h ?_), fun st x h => off (.inr fun d => ?_), by decide,
      fun _ _ _ => .rfl⟩
    · cases c <;> first | exact d.elim | exact d.imp And.left id
    · rcases d with ⟨-, m, hm, hs⟩ | e
      · exact hs (marks_shown hm)
      · obtain ⟨y, hy, -⟩ := h; rw [e] at hy; simp at hy
  have hid {sid : Dig} {m : ℕ} (hs : ∃ y ∈ s.seen, y.2.2.1 = sid) (hm : ∃ ms ∈ s.star, ms ld = m) :
      Like call (blank (fun z => Dead C' s z ∧ ¬ Moved C' ld s z) some') id (hidAt C' 9 s (.piece sid C') (fun _ => m) 0)
        (hidAt C' 9 (put s.sent s) (.piece sid C') (fun _ => m) 0) := by
    have e : hidAt C' 9 s (.piece sid C') (fun _ => m) 0 =
        Keygen.must ((s.made m).isSome = true) >>= fun _ =>
          up (cell (.hid (.piece sid C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr m : Key ⊕ ℕ) else .inl 0))) := by
      simp [hidAt, Stem.places, cov.hc]
    show Like _ _ _ (hidAt C' 9 s _ _ _) (hidAt C' 9 s _ _ _)
    rw [e]
    obtain ⟨ms, hms, rfl⟩ := hm
    exact (Like.must .rfl).both fun _ => .up (by
      rw [via_cell1, via_cell1]; exact off (.inl ⟨rfl, cov.hl, hs, ms, hms, by simp [cov.hc]⟩))
  have hl : Helps C' call (blank (fun z => Dead C' s z ∧ ¬ Moved C' ld s z) some') 9 9 s s.sent := by
    refine ⟨fun a u ha hr => ?_, fun a j u ha hj l hr => ?_, fun sid m hx hm => ?_⟩
    · obtain ⟨sid, L, e, kc⟩ := keyOf_ready C' ld cov v hr ha ha
      show Like _ _ _ (ownF C' 9 s a u) (ownF C' 9 s a u)
      simp only [ownF, show ¬ 10 ≤ 9 by decide, ↓reduceIte, e]
      exact Like.map (Like.up (by rw [via_cell1, via_cell1]; exact off (.inl kc))) fun _ => rfl
    · show Like _ _ _ (bothF C' 9 s a j u) (bothF C' 9 s a j u)
      simp only [bothF, show ¬ 10 ≤ 9 by decide, ↓reduceIte]
      refine Like.must' .rfl fun _ => ?_
      obtain ⟨sid, L, e, kc⟩ := keyOf_ready C' ld cov v hr ha hj
      rw [e]
      exact Like.map (Like.up (by rw [via_cell1, via_cell1]; exact off (.inl kc))) fun _ => rfl
    · obtain ⟨ms, hms, b, hb, rfl⟩ := hm
      have hb' : ld = b := Option.some.inj (cov.lc.symm.trans hb)
      subst hb'
      exact Like.map (hid hx ⟨ms, hms, rfl⟩) fun _ => rfl
  by_cases nt : x = .tries
  · subst nt
    refine avoids_of_blank (d := some') ?_
    rw [tries_eq]
    simp only [triesWith, show ¬ 10 ≤ 9 by decide, ↓reduceIte]
    by_cases c : s.lost ∨ s.won
    · simp only [c, ↓reduceIte]; rfl
    simp only [c, ↓reduceIte]
    split
    · rename_i m y hp hm hy
      obtain ⟨-, -, ms, hms, hmm⟩ := starAt_some hm
      rw [Hop.via_map, Hop.via_map]; congr 1
      exact Like.run ((hid ⟨y, hy, rfl⟩ ⟨ms, hms, hmm⟩).both fun r => like_triesOf n ..)
    · rfl
  · exact avoids_of_blank (high_like C' ld n (by decide) (fun _ => off (.inr id)) (fun _ _ => off (.inr id)) hl x nt)
end Rime.Estimates.Repair.Still.Keygen.Prf
