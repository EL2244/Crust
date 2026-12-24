import Refine.RangeKeys.Proof.Game.Decide
/-! # Round 4 plays the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G}

theorem receive_length {g : Group} {sh : Shape} {sid : Bytes} {i m : ℕ} {header pc secret : Bytes} {v : Vals}
    (h : receive O g sh sid i m header pc secret = .ok v) : v.length = sh.values g := by
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨u, hu, h⟩ := bind_ok h
    cases hu; split at h <;> cases h
    simp [stream, vals]
  · obtain ⟨u, hu, h⟩ := bind_ok h
    split at h <;> cases h
    unfold unpack at hu
    split at hu <;> cases hu
    simp [addVals, stream, vals]
theorem place_le {g : Group} {x : Dealt} {req : Bytes} {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.n) (fl : x.Flags req i) :
    x.place g req i + shownLen g x.session.shape i x.session.links.me ≤ x.place g req (g.n + 1) := by
  have : x.place g req (i + 1) = x.place g req i + shownLen g x.session.shape i x.session.links.me := by
    simp only [Dealt.place, Finset.sum_Ico_succ_top h1, if_pos fl, add_assoc]
  rw [← this]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) _
/-- A good verdict is on another party, and its points and digests have their lengths. -/
theorem good_facts {g : Group} {x : Dealt} {req : Bytes} {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.n)
    (hl : x.place g req (g.n + 1) = req.length) {v k c h} (e : x.verdicts O g req i = .good v k c h) :
    i ≠ x.session.links.me ∧ v.length = x.session.shape.values g ∧ c.length = 64 * x.session.shape.lots g := by
  unfold Dealt.verdicts at e
  split at e
  swap
  · cases e
  rename_i fl
  have := place_le h1 hi fl
  unfold Dealt.verdict at e
  dsimp only at e
  split at e
  · cases e
  split at e
  · rename_i r; cases e
    refine ⟨fl.1, receive_length r, ?_⟩
    simp only [cut_length, shownLen] at this ⊢; omega
  · cases e
theorem joinDigs_fix {n : ℕ} {c : Bytes} (h : c.length = 64 * n) : joinDigs (fun a : Fin n => fix 64 (c.drop (64 * a.val))) = c := by
  refine list_ext! (by rw [joinDigs_length, h]) fun i hi => ?_
  rw [joinDigs_length] at hi
  have := flatten_get (fun a : Fin n => List.ofFn (fix 64 (c.drop (64 * a.val)))) (fun _ => List.length_ofFn) ⟨i / 64, by omega⟩
    (Nat.mod_lt i (by norm_num : 0 < 64))
  rw [Nat.div_add_mod] at this
  rw [joinDigs, this, ofFn_get _ ⟨i % 64, Nat.mod_lt _ (by norm_num)⟩, fix, List.getD_eq_getElem?_getD, List.getElem?_drop,
    Nat.div_add_mod, List.getElem!_eq_getElem?_getD]; rfl

/-- A party takes dealings of distinct dealers in turn. -/
theorem takes (hl : l ∉ F.G.C) (es : List (Party F.G × (Fin F.G.Λ → Dig))) (hd : (es.map (·.1)).Nodup) (s : State F.G)
    (h : ∀ e ∈ es, (s.1.proc κ l).got e.1 = none ∧ (e.1 ∉ F.G.C → s.1.dealt κ e.1 ∧
      e.2 = fun a => (W.T (.g (κ, e.1, a) (coins W.T (κ, e.1, a)).op) : Dig × Cover F.G).1)) :
    ∃ s' got, Takes W κ l es s s' ∧ Moved κ l s s' ∧ s'.1.proc κ l = { s.1.proc κ l with got } ∧ ∀ e ∈ es, got e.1 = some e.2 := by
  induction es generalizing s with
  | nil => exact ⟨s, _, rfl, .refl s, rfl, nofun⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    let p := s.1.proc κ l
    let s₁ := s.1.put κ l { p with got := update p.got e.1 (some e.2) }
    have hp : s₁.proc κ l = { p with got := update p.got e.1 (some e.2) } := _root_.RangeKeys.put_same ..
    have mv : Moved κ l s (s₁, s.2) := .of_next (.got e.1 e.2 h1 fun c => (h2 c).1)
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨s', got, a, b, c, d⟩ := ih hd.2 (s₁, s.2) fun e' he' => by
      have := h e' (List.mem_cons_of_mem _ he')
      rw [hp]
      exact ⟨(update_of_ne (fun k : e'.1 = e.1 => hd.1 (k ▸ List.mem_map_of_mem he')) ..).trans this.1, this.2⟩
    refine ⟨s', got, ⟨(s₁, s.2), ?_, a⟩, mv.trans b, by rw [c, hp], fun e' he' => ?_⟩
    · split
      · rename_i k; exact serves hl (by simp only [act, eval_pure]; rw [if_pos ⟨k, h1⟩])
      · rename_i k
        refine serves hl ?_
        simp only [act, if_pos (And.intro k (And.intro (h2 k).1 h1)), eval_bind]
        rw [eval_each (v := fun b => needs W (.sealed (κ, e.1, b))) fun _ => rfl]
        simp only [s₁, (h2 k).2]; rfl
    · rcases List.mem_cons.1 he' with rfl | he'
      · have := (b.le.proc κ l).got e'.1 e'.2 (by rw [hp]; exact update_self ..)
        rwa [c] at this
      · exact d e' he'
theorem withGood_get {α : Type} [Inhabited α] {g : Group} (V : ℕ → Verdict) (old : List α) (new) {i : ℕ} (hi : i < g.n) :
    (withGood g V old new)[i]! = match V (i + 1) with | .good v k c h => new v k c h | _ => old[i]! := by
  rw [withGood, getElem!_pos _ i (by simpa [Group.parties] using hi)]
  simp only [Group.parties, List.getElem_map, List.getElem_range', one_mul, add_comm 1 i, Nat.add_sub_cancel]
  cases V (i + 1) <;> rfl
theorem mem_goods {G : Setting} {V : ℕ → Verdict} {e : Party G × (Fin G.Λ → Dig)} : e ∈ goods V ↔
    ∃ v k c h, V (e.1.val + 1) = .good v k c h ∧ e.2 = fun a => fix 64 (c.drop (64 * a.val)) := by
  simp only [goods, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, h⟩
    split at h <;> cases h
    exact ⟨_, _, _, _, ‹_›, rfl⟩
  · rintro ⟨v, k, c, h, a, b⟩
    exact ⟨e.1, by rw [a]; exact congrArg some (Prod.ext rfl b.symm)⟩
theorem goods_nodup {G : Setting} (V : ℕ → Verdict) : ((goods (G := G) V).map (·.1)).Nodup := by
  rw [goods, List.map_filterMap]
  refine List.Nodup.filterMap (fun a a' b h h' => ?_) (List.nodup_finRange _)
  have k : ∀ a, b ∈ Option.map (·.1) (match V (a.val + 1) with
      | .good _ _ c _ => some (a, fun j : Fin G.Λ => fix 64 (c.drop (64 * j.val))) | _ => none) → a = b := fun a h => by
    split at h <;> simp_all
  exact (k a h).trans (k a' h').symm

theorem follows_check (hF : F.Ok) (hl : l ∉ F.G.C) {x : Dealt} (h : Plays W κ l s (.dealt x)) {req : Bytes}
    (fair : Fair W κ l s O (.dealt x) (.check req)) : Follows W κ l s O (.dealt x) (.check req) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨_, -, e⟩ := bind_ok e
  split_ifs at e with c
  cases e
  obtain ⟨inn, got, none', d0, blank⟩ := h
  have fair := fair (not_not.1 (not_or.1 c).2)
  have hN := hF.2.2.2.1
  have hΛ := hF.2.2.2.2.2.2.1
  have facts := fun (i : Party F.G) v k c' h' => good_facts (O := O) (v := v) (k := k) (c := c') (h := h') (Nat.succ_pos i.val)
    (hN ▸ i.isLt) (not_not.1 (not_or.1 c).2)
  simp only [inn.1, inn.2, ← hΛ] at facts
  obtain ⟨s', g', tk, mv, hp, hg⟩ := takes (W := W) (κ := κ) hl (goods (x.verdicts O F.g req)) (goods_nodup _) s fun e he => by
    obtain ⟨v, k, c', h', a, b⟩ := mem_goods.1 he
    refine ⟨(none' _ fun k => (facts _ _ _ _ _ a).1 (by rw [k])).2, fun hc => ⟨(fair _ hc _ _ _ _ a).1, ?_⟩⟩
    exact joinDigs_inj (by rw [b, joinDigs_fix (facts _ _ _ _ _ a).2.2, (fair _ hc _ _ _ _ a).2.2])
  refine ⟨s', mv, ⟨inn, fun i hi => ?_, by rw [hp]; exact d0, by rw [hp]; exact blank⟩, by rw [hp]; exact ⟨rfl, rfl⟩, tk⟩
  have hn : i.val < F.g.n := hN ▸ i.isLt
  have hb : i ∈ F.G.C → held (W.after κ l (.dealt x) (.checked (x.settle F.g (x.verdicts O F.g req)).1)) κ l i =
      (x.settle F.g (x.verdicts O F.g req)).1.held.points[i.val]! := fun k => by simp [held, World.after, k]
  have hh : i ∉ F.G.C → held (W.after κ l (.dealt x) (.checked (x.settle F.g (x.verdicts O F.g req)).1)) κ l i =
      holding W.T κ i l := fun k => if_neg k
  simp only [Dealt.settle, withGood_get _ _ _ hn] at hi hb hh ⊢
  cases a : x.verdicts O F.g req (i.val + 1) with
  | good v k c' h' =>
    simp only [a] at hb ⊢
    refine ⟨if k : i ∈ F.G.C then (hb k).symm else (fair _ k _ _ _ _ a).2.1.trans (hh k).symm, (facts _ _ _ _ _ a).2.1, _,
      by rw [hp]; exact hg (i, _) (mem_goods.2 ⟨_, _, _, _, a, rfl⟩), (joinDigs_fix (facts _ _ _ _ _ a).2.2).symm⟩
  | _ =>
    simp only [a] at hi hb ⊢
    obtain rfl : i = l := not_not.1 fun k => hi (none' i k).1
    obtain ⟨p1, p2, cm, p3, p4⟩ := got i hi
    exact ⟨p1.trans ((if_neg hl).trans (hh hl).symm), p2, cm, (mv.le.proc κ i).got _ _ p3, p4⟩

end Refine.RangeKeys.Bridge
