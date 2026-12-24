import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireLink
/-! # The state of the wire after a fall, and the links that the fall reaches -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Wire (tupCons tupNil)
open MoulinMajority.Adaptive.Code (mem_numbers numbers_map numbers_read)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c : Code} {j m β π : ℕ} {l : Link G} {s : Wires G} {h : Party G} {F : Finset (Party G)}

def shut (k : Kit G) (h : Party G) (l : Link G) : Link G := if l.party ∈ k.places h then { l with isOpen := false } else l
theorem core_shut (l : Link G) : core (shut k h l) = core l := by unfold shut; split_ifs <;> rfl
theorem mates_shut (L : List (Link G)) : mates (L.map (shut k h)) = mates L := funext fun z => by
  have e (l : Link G) := core_shut (k := k) (h := h) l
  simp only [mates, List.find?_map, Option.map_map, Function.comp_def, e, show ∀ l, (shut k h l).party = l.party from fun l => congrArg (·.1) (e l),
    show ∀ l, (shut k h l).nonce = l.nonce from fun l => congrArg (·.2.1) (e l)]
theorem nears_shut (L : List (Link G)) : nears k (L.map (shut k h)) = nears k L := funext fun g => numbers_map origin
  (by rw [List.map_map]; exact List.map_congr_left fun l _ => congrArg (·.2.2.2) (core_shut l)) (Near k g)
theorem standing_drop (f : Firm k F) (e : h ∉ F) (pk : Party G → Bytes) (y : Bytes) :
    standing k pk (F ∪ k.places h) y = if y = pk h then standing k pk F (pk h) - #(k.places h) else standing k pk F y := by
  unfold standing; split_ifs with q
  · rw [← card_sdiff_of_subset fun i m => by simpa [(mem_filter.1 m).2] using f.apart e m]
    congr 1; ext i; simp [q]; tauto
  · congr 1; ext i; simp only [Kit.places, mem_filter, mem_univ, true_and, mem_union, not_or]
    exact ⟨fun u => ⟨u.1.1, u.2⟩, fun u => ⟨⟨u.1, fun g => q (g ▸ u.2.symm)⟩, u.2⟩⟩
theorem bears_iff (f : Firm k F) : G.Bears (F ∪ k.places h) ↔ ∀ i ∈ (k.places h).sort (· ≤ ·),
    #((G.members (G.committee i)).filter fun o => o ∈ F ∪ k.places h) ≤ G.f (G.committee i) := by
  simp only [filter_mem_eq_inter, mem_sort]
  refine ⟨fun u i _ => u _, fun u ρ => ?_⟩
  by_cases q : ∃ i ∈ k.places h, G.committee i = ρ
  · obtain ⟨i, m, rfl⟩ := q; exact u i m
  · refine (card_le_card fun i m => ?_).trans (f.1 ρ)
    simp only [mem_inter, mem_union] at *
    exact ⟨m.1, m.2.resolve_right fun p => q ⟨i, p, by simpa [Setup.members] using m.1⟩⟩
theorem grown_drop (g : Grown k j s) (e : k.host h = h) (b : G.Bears (s.fallen ∪ k.places h)) : Grown k j (dropped k h s) := by
  refine ⟨by simpa [dropped] using g.1, fun l m => ?_, g.2.2.1, b, fun i m => ?_⟩
  · obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
    split_ifs <;> exact g.2.1 x u
  · exact (mem_union.1 m).elim (fun u => mem_union_left _ (g.2.2.2.2 i u)) fun u => mem_union_right _ (by
      simp only [Kit.places, mem_filter, mem_univ, true_and] at *; rw [u, e])
/-- The link, if a fall that reaches its session hands it down. -/
def handed (l : Link G) : Option (Link G) := if l.attempts = 0 then l.rid.map fun _ => l else none
theorem touched_eq (L : List (Link G)) : (L.filter (·.attempts = 0)).filter (Touched ((k.places h).sort (· ≤ ·))) =
    ((nears k L h).filterMap fun i => L[i]?.bind handed).reverse := by
  rw [← List.filterMap_filterMap, nears, numbers_read (i := fun _ => propDecidable _), List.filterMap_reverse, List.reverse_reverse, List.filterMap_filter, List.filter_filter,
    ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun l _ => ?_
  simp only [Option.guard, handed, touched_iff]
  cases l.rid <;> by_cases l.attempts = 0 <;> simp [*]
theorem nears_length (L : List (Link G)) : (nears k L h).length = L.countP fun l => Near k h (origin l) := Adaptive.Code.numbers_length _ L
theorem nears_le (L : List (Link G)) : (nears k L h).length ≤ L.length := nears_length L ▸ List.countP_le_length
instance : Narrow' (falling β F) (2 ^ 31) := ⟨fun _ _ ⟨_, _, u⟩ => u.2.2.2.2⟩

variable (k)
theorem shut_makes : Makes k (2 ^ 12) (fun β => Cost.both (seat (G := G)) (wl β)) (fun x => shut k x.1 x.2) (fun β _ => wl β) ⟨2 ^ 12, 0, 0, 1, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · beta_reduce; unfold shut
      exact (Ev.wantCode (e := k.host x.2.party = x.1)).branch (fun _ => test_zero) (fun g => by rw [if_pos (by simpa [Kit.places] using g)]; exact mkLink h.2.2)
        fun g => by rw [if_neg (by simpa [Kit.places] using g)]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem handedDown_makes : Makes k (2 ^ 14) (fun β => such (Cost.both (flags (G := G)) (wl β)) fun x => x.2.party ∈ seats (origin x.2)) (fun x => handed x.2)
    (fun β x => maybe (falling β x.1)) ⟨2 ^ 21, 0, 0, 4, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    apply Ev.le
    · beta_reduce; unfold handed
      apply (Ev.wantCode (e := x.2.attempts = 0)).branch fun _ => test_zero
      swap; · exact fun g => by rw [if_neg g]; exact evNone
      intro g; rw [if_pos g, show x.2.rid.map (fun _ => x.2) = x.2.rid.elim none fun _ => some x.2 by cases x.2.rid <;> rfl]
      apply evKnown inferInstance evNone; intro I e; apply Ev.some
      have p : x.2.party ∈ seats I.a.1 := by simpa [origin, e] using h.2
      have T : Ev E (pair w I.w) I.a.1 task (.comp .fst .snd) 3 := ⟨_, _, rfl, I.ok.2.2, le_rfl⟩
      refine (tupCons ((trim_makes k).call (x := (I.a.1, x.2)) (evSuch (fun _ => p) Ev.want)) (tupCons (ev_snd I.ok)
        (tupCons (evOnList (L := seats I.a.1) (f := fun i => i ∈ x.1) (r := sized 2) inferInstance fun z _ => Ev.want) tupNil))).as ?_
      rintro _ ⟨_, _, rfl, u0, _, _, rfl, u1, _, _, rfl, u2, rfl⟩
      have := link_size u0; have := u1.2.1.2; have := u2.1
      exact ⟨_, e, u0, p, u1, fun i m => (u2.2 i).1 m, by simp only [Val.size, Nat.size_zero]; omega⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem drop_made : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] j (x : Wires G × Party G × ℕ × Finset (Party G)) w,
    Cost.both (held k β) (Cost.both seat (Cost.both cnt flags)) x w → Grown k j x.1 → j < 2 ^ 290 → x.2.1 ∉ x.1.fallen → x.2.2.1 = #(k.places x.2.1) →
    x.2.2.2 = x.1.fallen ∪ k.places x.2.1 → Ev E w (dropped k x.2.1 x.1) (held k β) g (2 ^ 20 + (nears k x.1.links x.2.1).length * (2 ^ 13 + π)) := by
  apply Exists.intro; refine ⟨fun E β π L j x w h g hj e₀ e₁ e₂ => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have K : Ev E w (x.1.pk x.2.1) (sized (2 ^ 17)) _ _ := evRead inferInstance Ev.wantCode
    have A : Ev E w (standing k x.1.pk x.1.fallen (x.1.pk x.2.1)) cnt _ _ := evRead inferInstance K
    have B : Ev E w (standing k x.1.pk x.1.fallen (x.1.pk x.2.1) - x.2.2.1) cnt _ _ := Ev.want
    have := evPut (g := standing k x.1.pk x.2.2.2) inferInstance K B fun y => by rw [e₂, e₁, standing_drop g.2.2.2 e₀]; congr
    have N : Ev E w (nears k x.1.links x.2.1) counters _ _ := evRead inferInstance Ev.wantCode
    have : Ev E w (fun i : ℕ => (x.1.links.map (shut k x.2.1))[i]?) (table (maybe (wl β))) _ _ := Ev.walk (fun d => table (maybe (wl β)) fun i : ℕ =>
      if i ∈ d then x.1.links[i]?.map (shut k x.2.1) else x.1.links[i]?) (N.as fun _ => id) (x := fun i : ℕ => x.1.links[i]?) inferInstance
      (fun _ p => by simpa using p) (fun d i _ _ u t q p => have : Has _ i u := ⟨q⟩
        (evPut (x := i) (Ev.soFar p) Ev.wantCode (Ev.caseOption (fun o => o.map (shut k x.2.1)) (o := x.1.links[i]?) inferInstance evNone
          fun z => ((shut_makes k).call (x := (x.2.1, z.a)) Ev.want).some) fun z => by by_cases e : z = i <;> simp [e]).as fun _ => id)
      fun _ p i => by
        have := p i; dsimp only at this ⊢; rw [List.getElem?_map]
        split_ifs at this with q; · exact this
        cases e : x.1.links[i]? <;> rw [e] at this; · exact this
        rwa [Option.map_some, shut, if_neg fun m => q (mem_numbers.2 ⟨_, e, _, (g.2.1 _ (List.mem_of_getElem? e)).2.2, by simpa [Kit.places] using m⟩)]
    apply Ev.le
    · apply evState; simp only [stateParts, dropped, ← e₂, List.length_map, ← shut.eq_1, mates_shut, nears_shut]; exact Ev.want
    · have : (nears k x.1.links x.2.1).length.size ≤ 290 := Nat.size_le.2 (by
        have := g.1; have := nears_le (k := k) (h := x.2.1) x.1.links; omega)
      have := Nat.mul_le_mul_left (nears k x.1.links x.2.1).length this
      simp only [Poly.pure, Nat.mul_add, Nat.mul_zero, Nat.zero_mul, Nat.one_mul, max_eq_right (show 1 ≤ _ from Nat.le_add_left ..)]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
