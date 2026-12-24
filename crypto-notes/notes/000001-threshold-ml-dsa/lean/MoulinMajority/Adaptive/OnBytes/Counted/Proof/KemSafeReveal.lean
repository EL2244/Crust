import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeAsk
/-! # A call of the source is opened -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
variable {G : Setup} {α γ : Type} {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' : Code} {j m m' n p β : ℕ}

/-- The owners and the items stay. -/
def Same (y y' : Safe G) : Prop := (y'.sources.map fun x => (x.owner, x.items)) = (y.sources.map fun x => (x.owner, x.items)) ∧
  y'.pairsOf = y.pairsOf ∧ y'.namesOf = y.namesOf
theorem Same.part {y y' : Safe G} (h : Same y y') (P) : part P y' = part P y := by
  have := congrArg (List.map fun x : Option (Party G) × List (ℕ ⊕ Bytes) => if P x.1 then 1 + x.2.length else 0) h.1
  rw [List.map_map, List.map_map] at this
  rw [Safes.part, Safes.part, h.2.1, h.2.2]; exact congrArg (·.sum + _ + _) this
def work (y : Safe G) (n : ℕ) : ℕ := y.sources[n]?.elim 0 fun x => 1 + x.items.length
theorem Same.work {y y' : Safe G} (h : Same y y') (n : ℕ) : work y' n = work y n := by
  have := congrArg (fun l => l[n]?.elim 0 fun x : Option (Party G) × List (ℕ ⊕ Bytes) => 1 + x.2.length) h.1
  simpa only [Safes.work, List.getElem?_map, Option.elim_map, comp_def] using this
theorem count_le {l : List (ℕ ⊕ Bytes)} (h : ∀ y ∈ l, 32 ≤ width y) : l.length * 32 ≤ (l.map width).sum := by
  simpa using List.card_nsmul_le_sum (l.map width) 32 (List.forall_mem_map.2 h)
theorem coin_made : Made 60 fun g => ∀ (G : Setup) [Fair G] E (h : Party G) coins (i : ℕ) u w, sentBy h coins u → cnt i w →
    Ev E (pair (pair (code h) u) w) (coins i) (sized 520) g 1200 := by
  apply Exists.intro; refine ⟨fun G _ E h coins i u w ⟨o, ho, e⟩ hw => ?_, ?_⟩
  · have : Has seat h (code h) := ⟨rfl, Adaptive.Code.seat_size h⟩
    have none {v} : Ev E v ([] : Bytes) (sized 520) (.num 1) 2 := ⟨_, _, rfl, sized_pack.2 ⟨rfl, by decide⟩, le_rfl⟩
    rw [e]
    refine Ev.le (Ev.caseOption (fun y : Option (Party G × Bytes) => (y.filter (·.1 = h)).elim [] fun x => x.2) (tget (Ev.soFar ho) (ev_snd hw)) none fun y =>
      (evIte (d := inferInstance) (x := y.a.2) (Ev.want (e := y.a.1 = h) (r := sized 2)) (fun _ => evCode) fun _ => none).as fun _ q => ?_) (by norm_num)
    simp only [Option.filter]; split_ifs at q ⊢ <;> simp_all
  · exact Sized.out.trans (by decide +kernel)
/-- The first bytes of the stream, from the items. -/
theorem head_made : Made 2400 fun g => ∀ (G : Setup) [Fair G] E (h : Party G) coins (x : Source G) u w, sentBy h coins u → listOf item x.items.reverse w →
    span x ≤ 2 ^ 25 → (∀ y ∈ x.items, 32 ≤ width y) →
    Ev E (pair (pair (code h) u) w) (x.items.flatMap (·.elim coins id)) headAt g (x.items.length * 2 ^ 18 + 2 ^ 9) := by
  apply Exists.intro; refine ⟨fun G _ E h coins x u w hu hw big few => ?_, ?_⟩
  · have l : x.items.length ≤ 2 ^ 20 := by have := count_le few; unfold span at big; omega
    have short (n) : (coins n).length ≤ 32 := by
      obtain ⟨o, ho, e⟩ := hu
      have := ho n
      rw [e]; rcases q : o n with _ | z <;> simp only [q, Option.filter] at this ⊢
      · simp
      · have := (sized_pack.1 this.2.2).2; split_ifs <;> simp <;> omega
    have A := (ev_snd (E := E) (v := pair (code h) u) (r := many item _) hw).revMap (f := (·.elim coins id)) (s := sized 520) fun z =>
      Ev.caseSum (·.elim coins id) (ev_snd z.ok) (fun i => evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) .snd) (k := 7)
        (coin_made.spec G E h coins i.a u _ hu i.ok) rfl) fun y => ev_snd y.ok
    rw [List.map_reverse, List.reverse_reverse, List.length_reverse] at A
    have := Nat.size_le.2 (l.trans_lt (by decide : 2 ^ 20 < 2 ^ 21))
    refine (A.comp fun _ q => Relay.heads_made.spec E _ _ _ q l (le_trans ?_ big)).le ?_
    · rw [List.length_flatten, List.map_map]
      exact List.sum_le_sum fun y _ => by cases y; exacts [short _, le_rfl]
    · generalize x.items.length.size = s at *
      have := Nat.mul_le_mul_left x.items.length (show 5 + (1 + max (1200 + 7 + 1) 1 + 13) + 1 + 3 + 1 + s + 23 ≤ 2 ^ 17 by omega)
      omega
  · exact Sized.out.trans (by decide +kernel)
/-- The view after the call number n is opened with the bytes a. -/
theorem seen_made : Made 300 fun g => ∀ (G : Setup) E β (y y' : Safe G) a n rest head u w₁ w₂ w₃ w₄, Seen y u → block a w₁ → cnt n w₂ → sized β rest w₃ →
    headAt head w₄ → y'.opened = y.opened ++ [(a, n, rest, head)] → n ∉ y.opened.map (·.2.1) →
    Ev E (pair u (tuple [w₁, w₂, w₃, w₄])) y' Seen g (2 * β + 4000) := by
  have : Sized (word (label "source")) 138 := ⟨by decide +kernel⟩
  apply Exists.intro; refine ⟨fun G E β y y' a n rest head u w₁ w₂ w₃ w₄ h h₁ h₂ h₃ h₄ e new => ?_, ?_⟩
  · have U : Ev E (pair u (tuple [w₁, w₂, w₃, w₄])) () (fun _ q => q = u) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have W : Ev E (pair u (tuple [w₁, w₂, w₃, w₄])) () (fun _ q => q = tuple [w₁, w₂, w₃, w₄]) .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have A := W.place (y := a) (r' := sized 514) 0 fun _ q => q ▸ h₁.1
    have N := W.place (y := n) (r' := cnt) 1 fun _ q => q ▸ h₂
    have T := U.place 0 fun _ q => q ▸ h.1.1.1
    have nd : (y'.opened.map (·.2.1)).Nodup := by
      rw [e, List.map_append]; exact List.nodup_append.2 ⟨h.2, by simp, fun _ q _ q' o => new (by simp at q'; exact q' ▸ o ▸ q)⟩
    have o : (asStore y').opened = (asStore y).opened ++ [(a, n)] := by simp [asStore, e]
    have T' := tput (f' := fun z => (asStore y').opened.lookup z) T A (Ev.caseOption (·.or (some n)) (tget T A) (ev_some N) fun z => Cost.evSome z.ok)
      (by simp [o, List.lookup_append]) fun z q => by simp [o, List.lookup_append, List.lookup_cons, beq_false_of_ne q]
    have K := tput (f' := Stored.known (asStore y') {}) (U.place 4 fun _ q => q ▸ h.1.2.2.2.2) (x := (3, n, label "source", rest))
      (evPair (c := .num 3) (m := 3) (a := 3) ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ (evPair N (evPair (Query.ev_label "source" (v := _))
        (W.place (y := rest) (r' := sized β) 2 fun _ q => q ▸ h₃))))
      (ev_some ((W.place (y := head) (r' := headAt) 3 fun _ q => q ▸ h₄).tag 1 (y := Sum.inr head) (r' := either stream headAt) fun _ q => ⟨rfl, q⟩))
      ((known_head (x := (a, n, rest, head)) (by simp [e]) nd rest).trans (if_pos rfl)) fun z q => by
        simp [Stored.known, asStore, e, List.lookup_append, List.lookup_cons, beq_false_of_ne q]
    refine (Adaptive.Code.ev_five T' (U.place 1 fun _ q => q ▸ h.1.2.1.1) (U.place 2 fun _ q => q ▸ h.1.2.2.1) (U.place 3 fun _ q => q ▸ h.1.2.2.2.1) K
      fun _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ => ⟨⟨⟨g₀, ?_⟩, ⟨g₁, h.1.2.1.2⟩, g₂, g₃, g₄⟩, nd⟩).le (by simp only [Nat.size_one]; omega)
    rw [o]; exact fun x q => (List.mem_append.1 q).elim (h.1.1.2 x) fun q => List.mem_singleton.1 q ▸ h₁.2
  · exact Sized.out.trans (by decide +kernel)
theorem opened_made : Made 8000 fun g => ∀ (G : Setup) [Fair G] E β j p (h : Party G) coins (y : Safe G) D n x a u w t t' z, β < 2 ^ 257 → sentBy h coins u →
    held β j p (y, D) w → cnt n t → source β x t' → block a z → y.sources[n]? = some x → x.coin = none →
    Ev E (pair (pair (pair (pair (pair (code h) u) w) t) t') z) { y with sources := y.sources.set n { x with coin := some a }
                                                                         opened := y.opened ++ [(a, n, encode x.rest, x.items.flatMap (·.elim coins id))] }
      (fun y' w' => held β j p (y', D) w' ∧ Same y y') g (x.items.length * 2 ^ 18 + 2 ^ 22 - 2 ^ 13 + 20 * β) := by
  apply Exists.intro; refine ⟨fun G _ E β j p h coins y D n x a u w t t' z small hu hw ht hx hz e none => ?_, ?_⟩
  · have g := hw.2.1
    have mem := List.mem_of_getElem? e
    have lt := (List.getElem?_eq_some_iff.1 e).1
    have H := (Ev.soFar (E := E) (v := pair (code h) u) (u := t) hw).inRound (s := t') |>.inRound (s := z)
    have N := (Ev.soFar (E := E) (v := pair (pair (code h) u) w) (u := t') ht).inRound (s := z)
    have Z := ev_snd (E := E) (v := pair (pair (pair (pair (code h) u) w) t) t') hz
    have Y : Ev E (pair (pair (pair (pair (pair (code h) u) w) t) t') z) x.hedge (hedged β) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 :=
      ⟨_, _, rfl, hx.2.1, le_rfl⟩
    have I : Ev E (pair (pair (pair (pair (pair (code h) u) w) t) t') z) x.items.reverse (listOf item) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 :=
      ⟨_, _, rfl, hx.2.2, le_rfl⟩
    have K := (⟨_, 7, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair (pair (pair (code h) u) w) t) t') z) () (fun _ q => q = pair (code h) u)
      (.comp .fst (.comp .fst (.comp .fst .fst))) 7).via I fun _ _ q q' => q ▸ head_made.spec G E h coins x u _ hu q' (g.items x mem).1 (g.items x mem).2
    have L : Ev E (pair (pair (pair (pair (pair (code h) u) w) t) t') z) (le 8 x.hedge.2) (sized 66) _ _ := evCode
    have C := MoulinMajority.Counted.Programs.Ev.encodeEight (B := β + 100) ((evCons (inferInstance : Ev E _ x.hedge.1 (sized β) _ _)
      (evCons L evNil)).as fun _ q => ⟨sized_le (by omega) q, by simp⟩) (by omega)
    have same : ((y.sources.set n { x with coin := some a }).map fun x => (x.owner, x.items)) = y.sources.map fun x => (x.owner, x.items) := by
      rw [List.map_set]; exact List.ext_getElem? fun i => by
        rw [List.getElem?_set]; split_ifs with q q'
        exacts [by subst q; simp [e], by simp at q'; omega, rfl]
    have own := callsOf_congr (l := y.sources) (l' := y.sources.set n { x with coin := some a })
      (by simpa only [List.map_map, comp_def] using congrArg (List.map Prod.fst) same)
    let y' : Safe G := { y with sources := y.sources.set n { x with coin := some a }
                                opened := y.opened ++ [(a, n, encode x.rest, x.items.flatMap (·.elim coins id))] }
    refine ((ev_view (ev_put 9 (ev_begin (y', D) H) (tput (f' := fun i : ℕ => (y.sources.set n { x with coin := some a })[i]?) (get9 H) N
      (ev_some (x := { x with coin := some a }) (r := source β) ((evBoth (ev_some Z) (evBoth Y I)).as fun _ => id)) (by simp [lt]) fun i q => by simp [q.symm]))
      ((H.comp (c' := .fst) (m' := 1) (e' := y) (r' := Seen) fun _ q => ⟨_, _, rfl, q.1, le_rfl⟩).via (Z.two (N.two (C.two (K.two Adaptive.Code.evEnd))))
        (by rintro _ _ q ⟨_, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, rfl⟩
            refine seen_made.spec G E _ y _ a n _ _ _ _ _ _ _ q q₁ q₂ q₃ q₄ rfl fun o => ?_
            obtain ⟨x', q, rfl⟩ := List.mem_map.1 o
            obtain ⟨_, q, o'⟩ := g.opened x' q
            exact o' (Option.some.inj (e.symm.trans q) ▸ none)))
      ⟨g.cap, g.lens, by simpa [y'] using g.hedge, fun x' o => ?_, fun x' o => ?_, fun x' o => ?_⟩ ((Same.part (y := y) (y' := y') ⟨same, rfl, rfl⟩ _).trans_le hw.2.2.1)
      fun i o _ => ?_).as fun _ q => ⟨q, same, rfl, rfl⟩).le (by norm_num [wd_eq, size_lit]; omega)
    · exact (List.mem_or_eq_of_mem_set o).elim (g.items x') fun o => o ▸ g.items x mem
    · simp only [y', List.getLast?_eq_getElem?, List.length_set, List.getElem?_set, Option.mem_def] at o
      split_ifs at o with q q'
      · cases o; exact g.last x (by rw [List.getLast?_eq_getElem?, ← q]; exact e)
      · exact g.last x' (by rw [List.getLast?_eq_getElem?]; exact o)
    · by_cases q : x'.2.1 = n
      · exact ⟨{ x with coin := some a }, by simp [y', q, lt], by simp⟩
      · obtain ⟨x₁, o, o'⟩ := g.opened x' ((List.mem_append.1 o).resolve_right fun o => q (by rw [List.mem_singleton.1 o]))
        exact ⟨x₁, by simpa [y', Ne.symm q] using o, o'⟩
    · unfold slot; split <;> first | exact id | exact absurd (by decide) o | simp only [y', List.length_set, own, imp_self]
  · exact Sized.out.trans (by decide +kernel)
theorem reveal_made : Made 9000 fun g => ∀ (G : Setup) [Fair G] E [Flips E] δ β φ j p (h : Party G) coins (y : Safe G) D n u w a, β < 2 ^ 257 → sentBy h coins u →
    held β j p (y, D) w → cnt n a → Cost.Ex E δ (low β G φ true) (pair (pair (pair (code h) u) w) a) (y.reveal coins n)
      (fun y' w' => held β j p (y', D) w' ∧ Same y y') g (work y n * (2 ^ 22 + 20 * β) + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun G _ E _ δ β φ j p h coins y D n u w a small hu hw ha => ?_, ?_⟩
  · have H : Ev E (pair (pair (pair (code h) u) w) a) (y, D) (held β j p) _ _ := Ev.soFar hw
    have stay {v c m} (q : Ev E v (y, D) (held β j p) c m) := exPure (δ := δ) (J := low β G φ true) (a := y)
      (r := fun y' w' => held β j p (y', D) w' ∧ Same y y') (q.as fun _ q => ⟨q, rfl, rfl, rfl⟩)
    apply exLe
    · apply Ex.caseOption (r := fun x w => source β x w ∧ y.sources[n]? = some x) (n'' := work y n * (2 ^ 22 + 20 * β))
        (fun o : Option (Source G) => (o.filter (·.coin = none)).elim (pure y) _) ((tget (get9 H) (ev_snd ha)).as fun _ q => by
          cases e : y.sources[n]? <;> rw [e] at q; exacts [q, ⟨q.1, q.2, rfl⟩]) (stay H)
      rintro ⟨x, t, hx, e⟩
      have X : Ev E (pair (pair (pair (pair (code h) u) w) a) t) x.coin (maybe block) (.comp .fst .snd) 3 := ⟨_, _, rfl, hx.1, le_rfl⟩
      apply exLe
      · rw [Option.filter_some, apply_ite (Option.elim · _ _)]
        exact exIte ((inferInstance : Ev E _ (x.coin = none) _ _ _).test (by simp)) (fun o => exMap (exFresh 64) fun z =>
          opened_made.spec G E β j p h coins y D n x z.a u w a t z.w small hu hw ha hx z.ok e (by simpa using o)) fun _ => stay H.inRound
      · simp only [work, e, Option.elim_some, Nat.add_mul, Nat.mul_add]; norm_num [wd_eq, size_lit]; omega
    · omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
