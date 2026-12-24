import Refine.GlazeSamples.Statement.SetupJoins
import Refine.GlazeSamples.Proof.Setup.Desk
import Refine.GlazeLasting.Proof.Setup.Closes
/-! # Whole parts are cut whole, and the replies of the coordinator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup.Meets
open Rust Classical Finset
open Common (Bytes)
open _root_.Moulin (P)
open _root_.Refine.MoulinUnaided _root_.Refine.MoulinUnaided.Wire
open GlazeLasting (ZQ need packZ unpackZ packZ_length)
open GlazeLasting.Setup (Ask Desk Grows addAt addAt_length each each_at each_get need_ok' partner partner_lt partner_ne proves)

theorem span_at {round a b i} {y x post : Bytes} (w : Whole round a b x) (le : i ≤ y.length) (e : y.drop i = x ++ post) :
    ∃ s, Shape.span round a b y i = some (s, i + x.length) := by
  have l := congrArg List.length e
  rw [List.length_drop, List.length_append] at l
  unfold Whole at w
  unfold Shape.span
  by_cases c : round = proves (Grows a b)
  · rw [if_pos c] at w ⊢
    rw [e, List.take_append_of_le_length (by omega)]
    exact ⟨_, by dsimp only; rw [if_pos (by omega)]; congr 2; omega⟩
  · rw [if_neg c] at w ⊢
    exact ⟨_, by dsimp only; rw [if_pos (by omega)]; congr 2; omega⟩
theorem span_whole {round a b i s e} {y : Bytes} (h : Shape.span round a b y i = some (s, e)) : Whole round a b ((y.take e).drop i) := by
  unfold Shape.span at h
  unfold Whole
  dsimp only at h
  split_ifs at h with c q q <;> cases h <;> dsimp only at q
  · rw [if_pos c, List.drop_take, List.take_take, min_eq_left (by omega), List.length_take, List.length_drop]; omega
  · rw [if_neg c, List.length_drop, List.length_take]; omega
theorem flat_succ (f : ℕ → Bytes) (n : ℕ) : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by simp [List.range_succ]
theorem drop_more {y x post : Bytes} {c : ℕ} (le : c ≤ y.length) (e : y.drop c = x ++ post) : c + x.length ≤ y.length ∧ y.drop (c + x.length) = post := by
  have l := congrArg List.length e
  rw [List.length_drop, List.length_append] at l
  exact ⟨by omega, by rw [← List.drop_drop, e, List.drop_left]⟩
theorem spans_flat {round own c} {y : Bytes} (f : ℕ → Bytes) (le : c ≤ y.length) : ∀ n post, (∀ k < n, Whole round (partner own k) own (f k)) →
    y.drop c = (List.range n).flatMap f ++ post → ∃ s, (List.range n).foldlM (init := (([] : List (ℕ × ℕ)), c)) (fun (s, i) k =>
      (Shape.span round (partner own k) own y i).map fun x => (s ++ [x], x.2)) = some (s, c + ((List.range n).flatMap f).length)
  | 0, _, _, _ => ⟨_, rfl⟩
  | n + 1, post, w, e => by
    rw [flat_succ, List.append_assoc] at e
    obtain ⟨s, es⟩ := spans_flat f le n _ (fun k hk => w k (by omega)) e
    obtain ⟨l, d⟩ := drop_more le e
    obtain ⟨t, et⟩ := span_at (w n (by omega)) l d
    rw [flat_succ, List.range_succ (n := n), List.foldlM_append, es, List.length_append, ← Nat.add_assoc]
    exact ⟨_, by simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, et, Option.map_some]; rfl⟩
theorem cuts_sums (d : Desk) (i c y) : ∀ m ≤ d.ask.N - 1, ∃ s, cuts d i c y m = some (s, c + ∑ k ∈ range m, d.part i (partner i k))
  | 0, _ => ⟨_, rfl⟩
  | m + 1, h => by
    obtain ⟨s, e⟩ := cuts_sums d i c y m (by omega)
    exact ⟨_, by rw [Board.cuts_succ, e, Option.bind_some, if_pos (by omega), sum_range_succ, ← Nat.add_assoc]; rfl⟩
theorem cuts_flat (d : Desk) (i c) {y : Bytes} (f : ℕ → Bytes) {b} (hb : b = c + ∑ k ∈ range (d.ask.N - 1), d.part i (partner i k)) (le : b ≤ y.length) :
    ∀ n post, (∀ k < n, Whole d.round i (partner i k) (f k)) → y.drop b = (List.range n).flatMap f ++ post →
    ∃ s, cuts d i c y (d.ask.N - 1 + n) = some (s, b + ((List.range n).flatMap f).length)
  | 0, _, _, _ => hb ▸ cuts_sums d i c y _ le_rfl
  | n + 1, post, w, e => by
    rw [flat_succ, List.append_assoc] at e
    obtain ⟨s, es⟩ := cuts_flat d i c f hb le n _ (fun k hk => w k (by omega)) e
    obtain ⟨l, q⟩ := drop_more le e
    obtain ⟨t, et⟩ := span_at (w n (by omega)) l q
    exact ⟨_, by rw [← Nat.add_assoc, Board.cuts_succ, es, Option.bind_some, if_neg (by omega), Nat.add_sub_cancel_left, et, flat_succ, List.length_append, ← Nat.add_assoc]; rfl⟩
/-- A head of the due length, and whole parts after it. -/
theorem cut_of (d : Desk) (i c) (head : Bytes) (f : ℕ → Bytes) (hb : head.length = c + ∑ k ∈ range (d.ask.N - 1), d.part i (partner i k))
    (w : ∀ k < d.ask.N - 1, Whole d.round i (partner i k) (f k)) : Cut d i c (head ++ (List.range (d.ask.N - 1)).flatMap f) := by
  obtain ⟨s, e⟩ := cuts_flat d i c (y := head ++ (List.range (d.ask.N - 1)).flatMap f) f hb (by simp) _ [] w (by simp)
  exact ⟨s, by rw [two_mul, e, List.length_append]⟩
theorem cuts_links {d : Desk} {i c y} : ∀ k s x, cuts d i c y k = some (s, x) → s.length = k ∧ ∀ m < k, d.ask.N - 1 ≤ m →
    Whole d.round i (partner i (m - (d.ask.N - 1))) ((y.take (s ++ [x])[m + 1]!).drop s[m]!)
  | 0, s, x, h => by cases h; exact ⟨rfl, nofun⟩
  | k + 1, s, x, h => by
    rw [Board.cuts_succ] at h
    obtain ⟨⟨s₀, x₀⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, r⟩ := cuts_links k s₀ x₀ e
    obtain ⟨x', e', h⟩ := Option.map_eq_some_iff.1 h
    cases h
    refine ⟨by simp [l], fun m hm ge => ?_⟩
    by_cases c : m = k
    · subst c
      rw [if_neg (by omega)] at e'
      obtain ⟨⟨u, v⟩, e'', rfl⟩ := Option.map_eq_some_iff.1 e'
      rw [show (s₀ ++ [x₀] ++ [v])[m + 1]! = v by simp [← l], show (s₀ ++ [x₀])[m]! = x₀ by simp [← l]]
      exact span_whole e''
    · have := r m (by omega) ge
      rwa [show (s₀ ++ [x₀] ++ [x])[m + 1]! = (s₀ ++ [x₀])[m + 1]! by
          simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left (by simp; omega)],
        show (s₀ ++ [x₀])[m]! = s₀[m]! by simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]]
theorem erase_flat (f : ℕ → Bytes) {h} (e : f h = []) : ∀ l : List ℕ, (l.erase h).flatMap f = l.flatMap f
  | [] => rfl
  | a :: l => by
    rw [List.erase_cons]
    split
    · next c => rw [List.flatMap_cons, beq_iff_eq.1 c, e, List.nil_append]
    · rw [List.flatMap_cons, List.flatMap_cons, erase_flat f e l]
theorem flatten_partner {a : Ask} {l : List Bytes} {h} (hl : l.length = a.N) (hh : h < a.N) (e : l[h]! = []) :
    l.flatten = (List.range (a.N - 1)).flatMap fun k => l[partner h k]! := by
  have one : l = (List.range a.N).map (l[·]!) := List.ext_getElem (by simp [hl]) fun i h1 _ => by simp [h1]
  have two := erase_flat (l[·]!) e (List.range a.N)
  rw [show (List.range a.N).erase h = a.others h from rfl, GlazeLasting.Setup.others_eq hh, List.flatMap_map] at two
  rw [two, List.flatMap_def, ← one]

theorem replies : Replies := by
  refine fun ε ω O En => ⟨fun a round ch => ⟨by simp [opened, Desk.opened], by simp [opened, Desk.opened], by simp [opened, Desk.opened], fun h hh => ?_⟩,
    fun d i y d' F e => ?_, fun d g x F eg all e h hh => ?_⟩
  · replace hh : h < a.N := hh
    simp only [opened, Desk.opened]
    rw [getElem!_pos (List.map _ _) h (by simpa using hh), getElem!_pos (List.replicate _ _) h (by simpa using hh), getElem!_pos (List.replicate _ _) h (by simpa using hh)]
    refine ⟨by split <;> simp [*], by split <;> simp [*], by simp, fun i hi => ?_⟩
    rw [List.getElem_replicate, getElem!_pos (List.replicate _ _) i (by simpa using hi)]
    simp
  · unfold take at e
    cases eg : d.gather with
    | none => simp [eg] at e
    | some g =>
    simp only [eg] at e
    obtain ⟨hi, e⟩ := need_ok' e
    generalize len (g.fields.flatMap (·.sent g.parties i)) = c at *
    cases ez : cuts d i c y (2 * (d.ask.N - 1)) with
    | none => rw [ez] at e; cases e
    | some z =>
    obtain ⟨s, last⟩ := z
    simp only [ez] at e
    obtain ⟨ly, e⟩ := need_ok' e
    obtain ⟨fit, e⟩ := need_ok' e
    obtain ⟨-, e⟩ := need_ok' e
    obtain ⟨-, e⟩ := need_ok' e
    obtain ⟨-, e⟩ := need_ok' e
    cases et : g.take i (y.take c) with
    | error _ => rw [et] at e; cases e
    | ok g' =>
    rw [et] at e
    cases e
    have came : g'.came = Function.update g.came i (some (y.take c)) ∧ g.came i = none := by
      unfold Gather.take check at et
      split at et
      · next q => cases et; exact ⟨rfl, by simpa using (List.mem_filter.1 q.1).2⟩
      · cases et
    have links := (cuts_links _ _ _ ez).2
    let x (k : ℕ) := (y.take (s ++ [last])[k + 1]!).drop s[k]!
    obtain ⟨l1, l2, l3, F⟩ := F
    let f1 (k : ℕ) (v : List Glaze.F) := List.zipWith (· + ·) v (readMod P (x k))
    let f2 (k : ℕ) (v : List ZQ) := addAt v (d.ask.dealtBy i) ((unpackZ (if x k = [] then 0 else (d.ask.dealtBy i).length) (x k)).getD [])
    let f3 (k : ℕ) (v : List Bytes) := v.set i (x (d.ask.N - 1 + k))
    refine ⟨?_, ?_, (each_get (i := i) f3 l3 _ le_rfl).1, fun h hh => ⟨?_, ?_, ?_⟩⟩
    · dsimp only; split; exacts [(each_get (i := i) f1 l1 _ le_rfl).1, l1]
    · dsimp only; split; exacts [l2, (each_get (i := i) f2 l2 _ le_rfl).1]
    · dsimp only
      split
      · next r =>
        refine each_at f1 l1 hi (fun h (v : List Glaze.F) => v.length = d.ask.handed h) (by rw [(F i hi).1, if_pos r]) (fun k hk => ?_) h hh
        have := fit k hk
        rw [if_pos r] at this
        simp only [f1]
        rw [List.length_zipWith, (pack_read count_P this).1, (F _ (partner_lt hk)).1, if_pos r, min_self]
      · next r => rw [(F h hh).1, if_neg r]
    · dsimp only
      by_cases r : d.round = 10
      · rw [if_pos r]; exact (F h hh).2.1
      · rw [if_neg r]
        exact each_at f2 l2 hi (fun _ (v : List ZQ) => v.length = if d.round = 11 then d.ask.sums else 0) (F i hi).2.1
          (fun k hk => by simp only [f2]; rw [addAt_length]; exact (F _ (partner_lt hk)).2.1) h hh
    · refine each_at f3 l3 hi (fun h (v : List Bytes) => v.length = d.ask.N ∧ ∀ j < d.ask.N,
        if j ≠ h ∧ ∃ g ∈ some g', g.came j ≠ none then Whole d.round j h v[j]! else v[j]! = []) ⟨(F i hi).2.2.1, fun j hj => ?_⟩ (fun k hk => ⟨?_, fun j hj => ?_⟩) h hh
      · have := (F i hi).2.2.2 j hj
        rw [eg] at this
        refine (if_congr (and_congr_right fun ne => ?_) rfl rfl).mp this
        simp [came.1, Function.update_of_ne ne]
      · simp only [f3]; rw [List.length_set]; exact (F _ (partner_lt hk)).2.2.1
      · obtain ⟨-, -, q1, q2⟩ := F _ (partner_lt hk)
        simp only [f3]
        by_cases e : j = i
        · rw [e, getElem!_pos (List.set _ _ _) i (by rw [List.length_set, q1]; exact hi), List.getElem_set_self, if_pos ⟨(partner_ne i k).symm, g', rfl, by simp [came.1]⟩]
          have := links (d.ask.N - 1 + k) (by omega) (by omega)
          rwa [Nat.add_sub_cancel_left] at this
        · have := q2 j hj
          rw [eg] at this
          rw [show (List.set _ i _)[j]! = (d.links[partner i k]!)[j]! by simp [List.getElem!_eq_getElem?_getD, Ne.symm e]]
          refine (if_congr (and_congr_right fun _ => ?_) rfl rfl).mp this
          simp [came.1, Function.update_of_ne e]
  · unfold close at e
    simp only [eg] at e
    obtain ⟨-, e⟩ := need_ok' e
    obtain ⟨-, -, -, F⟩ := F
    obtain ⟨f1, f2, f3, f4⟩ := F h hh
    have own := f4 h hh
    rw [if_neg (by simp)] at own
    have : x.1.1 = (List.range d.ask.N).map fun h => g.reply (En.handOut d.ask.N g.products) O h ++ packMod d.small[h]! ++ packZ d.large[h]! ++ d.links[h]!.flatten := by
      cases e; split <;> rfl
    rw [this, getElem!_pos (List.map _ _) h (by simpa using hh), List.getElem_map, List.getElem_range, flatten_partner f3 hh own]
    generalize g.reply _ O h = R
    have l : (R ++ packMod d.small[h]! ++ packZ d.large[h]!).length = R.length + d.ask.summed d.round h := by
      simp only [List.length_append, GlazeLasting.Setup.packMod_length, packZ_length, f1, f2, Ask.summed]
      split_ifs <;> omega
    generalize R ++ packMod d.small[h]! ++ packZ d.large[h]! = head at l
    obtain ⟨s, es⟩ := spans_flat (round := d.round) (own := h) (c := head.length) (y := head ++ (List.range (d.ask.N - 1)).flatMap fun k => (d.links[h]!)[partner h k]!) (fun k => (d.links[h]!)[partner h k]!) (by simp) (d.ask.N - 1) []
      (fun k hk => by have := f4 (partner h k) (partner_lt hk); rwa [if_pos ⟨partner_ne h k, g, eg, all _ (partner_lt hk)⟩] at this) (by simp)
    exact ⟨s, by rw [← l, List.length_append]; exact es⟩

end Refine.GlazeSamples.Setup.Meets
