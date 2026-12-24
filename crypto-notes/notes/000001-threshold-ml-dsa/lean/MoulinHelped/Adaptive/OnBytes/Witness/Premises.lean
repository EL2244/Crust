import MoulinHelped.Adaptive.OnBytes.Witness.Falls
/-! # The premises are met at 128 hosts with two places each -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Witness (corrupt_at)
open MoulinHelped.ByteMove.Wit (plainKem plain_fail plain_clash)
set_option exponentiation.threshold 300

theorem host_val (j : Party twice) : (twiceKit.host j).val = j.val % 128 := rfl
theorem mem_members {ρ : ℕ} {j : Party twice} : j ∈ twice.members ρ ↔ j.val / 128 = ρ := mem_filter.trans (and_iff_right (mem_univ _))
theorem lt256 (j : Party twice) : j.val < 256 := j.2
theorem twice_f (ρ : ℕ) : twice.f ρ = 63 := rfl
/-- The places of the hosts in S. -/
def placesOf (S : Finset (Party twice)) : Finset (Party twice) := {j | twiceKit.host j ∈ S}
theorem card_places {ρ : ℕ} (hρ : ρ < 2) {S : Finset (Party twice)} (h : ∀ j ∈ S, j.val < 128) : #(twice.members ρ ∩ placesOf S) = #S := by
  refine card_bij (fun j _ => twiceKit.host j) (fun j m => (mem_filter.1 (mem_inter.1 m).2).2) (fun i mi j mj e => Fin.ext ?_) fun j m => ?_
  · have a := mem_members.1 (mem_inter.1 mi).1; have b := mem_members.1 (mem_inter.1 mj).1
    have c : i.val % 128 = j.val % 128 := congrArg Fin.val e
    omega
  · have := h j m
    have e : twiceKit.host (⟨128 * ρ + j.val, show _ < 256 by omega⟩ : Party twice) = j := Fin.ext (by rw [host_val]; show (128 * ρ + j.val) % 128 = _; omega)
    exact ⟨_, mem_inter.2 ⟨mem_members.2 (by show (128 * ρ + j.val) / 128 = ρ; omega), mem_filter.2 ⟨mem_univ _, e.symm ▸ m⟩⟩, e⟩
theorem card_hosts : #{j : Party twice | j.val < 128} = 128 := Fin.card_filter_val_lt.trans (by decide)
theorem card_members {ρ : ℕ} (hρ : ρ < 2) : #(twice.members ρ) = 128 := by
  rw [← card_hosts, ← card_places hρ fun j m => (mem_filter.1 m).2]
  refine congrArg card (inter_eq_left.2 fun j _ => ?_).symm
  simp only [placesOf, mem_filter, mem_univ, true_and, host_val]
  omega
theorem members_empty {ρ : ℕ} (hρ : ¬ ρ < 2) : twice.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => by
  have := mem_members.1 m; have := lt256 j; omega
theorem twice_fit : twice.Fit := by
  refine ⟨fun j => ⟨Nat.le_add_left .., show j.val % 128 + 1 ≤ 128 by omega⟩, fun ρ => ⟨fun a ma b mb h => ?_, ?_, ?_⟩⟩
  · have := mem_members.1 ma; have := mem_members.1 mb; have : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1
    omega
  · rw [corrupt_at]; simp
  · by_cases h : ρ < 2
    · exact .inr ⟨⟨show 1 ≤ 63 by decide, show 63 < 128 by decide⟩, show max 128 (2 * 63 + 1) ≤ _ by rw [card_members h]; decide, rfl⟩
    · exact .inl (members_empty h)
theorem twice_ok : twiceKit.Ok := ⟨twice_fit, fun j => by
    rw [card_members (ρ := twice.committee j) (show j.val / 128 < 2 by have := lt256 j; omega)]; show j.val % 128 + 1 ≤ 128; omega,
  fun j => Fin.ext (Nat.mod_mod ..), fun y m => by
    show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]⟩
theorem card_pairs : #twiceKit.pairs = 2 ^ 14 := by
  have : twiceKit.pairs = ({j : Party twice | j.val < 128} : Finset _) ×ˢ ({j : Party twice | j.val < 128} : Finset _) := by
    ext p; simp [twiceKit]
  rw [this, card_product, card_hosts]; norm_num
theorem bears_iff {S : Finset (Party twice)} (h : ∀ j ∈ S, j.val < 128) : twice.Bears (placesOf S) ↔ #S ≤ 63 :=
  ⟨fun b => card_places (ρ := 0) (by decide) h ▸ twice_f 0 ▸ b 0, fun c ρ => by
    rw [twice_f]
    by_cases u : ρ < 2
    · rwa [card_places u h]
    · simp [members_empty u]⟩
theorem places_insert (S : Finset (Party twice)) (h : Party twice) : placesOf S ∪ twiceKit.places h = placesOf (insert h S) := by
  ext j; simp only [placesOf, mem_union, mem_filter, mem_univ, true_and, mem_places, mem_insert]; tauto
theorem own_host {h : Party twice} (u : h.val < 128) : twiceKit.host h = h := Fin.ext (Nat.mod_eq_of_lt u)

variable {G : Setup}
theorem fallAll_cons (j : Party G) (l : List (Party G)) :
    fallAll (j :: l) = .ask (.fall j) fun r => fallAll l >>= fun rs => pure (r.isSome :: rs) := by
  rw [fallAll, List.mapM_cons]; rfl
theorem falls_calls (c : ByteMove G → Bool) (n : ℕ) (hc : ∀ j, (c (.fall j)).toNat ≤ n) : ∀ l : List (Party G), Law.Calls c (fallAll l) (l.length * n)
  | [] => trivial
  | j :: l => by
    rw [fallAll_cons]
    exact ⟨by have := hc j; simp [Nat.succ_mul]; omega, fun _ => Law.calls_mono (Law.calls_map.2 (falls_calls c n hc l)) (by have := hc j; simp [Nat.succ_mul]; omega)⟩
theorem serve_falls : ∀ (l : List (Party twice)) (x : Party twice) (S : Finset (Party twice)) (s : St twiceKit), (l ++ [x]).Nodup → (∀ h ∈ l ++ [x], h.val < 128 ∧ h ∉ S) →
    (∀ h ∈ S, h.val < 128) → #S + l.length = 63 → Agree s → s.safe.sources = [] → s.wire.fallen = placesOf S →
    ∃ s' : St twiceKit, (fallAll (l ++ [x])).serve (Γ twiceKit).host s = .ret (List.replicate l.length true ++ [false], s') ∧
      s'.wire.fallen = placesOf (S ∪ l.toFinset) ∧ Agree s'
  | [], x, S, s, _, u, v, c, a, _, e => by
    have ⟨u1, u2⟩ := u x List.mem_cons_self
    have no : ¬ twice.Bears (s.wire.fallen ∪ twiceKit.places x) := by
      rw [e, places_insert, bears_iff (fun j m => (mem_insert.1 m).elim (· ▸ u1) (v j)), card_insert_of_notMem u2]; simp at c; omega
    have h : (Γ twiceKit).host (.fall x) s = .ret (none, s) := by
      rw [host_serve, show Wires.answer twiceKit (.fall x) s.1.1 = _ from fall_no _ s.1.1 x (by tauto)]; rfl
    refine ⟨s, ?_, by simpa using e, a⟩
    rw [List.nil_append, fallAll_cons, Prog.serve, h]; rfl
  | j :: l, x, S, s, n, u, v, c, a, z, e => by
    have ⟨u1, u2⟩ := u j List.mem_cons_self
    have v' : ∀ h ∈ insert j S, h.val < 128 := fun i m => (mem_insert.1 m).elim (· ▸ u1) (v i)
    have c' : #(insert j S) + l.length = 63 := by rw [card_insert_of_notMem u2]; simp at c; omega
    have h := host_fall twiceKit s j a (by rw [z]; rfl) (own_host u1) (fun m => u2 (by rw [e] at m; exact own_host u1 ▸ (mem_filter.1 m).2))
      (by rw [e, places_insert, bears_iff v']; omega)
    obtain ⟨s', r, f, a'⟩ := serve_falls l x (insert j S) (fellAll s j) (List.nodup_cons.1 n).2 (fun i m => ⟨(u i (List.mem_cons_of_mem _ m)).1, fun w =>
      (mem_insert.1 w).elim (fun q => (List.nodup_cons.1 n).1 (q ▸ m)) (u i (List.mem_cons_of_mem _ m)).2⟩) v' c' (agree_fell a (own_host u1)) z
      (show s.wire.fallen ∪ _ = _ by rw [e, places_insert])
    refine ⟨s', ?_, f.trans (by rw [List.toFinset_cons, insert_union, union_insert]), a'⟩
    rw [List.cons_append, fallAll_cons, Prog.serve, h]
    show Prog.serve _ (fallAll (l ++ [x]) >>= _) (fellAll s j) = _
    rw [serve_bind_, r]; rfl
theorem first_state {k : Kit G} {g pk} {s : St k} (h : (pk, s) ∈ (fixed g (raise ((Γ k).first ()))).support) :
    s.wire.fallen = ∅ ∧ s.steps = .init ∧ s.safe.sources = [] := by
  have e : fixed g (raise ((Γ k).first ())) = (unif (Party G → Dig)).bind fun x => PMF.pure ((fun h => (k.K.gen (x h)).1),
      ((({ pk := fun h => (k.K.gen (x h)).1 }, (), .init), {}, { seeds := x }) : St k)) := rfl
  rw [e] at h
  obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  cases (PMF.mem_support_pure_iff _ _).1 h
  exact ⟨rfl, rfl, rfl⟩
theorem premises : Premises := by
  refine ⟨card_pairs, ?_, fun l o n len u => ⟨fun q hq M hM => ⟨twice_ok, ⟨twice_fit, le_rfl, le_rfl, le_rfl, ?_⟩, hq, fun _ => ?_, fun _ => ?_⟩, fun g pk s h => ?_⟩⟩
  · have c := plain_clash
    show ((#twiceKit.pairs : ℝ) * (2 ^ 23 : ℕ)) * plainKem.fail + ((#twiceKit.pairs : ℝ) * (2 ^ 23 : ℕ)) ^ 2 * plainKem.clash ≤ _
    rw [card_pairs, plain_fail, mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left c (by positivity)).trans (by norm_num)
  · have a : (univ.sup fun h => #(twiceKit.places h)) ≤ 256 := Finset.sup_le fun h _ => (card_le_univ _).trans (Fintype.card_fin _).le
    have b := (mem_Icc.1 hM).2
    unfold moves
    exact (Nat.mul_le_mul (Nat.add_le_add_left a _) (Nat.add_le_add_right b 2)).trans (by norm_num)
  · exact Law.calls_map.2 (Law.calls_mono (falls_calls _ 0 (fun _ => le_rfl) l) (by omega))
  · exact Law.calls_map.2 (Law.calls_mono (falls_calls _ 1 (fun _ => le_rfl) l) (by have := (mem_Icc.1 hM).1; omega))
  · obtain ⟨h1, h2, h3⟩ := first_state h
    obtain ⟨l', x, rfl⟩ : ∃ l' x, l = l' ++ [x] := ⟨l.dropLast, l.getLast (by rintro rfl; cases len), (List.dropLast_append_getLast _).symm⟩
    have len' : l'.length = 63 := by simpa using len
    obtain ⟨s', r, f, a⟩ := serve_falls l' x ∅ s n (fun i m => ⟨u i m, notMem_empty _⟩) (by simp) (by simpa using len')
      ⟨by rw [h1, h2]; rfl, by simp [h1]⟩ h3 (by rw [h1]; ext j; simp [placesOf])
    refine ⟨s', by rw [r, len']; rfl, ?_, a.1⟩
    have v : ∀ j ∈ ∅ ∪ l'.toFinset, j.val < 128 := fun j m => u j (List.mem_append_left _ (by simpa using m))
    have c : #(∅ ∪ l'.toFinset) = 63 := by rw [empty_union, List.toFinset_card_of_nodup (List.nodup_append.1 n).1, len']
    have e : placesOf (∅ ∪ l'.toFinset) = twice.members 0 ∩ placesOf (∅ ∪ l'.toFinset) ∪ twice.members 1 ∩ placesOf (∅ ∪ l'.toFinset) := by
      rw [← union_inter_distrib_right]
      exact (inter_eq_right.2 fun j _ => by have := lt256 j; simp only [mem_union, mem_members]; omega).symm
    rw [f, e, card_union_of_disjoint (disjoint_left.2 fun j a b => by
      have := mem_members.1 (mem_inter.1 a).1; have := mem_members.1 (mem_inter.1 b).1; omega), card_places (by decide) v, card_places (by decide) v, c]
end MoulinHelped.Adaptive.OnBytes.Witness
