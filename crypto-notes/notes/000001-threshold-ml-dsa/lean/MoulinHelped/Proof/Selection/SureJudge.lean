import MoulinMajority.Proof.AlgFit
import MoulinHelped.Model.Selection
import MoulinHelped.Proof.AlgSeats
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup}

theorem curve_apply (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : curve f c e k = curve f (fun i => c i k) e := by
  simp only [curve, Finset.sum_apply, Pi.smul_apply]

theorem curve_congr {f : ℕ} {c c' : ℕ → Twin} (h : ∀ k ≤ f, c k = c' k) (e : ℕ) : curve f c e = curve f c' e :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem misfitValue_some {ρ : ℕ} {x : Party G → Vals} {s : List (Party G)} {v : Party G → Twin}
    (h : misfitValue ρ x s = some v) : ∃ k, v = fun i => x i k := by
  unfold misfitValue at h
  split_ifs at h with hk
  exact ⟨_, (Option.some.inj h).symm⟩

theorem disjoint_of_mem {α : Type} {l : List (Finset α)} (h : l.Pairwise Disjoint) {a b : Finset α} (ha : a ∈ l)
    (hb : b ∈ l) (hne : a ≠ b) : Disjoint a b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · subst ha; exact h.1 b hb
    · subst hb; exact (h.1 a ha).symm
    · exact ih h.2 ha hb

theorem liars_le {M : Finset (Party G)} {named : List (Party G)} {X : List (Finset (Party G))} {Y : List (Party G)}
    (hn : ∀ i ∈ named, i ∈ M) (hnd : named.Nodup) (hX : X.Pairwise Disjoint)
    (hXM : ∀ e ∈ X, ¬ Disjoint e M ∧ Disjoint e named.toFinset) (hY : Y.Nodup)
    (hYn : ∀ i ∈ Y, i ∉ named ∧ ∀ e ∈ X, i ∉ e) :
    (Y.filter (· ∈ M)).length + named.length + X.length ≤ #M := by
  rcases isEmpty_or_nonempty (Party G) with hE | hE
  · have hX0 : X = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he =>
      (hXM e he).1 (Finset.disjoint_left.mpr fun {i} _ => (IsEmpty.false i).elim)
    have hY0 : Y = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ => (IsEmpty.false i).elim
    have hn0 : named = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ => (IsEmpty.false i).elim
    subst hX0 hY0 hn0; simp
  have hpick : ∀ e ∈ X, ∃ i, i ∈ e ∧ i ∈ M := fun e he => by
    obtain ⟨i, hi1, hi2⟩ := not_disjoint_iff.mp (hXM e he).1; exact ⟨i, hi1, hi2⟩
  choose! g hg using hpick
  have hXnd : X.Nodup := hX.imp_of_mem fun {a b} ha _ hab h => by
    subst h; exact (Finset.disjoint_left.mp hab) (hg a ha).1 (hg a ha).1
  have hgnd : (X.map g).Nodup := hXnd.map_on fun a ha b hb hab => by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_of_mem hX ha hb hne) (hg a ha).1 (hab ▸ (hg b hb).1)
  have hYf : (Y.filter (· ∈ M)).Nodup := hY.filter _
  have h12 : Disjoint named.toFinset (Y.filter (· ∈ M)).toFinset := Finset.disjoint_left.mpr fun i hi hi' => by
    simp only [List.mem_toFinset, List.mem_filter] at hi hi'
    exact (hYn i hi'.1).1 hi
  have h3 : Disjoint (named.toFinset ∪ (Y.filter (· ∈ M)).toFinset) (X.map g).toFinset := Finset.disjoint_left.mpr
    fun i hi hi' => by
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_union, List.mem_filter] at hi hi'
      obtain ⟨e, he, rfl⟩ := hi'
      rcases hi with hi | hi
      · exact Finset.disjoint_left.mp (hXM e he).2 (hg e he).1 (List.mem_toFinset.mpr hi)
      · exact (hYn _ hi.1).2 e he (hg e he).1
  have hsub : named.toFinset ∪ (Y.filter (· ∈ M)).toFinset ∪ (X.map g).toFinset ⊆ M := by
    intro i hi
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_union, List.mem_filter, decide_eq_true_eq] at hi
    rcases hi with (hi | hi) | ⟨e, he, rfl⟩
    · exact hn i hi
    · exact hi.2
    · exact (hg e he).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h12, List.toFinset_card_of_nodup hnd,
    List.toFinset_card_of_nodup hYf, List.toFinset_card_of_nodup hgnd, List.length_map] at hc
  omega
theorem on_honest {ρ : ℕ} {L : Finset (Party G)} {S : List (Party G)} (hG : G.Ok) (hL : #(L ∩ G.members ρ) ≤ G.f ρ)
    (hSo : ∀ i ∈ S, i ∈ G.members ρ) {v : Party G → Twin} {A : ℕ → Twin}
    (hA : ∀ j ∈ S, j ∉ L → v j = curve (G.f ρ) A (G.point j)) {c : ℕ → Twin} {Y : List (Party G)}
    (hYS : ∀ i ∈ Y, i ∈ S) (hY : Y.Nodup) {m : ℕ} (hliars : (Y.filter (· ∈ L ∩ G.members ρ)).length + m ≤ #(L ∩ G.members ρ))
    (hmeet : (2 * G.f ρ + 1 : ℤ) - m ≤ (Y.length : ℤ) - (off ρ v c Y).length) :
    ∀ j ∈ S, j ∉ L → curve (G.f ρ) c (G.point j) = v j := by
  set M := L ∩ G.members ρ
  set met := Y.filter fun i => decide (curve (G.f ρ) c (G.point i) = v i)
  have hsplit : Y.length = met.length + (off ρ v c Y).length := by
    rw [List.length_eq_length_filter_add (fun i => decide (curve (G.f ρ) c (G.point i) = v i))]
    simp only [off, decide_not, met]
  have hmet : met.length = (met.filter (· ∈ M)).length + (met.filter fun i => !decide (i ∈ M)).length :=
    List.length_eq_length_filter_add _
  have hmetY : (met.filter (· ∈ M)).length ≤ (Y.filter (· ∈ M)).length :=
    ((List.filter_sublist).filter _).length_le
  set H := (met.filter fun i => !decide (i ∈ M)).toFinset
  have hHnd : (met.filter fun i => !decide (i ∈ M)).Nodup := (hY.filter _).filter _
  have hHmem : ∀ j ∈ H, j ∈ S ∧ j ∉ L ∧ curve (G.f ρ) c (G.point j) = v j := fun j hj => by
    simp only [H, met, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hj
    obtain ⟨⟨hjY, hjc⟩, hjM⟩ := hj
    refine ⟨hYS j hjY, fun hjL => hjM (Finset.mem_inter.mpr ⟨hjL, hSo j (hYS j hjY)⟩), hjc⟩
  have hHcard : G.f ρ + 1 ≤ #H := by
    rw [List.toFinset_card_of_nodup hHnd]; omega
  have hco : ∀ k ≤ G.f ρ, c k = A k := curve_unique ((point_injOn hG ρ).mono fun j hj => hSo j (hHmem j hj).1)
    (fun j _ => (point_le hG j).2) hHcard fun j hj => by
      rw [(hHmem j hj).2.2, hA j (hHmem j hj).1 (hHmem j hj).2.1]
  intro j hj hjL
  rw [curve_congr hco, hA j hj hjL]

theorem judge_sound {ρ : ℕ} {L : Finset (Party G)} {p : Selector G} {S : List (Party G)} {x : Party G → Vals}
    (hG : G.Ok) (hL : #(L ∩ G.members ρ) ≤ G.f ρ)
    (hm : ∀ e ∈ p.matched, e ⊆ G.members ρ ∧ ¬ Disjoint e L) (hmd : p.matched.Pairwise Disjoint)
    (hS : S.Nodup) (hSo : ∀ i ∈ S, i ∈ G.members ρ) (hfit : (fit G.point (S.toFinset \ L) (G.f ρ) x).isSome) :
    ∀ fuel (named : List (Party G)), (∀ i ∈ named, i ∈ L ∧ i ∈ G.members ρ) → named.Nodup →
      ∃ l, (blameByDecoding ρ p S x fuel named).1 = named ++ l ∧ (∀ i ∈ l, i ∈ S ∧ i ∈ L) ∧ (named ++ l).Nodup := by
  obtain ⟨A, hA⟩ := fit_isSome.mp hfit
  intro fuel
  induction fuel with
  | zero => intro named _ hnd; exact ⟨[], by simp [blameByDecoding], by simp, by simpa using hnd⟩
  | succ n ih =>
    intro named hn hnd
    simp only [blameByDecoding]
    rcases hmv : misfitValue ρ x (S.filter fun i => decide (i ∉ named)) with _ | v
    · exact ⟨[], by simp, by simp, by simpa using hnd⟩
    obtain ⟨k, rfl⟩ := misfitValue_some hmv
    simp only [Option.elim]
    set X := p.matched.filter fun e => decide (Disjoint e named.toFinset) with hX
    set s := S.filter fun i => decide (i ∉ named) with hs
    set Y := s.filter fun i => decide (∀ e ∈ X, i ∉ e) with hY
    rcases hd : decode ρ (fun i => x i k) Y with _ | c
    · exact ⟨[], by simp, by simp, by simpa using hnd⟩
    simp only []
    split_ifs with hlt
    · exact ⟨[], by simp, by simp, by simpa using hnd⟩
    have hsS : ∀ i ∈ s, i ∈ S ∧ i ∉ named := fun i hi => by simpa [hs] using hi
    have hsnd : s.Nodup := hS.filter _
    have hYs : ∀ i ∈ Y, i ∈ s ∧ ∀ e ∈ X, i ∉ e := fun i hi => by simpa [hY] using hi
    have hXm : ∀ e ∈ X, e ∈ p.matched ∧ Disjoint e named.toFinset := fun e he => by simpa [hX] using he
    have hliars := liars_le (M := L ∩ G.members ρ) (named := named) (X := X) (Y := Y)
      (fun i hi => Finset.mem_inter.mpr (hn i hi)) hnd (hmd.sublist List.filter_sublist)
      (fun e he => ⟨fun hd' => by
          obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.mp (hm e (hXm e he).1).2
          exact Finset.disjoint_left.mp hd' hie (Finset.mem_inter.mpr ⟨hiL, (hm e (hXm e he).1).1 hie⟩),
        (hXm e he).2⟩)
      (hsnd.filter _) fun i hi => ⟨(hsS i (hYs i hi).1).2, (hYs i hi).2⟩
    have hon := on_honest (S := S) hG hL hSo (v := fun i => x i k) (A := fun i => A i k)
      (fun j hj hjL => by
        have := hA j (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hj, hjL⟩)
        simp only [this, curve_apply])
      (c := c) (Y := Y) (fun i hi => (hsS i (hYs i hi).1).1) (hsnd.filter _) (m := named.length + X.length)
      (by omega) (by push_cast; linarith)
    have hoff : ∀ i ∈ off ρ (fun i => x i k) c s, i ∈ S ∧ i ∈ L ∧ i ∉ named := fun i hi => by
      simp only [off, List.mem_filter, decide_eq_true_eq] at hi
      refine ⟨(hsS i hi.1).1, ?_, (hsS i hi.1).2⟩
      by_contra hiL; exact hi.2 (hon i (hsS i hi.1).1 hiL)
    have hoffnd : (off ρ (fun i => x i k) c s).Nodup := hsnd.filter _
    obtain ⟨l, hl, hlS, hlnd⟩ := ih (named ++ off ρ (fun i => x i k) c s)
      (fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact hn i hi
        · exact ⟨(hoff i hi).2.1, hSo i (hoff i hi).1⟩)
      (List.nodup_append.mpr ⟨hnd, hoffnd, fun a ha b hb hab => (hoff b hb).2.2 (hab ▸ ha)⟩)
    refine ⟨off ρ (fun i => x i k) c s ++ l, by rw [hl, List.append_assoc], fun i hi => ?_, by
      rw [← List.append_assoc]; exact hlnd⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact ⟨(hoff i hi).1, (hoff i hi).2.1⟩
    · exact hlS i hi
end MoulinHelped
