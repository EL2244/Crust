import MoulinHelped.Proof.Selection.Always
import MoulinHelped.Proof.Selection.SmallJudge
import MoulinHelped.Proof.Selection.SmallNote
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem judge_value_form (p : Selector G) (S : List (Party G)) (x : Party G → Vals) :
    ∀ n named N v, blameByDecoding ρ p S x n named = (N, some v) → ∃ k, v = fun i => x i k := by
  intro n
  induction n with
  | zero => intro named N v h; simp [blameByDecoding] at h
  | succ n ih =>
    intro named N v h
    simp only [blameByDecoding] at h
    cases hm : misfitValue ρ x (S.filter (· ∉ named)) with
    | none => rw [hm] at h; simp at h
    | some w =>
      rw [hm] at h
      simp only [Option.elim] at h
      split at h
      · split_ifs at h
        · obtain ⟨-, h'⟩ := Prod.mk.inj h; cases h'; exact misfitValue_some hm
        · exact ih _ _ _ h
      · obtain ⟨-, h'⟩ := Prod.mk.inj h; cases h'; exact misfitValue_some hm

theorem many_mem {p1 : Selector G} {S : List (Party G)} {y : Finding G} (hF : p1.Few ρ)
    (hpS : ∀ e ∈ y.disputes, e ⊆ S.toFinset) {i : Party G} (hin : i ∉ p1.blamed)
    (hc : G.f ρ < (y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p1.disputes).countP (i ∈ ·)) : i ∈ S := by
  by_contra hiS
  obtain ⟨r, hr, hrl⟩ := foldl_addNew_append y.disputes p1.disputes
  have hr0 : r.countP (i ∈ ·) = 0 := List.countP_eq_zero.2 fun e he hie =>
    hiS (List.mem_toFinset.1 (hpS e (hrl e he) (by simpa using hie)))
  rw [hr, List.countP_append, hr0, add_zero] at hc
  exact absurd (hF i hin) (by omega)

theorem noteJ_named (p1 : Selector G) (W S : List (Party G)) (y : Finding G) (hWS : ∀ i ∈ W, i ∈ S) (hnS : ∀ i ∈ y.blamed, i ∈ S)
    (hF : p1.Few ρ) (hpS : ∀ e ∈ y.disputes, e ⊆ S.toFinset) :
    ∃ l, (noteJ ρ p1 W y).1 = p1.blamed ++ l ∧ (∀ i ∈ l, i ∈ S) ∧ (∀ i ∈ y.blamed, i ∉ p1.blamed → i ∈ l) ∧
      (l = [] → noteNamed ρ p1 y = p1.blamed) := by
  set new := ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (y.disputes.foldl (fun l e =>
    if e ∈ l then l else l ++ [e]) p1.disputes).countP (i ∈ ·)).toFinset \ p1.blamed.toFinset).sort (· ≤ ·) with hnew
  have hnn : noteNamed ρ p1 y = p1.blamed ++ new := rfl
  have hnewS : ∀ i ∈ new, i ∈ S := fun i hi => by
    simp only [hnew, Finset.mem_sort, mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_filter] at hi
    rcases hi.1 with h | h
    · exact hnS i h
    · exact many_mem hF hpS hi.2 (of_decide_eq_true h.2)
  have hnames : ∀ i ∈ y.blamed, i ∉ p1.blamed → i ∈ new := fun i hi hin => by
    simp [hnew, hi, hin]
  cases hx : y.misfit with
  | none =>
    refine ⟨new, by simp [noteJ, hx, hnn], hnewS, hnames, fun h => by rw [hnn, h, List.append_nil]⟩
  | some x =>
    obtain ⟨l2, hl2, hl2S⟩ := judge_in (ρ := ρ) p1 W x (W.length + 1) (noteNamed ρ p1 y)
    refine ⟨new ++ l2, by simp only [noteJ, hx, Option.elim]; rw [hl2, hnn, List.append_assoc], fun i hi => ?_,
      fun i hi hin => List.mem_append_left _ (hnames i hi hin), fun h => ?_⟩
    · rcases List.mem_append.1 hi with h | h
      · exact hnewS i h
      · exact hWS i (hl2S i h)
    · rw [hnn, List.append_eq_nil_iff.1 h |>.1, List.append_nil]

theorem noteJ_value (p1 : Selector G) (S : List (Party G)) (y : Finding G) {v : Party G → Twin}
    (h : (noteJ ρ p1 S y).2 = some v) : ∃ x k, y.misfit = some x ∧ v = (fun i => x i k) ∧
      fit G.point (S.filter (· ∉ (noteJ ρ p1 S y).1)).toFinset (G.f ρ) v = none := by
  cases hx : y.misfit with
  | none => simp [noteJ, hx] at h
  | some x =>
    have hJ : noteJ ρ p1 S y = blameByDecoding ρ p1 S x (S.length + 1) (noteNamed ρ p1 y) := by simp [noteJ, hx]
    rw [hJ] at h ⊢
    have hpair : blameByDecoding ρ p1 S x (S.length + 1) (noteNamed ρ p1 y) =
        ((blameByDecoding ρ p1 S x (S.length + 1) (noteNamed ρ p1 y)).1, some v) := by rw [← h]
    obtain ⟨k, hk⟩ := judge_value_form p1 S x _ _ _ _ hpair
    exact ⟨x, k, rfl, hk, judge_value p1 S x _ _ _ _ hpair⟩

theorem noteJ_none (p1 : Selector G) (S : List (Party G)) (y : Finding G) {x : Party G → Vals} (hx : y.misfit = some x)
    (h2 : (noteJ ρ p1 S y).2 = none) (h1 : (noteJ ρ p1 S y).1 = noteNamed ρ p1 y) :
    (fit G.point (S.filter (· ∉ noteNamed ρ p1 y)).toFinset (G.f ρ) x).isSome := by
  have hJ : noteJ ρ p1 S y = blameByDecoding ρ p1 S x (S.length + 1) (noteNamed ρ p1 y) := by simp [noteJ, hx]
  rw [hJ] at h1 h2
  exact misfitValue_none (judge_none p1 S x S.length _ h2 h1)

theorem note_small {L K : Finset (Party G)} {p : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K)
    (hK : #K + G.minBatch ρ ≤ #(G.members ρ)) (hk : 2 * #K ≤ min (G.f ρ) (#(G.members ρ) - G.minBatch ρ)) (hI : p.Inv ρ L)
    (hH : p.Held ρ K) (hw : p.wide = false) (hs : ∀ i ∈ p.suspects, i ∈ L) (hD : FailOn ρ z p W S)
    (hy : y.TrueOn ρ L K W S) :
    (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).wide = false ∧
    (∀ i ∈ (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).suspects, i ∈ L) ∧
    p.count ≤ (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count ∧
    (y.Nonempty → p.count < (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count) := by
  have hb := roster_bounds hG hne
  have hcK := count_le_bound hLK hI hH.queue hs
  have hk1 : 2 * #K ≤ G.f ρ := le_trans hk (min_le_left _ _)
  have hk2 : 2 * #K ≤ #(G.members ρ) - G.minBatch ρ := le_trans hk (min_le_right _ _)
  have hLK' := card_le_card hLK
  have hc : 2 * p.count ≤ min (G.f ρ) (#(G.members ρ) - G.minBatch ρ) := le_min (by omega) (by omega)
  have hpick := pick_small (ρ := ρ) z hLK hK hI hH hw hc
  set A := apart (among p.disputes p.marked) with hA
  have hcnt : p.count = #p.marked + A.length := rfl
  set X := p.marked ∪ A.foldr (· ∪ ·) ∅ with hX
  have hSX : S <+: (G.members ρ \ X).sort (· ≤ ·) := by have h := hD.2.2; rw [hpick] at h; exact h
  have hSnd : S.Nodup := (Finset.sort_nodup _ _).sublist hSX.sublist
  have hSmem : ∀ i ∈ S, i ∈ G.members ρ ∧ i ∉ p.marked ∧ i ∉ A.foldr (· ∪ ·) ∅ := by
    intro i hi
    have := (Finset.mem_sort _).1 (hSX.subset hi)
    simp only [hX, mem_sdiff, mem_union, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hWS : ∀ i ∈ W, i ∈ S := fun i hi => hD.2.1.subset hi
  have hWnd : W.Nodup := hSnd.sublist hD.2.1.sublist
  have hWlen : W.length = G.minBatch ρ := by
    have hS := hD.1
    have hSeq : W = ((G.members ρ \ X).sort (· ≤ ·)).take (G.minBatch ρ) := by rw [hpick] at hS; exact (Option.some.inj hS).symm
    rw [hSeq, List.length_take, Finset.length_sort]
    have h1 : #X ≤ #p.marked + #(A.foldr (· ∪ ·) ∅) := card_union_le _ _
    have h2 := ends_card A (fun e he => (hI.pairs e (mem_among.1 ((apart_sublist _).subset he)).1).1)
    have h3 := card_sdiff_add_card_inter (G.members ρ) X
    have h4 := card_le_card (inter_subset_right : G.members ρ ∩ X ⊆ X)
    omega
  have hSm : Disjoint S.toFinset p.marked := by
    rw [disjoint_left]; intro i hi; exact (hSmem i (List.mem_toFinset.1 hi)).2.1
  have hSA : Disjoint S.toFinset (A.foldr (· ∪ ·) ∅) := by
    rw [disjoint_left]; intro i hi; exact (hSmem i (List.mem_toFinset.1 hi)).2.2
  have hSP : ∀ e ∈ p.disputes, ¬ e ⊆ S.toFinset := by
    intro e he hsub
    by_cases hd : Disjoint e p.marked
    · obtain ⟨d, hd', hed⟩ := apart_meets (mem_among.2 ⟨he, hd⟩) (card_pos.1 (by rw [(hI.pairs e he).1]; omega))
      obtain ⟨i, hie, hid⟩ := not_disjoint_iff.1 hed
      exact disjoint_left.1 hSA (hsub hie) (mem_ends.2 ⟨d, hd', hid⟩)
    · obtain ⟨i, hie, him⟩ := not_disjoint_iff.1 hd
      exact disjoint_left.1 hSm (hsub hie) him
  rw [hpick]; dsimp only
  set p1 : Selector G := { ({ p with matched := A ++ z.pairs ∅ [], allowed := (G.members ρ \ X).sort (· ≤ ·) } : Selector G) with
    failed := b } with hp1
  have hdecA : ∀ v, (noteJ ρ p1 W y).2 = some v → ∃ c, decode ρ v W = some c ∧ ∀ i ∈ off ρ v c W, i ∈ L := by
    intro v hv
    obtain ⟨x, k, hx, rfl, -⟩ := noteJ_value p1 W y hv
    have hSl := hWlen
    obtain ⟨c0, hc0⟩ := fit_isSome.1 (hy.2.2.2 x hx).1
    have hAh : ∀ j ∈ W, j ∉ L → x j k = curve (G.f ρ) (fun m => c0 m k) (G.point j) := fun j hj hjL => by
      rw [hc0 j (by simp [hj, hjL]), curve_index]
    have hLS := card_le_card (inter_subset_left : L ∩ W.toFinset ⊆ L)
    obtain ⟨c, hc, hcA⟩ := decode_honest hG hWnd (fun i hi => (hSmem i (hWS i hi)).1) hAh (by omega)
    refine ⟨c, hc, fun i hi => ?_⟩
    simp only [off, List.mem_filter, decide_eq_true_eq] at hi
    by_contra hiL
    exact hi.2 (by rw [curve_coeffs hcA, ← hAh i hi.1 hiL])
  obtain ⟨ex, hQ, hXs, hW, hex1, hex2⟩ := note_shape p1 W y hw fun v hv => by
    obtain ⟨c, hc, -⟩ := hdecA v hv; simp [hc]
  obtain ⟨l, hl, hlS, hlnames, hl0⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) hH.few
    fun e he => (hy.2.1 e he).2.1
  have hN : (Selector.note ρ p1 W y).blamed = p.blamed ++ l := by rw [(note_fields ρ p1 W y).1]; exact hl
  obtain ⟨r, hr, hry⟩ := foldl_addNew_append y.disputes p1.disputes
  have hP : (Selector.note ρ p1 W y).disputes = p.disputes ++ r := by rw [(note_fields ρ p1 W y).2.1]; exact hr
  have hQ' : (Selector.note ρ p1 W y).queue = p.queue ++ y.silent := by
    rw [hQ]; congr 1
    exact List.filter_eq_self.2 fun i hi => by
      have : i ∉ y.silent := fun hs' => (hSmem i (hy.2.2.1.2 i hs').1).2.1 (mem_marked.2 (Or.inr (Or.inl hi)))
      simpa using this
  have hexS : ∀ i ∈ ex, i ∈ S := by
    rcases hex1 with rfl | ⟨v, c, -, -, rfl⟩
    · simp
    · intro i hi; exact hWS i (List.mem_filter.1 hi).1
  have hcount := count_after (S := S.toFinset) hN hQ' hXs hP
    (fun i hi => by
      simp only [List.mem_append] at hi
      rcases hi with (h | h) | h
      · exact List.mem_toFinset.2 (hlS i h)
      · exact List.mem_toFinset.2 (hy.2.2.1.2 i h).1
      · exact List.mem_toFinset.2 (hexS i h))
    (fun e he => (hy.2.1 e (hry e he)).2.1) hSm hSA
  refine ⟨hW, fun i hi => ?_, hcount.1, fun hsome => hcount.2 ?_⟩
  · rw [hXs] at hi
    rcases List.mem_append.1 hi with h | h
    · exact hs i h
    · rcases hex1 with rfl | ⟨v, c, hv, hc, rfl⟩
      · simp at h
      · obtain ⟨c', hc', hoff⟩ := hdecA v hv
        rw [hc] at hc'; obtain rfl := Option.some.inj hc'
        exact hoff i h
  · by_contra hcon
    push Not at hcon
    obtain ⟨hnil, hdis⟩ := hcon
    simp only [List.append_eq_nil_iff] at hnil
    obtain ⟨⟨rfl, hsil⟩, rfl⟩ := hnil
    have hJ1 : (noteJ ρ p1 W y).1 = p.blamed := by rw [hl, List.append_nil]
    have hSf : W.filter (· ∉ p.blamed) = W := List.filter_eq_self.2 fun i hi => by
      have := (hSmem i (hWS i hi)).2.1; simp only [mem_marked, not_or] at this; simpa using this.1
    rcases hsome with hn | hp | hsl | hm
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hn
      have := hlnames i hi (fun h' => (hSmem i (hy.1 i hi).1).2.1 (mem_marked.2 (Or.inl h')))
      simp at this
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hp
      have heP : e ∈ (Selector.note ρ p1 W y).disputes := by
        rw [(note_fields ρ p1 W y).2.1]; exact ((foldl_addNew y.disputes p1.disputes).2 e).2 (Or.inr he)
      rw [hP] at heP
      rcases List.mem_append.1 heP with h | h
      · exact hSP e h (hy.2.1 e he).2.1
      · exact hdis e h (disjoint_of_subset_left (hy.2.1 e he).2.1 hSm)
    · exact hsl hsil
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
      have hmis := (hy.2.2.2 x hx).2
      cases hv : (noteJ ρ p1 W y).2 with
      | none =>
        have hnn := hl0 rfl
        have := noteJ_none p1 W y hx hv (by rw [hJ1, hnn])
        rw [hnn, hSf, hmis] at this; simp at this
      | some v =>
        obtain ⟨c, hc, hexv⟩ := hex2 v hv (by rw [hJ1]; exact lt_irrefl _)
        obtain ⟨-, -, -, -, hfit⟩ := noteJ_value p1 W y hv
        rw [hJ1, hSf] at hfit
        exact off_ne_nil hfit c hexv.symm
end MoulinHelped
