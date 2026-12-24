import Block.Joined.Proof.Names.RunBelow
/-! # Formulas read only what was opened in earlier rounds: tied values and openings -/
open Common Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function Block.Joined.Layout Shared.Games
open MoulinUnaided.Box hiding whole slots plain
variable {φ φ' : Lin →ₗ[Fp] Fp} {n : ℕ} {V : View} {s : Lab → Fp}

theorem not_joins {A B C : Finset (Fin 7)} (T) (h : Disjoint C A ∨ Disjoint C B) : ¬ Joins A B (T ∩ C) := fun ⟨_, a, b⟩ =>
  h.elim (fun h => a.ne_empty (disjoint_iff_inter_eq_empty.1 (h.mono_left inter_subset_right)))
    fun h => b.ne_empty (disjoint_iff_inter_eq_empty.1 (h.mono_left inter_subset_right))
theorem join_none (T) {C : Finset (Fin 7)} (h : C ∈ [{5, 6}, {3, 4}, {1, 2}, {0}]) : joinOf (T ∩ C) = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    exact (if_neg (not_joins T (by decide))).trans ((if_neg (not_joins T (by decide))).trans (if_neg (not_joins T (by decide))))
theorem rel_slots {x x' : Both Lin} (h1 : ∀ j, φ (x.1 j) = φ' (x'.1 j)) (h2 : ∀ j, φ (x.2 j) = φ' (x'.2 j)) (c) :
    φ (whole (slots x) c) = φ' (whole (slots x') c) := rel_whole (rel_ntts h1) (rel_ntts h2) c
theorem rel_slice {x x' : Coord → Lin} (h : ∀ g, φ (x g) = φ' (x' g)) (i c) :
    φ (whole (slots (Box.slice x i)) c) = φ' (whole (slots (Box.slice x' i)) c) := rel_slots (fun _ => h _) (fun _ => h _) c
theorem rel_meet {x x' : Vec 5 Lin} {y y' : Vec 6 Lin} (h1 : ∀ j, φ (x j) = φ' (x' j)) (h2 : ∀ j, φ (y j) = φ' (y' j)) (z i) :
    φ (meet x y z i) = φ' (meet x' y' z i) := by
  cases i <;> simp only [meet, Sum.elim_inl, Sum.elim_inr]
  exacts [rel_ntt (a := poly x _) (a' := poly x' _) (fun _ => h1 _) _, rel_ntt (a := poly y _) (a' := poly y' _) (fun _ => h2 _) _]
theorem rel_copy {v : KeyVec Lin} (h : ∀ b a, φ (v b a) = φ' (v b a)) (c) :
    φ (whole (turned (ntts v.s.1), turned (ntts v.s.2)) c) = φ' (whole (turned (ntts v.s.1), turned (ntts v.s.2)) c) :=
  rel_whole (fun _ => rel_ntts (fun _ => rel_at h _) _) (fun _ => rel_ntts (fun _ => rel_at h _) _) c
variable (h : Near n V s φ φ')
include h

theorem Near.sq (hn : 0 < n) (i) : φ (Layout.prod (.sq i)) = φ' (Layout.prod (.sq i)) := h.prod (.sq i) nofun hn hn
theorem Near.cube (hn : 4 < n) (i) : φ (V.cube i) = φ' ((V.re s).cube i) := by
  simp only [View.cube, map_smul, map_add, h.tie (x := .tw i) hn, h.name (.source i) (by show 0 < n; omega),
    h.prod (.tw i) nofun hn (by show 0 < n; omega)]
theorem Near.trit (hn : 5 < n) (i) : φ (V.trit i) = φ' ((V.re s).trit i) := by
  simp only [View.trit, map_smul, map_sub, h.sh (.cube i) hn, h.name (.source i) (by show 0 < n; omega), h.sq (by omega : 0 < n)]
theorem Near.s1 (hn : 5 < n) (i) : φ (V.s.1 i) = φ' ((V.re s).s.1 i) := by
  simp only [View.s, keyOn, map_smul, map_add, h.trit hn]
theorem Near.s2 (hn : 5 < n) (i) : φ (V.s.2 i) = φ' ((V.re s).s.2 i) := by
  simp only [View.s, keyOn, map_smul, map_add, h.trit hn]
theorem Near.gm (hn : 6 < n) (i) : φ (V.gm i) = φ' ((V.re s).gm i) :=
  rel_nth (rel_intt (rel_paired _ _ fun _ _ => h.twins (r := .left (.gm _ _)) (r' := .right (.gm _ _)) hn hn rfl)) _
theorem Near.masks (hn : 0 < n) (b a) : φ (Layout.masks b a) = φ' (Layout.masks b a) :=
  h.cell ((congrArg Prod.fst (if_pos a.2)).trans_lt hn)
theorem Near.v (hn : 0 < n) (hk : V.k = .keygen → 6 < n) (b a) : φ (V.v b a) = φ' ((V.re s).v b a) := by
  unfold View.v
  split_ifs with e
  · unfold KeyVec.of
    dsimp only
    split_ifs
    exacts [rel_nth (h.s1 (by have := hk e; omega)) _, rel_nth (h.s2 (by have := hk e; omega)) _, rel_nth (h.gm (hk e)) _]
  · exact h.masks hn b a
theorem Near.tags (hn : 4 < n) (hk : V.k = .keygen → 7 < n) (b c) : φ (V.tags b c) = φ' ((V.re s).tags b c) := by
  have f (i : Fin 2946) : (Mask.mask .tag i).round V.k < n := by
    simp only [Mask.round, RowId.at]; split_ifs with e; exacts [hk e, hn]
  simp only [View.tags, map_sum, map_smul, map_add, h.tie (f _), h.alpha (by omega : 0 < n), h.rowProd hn _ (f _)]
theorem Near.base (hn : 0 < n) (p) : φ (V.base p) = φ' ((V.re s).base p) := by
  refine h.name _ (lt_of_eq_of_lt ?_ hn)
  generalize V.k = k
  cases k <;> rcases p with (x | _ | _) | l <;>
    first | rfl | exact congrArg Prod.fst (if_pos x.2.2) | exact congrArg Prod.fst (if_pos (Nat.mod_lt l three_pos))
theorem Near.rest (hn : 5 < n) (c) : φ (V.rest c) = φ' ((V.re s).rest c) := by
  simp only [View.rest, map_add, map_smul, map_sum, h.s2 hn, h.bit (by omega : 0 < n)]
theorem Near.tested (hn : 7 < n) (x) : φ (V.tested x) = φ' ((V.re s).tested x) := by
  unfold View.tested
  split_ifs
  · exact h.gm (by omega) 0
  · simp only [map_sum, h.square (β := .gram _) hn]
theorem Near.passes (hn : 16 < n) (x) : φ (V.passes x) = φ' ((V.re s).passes x) := by
  simp only [View.passes, map_add, map_sub, h.less (.cap x _) hn, h.sh (.o x) (by show 11 < n; omega)]
  congr 1
  show φ (ite ((s _).val < V.cap x) _ _) = φ' (ite ((s _).val < V.cap x) _ _)
  split_ifs
  exacts [h.one, (map_zero φ).trans (map_zero φ').symm]
theorem Near.short (hn : 0 < n) (l) : φ (V.short l) = φ' ((V.re s).short l) := by
  simp only [View.short, Box.short, Box.read, map_smul, map_add, map_sum, h.sign hn]
theorem Near.long (hn : 0 < n) (l) : φ (V.long l) = φ' ((V.re s).long l) := by
  simp only [View.long, Box.long, Box.read, map_smul, map_add, map_sum, h.sign hn]
theorem Near.entry (hn : 4 < n) (l) : φ (V.entry l) = φ' ((V.re s).entry l) :=
  h.twins (r := .left (.line l)) (r' := .right (.line l)) (p := .twin (.line l)) hn hn rfl
theorem Near.mixed (hn : 4 < n) (v) : φ (Box.mixed V.entry v) = φ' (Box.mixed (V.re s).entry v) := by
  simp only [Box.mixed, map_smul, map_sum, h.entry hn]
theorem Near.nx (hn : 5 < n) (v) : φ (V.nx v) = φ' ((V.re s).nx v) := by
  simp only [View.nx, map_smul, map_add, h.tie (x := .sg v) hn, h.name (.sign _) (by omega : 0 < n),
    h.prod (.sg v) nofun (by show 0 < n; omega) hn]
theorem Near.gn (hn : 9 < n) (i) : φ (V.gn i) = φ' ((V.re s).gn i) := by
  simp only [View.gn, map_smul, map_add, map_sum, h.less (.th i _) hn, h.bit (by omega : 0 < n)]
theorem Near.cross (hn : 6 < n) (i k) : φ (V.cross i k) = φ' ((V.re s).cross i k) := by
  refine rel_paired _ _ (fun c hc => ?_) k
  have e1 : (Fin.ofNat 3201 c).val = c := Nat.mod_eq_of_lt (by omega)
  have e2 : (Fin.ofNat 2816 c).val = c := Nat.mod_eq_of_lt hc
  refine h.twins ((congrArg Prod.fst (if_pos (e1.trans_lt hc))).trans_lt hn) (by show 4 < n; omega) ?_
  rw [Pr.sides, show Fin.castLE _ (Fin.ofNat 2816 c) = Fin.ofNat 3201 c from Fin.ext (e2.trans e1.symm)]
theorem Near.masked {r : RowId} (hu : r.Uses V.k) {i : ℕ} (h0 : (r.at V.k i).1 ≠ 0) (hn : (r.at V.k i).1 ≤ n) :
    φ (V.masked r i) = φ' ((V.re s).masked r i) := by
  have n0 : 0 < n := by omega
  cases r <;> simp only [View.masked, RowId.at] at h0 hn ⊢
  case tag => exact rel_at (h.v n0 fun e => by rw [if_pos e] at hn; omega) i
  case key b =>
    split_ifs with e
    · exact rel_nth (h.alpha n0 _) _
    · rw [if_neg (by omega), if_neg e] at hn
      refine rel_nth (fun a => ?_) _
      simp only [Pi.sub_apply, map_sub, h.tags hn (fun e => absurd e hu), Layout.plain, h.name (.plain _) n0]
  case tie =>
    by_cases e : V.k = .keygen
    · rw [if_pos e, if_pos e]
      refine rel_nth (h.s1 ?_) _
      split_ifs at h0 hn <;> first | exact absurd rfl h0 | exact hn
    · rw [if_neg e, if_neg e]
      exact rel_nth (fun _ => rel_at (h.masks n0) _) _
  case omega => exact absurd rfl h0
  case bits => exact rel_nth (h.passes hn) _
  case tz =>
    split_ifs
    exacts [rel_nth (fun _ => rel_meet (h.s1 hn) (h.rest hn) _ _) _, rel_nth (fun _ => rel_meet (h.s1 hn) (h.rest hn) _ _) _]
  case gate t =>
    split_ifs at hn ⊢
    · exact rel_slice (h.nx hn) _ _
    · exact rel_nth (h.cross hn t) _
    · exact rel_nth (fun _ => rel_at (h.masks n0) _) _
    · rw [map_add, map_add, h.gn (by omega), ← h.taken hn, rel_val (h.numBit n0 (.cand _))]
  case cell t => rw [← h.taken hn]; exact rel_nth (h.hot (by omega) t _) _
  case digit => exact absurd rfl h0
  case cover t g =>
    have e (l : Fin 3) : φ (veil t l) = φ' (veil t l) := h.cell ((congrArg Prod.fst (if_pos l.2)).trans_lt n0)
    simp only [MoulinUnaided.Box.ext, map_sum, map_smul, e]
theorem Near.blinded {β : Blind} (hn : (Mask.blind β).round V.k ≤ n) : φ (V.blinded β) = φ' ((V.re s).blinded β) := by
  rcases β with ⟨x, i⟩ | ⟨c, r, j, t⟩ | ⟨i, c, T⟩ | i
  · have : 4 ≤ n := hn
    simp only [View.blinded, map_add, h.bit (by omega : 0 < n)]
  · have e := rel_getD (h.segs c r r.2.le hn)
    simp only [View.blinded, map_add, (e _).2]
    split_ifs
    exacts [congrArg _ (e _).1, congrArg _ (e _).2]
  · have n5 : 4 < n := by simp only [Mask.round] at hn; split_ifs at hn <;> omega
    have low {C} (hC : C ∈ [{5, 6}, {3, 4}, {1, 2}, {0}]) := h.sets1 n5 i c (T := T ∩ C) fun e => by
      rw [join_none T hC] at e
      exact nomatch e
    simp only [View.blinded, joinOf]
    split_ifs with a b d
    · simp only [Option.elim_some, map_add]; rw [low (by simp), low (by simp)]
    · simp only [Option.elim_some, map_add]; rw [low (by simp), low (by simp)]
    · have n6 : 5 < n := (if_pos d).symm.trans_le hn
      have mid {C} (hC : Disjoint C {3, 4, 5, 6} ∨ Disjoint C {0, 1, 2}) :=
        h.sets1 n5 i c (T := T ∩ C) fun _ => (if_neg (not_joins T hC)).trans_lt n6
      simp only [Option.elim_some, map_add]; rw [mid (by decide), mid (by decide)]
    · exact (map_zero φ).trans (map_zero φ').symm
  · exact h.gm hn _
theorem Near.tiedTo {m : Mask} (hu : m.Uses V.k) (h0 : m.round V.k ≠ 0) (hn : m.round V.k ≤ n) :
    φ (V.tiedTo m) = φ' ((V.re s).tiedTo m) := by
  have n0 : 0 < n := by omega
  rcases m with _ | _ | _ | (_ | _) | (_ | _) | _ | _ | _
  · exact h.alpha n0 _ _
  · exact h.masked hu h0 hn
  · exact h.blinded hn
  · exact rel_slots (h.s1 hn) (h.s2 hn) _
  · exact h.short n0 _
  · exact rel_slots (h.s1 hn) (h.s2 hn) _
  · exact h.long n0 _
  · exact h.mixed hn _
  · exact rel_copy (h.masks n0) _
  · exact h.sq n0 _
theorem Near.told {x : Lab} (hx : V.Shows x) (hn : x.round V.k ≤ n) (hc : ∀ m, x = .tie m → φ (Layout.cell m) = φ' (Layout.cell m)) :
    φ (V.told x) = φ' ((V.re s).told x) := by
  rcases x with m | c | x | l | p | i
  · rw [View.told, View.told, map_sub, map_sub, h.tiedTo hx.1 hx.2.1 hn, hc m rfl]
  · exact h.less (.good c) (by cases c <;> exact hn)
  · have hn : 11 ≤ n := hn
    rw [View.told, View.told, map_add, map_add, h.tested (by omega), View.chosen, View.chosen, ← h.goods hn,
      rel_val (h.numBit (by omega) (.cand _))]
  · have hn : 4 ≤ n := hn
    simp only [View.told, said, map_add, map_sum, map_smul, h.base (by omega : 0 < n)]
  · have hn : 17 ≤ n := hn
    rw [View.told, View.told, map_sub, map_sub, h.base (by omega)]
    rcases p with p | l | p
    exacts [congrArg (· - _) (h.v (by omega) (fun _ => by omega) _ _), congrArg (· - _) (h.alpha (by omega) _ _),
      congrArg (· - _) (h.tags (by omega) (fun _ => by omega) _ _)]
  · exact h.cube hn i
end Block.Joined.Names
