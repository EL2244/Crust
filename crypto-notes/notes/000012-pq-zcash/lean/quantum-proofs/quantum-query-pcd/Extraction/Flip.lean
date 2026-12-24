import Extraction.Clean
/-! Step (2): cleanness changes on a set of density (3n + u')η. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
lemma cycle_keep {α : Type} {E E' : α → α → Prop} {a : α} (h1 : ∀ s t, E' s t → t ≠ a) (h2 : ∀ s t, E' s t → s ≠ a → E s t) {ω}
    (c : Relation.TransGen E' ω ω) : Relation.TransGen E ω ω := by
  have k : ∀ s t, Relation.TransGen E' s t → t ≠ a ∧ (s ≠ a → Relation.TransGen E s t) := fun s t h => by
    induction h with
    | single e => exact ⟨h1 _ _ e, fun n => .single (h2 _ _ e n)⟩
    | tail _ e ih => exact ⟨h1 _ _ e, fun n => .tail (ih.2 n) (h2 _ _ e ih.1)⟩
  exact (k _ _ c).2 (k _ _ c).1
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable {S} {D : DB S.cl Y} {a : W} {v : Val S.cl Y (some a)} {η : ℝ} {lg : Finset W}
lemma Jl_card (D : DB S.cl Y) (w) : #(S.Jl D w) ≤ S.Z.O.u' := by
  unfold Jl; split_ifs
  · exact S.Z.O.Jt_card _ _
  · cases S.tau D w with
    | none => simp
    | some p => exact S.Z.O.Jc_card _ _
lemma parse_round {U : DB S.cl Y} {w p} (h : S.parse U w = some p) : S.Z.M.Round w := by
  unfold parse Fmt1.parseHeads at h
  split_ifs at h with c
  obtain ⟨sk, k, rfl⟩ := c
  exact k.round
lemma Jl_congr {D' : DB S.cl Y} {w} (h : S.under D' w = S.under D w) (c : S.Z.M.Round w → S.cv D' w = S.cv D w) : S.Jl D' w = S.Jl D w := by
  unfold Jl tau; rw [h]
  split_ifs
  · rfl
  · cases e : S.parse (S.under D w) w with
    | none => rfl
    | some p => simp only [Option.elim, c (parse_round e)]
lemma cv_put {w} (r : S.Z.M.Round w) (n : w ≠ a) (o) : S.cv (Function.update D (some a) o) w = S.cv D w :=
  funext fun i => by rw [cv, cv, q_put (by rwa [S.Z.hd_blk w i r])]
lemma Jl_coin (l : S.Live a) {y y'} (k : S.Z.O.kap (S.Z.o a + y) = S.Z.O.kap (S.Z.o a + y')) :
    S.Jl (Function.update D (some a) (some (Function.update v ⟨_, l⟩ y))) a =
      S.Jl (Function.update D (some a) (some (Function.update v ⟨_, l⟩ y'))) a := by
  refine Jl_congr (by rw [under_self, under_self]) fun r => funext fun i => ?_
  unfold cv
  by_cases n : S.App (S.Z.blk i a)
  · simp [q, n]
  rw [q_here n (S.Z.hd_blk a i r), q_here n (S.Z.hd_blk a i r)]
  by_cases c : S.Z.blk i a = a
  · rw [c, val_upd l y, val_upd l y']; simp only [Option.getD_some, PCDBlocks.kp, k]
  · have h : S.cl (S.bits (S.Z.blk i a)) = some a := by rw [S.cl_bits n, S.Z.hd_blk a i r]
    have : (⟨_, h⟩ : {p // S.cl p = some a}) ≠ ⟨_, l⟩ := fun e => c (S.bits.injective (congrArg Subtype.val e))
    simp only [val, dif_pos h, Function.update_of_ne this]
variable [Fintype W]
lemma link_put (n : a ∉ lg) (o) : S.Broken lg (Function.update D (some a) o) ↔ S.Broken lg D := by
  refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => not_congr (exists_congr fun a0 =>
    and_congr_right fun m => exists_congr fun y => and_congr_left fun h => ?_)
  rw [q_put (by rw [S.Z.head_ty _ _ _ h.2]; rintro rfl; exact n m)]
/-- the values of cell a that may change cleanness, apart from edges into a -/
def Risk (D : DB S.cl Y) (a : W) (v : Val S.cl Y (some a)) : Prop :=
  (S.Live a ∧ Fills D a v) ∨ (S.Live a ∧ ∃ w ∈ S.ents D, (S.q D w).map S.Z.M.τ = some (S.Z.M.τ (S.Z.o a + S.val v a))) ∨
  (S.Live a ∧ ∃ x ∈ S.Z.Lc.R' (S.Jl (Function.update D (some a) (some v)) a), S.Z.M.slot x (S.Z.M.ty a) = some (S.dg a v))
def Enters (D : DB S.cl Y) (a : W) (v : Val S.cl Y (some a)) : Prop :=
  S.Live a ∧ ∃ ω ∈ insert a (S.ents D), ∃ t, S.Into D ω a t ∧ S.val v a ∈ t.2
omit [Fintype W] in
lemma into_fst {ω ω' t} (h : S.Into D ω ω' t) : t.1 = ω' := by
  obtain ⟨p, -, e⟩ := h; simpa using List.find?_some e
lemma unc0_put (e : D (some a) = none) (h : ¬ Risk D a v) {lg' : Finset W} (sub : lg ⊆ lg') (h3 : a ∉ lg' → ¬ Enters D a v) :
    (S.Unc0 lg' (Function.update D (some a) (some v)) → S.Unc0 lg D) ∧
    (S.Unc0 lg' D → S.Unc0 lg' (Function.update D (some a) (some v))) := by
  simp only [Risk, not_or, not_and] at h
  obtain ⟨h1, h2, h4⟩ := h
  have uk := fun w => under_keep (v := v) e h1 (w := w)
  have sb := q_sub e (some v)
  have old : ∀ {w y}, S.Z.hd w = w → S.q (Function.update D (some a) (some v)) w = some y →
      (w ≠ a ∧ S.q D w = some y) ∨ (w = a ∧ S.Live a ∧ y = S.Z.o a + S.val v a) := fun {w y} hw i => by
    by_cases c : w = a
    · subst c
      have n := (q_some i).1
      rw [q_here n hw] at i
      exact .inr ⟨rfl, live n hw, (Option.some.inj i).symm⟩
    · exact .inl ⟨c, (q_put (by rwa [hw]) _).symm.trans i⟩
  have ent : ∀ {w y}, S.Z.hd w = w → S.q D w = some y → w ∈ S.ents D := fun hw i => mem_filter.2 ⟨mem_univ _, hw, by simp [i]⟩
  have jl : ∀ {w y}, S.Z.hd w = w → S.q D w = some y → S.Jl (Function.update D (some a) (some v)) w = S.Jl D w := fun hw i =>
    Jl_congr (uk _ (.inl (by simp [i]))) fun r => cv_put r (hw ▸ q_ne e i) _
  have into : ∀ {ω ω' t}, S.q D ω ≠ none ∨ S.Z.hd ω = a → (S.Into (Function.update D (some a) (some v)) ω ω' t ↔ S.Into D ω ω' t) :=
    fun c => by unfold Into tau; rw [uk _ c]
  constructor
  · rintro (⟨w, w', y, y', n, a1, a2, a3, a4, a5, a6⟩ | ⟨w, hw, y, i, x, m, s⟩ | ⟨ω, c⟩)
    · rcases old a1 a4 with ⟨-, b⟩ | ⟨rfl, l, rfl⟩ <;> rcases old a2 a5 with ⟨-, b'⟩ | ⟨rfl, l', rfl⟩
      · exact .inl ⟨w, w', y, y', n, a1, a2, a3, b, b', a6⟩
      · exact absurd ⟨w, ent a1 b, by simp [b, a6]⟩ (h2 l')
      · exact absurd ⟨w', ent a2 b', by simp [b', a6]⟩ (h2 l)
      · exact absurd rfl n
    · rcases old hw i with ⟨-, b⟩ | ⟨rfl, l, rfl⟩
      · exact .inr (.inl ⟨w, hw, y, b, x, jl hw b ▸ m, s⟩)
      · exact absurd ⟨x, m, s⟩ (h4 l)
    · have src : ∀ {s}, S.Z.hd s = s → S.q (Function.update D (some a) (some v)) s ≠ none → S.q D s ≠ none ∨ s = a := fun hs i => by
        obtain ⟨y, i⟩ := Option.ne_none_iff_exists'.1 i
        exact (old hs i).imp (fun b => by simp [b.2]) fun b => b.1
      have no : ∀ s t, S.Edge lg' (Function.update D (some a) (some v)) s t → t ≠ a := by
        rintro s t ⟨b1, b2, b3, b4, g, b5, y, b6, b7⟩ rfl
        have b5' := (into ((src b2 b1).imp id fun c => b2.trans c)).1 b5
        rw [into_fst b5] at b7
        rcases old b3 b7 with ⟨c, -⟩ | ⟨-, l, c⟩
        · exact c rfl
        · refine h3 b4 ⟨l, s, ?_, g, b5', add_left_cancel c ▸ b6⟩
          rcases src b2 b1 with c | rfl
          · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, b2, c⟩)
          · exact mem_insert_self _ _
      refine .inr (.inr ⟨ω, cycle_keep no (fun s t E n => ?_) c⟩)
      have nt := no s t E
      obtain ⟨b1, b2, b3, b4, g, b5, y, b6, b7⟩ := E
      have c := (src b2 b1).resolve_right n
      exact ⟨c, b2, b3, fun m => b4 (sub m), g, (into (.inl c)).1 b5, y, b6, by rwa [q_put (by rwa [into_fst b5, b3])] at b7⟩
  · rintro (⟨w, w', y, y', n, a1, a2, a3, a4, a5, a6⟩ | ⟨w, hw, y, i, x, m, s⟩ | ⟨ω, c⟩)
    · exact .inl ⟨w, w', y, y', n, a1, a2, a3, sb _ _ a4, sb _ _ a5, a6⟩
    · exact .inr (.inl ⟨w, hw, y, sb _ _ i, x, (jl hw i).symm ▸ m, s⟩)
    · refine .inr (.inr ⟨ω, Relation.TransGen.mono ?_ _ _ c⟩)
      rintro s t ⟨b1, b2, b3, b4, g, b5, y, b6, b7⟩
      obtain ⟨z, i⟩ := Option.ne_none_iff_exists'.1 b1
      exact ⟨by simp [sb _ _ i], b2, b3, b4, g, (into (.inl b1)).2 b5, y, b6, sb _ _ b7⟩
variable [Fintype Cu] [Fintype (Φ →ₗ[F] Y)]
omit [Fintype Cu] [Fintype (Φ →ₗ[F] Y)] [Fintype W] in
lemma test_den (hδ : S.Z.O.δ ≤ η) {c t} (h : t ∈ S.tests c) : P (· ∈ t.2) ≤ η := by
  obtain ⟨g, m, e⟩ := List.mem_filterMap.1 h
  split_ifs at e
  cases e
  exact (P_mono fun y hy => (mem_filter.1 hy).2).trans ((S.Z.O.gate_den c g m).trans hδ)
lemma enters_dens (η0 : 0 ≤ η) (hδ : S.Z.O.δ ≤ η) : P (Enters D a) ≤ #(insert a (S.ents D)) * η :=
  dens_set η0 _ (fun ω y => ∃ t, S.Into D ω a t ∧ y ∈ t.2) fun ω _ => by
    by_cases c : ∃ t, S.Into D ω a t
    · obtain ⟨t, p, b, e⟩ := c
      refine (P_mono ?_).trans (test_den hδ (List.mem_of_find?_eq_some e))
      rintro y ⟨t', ⟨p', b', e'⟩, m⟩
      rw [b] at b'; cases b'; rw [e] at e'; cases e'; exact m
    · exact (P_mono fun y ⟨t, b, _⟩ => c ⟨t, b⟩).trans (P_false.trans_le η0)
omit [Fintype Cu] [Fintype (Φ →ₗ[F] Y)] [Fintype W] in
lemma set_coin (η0 : 0 ≤ η) (hη : S.Z.Eta η) (s : Finset W) (t r) (o : Y) :
    P (fun y => S.Z.O.kap (o + y) = r ∧ ∃ x ∈ s, S.Z.M.slot x t = some (S.Z.M.τ (o + y))) ≤ #s * η * P (fun y => S.Z.O.kap (o + y) = r) := by
  rw [show P (fun y => S.Z.O.kap (o + y) = r) = P (S.Z.O.kap · = r) from P_equiv (Equiv.addLeft o) (S.Z.O.kap · = r)]
  refine le_trans (le_of_eq (P_equiv (Equiv.addLeft o) fun y => S.Z.O.kap y = r ∧ ∃ x ∈ s, S.Z.M.slot x t = some (S.Z.M.τ y))) ?_
  refine (P_mono fun y ⟨b, x, m, e⟩ => ⟨x, m, b, e⟩).trans ((P_exists s fun x y => S.Z.O.kap y = r ∧ S.Z.M.slot x t = some (S.Z.M.τ y)).trans
    ((sum_le_card_nsmul _ _ (η * P (S.Z.O.kap · = r)) fun x _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_assoc])))
  cases S.Z.M.slot x t with
  | none => simpa [P_false] using mul_nonneg η0 (P_nonneg _)
  | some d => exact (P_mono fun y e => ⟨e.1, (Option.some.inj e.2).symm⟩).trans (hη d r)
lemma risk_dens (η0 : 0 ≤ η) (hη : S.Z.Eta η) (hB : S.Z.O.u' ≤ S.Z.Lc.B') :
    P (Risk D a) ≤ (2 * #(S.ents D) + S.Z.O.u') * η := by
  refine (P_or _ _).trans ((add_le_add (fills_dens η0 hη) ((P_or _ _).trans (add_le_add
    (dens_set η0 _ (fun w y => (S.q D w).map S.Z.M.τ = some (S.Z.M.τ (S.Z.o a + y))) fun _ _ => dig_one η0 hη _)
    (dens (e := S.Z.O.u' * η) (by positivity) fun l v => ?_)))).trans_eq (by ring))
  simp only [dg, val_upd]
  have := P_cond (fun y => S.Z.O.kap (S.Z.o a + y)) (fun _ => True) (fun r y => ∃ y', S.Z.O.kap (S.Z.o a + y') = r ∧
    ∃ x ∈ S.Z.Lc.R' (S.Jl (Function.update D (some a) (some (Function.update v ⟨_, l⟩ y'))) a),
      S.Z.M.slot x (S.Z.M.ty a) = some (S.Z.M.τ (S.Z.o a + y))) (S.Z.O.u' * η) fun r _ => by
    by_cases c : ∃ y0, S.Z.O.kap (S.Z.o a + y0) = r
    · obtain ⟨y0, rfl⟩ := c
      refine (P_mono fun y ⟨b, y', k, h⟩ => ⟨b, Jl_coin l k ▸ h⟩).trans ((set_coin η0 hη _ _ _ _).trans ?_)
      have := (S.Z.Lc.R'_card _ ((Jl_card (Function.update D (some a) (some (Function.update v ⟨_, l⟩ y0))) a).trans hB)).trans (Jl_card _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast this) η0) (P_nonneg _)
    · exact (P_mono fun y b => c ⟨y, b.1⟩).trans (P_false.trans_le (mul_nonneg (by positivity) (P_nonneg _)))
  rw [P_true, mul_one] at this
  exact (P_mono fun y h => ⟨trivial, y, rfl, h⟩).trans this
lemma unc_thin (η0 : 0 ≤ η) (hη : S.Z.Eta η) (hδ : S.Z.O.δ ≤ η) (hB : S.Z.O.u' ≤ S.Z.Lc.B') (D : DB S.cl Y) (na : a ∉ lg) {n : ℕ}
    (hn : #(insert (some a) (dom none D)) ≤ n) :
    Thin (fun o => S.Unc lg (Function.update D (some a) o)) ((3 * n + S.Z.O.u' : ℕ) * η) := by
  have c := (ents_card D a).trans hn
  have c' := (card_le_card (subset_insert _ _)).trans c
  refine thin_of (fun v => Risk (Function.update D (some a) none) a v ∨ Enters (Function.update D (some a) none) a v)
    ((P_or _ _).trans ((add_le_add (risk_dens η0 hη hB) (enters_dens η0 hδ)).trans ?_)) fun v h => ?_
  · rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ η0
    exact_mod_cast (by omega)
  · have k := unc0_put (lg := lg) (by simp) (not_or.1 h).1 subset_rfl fun _ => (not_or.1 h).2
    rw [Function.update_idem] at k
    exact propext (or_congr ⟨k.1, k.2⟩ ((link_put na _).trans (link_put na _).symm))
end Sys
end QueryPcd
