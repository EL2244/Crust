import Refine.MoulinMajorityFull.Proof.ClaimFedLazy
import Refine.MoulinMajorityFull.Proof.ClaimStopsClash
import Refine.MoulinMajorityFull.Proof.ClaimStopsMatch
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def hostC (d : Drawn) : (c : Probe Point) → Looks → PMF (Point.Ans c.point × Looks)
  | .ask x, l => PMF.pure (d x, l)
  | .look x, l => PMF.pure (d x, ⟨x, d x⟩ :: l)
theorem fixed_answerC (d : Drawn) (c : Probe Point) (l : Looks) :
    fixed d (Collide.answer (Y := Point.Ans) c l) = hostC d c l := by
  rcases c with x | x <;> rfl

theorem traced_askP (d : Drawn) (q : Prog Point Point.Ans β) (T : Side Nothing) (l : Looks) :
    lawWith (hostC d) (Common.down (fun e => e.elim) (readP false q) T) l = (tracedAt d q).map fun r => ((r.1, T), l) := by
  induction q with
  | ret b => simp only [readP, Common.down, lawWith, tracedAt, PMF.pure_map]
  | draw p f ih => simp only [readP, Common.down, lawWith, tracedAt, ih, PMF.map_bind]
  | ask z f ih =>
    simp only [readP, Common.down, lawWith, tracedAt, hostC, PMF.pure_bind, ih, PMF.map_comp]
    rfl
theorem traced_lookP (d : Drawn) (q : Prog Point Point.Ans β) (T : Side Nothing) (l : Looks) :
    lawWith (hostC d) (Common.down (fun e => e.elim) (readP true q) T) l =
      (tracedAt d q).map fun r => ((r.1, T), looksOf d r.2 ++ l) := by
  induction q generalizing l with
  | ret b => simp only [readP, Common.down, lawWith, tracedAt, PMF.pure_map, looksOf, List.map_nil, List.reverse_nil, List.nil_append]
  | draw p f ih => simp only [readP, Common.down, lawWith, tracedAt, ih, PMF.map_bind]
  | ask z f ih =>
    simp only [readP, Common.down, lawWith, tracedAt, hostC, PMF.pure_bind, ih, PMF.map_comp]
    congr 1
    funext r
    simp [looksOf]

def hostFC (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (x : Frame (Move G) α)
    (s : Option P.σ × Side Nothing × Looks) :
    PMF (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × Option P.σ × Side Nothing × Looks) :=
  (lawWith (hostC d) (Common.down (toCollide k P w).ν ((toCollide k P w).answer x s.1) s.2.1) s.2.2).map
    fun (r : ((Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × Option P.σ) × Side Nothing) × Looks) =>
      (r.1.1.1, (r.1.1.2, r.1.2, r.2))

theorem hostFC_start (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (T : Side Nothing) (l : Looks) :
    hostFC d k P w .start (none, T, l) =
      (tracedAt d (P.first w)).map fun r => (fun j => (k.K.gen (w j)).1, (some r.1, T, looksOf d r.2 ++ l)) := by
  simp only [hostFC]
  show PMF.map _ (lawWith (hostC d) (Common.down (fun e => e.elim)
    ((fun t => (fun j => (k.K.gen (w j)).1, some t)) <$> readP true (P.first w)) T) l) = _
  rw [down_map, distWith_map, traced_lookP, PMF.map_comp, PMF.map_comp]
  rfl
theorem hostFC_finish (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (a : α)
    (s : Option P.σ × Side Nothing × Looks) : hostFC d k P w (.finish a) s = PMF.pure (false, s) := by
  simp only [hostFC]
  exact PMF.pure_map _ _
theorem hostFC_ora (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) {y : Move G} (hy : y.isOra = true) (t : P.σ)
    (T : Side Nothing) (l : Looks) :
    hostFC d k P w (.call y) (some t, T, l) = (tracedAt d (P.step y 0 t)).map fun r => (r.1.1, (some r.1.2, T, l)) := by
  simp only [hostFC]
  rw [show (toCollide k P w).answer (.call y) (some t) = (fun r => (r.1, some r.2)) <$> readP false (P.step y 0 t) from
    answerC_ora k P w hy]
  show PMF.map _ (lawWith (hostC d) (Common.down (fun e => e.elim) ((fun r => (r.1, some r.2)) <$> readP false (P.step y 0 t)) T) l) = _
  rw [down_map, distWith_map, traced_askP, PMF.map_comp, PMF.map_comp]
  rfl
theorem hostFC_msg (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) {y : Move G} (hy : y.isOra = false) (t : P.σ)
    (T : Side Nothing) (l : Looks) :
    hostFC d k P w (.call y) (some t, T, l) = (PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u =>
      (tracedAt d (P.step y u t)).map fun r => (r.1.1, (some r.1.2, T, looksOf d r.2 ++ l)) := by
  simp only [hostFC]
  rw [show (toCollide k P w).answer (.call y) (some t) = Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u =>
    (fun r => (r.1, some r.2)) <$> readP true (P.step y u t) from answerC_msg k P w hy]
  show PMF.map _ ((PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u => lawWith (hostC d) (Common.down (fun e => e.elim)
    ((fun r => (r.1, some r.2)) <$> readP true (P.step y u t)) T) l) = _
  rw [PMF.map_bind]
  congr 1
  funext u
  rw [down_map, distWith_map, traced_lookP, PMF.map_comp, PMF.map_comp]
  rfl

def CT (g : Tables) (x : Move G) (_ : Fin 3 → Sixty) (hist l : List Point) : Prop := x.isOra = false ∧ Collides g hist l
def EC (l : Looks) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ mark a.1 a.2 = mark b.1 b.2
theorem EC_mono {l l' : Looks} (h : ∀ a ∈ l, a ∈ l') : EC l → EC l' := by
  rintro ⟨a, ha, b, hb, hne, he⟩; exact ⟨a, h a ha, b, h b hb, hne, he⟩
theorem mem_looksOf {d : Drawn} {z : Point} {hist : List Point} (h : z ∈ hist) : (⟨z, d z⟩ : (x : Point) × x.Ans) ∈ looksOf d hist := by
  simp only [looksOf, List.mem_reverse, List.mem_map]; exact ⟨z, h, rfl⟩
theorem looksOf_append (d : Drawn) (hist asked : List Point) : looksOf d asked ++ looksOf d hist = looksOf d (hist ++ asked) := by
  simp [looksOf, List.reverse_append]
theorem collides_EC (k : Kit G) (r : Rest) (d : Drawn) {hist asked : List Point}
    (h : Collides (Tables.of k r d) hist asked) : EC (looksOf d (hist ++ asked)) := by
  obtain ⟨z, hz, z', hz', hne, hs, he⟩ := h
  refine ⟨⟨z, d z⟩, mem_looksOf (List.mem_append_right _ hz), ⟨z', d z'⟩, mem_looksOf hz', hne, ?_⟩
  rcases z with _ | (h1 | _ | _)
  all_goals simp [hashVal] at hs
  rcases z' with _ | (h2 | _ | _)
  all_goals simp [hashVal] at he
  show (Sum.inl (d (.inr (.hash h1))) : Dig ⊕ Point) = Sum.inl (d (.inr (.hash h2)))
  exact congrArg Sum.inl he

theorem servedC_le (d : Drawn) (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (w : Party G → Dig) (r : Rest) :
    ∀ (A' : Prog (Move G) Move.Reply α) (t : P.σ) (T : Side Nothing) (hist : List Point) (b : Bool),
      (b = true → EC (looksOf d hist)) →
      P.toFed.marked (Tables.of k r d) (CT (Tables.of k r d)) A' t b hist ≤
        (lawWith (hostFC d k P w) (served A') (some t, T, looksOf d hist)).toOuterMeasure {r | EC r.2.2.2} := by
  have hg := pt_of k r d
  intro A'
  induction A' with
  | ret a =>
    intro t T hist b hb
    simp only [served, Prog.serve, Prog.bind, lawWith, hostFC_finish, PMF.pure_bind, Fed.marked, distOn,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    cases b
    · simp
    · simp [hb rfl]
  | draw q f ih =>
    intro t T hist b hb
    simp only [served, Prog.serve, Prog.bind, lawWith, Fed.marked, distOn, PMF.toOuterMeasure_bind_apply] at ih ⊢
    exact ENNReal.tsum_le_tsum fun c => by gcongr; exact ih c t T hist b hb
  | ask y f ih =>
    intro t T hist b hb
    rw [marked_ask_prog P _ (CT (Tables.of k r d)) y f t b hist]
    simp only [hg]
    simp only [served, Prog.serve, Prog.bind, lawWith, PMF.toOuterMeasure_bind_apply] at ih ⊢
    cases hy : y.isOra with
    | true =>
      rw [hostFC_ora d k P w hy, tsum_map_mul]
      obtain ⟨f0, -, e⟩ := hP.ora y t hy
      have e' : ∀ u, P.step y u t = P.step y 0 t := fun u => by rw [e u, e 0]
      simp only [e']
      have tf : ∀ u (x : List Point), decide (CT (Tables.of k r d) y u hist x) = false := fun u x => by simp [CT, hy]
      have hk : ∀ x : List Point, y.keep hist x = hist := fun x => by simp [Move.keep, hy]
      simp only [tf, Bool.or_false, hk]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact ENNReal.tsum_le_tsum fun x => by gcongr; exact ih x.1.1 x.1.2 T hist b hb
    | false =>
      rw [hostFC_msg d k P w hy, tsum_bind_mul]
      refine ENNReal.tsum_le_tsum fun u => ?_
      gcongr
      rw [tsum_map_mul]
      refine ENNReal.tsum_le_tsum fun x => ?_
      gcongr
      have hk : y.keep hist x.2 = hist ++ x.2 := by simp [Move.keep, hy]
      rw [hk, looksOf_append]
      refine ih x.1.1 x.1.2 T (hist ++ x.2) _ fun h => ?_
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact EC_mono (fun a ha => by rw [← looksOf_append]; exact List.mem_append_right _ ha) (hb h)
      · exact collides_EC k r d (of_decide_eq_true h).2
end Refine.MoulinMajorityFull
