import Rime.Mldsa87.Masked.Proof.Box.CallSets
import Rime.Mldsa87.Masked.Proof.Box.ManySpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Anew
open Rime.Mldsa87.Constants (wide)
attribute [local irreducible] cells choose
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
abbrev Now (ρ : Row) (W : World ρ.n) := State ρ W (Sums.Content ρ W)
def spots (k : Start) (mu : Dig) (off : Masked.Wraps ρ) (m : Fin ρ.K) (x : Pair) : Fin 8 → Bytes :=
  points mu (cellsAt k.A ρ.t ρ.hidden (off m) (image k.A x))
def Full (c : Sums.Content ρ W) : Prop := ∀ j ∈ c.honest, (c.x j).isSome
def joined (c : Sums.Content ρ W) (i : Fin ρ.n) (x : Fin ρ.K → Pair) : Sums.Content ρ W := { c with x := update c.x i (some x) }
theorem full_joined (c : Sums.Content ρ W) (i x x') : Full (joined c i x) ↔ Full (joined c i x') := by
  refine forall₂_congr fun j _ => ?_
  by_cases e : j = i
  · subst e; simp [joined]
  · simp [joined, update_of_ne e]
def code : (x : Sums.Call ρ W) → Now ρ W → C Pair (x.Reply × Now ρ W)
  | .f y, s => (·, s) <$> rd s.k.g blank y
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if ¬ s.lost ∧ i ∈ c.honest ∧ c.x i = none then
        if ¬ c.spoilt ∧ Full (joined c i 0) then
          (fun d => (some fun k => cellOf (image s.k.A ((d k).getD 0).1), { s with
            contents := s.contents.set m { joined c i fun k => ((d k).getD 0).1 with picks := some fun k => (pickOn s.k.g ρ.hidden
              (∑ C, img C) c.mu (cellsAt s.k.A ρ.t ρ.hidden (off k) (image s.k.A ((d k).getD 0).1)) ((d k).getD 0).2) } })) <$>
            sets (fun _ => wide 1 ρ.V 0) (spots s.k c.mu off)
        else sample (each ρ.K fun _ => wide 1 ρ.V 0) >>= fun x =>
          pure (some fun k => cellOf (image s.k.A (x k)), { s with contents := s.contents.set m (joined c i x) })
      else pure (none, s)
    | _, _ => pure (none, s)
  | x, s => (held C' .exact x s).via fun y => call (Ask.ask y)
def close (wins : Sums.Content ρ W → Bytes → Prop) (o : Bytes × Bytes) (s : Now ρ W) : C Pair Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, ∀ c ∈ s.contents, wins c x)) <$>
    pointOf (rd s.k.g blank) ⟨s.k.rho, s.k.A, high (∑ C, img C)⟩ o.1 o.2
variable (ρ W) in
def begin (φ : Figures) : PMF ((Key × Mat) × Now ρ W) := (startLaw (Masked.setting ρ W) true).map fun k =>
  ((k.rho, k.A), ⟨k, false, none, fun _ => none, true && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩)
def full (l : List (Sums.Content ρ W)) : ℕ := l.countP fun c => Full c
theorem full_le (l : List (Sums.Content ρ W)) : full l ≤ l.length := List.countP_le_length
theorem full_set {l : List (Sums.Content ρ W)} {m c} (h : l[m]? = some c) (c' : Sums.Content ρ W) :
    full (l.set m c') + (if Full c then 1 else 0) = full l + if Full c' then 1 else 0 := by
  induction l generalizing m with
  | nil => cases h
  | cons a l ih =>
    cases m with
    | zero => cases h; simp only [full, List.set_cons_zero, List.countP_cons, decide_eq_true_eq]; omega
    | succ m => have := ih (m := m) h; simp only [full, List.set_cons_succ, List.countP_cons] at this ⊢; omega
theorem full_keep {l : List (Sums.Content ρ W)} {m c c'} (h : l[m]? = some c) (e : Full c ↔ Full c') : full l ≤ full (l.set m c') := by
  have := full_set h c'; simp only [e] at this; omega
def Next (s : Now ρ W) (j : ℕ) (t : Now ρ W) : Prop := full s.contents + j ≤ full t.contents ∧
  (t.contents.length = s.contents.length ∨ t.contents.length = s.contents.length + 1 ∧ s.contents.length < W.qS) ∧
  t.k = s.k ∧ (s.lost → t.lost)
theorem next_refl (s : Now ρ W) : Next s 0 s := ⟨le_rfl, .inl rfl, rfl, id⟩
theorem code_counts (x : Sums.Call ρ W) (s : Now ρ W) : ∃ j, (¬ x.isOra → Cost (code C' x s) (j * ρ.K * 8)) ∧
    Law.Calls isSet (code C' x s) (j * ρ.K) ∧ full s.contents + j ≤ s.contents.length ∧ Leaves (Next s j ·.2) (code C' x s) := by
  cases x with
  | f y => exact ⟨0, fun h => (h rfl).elim, Law.calls_map.2 (Law.calls_mono (sets_rd ..) (Nat.zero_le _)), full_le _,
      leaves_map _ fun _ => next_refl s⟩
  | tries => exact ⟨0, fun _ => trivial, trivial, full_le _, le_rfl, .inl rfl, rfl, id⟩
  | deal img =>
    refine ⟨0, fun _ => trivial, trivial, full_le _, ?_⟩
    show Next s 0 (deal C' img s).2
    unfold deal; split_ifs <;> exact ⟨le_rfl, .inl rfl, rfl, id⟩
  | load i E =>
    refine ⟨0, fun _ => trivial, trivial, full_le _, ?_⟩
    show Next s 0 (load C' i E s).2
    unfold load; split
    · dsimp only; split_ifs <;> first | exact ⟨le_rfl, .inl rfl, rfl, id⟩ | exact ⟨le_rfl, .inl rfl, rfl, fun _ => rfl⟩
    · exact next_refl s
  | start S mu =>
    refine ⟨0, fun _ => trivial, trivial, full_le _, ?_⟩
    show Next s 0 (start _ s).2
    unfold start; split_ifs with h
    · exact ⟨by simp [full], .inr ⟨by simp, h.1⟩, rfl, id⟩
    · exact next_refl s
  | sign m i c₀ =>
    refine ⟨0, ?_⟩
    simp only [code, held]; split
    · rename_i c hc; split
      · refine ⟨fun _ _ _ => trivial, fun _ _ => trivial, full_le _, fun u => ⟨?_, .inl (List.length_set ..), rfl, id⟩⟩
        exact full_keep hc (by exact Iff.rfl)
      · exact ⟨fun _ => trivial, trivial, full_le _, next_refl s⟩
    · exact ⟨fun _ => trivial, trivial, full_le _, next_refl s⟩
  | bind m i off =>
    simp only [code]; split
    · rename_i img c _ hc; split_ifs with h l
      · have no : ¬ Full c := fun u => by have := u i h.2.1; rw [h.2.2] at this; cases this
        have up (c' : Sums.Content ρ W) (u : Full c') : full s.contents + 1 = full (s.contents.set m c') := by
          have := full_set hc c'; rw [if_neg no, if_pos u] at this; omega
        refine ⟨1, fun _ => cost_map _ (cost_mono cost_sets (by omega)), Law.calls_map.2 (Law.calls_mono count_sets (by omega)), ?_,
          leaves_map _ fun d => ⟨(up _ (by exact (full_joined c i _ _).1 l.2)).le, .inl (List.length_set ..), rfl, id⟩⟩
        exact (up _ l.2).trans_le ((full_le _).trans_eq (List.length_set ..))
      · have no : ¬ Full c := fun u => by have := u i h.2.1; rw [h.2.2] at this; cases this
        refine ⟨0, fun _ _ _ => trivial, fun _ _ => trivial, full_le _, fun x => ⟨?_, .inl (List.length_set ..), rfl, id⟩⟩
        have := full_set hc (joined c i x); rw [if_neg no] at this; dsimp only; omega
      · exact ⟨0, fun _ => trivial, trivial, full_le _, next_refl s⟩
    · exact ⟨0, fun _ => trivial, trivial, full_le _, next_refl s⟩
theorem run_drawn {S α β γ : Type} {m ε G new} (f : α × ℕ × Cover → β) (q : PMF γ) (k : γ → α) (t) :
    (q.bind fun u => PMF.pure (f (k u, t))) = (Anew.run m ε G new (sample q >>= fun u => pure (k u) : C S α) t).map f :=
  ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))).symm
variable {φ : Figures} {y top : ℝ}
theorem world_stage (H : φ.HoldsMasked ρ y top) (new : Bool) (wins) (B : Caller ρ W) :
    (world (W.qS * ρ.K) (φ.e * φ.cell) new (begin ρ W φ) (code C') (close wins)).chance B =
      (Game.on (fun _ : Bytes => unif Out) (first φ true true) (held C' (if new then .fresh else .exact)) (ending wins)).chance B := by
  refine world_eq (fun s T => { s with set := merge blank T }) (fun s => full s.contents * ρ.K)
    (fun s => (¬ s.lost → φ.Good s.k.A) ∧ s.contents.length ≤ W.qS)
    (fun G => ?_) (fun y hy => ?_) (fun x s J => ?_) (fun G x s c T J hc hT => ?_) (fun G a s c T => ?_) B
  · rw [begin, PMF.map_comp, first, fixed_bind, Anew.fixed_sample]
    refine congrArg _ (funext fun k => congrArg PMF.pure (Prod.ext rfl ?_))
    dsimp only [comp]; congr 1; funext y; simp [merge]
  · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨fun h => by by_contra g; exact h (by simp [g]), Nat.zero_le _⟩
  · obtain ⟨j, -, a, -, b⟩ := code_counts C' x s
    refine ⟨_, a, bind_pure (code C' x s) ▸ leaves_bind (f := pure) b fun y u => ?_⟩
    exact ⟨add_mul _ j ρ.K ▸ Nat.mul_le_mul_right _ u.1, fun h => u.2.2.1 ▸ J.1 fun l => h (u.2.2.2 l),
      by have := J.2; have := u.2.1; omega⟩
  · obtain ⟨j, -, -, fit, -⟩ := code_counts C' x s
    obtain ⟨k, asked, img, shares, lost, contents, set⟩ := s
    cases x with
    | f y => simp only [held, code, fixed_map, fixed_read, run_map, run_rd, PMF.pure_map]
    | tries => exact Eq.trans (by rfl) (run_done _ _ _)
    | deal v => simp only [held, code, Hop.via_pure, run_pure, PMF.pure_map, deal]; split_ifs <;> rfl
    | load i E =>
      simp only [held, code, Hop.via_pure, run_pure, PMF.pure_map, load]
      cases img with
      | none => rfl
      | some img => dsimp only; split_ifs <;> rfl
    | start S mu => simp only [held, code, Hop.via_pure, run_pure, PMF.pure_map, start]; split_ifs <;> rfl
    | sign m i c₀ =>
      simp only [held, code]
      rcases contents[m]? with _ | c
      · exact Eq.trans (by rfl) (run_done _ _ _)
      dsimp only
      rcases c.x i with _ | x <;> rcases shares i with _ | E <;> rcases c.flags i with _ | fl <;>
        first | exact Eq.trans (by rfl) (run_done _ _ _) | exact Eq.trans (by rfl) (run_drawn _ _ _ _)
    | bind m i off =>
      simp only [held, code]
      rcases img with _ | img
      · exact Eq.trans (by rfl) (run_done _ _ _)
      rcases hc' : contents[m]? with _ | a
      · exact Eq.trans (by rfl) (run_done _ _ _)
      dsimp only
      by_cases h : ¬ lost ∧ i ∈ a.honest ∧ a.x i = none
      swap
      · rw [if_neg h, if_neg h]; exact Eq.trans (by rfl) (run_done _ _ _)
      rw [if_pos h, if_pos h, fixed_bind, Anew.fixed_sample]
      simp only [show ((if new then Stage.fresh else .exact) = .early) = False by cases new <;> simp, if_false]
      by_cases l : ¬ a.spoilt ∧ Full (joined a i 0)
      swap
      · rw [if_neg l]
        refine Eq.trans (congrArg _ (funext fun x => congrArg (fixed G) (if_neg fun u => l ⟨u.1, (full_joined a i x 0).1 u.2⟩))) ?_
        exact Eq.trans (by rfl) (run_drawn _ _ _ _)
      refine (congrArg _ (funext fun x => congrArg (fixed G) (if_pos ⟨l.1, (full_joined a i 0 x).1 l.2⟩))).trans ?_
      have fit (m : Fin ρ.K) : Fits (φ.e * φ.cell) (wide 1 ρ.V 0) (spots k a.mu off m) fun _ => True :=
        fits H.common k.A a.mu (off m) (fun x => (H.common.flat k.A (J.1 h.1) _ rfl 1 le_rfl 0 x).1) _
      have room : c + ρ.K ≤ W.qS * ρ.K := by
        have no : ¬ Full a := fun u => by have := u i h.2.1; rw [h.2.2] at this; cases this
        have e := full_set hc' (joined a i 0); rw [if_neg no, if_pos l.2] at e
        have : full contents + 1 ≤ W.qS := by have := full_le (contents.set m (joined a i 0)); have := J.2; simp at *; omega
        have := Nat.mul_le_mul_right ρ.K this; rw [add_mul] at this; dsimp only at hc; omega
      rw [if_pos l, run_map, PMF.map_comp]
      cases new
      · obtain rfl := hT rfl
        rw [sets_old fit room, PMF.map_comp]
        refine congrArg _ (funext fun x => ?_)
        simp only [Bool.false_eq_true, if_false, reduceCtorEq]
        rw [fixed_bind, fixed_each G (v := fun m i => G (spots k a.mu off m (x m) i)) fun m => fixed_each G fun i => rfl, PMF.pure_bind]
        simp only [comp, Option.getD_some, Anew.look, Option.getD_none, spots]; rfl
      · rw [sets_new fit room, PMF.map_bind]
        refine congrArg _ (funext fun x => ?_)
        simp only [if_true]
        rw [fixed_bind, Anew.fixed_sample, PMF.map_comp]
        refine congrArg _ (funext fun o => congrArg PMF.pure (Prod.ext rfl ?_))
        dsimp only [comp]; congr 1
        exact (merge_blank_puts _ (fun _ _ => length_points ..) _).symm
  · unfold close ending; dsimp only; cases s.img with
    | none => exact Eq.trans (by rfl) (run_done _ _ _)
    | some t => simp only [Option.elim, fixed_map, run_map, PMF.map_comp]; rw [run_pointOf (S := Pair) _ _ _ _ _ c, PMF.map_comp]; rfl
theorem freshens (T : Tools) : Freshens := fun ρ W C' φ _ _ B weak _ _ H v bounds => by
  have pos : 0 ≤ φ.e * φ.cell := mul_nonneg (zero_le_one.trans H.common.e.1) H.common.signs.2.2.1
  have := near (W.qS * ρ.K) _ false (begin ρ W φ) (code C') (close fun c x =>
    if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x) T Sums.Call.isOra
    (fun s => (s.contents.length - full s.contents + (W.qS - s.contents.length)) * ρ.K * 8 + 8) (8 * (W.qS * ρ.K) + 8) pos ?_
    (fun y hy => ?_) ?_ ?_ B v bounds
  · rwa [world_stage C' H, world_stage C' H] at this
  · intro x s h; cases x <;> first | exact ora_rd .. | cases h
  · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    simp only [List.length_nil, Nat.zero_sub, Nat.sub_zero, zero_add]; omega
  · intro x s h
    obtain ⟨j, a, -, b, c⟩ := code_counts C' x s
    have e : j * ρ.K ≤ (s.contents.length - full s.contents + (W.qS - s.contents.length)) * ρ.K := Nat.mul_le_mul_right _ (by omega)
    refine ⟨_, a h, by omega, bind_pure (code C' x s) ▸ leaves_bind (f := pure) c fun y u => ?_⟩
    have : (y.2.contents.length - full y.2.contents + (W.qS - y.2.contents.length) + j) * ρ.K ≤
      (s.contents.length - full s.contents + (W.qS - s.contents.length)) * ρ.K :=
      Nat.mul_le_mul_right _ (by have := u.1; have := u.2.1; have := full_le y.2.contents; omega)
    rw [add_mul] at this; show _ ≤ _; omega
  · intro a s; unfold close; cases s.img with
    | none => trivial
    | some t => exact cost_map _ (cost_mono (cost_pointOf ..) (by omega))
end Rime.Mldsa87.MaskedForm.Core.Many
