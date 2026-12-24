import Moulin.Counted.MetSize
import MoulinHelped.Adaptive.Counted.Witness.Met
import MoulinHelped.Adaptive.Counted.Witness.Script
/-! # A program that visits all runs at each fall does not fit the count -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 1100
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Met
open Cost.Data (code)
open MoulinHelped.Adaptive.Witness (afterAll afterAll_falls afterAll_opened afterAll_runs corrupt_at)
open MoulinHelped.Adaptive.Witness.Won (script_falls)
variable {m : ℕ}

/-! ## The game takes all moves -/
theorem trios_fit : (trios m).Fit := fit_rows (k := 3) le_rfl (by decide) (Dvd.intro _ rfl) (fun _ => rfl) (fun _ => rfl) fun _ =>
  ⟨show 1 ≤ 1 ∧ 1 < 3 by decide, show max 3 (2 * 1 + 1) ≤ 3 by decide, rfl⟩
theorem second_mem (ρ : Fin m) : second ρ ∈ (trios m).members ρ := mem_filter.2 ⟨mem_univ _, show (3 * ρ.val + 1) / 3 = ρ by omega⟩
theorem second_inj : Injective (second (m := m)) := fun a b e => Fin.ext (by have : 3 * a.val + 1 = 3 * b.val + 1 := congrArg Fin.val e; omega)
abbrev opens (ρ : Fin m) : Call (trios m) := .start (second ρ) (.keygen ρ) []
abbrev drops (ρ : Fin m) : Call (trios m) := .fall (second ρ)
theorem answer_opens (ρ : Fin m) {z : Stand (trios m)} (h0 : z.falls = []) (hl : z.w.runs.length < m) :
    ∃ r w, z.answer (opens ρ).act = pure (r, { z with w := w }) ∧ Front.begun { z with w := w } = Front.begun z ++ [(second ρ, .keygen ρ)] := by
  have f0 : z.fallen = ∅ := by rw [Stand.fallen, h0]; rfl
  let _ := Bad.of z.fallen
  have k := ((trios_fit (m := m)).2 ρ).2.2.resolve_left (nonempty_iff_ne_empty.1 ⟨_, second_mem ρ⟩)
  refine ⟨_, _, congrArg (_ <$> StateT.run · _) (if_pos ⟨⟨subset_rfl, ⟨_, second_mem ρ⟩, k.2.1, trivial⟩, ?_, hl, rfl⟩), by simp [Front.begun, Run.send]⟩
  simp [Task.parties, corrupt_at, f0, second_mem]
theorem serve_opens {P} (o : Win) (xs : List (Act (trios m))) : ∀ (l : List (Fin m)) (z : Stand (trios m)), z.falls = [] → z.opened = [] →
    z.w.runs.length + l.length = m → (∀ y : Stand (trios m), y.falls = [] → y.opened = [] →
      Front.begun y = Front.begun z ++ l.map (fun ρ => (second ρ, .keygen ρ)) → Leaves P ((Adaptive.Witness.script o xs).serve Stand.answer y)) →
      Leaves P ((Adaptive.Witness.script o (l.map (fun ρ => (opens ρ).act) ++ xs)).serve Stand.answer z)
  | [], z, h0, ho, _, h => h z h0 ho (List.append_nil _).symm
  | ρ :: l, z, h0, ho, hl, h => by
    rw [List.length_cons] at hl
    obtain ⟨r, w, e, hw⟩ := answer_opens ρ h0 (by omega)
    have := congrArg List.length hw
    show Leaves P ((z.answer (opens ρ).act).bind _)
    rw [e]
    exact serve_opens o xs l { z with w := w } h0 ho (by simp [Front.begun] at this ⊢; omega) fun y a b c => h y a b (by rw [c, hw]; simp)
/-- No run is at a least holder, since the least party of a committee neither starts nor falls. -/
theorem sweep_capped {z : Stand (trios m)} (f : ∀ j ∈ z.fallen, ∃ ρ, second ρ = j) (o : z.opened = [])
    (r : ∀ y ∈ Front.begun z, ∃ ρ : Fin m, (second ρ, .keygen ρ) = y) : z.Capped := fun D hD => ⟨fun t => by
  refine (List.countP_eq_zero.2 fun a ha u => ?_).le.trans (Nat.zero_le _)
  obtain ⟨ρ, e⟩ := r _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have lead := (of_decide_eq_true u).1
  simp only [← e₁, ← e₂, Task.IsLeader, corrupt_at] at lead
  let j : Party (trios m) := ⟨3 * ρ, by have := ρ.2; show _ < 3 * m; omega⟩
  exact absurd (min_le_of_eq (a := j) (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, show 3 * ρ.val / 3 = ρ by omega⟩, fun v =>
    let ⟨_, e⟩ := f _ (hD v); by have : 3 * _ + 1 = 3 * ρ.val := congrArg Fin.val e; omega⟩) lead) (Nat.not_succ_le_self _), by simp [o]⟩
theorem sweep_ends : EndsIn (sweep m) fun z => z.w.runs.length = m ∧ #z.fallen = m ∧ z.Capped := by
  have nd : ((List.finRange m).map second).Nodup := (List.nodup_finRange m).map second_inj
  have bears : (trios m).Bears ((List.finRange m).map second).toFinset := fun ρ => (card_le_one.2 fun a ha b hb => by
    simp only [mem_inter, Setup.members, mem_filter, List.mem_toFinset, List.mem_map] at ha hb
    obtain ⟨⟨-, ha⟩, i, -, rfl⟩ := ha
    obtain ⟨⟨-, hb⟩, j, -, rfl⟩ := hb
    exact congrArg second (Fin.ext (((mem_filter.1 (second_mem i)).2.symm.trans ha).trans (hb.symm.trans (mem_filter.1 (second_mem j)).2)))).trans_eq rfl
  unfold EndsIn sweep sweeping
  rw [front_script, List.map_append, List.map_map, List.map_map]
  refine serve_opens _ _ _ _ rfl rfl (by simp [Stand.init, GameState.init]) fun z h0 ho hl => ?_
  have := script_falls (Win.shareModQ 0 0) ((List.finRange m).map second) z (by rwa [h0]) (by rwa [h0])
  rw [List.map_map] at this
  replace hl := (afterAll_runs ((List.finRange m).map second) z).trans (hl.trans (List.nil_append _))
  refine (congrArg (Leaves _) this).mpr ⟨by simpa using congrArg List.length hl, ?_, sweep_capped ?_ ((afterAll_opened ..).trans ho) fun y v => ?_⟩
  · simp [Stand.fallen, afterAll_falls, h0, List.toFinset_card_of_nodup nd]
  · simp [Stand.fallen, afterAll_falls, h0]
  · exact (List.mem_map.1 ((congrArg (y ∈ ·) hl).mp v)).imp fun _ u => u.2
theorem num_size {n k : ℕ} (h : n < 2 ^ k) : (num n).size ≤ k + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem sizes_small (hm : m ≤ 2 ^ 89) (ρ : Fin m) : (code (Task.keygen ρ : Task (trios m))).size ≤ 92 ∧ (code (opens ρ)).size ≤ 200 ∧
    (code (drops ρ)).size ≤ 200 := by
  have a := num_size (k := 89) (ρ.2.trans_le hm)
  have b := num_size (n := 3 * ρ + 1) (k := 91) (by have := ρ.2; omega)
  have c := num_size (n := 1) (k := 4) (by decide)
  have d := num_size (n := 8) (k := 4) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · show 1 + (num ρ).size + 1 ≤ _; omega
  · show (num 1).size + ((num (3 * ρ + 1)).size + (1 + (num ρ).size + 1 + 1 + 1) + 1) + 1 ≤ _; omega
  · show (num 8).size + (num (3 * ρ + 1)).size + 1 ≤ _; omega
theorem out_small : (code (Win.shareModQ 0 0)).size ≤ 2567 := by
  have a := fun_size' (b := 1) (0 : Vec 5 Fq) fun _ => num_size (n := (0 : Fq).val) (k := 0) (by simp)
  have b := num_size (n := 3) (k := 2) (by decide)
  have e (y : Vec 5 Fq) : code (Win.shareModQ 0 y) = .pair (num 3) (.pair (num 0) (code y)) := rfl
  have c := num_size (n := 0) (k := 0) (by decide)
  rw [e]; simp only [Val.size] at b c ⊢; omega

/-! ## A walk costs the square -/
section
variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ z, Data (R' z)] {E : Library} {ρ b : ℕ} {α' : Type} [Data α'] {M : Reduction}
  {ok : Val → Prop} {o : Win} (some : ∀ z, ∃ r : R' z, (code r).size ≤ ρ)
include some
/-- Two claims on the ends of a run meet at one end. -/
theorem ends_both {β : Type} {P P' : β → ℕ → Prop} : ∀ {p : Cost.Run β} {a a'}, Cost.Ends R' E ρ P p a → Cost.Ends R' E ρ P' p a' →
    ∃ r k k', P r k ∧ P' r k'
  | .ret r, _, _, h, h' => ⟨r, _, _, h, h'⟩
  | .draw l _, _, _, h, h' => let ⟨v, hv⟩ := l.support_nonempty; ends_both (h v hv) (h' v hv)
  | .ask (.inl _) _, _, _, ⟨⟨x, e⟩, h⟩, h' => let ⟨r, hr⟩ := some x; ends_both (h x e r hr) (h'.2 x e r hr)
  | .ask (.inr z) _, _, _, h, h' => let ⟨v, hv⟩ := (E.law z.1 z.2).support_nonempty; ends_both (h v hv) (h' v hv)
theorem pay_drops {k} : ∀ (l : List (Fin m)) s n, Visits R' E ρ M k (l.map drops) s → M.Own α' R' E Call.isOra ρ b ok (script o (l.map drops)) s n →
    l.length * k ≤ n
  | [], _, _, _, _ => by simp
  | j :: l, s, n, w, h => by
    obtain ⟨r, u, _, ⟨h₁, -, h₂⟩, h₃, h₄⟩ := ends_both some h.2 w
    have := pay_drops l _ _ h₄ h₂
    rw [List.length_cons, add_mul]; omega
theorem pay_opens : ∀ (l : List (Fin m)) k s n, k + l.length = m → Visits R' E ρ M k (l.map opens ++ (List.finRange m).map drops) s →
    M.Own α' R' E Call.isOra ρ b ok (script o (l.map opens ++ (List.finRange m).map drops)) s n → m ^ 2 ≤ n
  | [], k, s, n, hk, w, h => by simpa [sq, show k = m from hk] using pay_drops some _ s n w h
  | j :: l, k, s, n, hk, w, h => by
    obtain ⟨r, u, _, ⟨-, -, h₂⟩, h₃⟩ := ends_both some h.2 w
    exact (pay_opens l _ _ _ (by rw [List.length_cons] at hk; omega) h₃ h₂).trans (Nat.sub_le _ _)
theorem pay_sweep {T i} (w : Walks R' E ρ M m i) (h : M.Costs Instance α' R' E Call.isOra ρ b (sweep m) (2 ^ 20) T ok) : m ^ 2 ≤ T := by
  have a := mat_size' i.1.2; have c := vec_size' i.2; have d : (code i.1.1).size = 8 * 32 + 2 := (bytes_size' _).trans (by rw [List.length_ofFn])
  have h := h i (show (code i.1.1).size + (code i.1.2).size + 1 + (code i.2).size + 1 ≤ _ by omega)
  obtain ⟨r, u, _, ⟨-, -, h₂⟩, h₃⟩ := ends_both some h w
  exact (pay_opens some _ _ _ _ (by simp) h₃ h₂).trans (Nat.sub_le _ _)
end

/-! ## A short program that walks -/
def pass : Code := .pair (.num 1) .snd
/-- The state is the list of starts. A fall passes along it. -/
def walker : Reduction := ⟨.pair (.num 0) (.num 0), .id, .ite (.comp (.op .eq) (.pair (.comp .fst .fst) (.num 1))) (.pair (.num 0) .id)
  (.pair (.num 0) (.comp .fst (.pair .snd (.comp (.loop pass) (.pair .snd .snd))))), .num 0⟩
variable (E : Library)
theorem fst_pair (a b : Val) : (a.pair b).fst = a := rfl
theorem snd_pair (a b : Val) : (a.pair b).snd = b := rfl
theorem passes : ∀ n s, ∃ w k, Cost.again (run E pass) n s = pure (w, k) ∧ n ≤ k ∧ (n < 2 ^ 91 → k ≤ 95 * n + 1)
  | 0, s => ⟨s, 1, rfl, by omega, by omega⟩
  | n + 1, s => by
    obtain ⟨w, k, e, h, h'⟩ := passes n s.snd
    have p : run E pass s = pure ((num 1).pair s.snd, 4) := by simp [pass, run]
    refine ⟨w, 4 + k + (n + 1).size, by simp [Cost.again, p, e, fst_pair, snd_pair], by omega, fun l => ?_⟩
    have := Nat.size_le.2 l; have := h' (by omega); omega
theorem run_opens {G : Setup} (j : Party G) (t l s) : let v := (code (Call.start j t l)).pair s
    run E walker.host v = pure ((num 0).pair v, 15) := by
  have e : (code (Call.start j t l)).fst = num 1 := rfl
  simp [walker, run, Op.run, fst_pair, snd_pair, e, Val.size]
theorem run_drops {G : Setup} (j : Party G) (s) : ∃ k, run E walker.host ((code (Call.fall j)).pair s) = pure ((num 0).pair s, k) ∧
    s.rounds ≤ k ∧ (s.rounds < 2 ^ 91 → k ≤ 95 * s.rounds + 40) := by
  obtain ⟨w, k, e, h, h'⟩ := passes E s.rounds s
  have f : (code (Call.fall j)).fst = num 8 := rfl
  have z := Nat.size_le.2 (show 8 < 2 ^ 4 by decide)
  refine ⟨_, by simp [walker, run, Op.run, fst_pair, snd_pair, f, e, Val.size]; rfl, by omega, fun l => by have := h' l; omega⟩
theorem walker_visits : ∀ (xs : List (Call (trios m))) k s, (∀ x ∈ xs, ∃ ρ, x = opens ρ ∨ x = drops ρ) → k ≤ s.rounds →
    Visits Hash E (2 ^ 14) walker k xs s
  | [], _, _, _, _ => trivial
  | x :: xs, k, s, hx, hk => by
    have go (k' s') := walker_visits xs k' s' fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨ρ, rfl | rfl⟩ := hx x List.mem_cons_self <;> unfold Visits
    · rw [run_opens]; exact go _ _ (Nat.succ_le_succ hk)
    · obtain ⟨_, e, h, -⟩ := run_drops E (second ρ) s
      rw [e]; exact ⟨hk.trans h, go _ _ hk⟩
/-- Each move costs at most 240 steps beside 95 for each item of the list. -/
theorem walker_own (hm : m ≤ 2 ^ 89) {o : Win} (ho : (code o).size ≤ 2567) : ∀ (xs : List (Call (trios m))) s n, (∀ x ∈ xs, ∃ ρ, x = opens ρ ∨ x = drops ρ) →
    s.rounds + xs.length ≤ 2 * m → xs.length * (240 + 190 * m) + 2570 ≤ n →
    walker.Own Prop Hash E Call.isOra (2 ^ 14) 1 (fun _ => True) (script o xs) s n
  | [], s, n, _, _, hn => ⟨trivial, show 1 + _ ≤ n by omega, ⟨False, by simp [code]⟩, show 1 ≤ n - (1 + _) by omega⟩
  | x :: xs, s, n, hx, hs, hn => by
    rw [List.length_cons] at hs hn
    rw [add_mul] at hn
    have go (s' n') := walker_own hm ho xs s' n' fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨ρ, rfl | rfl⟩ := hx x List.mem_cons_self <;> obtain ⟨-, a, b⟩ := sizes_small hm ρ <;> refine ⟨trivial, ?_⟩
    · show Cost.Ends _ _ _ _ (run E walker.host (Val.pair _ s)) _
      rw [run_opens]
      exact ⟨show 15 + _ ≤ n by omega, ⟨⟨_, rfl⟩, le_rfl⟩, go _ _ (show s.rounds + 1 + _ ≤ _ by omega) (show _ ≤ n - (15 + _) by omega)⟩
    · obtain ⟨k, e, -, h⟩ := run_drops E (second ρ) s
      have := h (by omega)
      show Cost.Ends _ _ _ _ (run E walker.host (Val.pair _ s)) _
      rw [e]
      exact ⟨show k + _ ≤ n by omega, ⟨⟨_, rfl⟩, le_rfl⟩, go s _ (by omega) (show _ ≤ n - (k + _) by omega)⟩

theorem walk_fails : WalkFails := ⟨MoulinHelped.Counted.Witness.sampler, fun m hm B ⟨lo, hi⟩ => by
  have all (x) (h : x ∈ sweeping m) : ∃ ρ, x = opens ρ ∨ x = drops ρ := by
    rcases List.mem_append.1 h with h | h <;> obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 h
    exacts [⟨ρ, .inl rfl⟩, ⟨ρ, .inr rfl⟩]
  have len : (sweeping m).length = 2 * m := by simp [sweeping, two_mul]
  refine ⟨⟨⟨trios_fit, le_rfl, MoulinHelped.Counted.Witness.samples, by simp only [trios]; omega, fun j => ?_, fun _ => by simp only [trios]; omega,
    Nat.zero_le _⟩, ⟨trios_fit, le_rfl, le_rfl, le_rfl, by dsimp only; omega⟩, brief_script len.le (fun x h => ?_) (out_small.trans (by dsimp only; omega)),
    sweep_ends⟩, fun y E c M i Q' R' α' _ _ _ ρ ok some walks lt h => (pay_sweep some walks h).not_gt lt,
    walker, by simp [walker, pass, Reduction.size, Code.size], fun E => ⟨fun _ => walker_visits E _ _ _ all (Nat.zero_le _), fun i hi => ?_⟩⟩
  · have := j.2; simp only [trios] at this ⊢; omega
  · obtain ⟨ρ, rfl | rfl⟩ := all x h
    exacts [⟨⟨(sizes_small hm ρ).1.trans (by norm_num), trivial⟩, Nat.zero_le _⟩, trivial]
  · refine ⟨show 3 + _ ≤ _ by nlinarith, ⟨⟨(), rfl⟩, le_rfl⟩, walker_own E hm out_small _ _ _ all (by rw [len]; exact (zero_add _).le) ?_⟩
    rw [len]
    show _ ≤ _ - (3 + _)
    exact Nat.le_sub_of_add_le (by nlinarith)⟩
end MoulinHelped.Adaptive.Counted.Witness
