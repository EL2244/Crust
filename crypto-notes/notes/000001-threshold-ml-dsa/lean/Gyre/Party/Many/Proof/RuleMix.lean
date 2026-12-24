import Gyre.Party.Many.Proof.RuleLevels
import Gyre.Party.Many.Proof.SeedMark
import Gyre.Party.Many.Proof.SeedStage
/-! # Seeds against quantum queries: the first game, and the mixed table -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted.Mix
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (level Tbl Fresh New only P₂ Hedged)
open Gyre.Party.Seeds.Lifted.Mix (level_cases)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal
variable {p : Setup} {K : ℕ} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder} {wide : Bool}
  {ids : Fin p.N → Seed} {links : Fin K → Seed} {a : ℕ}
  {x : Move p} {u : St p K} {L : ℕ} {r s t : Tbl} {w w' : Fresh p}

theorem at_lower {j} (hv : w.1 = w'.1) (h : ∀ i, level i < level j → w.2 i = w'.2 i) :
    at' κ g wide ids links x u w j = at' κ g wide ids links x u w' j := at'_level x u j hv h
theorem pull_off {j} (h : level j ≠ L) : (pull κ g wide ids links L r x u w).2 j = w.2 j := by simp only [pull, only, if_neg h, Option.elim]
theorem pull_on {j} (h : level j = L) : (pull κ g wide ids links L r x u w).2 j = (at' κ g wide ids links x u w j).elim (w.2 j) r := by
  simp only [pull, only, if_pos h]
theorem above_fst : (above κ g wide ids links L r x u w).1 = w.1 := by unfold above; dsimp only; split_ifs <;> rfl
theorem above_low {j} (h : level j ≤ L) : (above κ g wide ids links L r x u w).2 j = w.2 j := by
  unfold above; dsimp only; split_ifs <;> simp (disch := omega) only [pull_off]
theorem above_zero : above κ g wide ids links 0 s x u w = (w.1, taken κ K g wide ids links s x u.st u.gh w.1 w.2) := by
  refine Prod.ext rfl ?_
  have S := stages_staged (place_stages κ K g wide ids links x u.st u.gh w.1)
  refine S.uniq s w.2 _ _ (fun j => ?_) (S.fix s w.2)
  let w₁ := pull κ g wide ids links 1 s x u w
  let w₂ := pull κ g wide ids links 2 s x u w₁
  show (pull κ g wide ids links 3 s x u w₂).2 j = (at' κ g wide ids links x u (pull κ g wide ids links 3 s x u w₂) j).elim (w.2 j) s
  rcases level_cases j with h | h | h
  · rw [pull_off (by omega), pull_off (by omega), pull_on h, ← at_lower (w := pull κ g wide ids links 3 s x u w₂) (w' := w) rfl fun i c => by have := level_cases i; omega]
  · rw [pull_off (by omega), pull_on h, pull_off (by omega), ← at_lower (w := pull κ g wide ids links 3 s x u w₂) (w' := w₁) rfl fun i c => by rw [pull_off (by omega), pull_off (by omega)]]
  · rw [pull_on h, pull_off (by omega), pull_off (by omega), ← at_lower (w := pull κ g wide ids links 3 s x u w₂) (w' := w₂) rfl fun i c => by rw [pull_off (by omega)]]
theorem left_le {α : Type} {𝒜 : Run p α} {n} (hc : Law.Calls (fun y => !(y matches .hash _)) 𝒜 n) (u : St p K) (hn : u.m + n ≤ a) (hv : u.v = vaultOf links s)
    (φ : α → Drawn.State p → ℝ≥0∞) :
    mean (lawWith (left κ K g H E Ends dec wide ids links s) 𝒜 (u.st, u.gh)) (fun r => φ r.1 r.2.1) ≤
      mean (lawWith (D κ g H E Ends dec wide ids links a 0 same s) 𝒜 u) fun r => φ r.1 r.2.st := by
  induction 𝒜 generalizing u n with
  | ret => exact le_of_eq ((mean_pure _ _).trans (mean_pure (_, u) fun r => φ r.1 r.2.st).symm)
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b (hc b hb) u hn hv
  | ask x k ih =>
    have mv (x : Move p) (k : Except Abort Bytes → Run p α) (h₁ : 1 ≤ n) (ih : ∀ b (u : St p K), u.m + (n - 1) ≤ a → u.v = vaultOf links s →
        mean (lawWith (left κ K g H E Ends dec wide ids links s) (k b) (u.st, u.gh)) (fun r => φ r.1 r.2.1) ≤
          mean (lawWith (D κ g H E Ends dec wide ids links a 0 same s) (k b) u) fun r => φ r.1 r.2.st) :
        mean ((unif (Seed × Draw p)).map fun w => let d := taken κ K g wide ids links s x u.st u.gh w.1 w.2
            let y := apply κ K g H E Ends dec wide ids (vaultOf links s) x u.st d; (y.1, y.2, ghost u.st y.2 u.gh d))
          (fun b => mean (lawWith (left κ K g H E Ends dec wide ids links s) (k b.1) b.2) fun r => φ r.1 r.2.1) ≤
        mean ((unif (Fresh p)).map fun w => step κ g H E Ends dec wide ids links a x u (above κ g wide ids links 0 s x u w))
          fun b => mean (lawWith (D κ g H E Ends dec wide ids links a 0 same s) (k b.1) b.2) fun r => φ r.1 r.2.st := by
      rw [mean_map, mean_map]
      refine mean_mono _ fun w _ => ?_
      rw [above_zero, step, if_neg (by omega), hv]
      exact ih _ ⟨_, _, _, _, u.m + 1, _⟩ (by dsimp only; omega) rfl
    simp only [lawWith, mean_bind]
    cases x
    case hash y => exact (mean_pure _ _).trans_le ((ih _ (hc.2 _) u hn hv).trans_eq (mean_pure (_, u) fun b =>
      mean (lawWith (D κ g H E Ends dec wide ids links a 0 same s) (k b.1) b.2) fun r => φ r.1 r.2.st).symm)
    all_goals exact mv _ k hc.1 fun b u h => ih b (hc.2 b) u h
theorem _root_.Gyre.Party.Many.Seeds.Lifted.begins : Begins := fun p K κ g H E Ends dec wide ids links a hN s NG N 𝒜 hc => by
  have := mean_le_of_coupled (runs_rel (Inv := Tie κ s ids links)
    (fun x r u T => step_tie (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) hN T x) 𝒜 (Tie.start κ s ids links))
    (F := fun r => ind (Wins κ H E ids (Party.oracles κ (merge g s)) (·.sharing) logOf NG N r.1 r.2))
    (F' := fun r => ind (Won κ g H E ids NG N r.1 r.2.1)) (fun _ => ind_le_one _) fun a b h => ind_mono fun w => h.1 ▸ h.2.won w
  exact this.trans ((left_le hc (start links (vaultOf links s)) (by simp [start]) rfl fun y s => ind (Won κ g H E ids NG N y s)).trans
    (mean_mono _ fun _ _ => ind_mono .inl))

/-! ## The mixed table -/
theorem at_tag {j y} (h : y ∈ at' κ g wide ids links x u w j) : (y.1, y.2.2) = slotTag j := (kind_of h).tag
theorem pull_congr (h : ∀ j, level j = L → ∀ y ∈ at' κ g wide ids links x u w j, r y = s y) :
    pull κ g wide ids links L r x u w = pull κ g wide ids links L s x u w := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases c : level j = L
  · rw [pull_on c, pull_on c]
    cases e : at' κ g wide ids links x u w j with
    | none => rfl
    | some y => exact h j c y e
  · rw [pull_off c, pull_off c]
theorem step_dead (h : u.dead) : (step κ g H E Ends dec wide ids links a x u w).2.dead := by unfold step; split; exacts [h, .inl h]
theorem mix_le {base : Eff p K} {P : Set Pt} (hL : 1 ≤ L ∧ L ≤ 3) {Inv : St p K → Prop}
    (high : ∀ x u w j, L < level j → ∀ y ∈ at' κ g wide ids links x u w j, y ∉ P)
    (own : ∀ x u w, Inv u → u.m < a → (∀ j, level j = L → ∀ y ∈ at' κ g wide ids links x u (base x u w) j, y ∈ P) ∨
      ∃ c ∈ dealing κ g x u.st, c.1 ∈ Dealt u.τ)
    (keep : ∀ x u w w', Inv u → (∀ j, level j < L → w'.2 j = (base x u w).2 j) → Inv (step κ g H E Ends dec wide ids links a x u w').2)
    (NG N : ℕ) (𝒜 : Run p _) (u : St p K) (hu : Inv u) :
    mean (lawWith (D κ g H E Ends dec wide ids links a (L - 1) base (P.piecewise t s)) 𝒜 u) (fun r => ind (Over κ g H E ids NG N r)) ≤
      mean (lawWith (W κ g H E Ends dec wide ids links a L base P s t true) 𝒜 u) fun r => ind (Over κ g H E ids NG N r) := by
  have free {α : Type} (P : Run p α) : P.Spent (fun _ => 0) 0 := by induction P <;> simp_all [Prog.Spent]
  have low (x u w j) (h : level j < L) : (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w))).2 j = (base x u w).2 j := by
    rw [above_low h.le, pullNew]; split; exacts [pull_off h.ne, rfl]
  have fst (x u w) : (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w))).1 = (base x u w).1 := by
    rw [above_fst, pullNew]; split <;> rfl
  have one (x u w) (hu : Inv u) : let y := step κ g H E Ends dec wide ids links a x u (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w)))
      y.2.dead ∨ step κ g H E Ends dec wide ids links a x u (above κ g wide ids links (L - 1) (P.piecewise t s) x u (base x u w)) = y := by
    intro y
    by_cases hm : a ≤ u.m
    · exact .inr (by simp only [y, step, if_pos hm])
    have sm {j} (h : level j = L) := at_lower (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) (x := x) (u := u) (j := j) (fst x u w)
      fun i c => low x u w i (h ▸ c)
    by_cases nw : New u.τ (only L (at' κ g wide ids links x u (base x u w)))
    swap
    · refine .inl (by
        simp only [y, step, if_neg hm]
        refine .inr (.inl fun c => nw ⟨fun j z hz => ?_, fun j j' z hz hz' => ?_⟩)
        all_goals simp only [only, Option.mem_def, Option.ite_none_right_eq_some] at *
        exacts [c.1 j z ((sm hz.1).trans hz.2), c.2 j j' z ((sm hz.1).trans hz.2) ((sm hz'.1).trans hz'.2)])
    rcases own x u w hu (by omega) with h | h
    · refine .inr (congrArg _ ?_)
      have up (K : ℕ) (hK : L < K) (w) : pull κ g wide ids links K (P.piecewise t s) x u w = pull κ g wide ids links K s x u w :=
        pull_congr fun j c y hy => Set.piecewise_eq_of_notMem _ _ _ (high x u w j (c ▸ hK) y hy)
      rw [pullNew, if_pos nw, ← pull_congr (r := P.piecewise t s) fun j c y hy => Set.piecewise_eq_of_mem _ _ _ (h j c y hy)]
      obtain rfl | rfl | rfl : L = 1 ∨ L = 2 ∨ L = 3 := by omega
      all_goals simp [above, up]
    · exact .inl (by simp only [y, step, if_neg hm]; exact .inr (.inr h))
  refine until_lost (c := fun _ => 0) (J := fun _ u => Inv u) (Lost := fun u => u.dead) (Rel := Eq) (fun x n u _ hu r hr => ?_) (fun x n u _ _ hu e => ?_)
    (fun _ => ind_le_one _) (fun r h => ind_pos (.inr (.inr h))) (fun _ _ _ e => e ▸ le_rfl) (free 𝒜) hu (.inr rfl)
  · cases x
    case hash => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨hu, id⟩
    all_goals obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨keep _ u w _ hu (low _ u w), step_dead⟩
  · subst e
    cases x
    case hash y =>
      refine Coupled.pure ((Classical.em u.dead).imp_right fun d => ⟨?_, rfl⟩)
      simp only [seen, seenW, d, if_pos (show L - 1 < 3 by omega), not_false_eq_true, and_self, if_true]
    all_goals exact coupled_maps fun w => (one _ u w hu).imp_right fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
/-- The ghost holds the seeds of `k`. -/
def Seeded (k : Early p a) (u : St p K) : Prop := u.gh.length = u.st.procs.length ∧ (∀ y ∈ u.st.procs, Fine y ∧ y.member.1.calls ≤ u.m) ∧
  ∀ e ∈ u.gh, ∃ j, e = (bs (k j).2, List.ofFn (hsd (k j).2))
theorem seeded_step {k : Early p a} (h : Seeded k u) (e : ∀ j, level j < 2 → w'.2 j = (early k x u w).2 j) :
    Seeded k (step κ g H E Ends dec wide ids links a x u w').2 := by
  unfold step; split
  · exact h
  rename_i hm
  have c := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := u.v) x w'.2 fun y hy => (h.2.1 y hy).1
  have old (y) (hy : y ∈ u.st.procs) : Fine y ∧ y.member.1.calls ≤ u.m + 1 := ⟨(h.2.1 y hy).1, (h.2.1 y hy).2.trans (Nat.le_succ _)⟩
  unfold Seeded ghost; dsimp only
  rcases c with ⟨c, -⟩ | ⟨_, _, _, y, -, c, f, -, z⟩ | ⟨n, _, _, y, z, -, hy, c, G, k₁, -⟩ | ⟨n, _, y, z, -, -, hy, c, G, -⟩ <;> rw [c]
  · rw [if_neg (lt_irrefl _)]; exact ⟨h.1, old, h.2.2⟩
  · rw [if_pos (by simp)]
    refine ⟨by simp [h.1], fun v hv => (List.mem_append.1 hv).elim (old v) fun hv => by rw [List.mem_singleton.1 hv]; exact ⟨f, by omega⟩,
      fun v hv => (List.mem_append.1 hv).elim (h.2.2 v) fun hv => ⟨⟨u.m, by omega⟩, ?_⟩⟩
    rw [List.mem_singleton.1 hv]
    simp only [bs, hsd, e (.batch _) Nat.one_lt_two, e (.hedgeSeed _) Nat.one_lt_two, early, timed, dif_pos (show u.m < a by omega)]
  · rw [List.length_set, if_neg (lt_irrefl _)]
    exact ⟨h.1, fun v hv => (List.mem_or_eq_of_mem_set hv).elim (old v) fun hv => hv ▸ ⟨G.fine, k₁ ▸ (old y (List.mem_of_getElem? hy)).2⟩, h.2.2⟩
  · have := (h.2.1 y (List.mem_of_getElem? hy)).2
    obtain ⟨G, k₁⟩ := G
    rw [List.length_set, if_neg (lt_irrefl _)]
    exact ⟨h.1, fun v hv => (List.mem_or_eq_of_mem_set hv).elim (old v) fun hv => hv ▸ ⟨G.fine, by omega⟩, h.2.2⟩
theorem fine_step (h : u.m ≤ a ∧ ∀ y ∈ u.st.procs, Fine y ∧ y.member.1.calls ≤ u.m) :
    let u' := (step κ g H E Ends dec wide ids links a x u w).2; u'.m ≤ a ∧ ∀ y ∈ u'.st.procs, Fine y ∧ y.member.1.calls ≤ u'.m := by
  unfold step; split
  · exact h
  have c := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := u.v) x w.2 fun y hy => (h.2 y hy).1
  have old (y) (hy : y ∈ u.st.procs) : Fine y ∧ y.member.1.calls ≤ u.m + 1 := ⟨(h.2 y hy).1, (h.2 y hy).2.trans (Nat.le_succ _)⟩
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only
  rcases c with ⟨c, -⟩ | ⟨_, _, _, y, -, c, f, -, z⟩ | ⟨n, _, _, y, z, -, hy, c, G, k₁, -⟩ | ⟨n, _, y, z, -, -, hy, c, G, -⟩ <;> rw [c]
  · exact old
  · exact fun v hv => (List.mem_append.1 hv).elim (old v) fun hv => by rw [List.mem_singleton.1 hv]; exact ⟨f, by omega⟩
  · exact fun v hv => (List.mem_or_eq_of_mem_set hv).elim (old v) fun hv => hv ▸ ⟨G.fine, k₁ ▸ (old y (List.mem_of_getElem? hy)).2⟩
  · have := (h.2 y (List.mem_of_getElem? hy)).2
    obtain ⟨G, k₁⟩ := G
    exact fun v hv => (List.mem_or_eq_of_mem_set hv).elim (old v) fun hv => hv ▸ ⟨G.fine, by omega⟩
theorem _root_.Gyre.Party.Many.Seeds.Lifted.mixes : Mixes := fun p K κ g H E Ends dec wide ids links a _ s t NG N 𝒜 => by
  refine ⟨?_, fun k kem => ?_, fun k A kem => ?_⟩
  · have e : vaultOf links ((P₁ links).piecewise t s) = vaultOf links t := by
      have m₁ (i b) : ((.kem, inp (List.ofFn (links i)), b) : Pt) ∈ P₁ links := ⟨.inl rfl, i, by rw [inp_val (by simp)]; simp⟩
      have m₂ (i) (d : Seed) : ((.link, inp (List.ofFn (links i) ++ List.ofFn d), false) : Pt) ∈ P₁ links :=
        ⟨.inr (.inl rfl), i, by rw [inp_val (by simp), List.take_left' (by simp)]⟩
      simp only [vaultOf, Seeds.whole, Set.piecewise_eq_of_mem _ _ _ (m₁ _ _), Set.piecewise_eq_of_mem _ _ _ (m₂ _ _)]
    rw [e]
    refine mix_le (L := 1) (Inv := fun _ => True) (by omega) (fun x u w j c y hy m => ?_) (fun x u w _ _ => .inl fun j c y hy => And.intro ?_ ?_)
      (fun _ _ _ _ _ _ => trivial) NG N 𝒜 _ trivial
    · have := (Prod.mk.inj (at_tag hy)).1; have := m.1
      cases j <;> simp_all [level, slotTag]
    · have := (Prod.mk.inj (at_tag hy)).1
      cases j <;> simp_all [level, slotTag]
    · cases kind_of hy with
      | join _ h ht _ => exact ⟨⟨_, h⟩, (join_part ht).1.trans (lk_val links h)⟩
      | key _ _ _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases c
      | _ => cases c
  · refine mix_le (L := 2) (Inv := Seeded k) (by omega) (fun x u w j c y hy m => ?_) (fun x u w hu hm => .inl fun j c y hy => ?_)
      (fun _ _ _ _ h e => seeded_step h e) NG N 𝒜 _ ⟨rfl, by simp [start, blank], by simp [start]⟩
    · have := (Prod.mk.inj (at_tag hy)).1
      rcases m with m | m <;> have := m.1 <;> cases j <;> simp_all [level, slotTag]
    · have gh {n y} (h : u.st.procs[n]? = some y) : ∃ j, u.gh.getD n ([], []) = (bs (k j).2, List.ofFn (hsd (k j).2)) := by
        have : n < u.gh.length := hu.1 ▸ (List.getElem?_eq_some_iff.1 h).1
        rw [List.getD_eq_getElem _ _ this]; exact hu.2.2 _ (List.getElem_mem _)
      cases kind_of hy with
      | first => exact .inl ⟨rfl, ⟨u.m, hm⟩, by
          rw [inp_val (by simp [word_len]), List.append_assoc, List.take_left' (by simp)]; simp only [hsd, early, timed, dif_pos hm]⟩
      | hedge _ _ hz =>
        obtain ⟨j, e⟩ := gh hz
        exact .inl ⟨rfl, j, by rw [e, inp_val (by simp [word_len]), List.append_assoc, List.take_left' (by simp)]⟩
      | session _ _ hz hB =>
        obtain ⟨j, e⟩ := gh hz
        exact .inr ⟨rfl, j, by rw [e, inp_val (by simp [word_len, bs_len, (opens_some (digest_len κ g) hB).2]), List.take_left' (bs_len _)]⟩
      | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases c
      | key _ _ _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases c
      | sign => cases c
  · refine mix_le (L := 3) (Inv := fun u => u.m ≤ a ∧ ∀ y ∈ u.st.procs, Fine y ∧ y.member.1.calls ≤ u.m) (by omega)
      (fun x u w j c => by have := level_cases j; omega) (fun x u w hu hm => ?_) (fun _ _ _ _ h _ => fine_step h) NG N 𝒜 _
      ⟨Nat.zero_le _, by simp [start, blank]⟩
    by_cases h₁ : ∃ c ∈ dealing κ g x u.st, c.1 ∈ Dealt u.τ
    · exact .inr h₁
    refine .inl fun j c y hy => ?_
    have e₁ : (hedged κ g k A x u w).1 = (k ⟨u.m, hm⟩).1 := by simp only [hedged, celled, late, timed, dif_pos hm]
    have e₂ : hdg (hedged κ g k A x u w).2 = hdg (k ⟨u.m, hm⟩).2 := by simp only [hdg, hedged, celled, late, timed, dif_pos hm]
    cases kind_of hy with
    | sign o => exact .inl ⟨rfl, ⟨u.m, hm⟩, by
        rw [← e₁, ← e₂, sign_part (by rcases o with rfl | rfl <;> exact List.length_ofFn)]; exact o⟩
    | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases c
    | @key n b z B l i _ _ hx hb hz hB hi o =>
      subst hx
      have ln := (opens_some (digest_len κ g) hB).2
      have dl : dealing κ g (.deliver n b) u.st = some (B.sid ++ word z.member.1.me, size z.record) := by
        simp only [dealing, if_neg hb, hz, Option.bind_some, hB, Option.map_some]
      have nu : B.sid ++ word z.member.1.me ∉ Dealt u.τ := fun m => h₁ ⟨_, dl, m⟩
      refine .inr (Set.mem_iUnion.2 ⟨(B.sid ++ word z.member.1.me, size z.record), o.imp (·.2) (·.2), rfl, by simp [ln, word_len], i,
        mem_size (hu.2 z (List.mem_of_getElem? hz)).1.small (party_mem (numberOf_some hi)), ?_⟩)
      rw [inp_val (by simp [ln, word_len])]
      simp only [hedged, celled, dl, Option.filter, nu, not_false_eq_true, decide_true, if_true, Option.elim]
    | _ => cases c
end Gyre.Party.Many.Seeds.Lifted.Mix
