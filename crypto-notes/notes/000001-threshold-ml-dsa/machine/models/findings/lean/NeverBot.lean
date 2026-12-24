import Invariant
import Hall
namespace Moulin.Ident
open Classical

variable {N : Nat}

theorem State.psi_eq (s : State N) : s.psi = card s.O1 + (apartB s.O1 s.Disp).length := by
  simp [State.psi, apart_restrict]

theorem card_O1_apart (s : State N) : card (union s.O1 (ends (apartB s.O1 s.Disp))) ≤ 2 * s.psi := by
  have := card_union_le s.O1 (ends (apartB s.O1 s.Disp))
  have := card_ends_le (apartB s.O1 s.Disp)
  rw [State.psi_eq]; omega

theorem two_j0_le_e (P : Params) (N : Nat) : 2 * P.j0 N ≤ P.e N := by simp only [Params.j0]; omega
theorem two_j0_le_f (P : Params) (N : Nat) : 2 * P.j0 N ≤ P.f := by simp only [Params.j0]; omega

theorem choose1_susp (P : Params) (s : State N) :
    IsEmpty (choose1 P s).Susp ∨ (choose1 P s).psi ≤ P.j0 N := by
  rcases choose1_cases P s with ⟨_, h1, _⟩ | ⟨h0, h1, _⟩
  · left; rw [h1]; exact isEmpty_emp
  · rcases h0 with h0 | h0
    · left; rw [h1]; exact h0
    · right; simp only [State.psi, State.O1, h1, choose1_Id, choose1_Late, choose1_Disp]; exact h0

theorem fits_O2 {P : Params} {wd : World N} {t : State N} (hi : Inv0 P wd t) (hC : card wd.C ≤ P.e N)
    (hs : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) : Fits (P.e N) t.Disp (t.O2 (P.e N)) := by
  apply fits_addLate
  rcases hs with hs | hs
  · exact fits_of_cover (Z := wd.C) (fun p hp => (hi.pairs p hp).2)
      (fun x hx => hi.idC x (by simpa [union, hs x] using hx)) hC
  · refine fits_of_cover (covers_apartB t.O1 t.Disp) (fun x hx => ?_) ?_
    · simp only [union, State.O1, Bool.or_eq_true] at hx ⊢
      rcases hx with h | h <;> simp [h]
    · have := card_O1_apart t; have := two_j0_le_e P N; omega

theorem O3_zero (t : State N) (e : Nat) : t.O3 e 0 = t.O2 e := by simp [State.O3]

theorem passes_wide {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) {t pl n} (hi : Inv0 P wd t) (hp : PlanOK P t pl n) (hw : t.wide = true)
    {B' : PSet N} (hCB : Sub wd.C B') (hB : card B' ≤ P.e N) (hO : Sub (t.O2 (P.e N)) B')
    (L : Shares N P.f) {w} (hfit : Fit L.code (diff pl.W wd.C) w) : ∃ q, Passes L pl.W pl.Match t.Id w q := by
  obtain ⟨q, hq, hqw⟩ := hfit
  have hMC : ∀ p ∈ pl.Match, meets wd.C p = true := fun p h => (hi.pairs p (hp.mDisp p h).1).2
  refine ⟨q, passes_of_counts L hp.matching hMC hi.idC hf hq hqw (Or.inl ?_)⟩
  have h1 := card_ends_diff_le pl.Match wd.C hMC
  have h2 := card_lin3 (fun _ => true) emp emp (diff (ySet pl.W pl.Match t.Id) wd.C) B'
    (diff (ends pl.Match) wd.C) (fun x => by
      have a := hp.XM x; have b := hO x; have c := hCB x; have d := hi.idC x
      simp only [ySet, hp.aside_eq, hp.wideW hw, diff, compl, emp, union] at a ⊢
      cases h1 : pl.X x <;> cases h2 : t.Id x <;> cases h3 : ends pl.Match x <;> cases h4 : wd.C x <;>
        cases h5 : B' x <;> cases h6 : t.O2 (P.e N) x <;> simp_all)
  rw [card_full, card_emp] at h2
  rw [hp.aside_eq]
  simp only [Params.e] at hB
  omega

theorem passes_half {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) {t pl n} (hi : Inv0 P wd t) (hp : PlanOK P t pl n) (hh : P.f ≤ 2 * card t.Id)
    (L : Shares N P.f) {w} (hfit : Fit L.code (diff pl.W wd.C) w) : ∃ q, Passes L pl.W pl.Match t.Id w q := by
  obtain ⟨q, hq, hqw⟩ := hfit
  have hMC : ∀ p ∈ pl.Match, meets wd.C p = true := fun p h => (hi.pairs p (hp.mDisp p h).1).2
  refine ⟨q, passes_of_counts L hp.matching hMC hi.idC hf hq hqw (Or.inr ⟨?_, hh⟩)⟩
  have h1 := card_ends_diff_le pl.Match pl.X (fun p h => hp.covers p (hp.mDisp p h).1)
  have h2 := card_lin2 pl.W emp (ySet pl.W pl.Match t.Id) (diff (ends pl.Match) pl.X) (fun x => by
      have a := hp.SX x; have b := hp.WS x; have c := hp.IdX x
      simp only [ySet, hp.aside_eq, diff, emp]
      cases h1 : pl.X x <;> cases h2 : t.Id x <;> cases h3 : ends pl.Match x <;> cases h4 : pl.W x <;>
        simp_all)
  have h3 := hp.cardW hN
  rw [hp.aside_eq]
  simp at h2; omega

theorem open_facts {P : Params} {wd : World N} {t pl fd L Id' w} (hi : Inv0 P wd t) (hs : Sound wd pl fd)
    (hL : fd.list = some L) (hJ : Judge L pl.W pl.Match (note1 P t fd).Id Id' (some w))
    (hg : ¬ Grew t.Id Id') : Id' = t.Id ∧ FirstMisfit L (diff pl.W t.Id) w ∧
      Fit L.code (diff pl.W wd.C) w ∧ ¬ ∃ p, Passes L pl.W pl.Match t.Id w p := by
  rw [(note1_list hi hs hL).1] at hJ
  obtain ⟨e, h | ⟨w', e', h1, h2⟩⟩ := judge_first hJ hg
  · simp at h
  · cases e'
    exact ⟨e, h1, (hs.list L hL).2.2.2.1 w h1.mem, h2⟩

theorem notes_notStuck {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {t pl n fd u}
    (hi : Inv0 P wd t) (hp : PlanOK P t pl n) (hs : Sound wd pl fd) (hn : Notes P t pl fd u) :
    u.stuck = false := by
  cases hn with
  | setStuck L Id' w hL hJ hg hw hl =>
    exfalso
    obtain ⟨_, _, h2, h3⟩ := open_facts hi hs hL hJ hg
    rw [(note1_list hi hs hL).2.2] at hl
    refine h3 (passes_wide hT hN hf hi hp hw (B' := wd.C) (fun _ h => h) hC ?_ L h2)
    intro x hx
    simp only [State.O2, hl, List.reverse_nil, addLate, union, hi.wideSusp hw x, Bool.or_false] at hx
    exact hi.idC x hx
  | _ => exact hp.notStuck

theorem Run.notStuck {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {s n} (h : Run P wd s n) : s.stuck = false := by
  induction h with
  | init => rfl
  | finding fd hr hc hs _ hn _ =>
    obtain ⟨k, hp⟩ := hc.planOK
    exact notes_notStuck hT hN hf hC (hc.eq_choose1 ▸ (hr.inv0 hf).choose1) hp hs hn
  | noFinding hr hc hn _ =>
    obtain ⟨k, hp⟩ := hc.planOK
    exact notes_notStuck hT hN hf hC (hc.eq_choose1 ▸ (hr.inv0 hf).choose1) hp (Sound.none _ _) hn
  | retire _ hc _ => obtain ⟨k, hp⟩ := hc.planOK; exact hp.notStuck
  | signed _ ih => exact ih

theorem exists_longest (p : Nat → Prop) (h0 : p 0) (m : Nat) :
    ∃ n, n ≤ m ∧ p n ∧ ∀ n', n < n' → n' ≤ m → ¬ p n' := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, h0, fun n' a b => by omega⟩
  | succ m ih =>
    by_cases h : p (m + 1)
    · exact ⟨m + 1, Nat.le_refl _, h, fun n' a b => by omega⟩
    · obtain ⟨n, h1, h2, h3⟩ := ih
      refine ⟨n, by omega, h2, fun n' a b => ?_⟩
      by_cases e : n' = m + 1
      · exact e ▸ h
      · exact h3 n' a (by omega)

theorem chooses_plan {P : Params} {s : State N} (hst : (choose1 P s).stuck = false)
    (hfit : Fits (P.e N) (choose1 P s).Disp ((choose1 P s).O2 (P.e N))) :
    ∃ pl, Chooses P s (choose1 P s) (some pl) ∧ pl.S = pl.W := by
  obtain ⟨n, h1, h2, h3⟩ := exists_longest
    (fun n => Fits (P.e N) (choose1 P s).Disp ((choose1 P s).O3 (P.e N) n)) (by rw [O3_zero]; exact hfit)
    (apart (restrict (choose1 P s).Disp ((choose1 P s).O2 (P.e N)))).length
  obtain ⟨Cov, hCov⟩ := leastCover_exists (restrict (choose1 P s).Disp ((choose1 P s).O3 (P.e N) n))
  obtain ⟨M2, m1, m2, m3⟩ := match_exists _ Cov hCov
  refine ⟨_, Chooses.plan _ n Cov M2 _ rfl hst h1 h2 h3 hCov m1 m2 m3 (fun _ h => h) ?_, rfl⟩
  split
  · exact fun _ h => h
  · exact firstOf_sub _ _

theorem chooses_total (P : Params) (s : State N) : ∃ o, Chooses P s (choose1 P s) o := by
  cases hst : (choose1 P s).stuck
  · by_cases h : ∃ n, Fits (P.e N) (choose1 P s).Disp ((choose1 P s).O3 (P.e N) n)
    · obtain ⟨n, hn⟩ := h
      have : Fits (P.e N) (choose1 P s).Disp ((choose1 P s).O2 (P.e N)) := by
        obtain ⟨c, hc, hc'⟩ := hn
        refine fits_of_cover (Z := union ((choose1 P s).O3 (P.e N) n) c) (fun p hp => ?_)
          (fun x hx => by simp [State.O3, union, hx]) (by
            have := card_union_le ((choose1 P s).O3 (P.e N) n) c; omega)
        rw [meets_union]
        cases hm : meets ((choose1 P s).O3 (P.e N) n) p
        · simpa using hc p (mem_restrict.2 ⟨hp, hm⟩)
        · rfl
      obtain ⟨pl, h, _⟩ := chooses_plan hst this
      exact ⟨_, h⟩
    · exact ⟨none, Chooses.noPrefix (fun n hn => h ⟨n, hn⟩)⟩
  · exact ⟨none, Chooses.stuck hst⟩

theorem notes_total (P : Params) (t : State N) (pl : Plan N) (fd : Finding N P.f) :
    ∃ u, Notes P t pl fd u := by
  cases hL : fd.list with
  | none => exact ⟨_, Notes.noList hL⟩
  | some L =>
    obtain ⟨Id', r, hJ⟩ := judge_total L pl.W pl.Match (note1 P t fd).Id
    by_cases hg : Grew t.Id Id'
    · exact ⟨_, Notes.stop L Id' r hL hJ (Or.inr hg)⟩
    · cases r with
      | none => exact ⟨_, Notes.stop L Id' none hL hJ (Or.inl rfl)⟩
      | some w =>
        cases hw : t.wide
        · by_cases hd : ∃ p, DecodesTo L.code pl.W w p
          · obtain ⟨p, hp⟩ := hd
            exact ⟨_, Notes.suspect L Id' w p hL hJ hg hw hp⟩
          · exact ⟨_, Notes.widen L Id' w hL hJ hg hw hd⟩
        · cases hl : (note1 P t fd).Late with
          | nil => exact ⟨_, Notes.setStuck L Id' w hL hJ hg hw hl⟩
          | cons x rest => exact ⟨_, Notes.pop L Id' w x rest hL hJ hg hw hl⟩

theorem Run.neverBot {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {s n} (h : Run P wd s n) :
    (∀ t, ¬ Chooses P s t none) ∧ ∃ pl, Chooses P s (choose1 P s) (some pl) ∧ P.T ≤ card pl.W := by
  have hst : (choose1 P s).stuck = false := by rw [choose1_stuck]; exact h.notStuck hT hN hf hC
  have hfit := fits_O2 (h.inv0 hf).choose1 hC (choose1_susp P s)
  refine ⟨fun t hc => ?_, ?_⟩
  · cases hc with
    | stuck h' => simp [hst] at h'
    | noPrefix h' => exact h' 0 (by rw [O3_zero]; exact hfit)
  · obtain ⟨pl, hc, _⟩ := chooses_plan hst hfit
    obtain ⟨k, hp⟩ := hc.planOK
    exact ⟨pl, hc, hp.cardW hN⟩

end Moulin.Ident
