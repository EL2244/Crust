import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardFacts
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardM
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

def recLen (c : program.Program) (k : ℕ) : ℕ := (((waitRecs c)[k]?).map (·.len.val)).getD 0
def expShow (t : MoulinMajority.Task G) (c : program.Program) (r : Broadcast G) (n k : ℕ) : Kind × List ℕ :=
  (kindAt t r n (recP c k), (List.range (recLen c k)).map fun x => coverOf t r n (recP c k + x))

def EndsOk (κ : Kind) (e : packed.program.Ends) : Prop :=
  EndsFit κ e ∨ (κ = .Masked ∧ e = .Receives) ∨ (κ = .Good ∧ e = .Bits)

structure Inv (c : packed.program.Packed) (t : MoulinMajority.Task G) (r : Broadcast G) (n k : ℕ) (s : BSt) : Prop where
  place : s.2.2.2 = placesTo t n + recP c.wide k
  zeros : s.2.1 = c.zeros.val + unnamedBefore t n (recP c.wide k)
  next : c.next.val ≤ s.1 ∧ s.1 ≤ c.named.val.length
  before : ∀ i, c.next.val ≤ i → i < s.1 → ∀ e, c.named.val[i]? = some e → e.1.val < placesTo t n + recP c.wide k
  after : ∀ i, s.1 ≤ i → ∀ e, c.named.val[i]? = some e → placesTo t n + recP c.wide k ≤ e.1.val
  shows : s.2.2.1.map (fun x => (x.1, x.2.1)) = (List.range k).map fun k' => (placesTo t n + recP c.wide k', expShow t c.wide r n k')
  kinds : ∀ x ∈ s.2.2.1, x.2.1.1 = .Masked ∨ x.2.1.1 = .Good ∨
    ∃ e ∈ c.named.val.drop c.next.val, e.1.val = x.1 ∧ absS e.2.1 = x.2.1
  ends : ∀ x ∈ s.2.2.1, EndsOk x.2.1.1 x.2.2
  consumed : ((c.named.val.take s.1).drop c.next.val).map (fun e => (e.1.val, absS e.2.1, e.2.2)) =
    s.2.2.1.filter fun x => x.2.1.1 ∈ [.Square, .Mixed, .Nx, .Tie]

theorem named_sorted (h : Is c t seat keeps V vq cov γ n mw ms) {i j : ℕ} (hij : i < j)
    {a b : Usize × Reveal × packed.program.Ends} (ha : c.named.val[i]? = some a)
    (hb : c.named.val[j]? = some b) : a.1.val < b.1.val := by
  have hs := h.named.2.1
  have hj : j < c.named.val.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; simp at hb
  have hi : i < c.named.val.length := by omega
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ha
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hb
  rw [List.pairwise_iff_getElem] at hs
  have := hs i j (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_map] at this
  rw [← ha, ← hb]; exact this

theorem fold_inv (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11) :
    ∀ k ≤ (waitRecs c.wide).length,
      Inv c t (γ 3) n k (bfold c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
        (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) k) ∧ ∀ j < k, StepOk c (formsOf c.wide) j := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => absurd hj (by omega)⟩
    · simp [bfold, recP, h.places.1]
    · simp [bfold, recP, unnamedBefore]
    · exact ⟨le_rfl, h.named.1⟩
    · intro i hi hi'; simp [bfold] at hi'; omega
    · intro i hi e he
      simp only [bfold, List.take_zero, List.foldl_nil, recP, List.map_nil, List.sum_nil, Nat.add_zero] at hi ⊢
      rw [← h.places.1]
      refine h.named.2.2.2.2.1 e ?_
      rw [List.mem_drop_iff_getElem]
      have hi2 : i < c.named.val.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at he; simp at he
      exact ⟨i - c.next.val, by omega, by rw [List.getElem?_eq_getElem hi2] at he; simp [Nat.add_sub_cancel' hi]; exact Option.some.inj he⟩
    · simp [bfold]
    · simp [bfold]
    · simp [bfold]
    · simp [bfold]
  | succ k ih =>
    obtain ⟨hI, hS⟩ := ih (by omega)
    have hkW : k < (waitRecs c.wide).length := by omega
    have hkF : k < (formsOf c.wide).length := by rw [formsOf_length]; exact hkW
    have hfs := bfold_succ c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
      (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) hkF
    rw [formsOf_getElem _ hkF] at hfs
    have hpos := wait_pos h hkW
    have hP' := recP_succ c.wide hkW
    have hall := recP_all h hb
    have hP'le := recP_mono c.wide (k := k + 1) (k' := (waitRecs c.wide).length) hk
    generalize hsd : bfold c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
      (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) k = s at hI hfs
    have hrl : recLen c.wide k = ((waitRecs c.wide)[k]).len.val := by simp [recLen, List.getElem?_eq_getElem hkW]
    suffices hboth : StepOk c (formsOf c.wide) k ∧ Inv c t (γ 3) n (k + 1) (bstep c.named.val
        (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val)) s
        (((waitRecs c.wide)[k]).len.val, ((waitRecs c.wide)[k]).len.val * ((waitRecs c.wide)[k]).per.val)) by
      refine ⟨hfs ▸ hboth.2, fun j hj => if hjk : j < k then hS j hjk else by rw [show j = k by omega]; exact hboth.1⟩
    have hstep : ∀ (P : Prop), (isNamed c.named.val s.1 s.2.2.2 = true → P) → (isNamed c.named.val s.1 s.2.2.2 = false → P) → P :=
      fun P h1 h2 => by cases hh : isNamed c.named.val s.1 s.2.2.2 <;> simp_all
    have hokEq : StepOk c (formsOf c.wide) k ↔ (if isNamed c.named.val s.1 s.2.2.2 then
        ((c.named.val[s.1]?).map (·.2.1.covers.val.length)) = some ((waitRecs c.wide)[k]).len.val
      else c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) + s.2.1 + ((waitRecs c.wide)[k]).len.val ≤
        c.layout.covers.val) := by
      unfold StepOk
      simp only
      rw [hsd, List.getD_eq_getElem _ _ hkF, formsOf_getElem _ hkF]
    rw [hokEq]
    refine hstep _ (fun hnm => ?_) (fun hnm => ?_)
    ·
      have hn1 := hnm
      unfold isNamed at hn1
      rw [Bool.and_eq_true, decide_eq_true_eq] at hn1
      obtain ⟨hlt, hpe⟩ := hn1
      have hnx := hI.next
      obtain ⟨e, he⟩ : ∃ e, c.named.val[s.1]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [he] at hpe
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hpe
      have hmem : e ∈ c.named.val.drop c.next.val := by
        rw [List.mem_drop_iff_getElem]
        exact ⟨s.1 - c.next.val, by omega, by rw [List.getElem?_eq_getElem hlt] at he; simp [Nat.add_sub_cancel' hI.next.1]; exact Option.some.inj he⟩
      obtain ⟨k', hk', he1, hlen⟩ := named_rec h hb hmem
      have hkk : k' = k := recP_inj h (by omega) (by omega) (by rw [hI.place] at hpe; omega)
      subst hkk
      rw [List.getElem?_eq_getElem hk', Option.map_some, Option.some.injEq] at hlen
      obtain ⟨j0, hj0, hx, -⟩ := hb.named e hmem
      have hj0' : j0 = recP c.wide k' := by omega
      subst hj0'
      refine ⟨by rw [if_pos hnm, he]; simp [hlen], ?_⟩
      rw [bstep_named _ hnm he]
      refine ⟨?_, ?_, ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s.2.2.2 + _ = _; rw [hI.place, hP']; ring
      · show s.2.1 = _; rw [hI.zeros, hP', unnamed_named t n _ _ fun x hx' => (hx x (by omega)).1]
      · intro i hi hi' e' he'
        rcases Nat.lt_or_ge i s.1 with hl | hg
        · have := hI.before i hi hl e' he'; omega
        · have : i = s.1 := by omega
          subst this; rw [he] at he'; cases he'; omega
      · intro i hi e' he'
        have hlt' := named_sorted h (by omega : s.1 < i) he he'
        have hmem' : e' ∈ c.named.val.drop c.next.val := by
          have hi2 : i < c.named.val.length := by
            by_contra hc; rw [List.getElem?_eq_none (by omega)] at he'; simp at he'
          rw [List.mem_drop_iff_getElem]
          exact ⟨i - c.next.val, by omega, by rw [List.getElem?_eq_getElem hi2] at he'; simp [Nat.add_sub_cancel' (by omega : c.next.val ≤ i)]; exact Option.some.inj he'⟩
        obtain ⟨k'', hk'', he1', -⟩ := named_rec h hb hmem'
        have : k' < k'' := by
          by_contra hc
          have := recP_mono c.wide (k := k'') (k' := k') (by omega)
          omega
        have := recP_mono c.wide (k := k' + 1) (k' := k'') (by omega)
        omega
      · show (s.2.2.1 ++ _).map _ = _
        rw [List.map_append, hI.shows, List.range_succ, List.map_append]
        simp only [List.map_cons, List.map_nil]
        congr 1
        congr 1
        refine Prod.ext hI.place ?_
        · show absS e.2.1 = expShow t c.wide (γ 3) n k'
          unfold expShow absS
          rw [hrl]
          have hk0 := (hx 0 (by omega)).2.1
          simp only [Nat.add_zero] at hk0
          refine Prod.ext hk0.symm ?_
          apply List.ext_getElem (by simp [hlen])
          intro x h1 h2
          simp only [List.getElem_map, List.getElem_range]
          have := (hx x (by simpa using h1)).2.2
          rw [List.getD_eq_getElem _ _ (by simpa using h1)] at this
          exact this
      · intro x hx'
        rcases List.mem_append.1 hx' with hx' | hx'
        · exact hI.kinds x hx'
        · rw [List.mem_singleton.1 hx']
          exact .inr (.inr ⟨e, hmem, hpe, rfl⟩)
      · intro x hx'
        rcases List.mem_append.1 hx' with hx' | hx'
        · exact hI.ends x hx'
        · rw [List.mem_singleton.1 hx']
          exact .inl (h.named.2.2.1 e (List.mem_of_mem_drop hmem))
      · show ((c.named.val.take (s.1 + 1)).drop c.next.val).map _ = (s.2.2.1 ++ _).filter _
        have hfit := h.named.2.2.1 e (List.mem_of_mem_drop hmem)
        have hkn : e.2.1.kind ∈ [Kind.Square, .Mixed, .Nx, .Tie] := by
          revert hfit; cases e.2.1.kind <;> cases e.2.2 <;> simp [EndsFit]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.drop_append_of_le_length (by simp; omega),
          List.map_append, hI.consumed, List.filter_append]
        rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at he
        subst he
        simp only [List.filter_cons, List.filter_nil]
        split
        · simp [absS, hpe]
        · rename_i hh; exfalso; apply hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkn; simpa [absS] using hkn
    ·
      have hnx := hI.next
      have hP := hI.place
      have hnone : ∀ i, c.next.val ≤ i → ∀ e, c.named.val[i]? = some e →
          e.1.val ≠ placesTo t n + recP c.wide k := by
        intro i hi e he hE
        rcases Nat.lt_trichotomy i s.1 with hl | hq | hg
        · have := hI.before i hi hl e he; omega
        · subst hq
          have hlt : s.1 < c.named.val.length := by
            by_contra hc; rw [List.getElem?_eq_none (by omega)] at he; simp at he
          have hge : c.named.val[s.1] = e := by rw [List.getElem?_eq_getElem hlt] at he; exact Option.some.inj he
          have : isNamed c.named.val s.1 s.2.2.2 = true := by
            simp [isNamed, hlt, List.getElem?_eq_getElem hlt, hge, hE, hP]
          rw [this] at hnm; cases hnm
        · have hlt : s.1 < c.named.val.length := by
            have : i < c.named.val.length := by
              by_contra hc; rw [List.getElem?_eq_none (by omega)] at he; simp at he
            omega
          have h1 := named_sorted h hg (List.getElem?_eq_getElem hlt) he
          have h2 := hI.after s.1 le_rfl _ (List.getElem?_eq_getElem hlt)
          omega
      have hmemOf : ∀ i, c.next.val ≤ i → ∀ e, c.named.val[i]? = some e → e ∈ c.named.val.drop c.next.val := by
        intro i hi e he
        have hi2 : i < c.named.val.length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at he; simp at he
        rw [List.mem_drop_iff_getElem]
        exact ⟨i - c.next.val, by omega, by rw [List.getElem?_eq_getElem hi2] at he; simp [Nat.add_sub_cancel' hi]; exact Option.some.inj he⟩
      have hun : ∀ x < ((waitRecs c.wide)[k]).len.val, ¬ Named t n (recP c.wide k + x) := by
        intro x hx hN
        obtain ⟨e, hem, he1, he2⟩ := hb.all (recP c.wide k + x) (by omega) hN
        obtain ⟨k'', hk'', hr1, hr2⟩ := named_rec h hb hem
        rw [List.getElem?_eq_getElem hk'', Option.map_some, Option.some.injEq] at hr2
        have hP'' := recP_succ c.wide hk''
        have hkk : k'' = k := by
          rcases Nat.lt_trichotomy k'' k with hl | hq | hg
          · have := recP_mono c.wide (k := k'' + 1) (k' := k) (by omega); omega
          · exact hq
          · have := recP_mono c.wide (k := k + 1) (k' := k'') (by omega); omega
        subst hkk
        obtain ⟨i, hi, hie⟩ := List.mem_drop_iff_getElem.1 hem
        have hget : c.named.val[c.next.val + i]? = some e := by
          rw [Nat.add_comm, List.getElem?_eq_getElem hi]
          exact congrArg some (by simpa [Nat.add_comm] using hie)
        exact hnone (c.next.val + i) (by omega) e hget hr1
      have hn3 : n ≠ 3 := fun e => hun 0 hpos (.inl e)
      have hn4 : 4 ≤ n := by have := h.round.1; omega
      have hL := h.layout
      have hzs : c.zeros.val = start t n := by rw [h.zeros, Nat.max_eq_left hn4]
      have hfz : c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) =
          Packed.width t * (mixing t + tied t) := by rw [hL.width, hL.mixing, hL.tied]
      have hunP := unnamed_unnamed t n (recP c.wide k) _ hun
      have hunAll := unnamed_all h.okT (n := n) ⟨by omega, hn⟩
      rw [if_neg hn3] at hunAll
      have hunle := unnamed_mono t n (a := recP c.wide k + ((waitRecs c.wide)[k]).len.val) (b := openedIn t n) (by omega)
      have hst := start_succ t (n := n) (by omega)
      have hst12 := start_mono t (a := n + 1) (b := 12) (by omega)
      have hz := hI.zeros
      have hP0 : ¬ Named t n (recP c.wide k) := by simpa using hun 0 hpos
      have hA : Packed.ahead t n ≤ recP c.wide k := by by_contra hc; exact hP0 (.inr (.inl (by omega)))
      have hunk := unnamed_eq t ⟨hn4, hn⟩ hP0
      refine ⟨?_, ?_⟩
      · rw [if_neg (by simp [hnm]), hfz, hL.covers]
        omega
      rw [bstep_unnamed _ hnm]
      refine ⟨?_, ?_, hnx, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s.2.2.2 + _ = _; rw [hP, hP']; ring
      · show s.2.1 + _ = _; rw [hz, hP', hunP]; ring
      · intro i hi hi' e he; have := hI.before i hi hi' e he; omega
      · intro i hi e he
        have h1 := hI.after i hi e he
        obtain ⟨k'', hk'', hr1, -⟩ := named_rec h hb (hmemOf i (by omega) e he)
        have hne := hnone i (by omega) e he
        have : k < k'' := by
          by_contra hc
          have := recP_mono c.wide (k := k'') (k' := k) (by omega)
          omega
        have := recP_mono c.wide (k := k + 1) (k' := k'') (by omega)
        omega
      · show (s.2.2.1 ++ _).map _ = _
        rw [List.map_append, hI.shows, List.range_succ, List.map_append]
        simp only [List.map_cons, List.map_nil]
        congr 1
        congr 1
        refine Prod.ext hP ?_
        unfold expShow
        rw [hrl]
        refine Prod.ext ?_ ?_
        · have hpw := pairs_wait h hb hkW (x := 0) hpos
          simp only [Nat.add_zero] at hpw
          obtain ⟨sh, hsh, hpl⟩ : ∃ sh, (showsAt t (γ 3) n)[recP c.wide k]? = some sh ∧
              sh.pairs.length = ((waitRecs c.wide)[k]).per.val := by
            rcases hs : (showsAt t (γ 3) n)[recP c.wide k]? with _ | sh
            · rw [hs] at hpw; simp at hpw
            · rw [hs] at hpw; simp only [Option.map_some, Option.some.injEq] at hpw; exact ⟨sh, rfl, hpw⟩
          have h5 : ¬ (n = 5 ∧ recP c.wide k < polysPerVector t) := by
            rintro ⟨rfl, hb5⟩; simp [Packed.ahead] at hA; omega
          have h6 : ¬ (n = 6 ∧ recP c.wide k < polysPerVector t) := by
            rintro ⟨rfl, hb6⟩; simp [Packed.ahead] at hA; omega
          have h11 : ¬ (n = 11 ∧ 2 * attemptGroups t ≤ recP c.wide k) := fun hh => hP0 (.inr (.inr hh))
          show (if 0 < _ then _ else _) = kindAt t (γ 3) n (recP c.wide k)
          unfold kindAt
          rw [if_neg hn3, if_neg h5, if_neg h6, if_neg h11, hsh]
          simp only [Option.map_some, Option.getD_some, List.isEmpty_iff, ← List.length_eq_zero_iff, hpl]
          by_cases hp : ((waitRecs c.wide)[k]).per.val = 0
          · simp [hp]
          · have : 0 < ((waitRecs c.wide)[k]).len.val * ((waitRecs c.wide)[k]).per.val := Nat.mul_pos hpos (by omega)
            simp [hp, this]
        · show (List.range _).map _ = _
          refine List.map_congr_left fun x hx => ?_
          have hx' := List.mem_range.1 hx
          have hnx' := hun x hx'
          have h5 : ¬ (n = 5 ∧ recP c.wide k + x < polysPerVector t) := by
            rintro ⟨rfl, hb5⟩; simp [Packed.ahead] at hA; omega
          have hc2 : ¬ (recP c.wide k + x < Packed.ahead t n ∨ n = 11 ∧ 2 * attemptGroups t ≤ recP c.wide k + x) := by
            rintro (hh | hh)
            · omega
            · exact hnx' (.inr (.inr hh))
          unfold coverOf
          rw [if_neg h5, if_neg hc2, hfz, hz, hzs, hunk]
          omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hI.kinds x hx
        · rw [List.mem_singleton.1 hx]
          by_cases hp : 0 < ((waitRecs c.wide)[k]).len.val * ((waitRecs c.wide)[k]).per.val
          · exact .inl (by simp [hp])
          · exact .inr (.inl (by simp [hp]))
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hI.ends x hx
        · rw [List.mem_singleton.1 hx]
          by_cases hp : 0 < ((waitRecs c.wide)[k]).len.val * ((waitRecs c.wide)[k]).per.val
          · exact .inr (.inl (by simp [hp]))
          · exact .inr (.inr (by simp [hp]))
      · rw [hI.consumed, List.filter_append]
        by_cases hp : 0 < ((waitRecs c.wide)[k]).len.val * ((waitRecs c.wide)[k]).per.val <;> simp [hp]
end Refine.MoulinMajorityFull.Packed
