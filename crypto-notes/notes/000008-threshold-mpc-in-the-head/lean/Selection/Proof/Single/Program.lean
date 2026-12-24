import Selection.Proof.Single.Defs
/-! Programming the rows is not noticed until `bad`. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α β α' β' : Type}

namespace Program

theorem simLe_refl (p : P0 α) : SimLe Eq (fun _ => False) p p :=
  fun _ _ _ _ h _ => expect_mono p fun a => h a a rfl

theorem simLe_same {R : α' → β' → Prop} {bad} (p : P0 α) {g₁ : α → P0 α'} {g₂ : α → P0 β'}
    (h : ∀ a, SimLe R bad (g₁ a) (g₂ a)) : SimLe R bad (p.bind g₁) (p.bind g₂) :=
  (simLe_refl p).bind (fun a _ e => e ▸ h a) nofun

theorem vec_succ_bind {T : Sig} (p : Prog T α) (m : Nat) (g : List α → Prog T β) :
    ((vec p (m + 1)).bind fun v => g v.toList) = p.bind fun a => (vec p m).bind fun v => g (a :: v.toList) := by
  induction m generalizing g with
  | zero => simp [vec]
  | succ m ih =>
    have := ih fun l => p.bind fun a => g (l ++ [a])
    rw [vec]
    simp only [bind_assoc', pure_bind', Vector.toList_push, this]
    simp [vec, Vector.toList_push]

theorem mapList_const {T : Sig} (p : Prog T α) {m : Nat} {l : List β} (h : l.length = m) :
    mapList (fun _ => p) l = (vec p m).bind fun v => .pure v.toList := by
  induction l generalizing m with
  | nil => subst h; rfl
  | cons b l ih =>
    subst h
    rw [List.length_cons, vec_succ_bind p _ .pure, mapList, ih rfl]; simp

/-! ### Single calls -/

theorem rom_g (f : S.Others) (j x) (c : Scheme.Cache S) : rom f (.g j x) c =
    (c.g.lookup (j, x)).elim ((bits S.γ).bind fun y => .pure (y, { c with g := ((j, x), y) :: c.g }))
      fun y => .pure (y, c) := by
  simp only [rom, Scheme.lazy]; split <;> simp only [*] <;> rfl

theorem rom_last (f : S.Others) (ι μ ctr) (c : Scheme.Cache S) : rom f (.last ι μ ctr) c =
    (c.last.lookup (ι, μ, ctr)).elim
      ((bits S.h).bind fun y => .pure (y, { c with last := ((ι, μ, ctr), y) :: c.last })) fun y => .pure (y, c) := by
  simp only [rom, Scheme.lazy]; split <;> simp only [*] <;> rfl

def SameG (c₁ c₂ : Scheme.Cache S) (x y : α × Scheme.Cache S) : Prop :=
  x.1 = y.1 ∧ x.2.g = y.2.g ∧ x.2.last = c₁.last ∧ y.2.last = c₂.last

theorem g_sim (f : S.Others) (j x) {c₁ c₂ : Scheme.Cache S} (h : c₁.g = c₂.g) :
    SimLe (SameG c₁ c₂) (fun _ => False) (rom f (.g j x) c₁) (rom f (.g j x) c₂) := by
  rw [rom_g, rom_g, h]
  cases c₂.g.lookup (j, x) with
  | some y => exact .pure ⟨rfl, h, rfl, rfl⟩
  | none => exact simLe_same _ fun y => .pure ⟨rfl, rfl, rfl, rfl⟩

theorem chain_sim (f : S.Others) (pub a js v) {c₁ c₂ : Scheme.Cache S} (h : c₁.g = c₂.g) :
    SimLe (SameG c₁ c₂) (fun _ => False) (run f (S.chain pub a js v) c₁) (run f (S.chain pub a js v) c₂) := by
  induction js generalizing v c₁ c₂ with
  | nil => exact .pure ⟨rfl, h, rfl, rfl⟩
  | cons j js ih =>
    refine (g_sim f j _ h).bind (fun x y ⟨e, hg, h₁, h₂⟩ => ?_) nofun
    rw [e]
    exact (ih _ hg).mono (fun _ _ ⟨e, hg, h₃, h₄⟩ => .inl ⟨e, hg, h₃.trans h₁, h₄.trans h₂⟩) nofun

theorem inp_sim (f : S.Others) (pub a) {c₁ c₂ : Scheme.Cache S} (h : c₁.g = c₂.g) :
    SimLe (SameG c₁ c₂) (fun _ => False) (run f (S.inp pub a) c₁) (run f (S.inp pub a) c₂) := by
  simp only [Scheme.inp, bind_eq, pure_eq, run_bind, run_pure]
  exact (chain_sim f pub a _ _ h).bind (fun x y ⟨e, hg⟩ => .pure ⟨congrArg (S.link S.d pub a) e, hg⟩) nofun

theorem calls_sim (f : S.Others) (ι μ) {l : List (Fin S.c)} (hl : l.Nodup) {c : Scheme.Cache S}
    (h : ∀ ctr ∈ l, c.last.lookup (ι, μ, ctr) = none) :
    SimLe (fun x ys => x.1 = ys ∧ x.2.g = c.g ∧
        (∀ ι' μ' ctr, ¬(ι' = ι ∧ μ' = μ ∧ ctr ∈ l) → x.2.last.lookup (ι', μ', ctr) = c.last.lookup (ι', μ', ctr)) ∧
        ∀ i (hi : i < l.length), x.2.last.lookup (ι, μ, l[i]) = some (ys.getD i 0)) (fun _ => False)
      (run f (mapList (β := BitVec S.h) (fun ctr => ask (S := S.All) (.last ι μ ctr)) l) c)
      (mapList (fun _ => bits S.h) l) := by
  induction l generalizing c with
  | nil => exact .pure ⟨rfl, rfl, fun _ _ _ _ => rfl, nofun⟩
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have e : run f (ask (S := S.All) (.last ι μ a)) c = _ := (simulate_ask ..).trans (rom_last ..)
    simp only [mapList, run_bind, e, h a (by simp), Option.elim, bind_assoc', pure_bind', run_pure]
    refine simLe_same _ fun y => (ih hl fun ctr hc => ?_).bind (fun x ys ⟨e, hg, h₁, h₂⟩ => .pure ?_) nofun
    · have : ctr ≠ a := fun e => ha (e ▸ hc)
      simp [List.lookup_cons, beq_false_of_ne, this, h ctr (by simp [hc])]
    · refine ⟨congrArg _ e, hg, fun ι' μ' ctr hn => ?_, fun i hi => ?_⟩
      · have : (ι', μ', ctr) ≠ (ι, μ, a) := by grind
        rw [h₁ _ _ _ (by grind), List.lookup_cons, beq_false_of_ne this]
      · cases i with
        | zero => simp [h₁ ι μ a (by simp [ha])]
        | succ i => simpa using h₂ i (by simpa using hi)

theorem row_sim (f : S.Others) (ι μ) {c : Scheme.Cache S} (h : ∀ ctr, c.last.lookup (ι, μ, ctr) = none) :
    SimLe (fun x R => x.1 = R ∧ x.2.g = c.g ∧ ∀ ι' μ' ctr, x.2.last.lookup (ι', μ', ctr) =
        if (ι', μ') = (ι, μ) then some R[ctr] else c.last.lookup (ι', μ', ctr)) (fun _ => False)
      (run f (S.row ι μ) c) (uniformRow S) := by
  have := calls_sim f ι μ (List.nodup_finRange S.c) fun ctr _ => h ctr
  rw [mapList_const _ List.length_finRange] at this
  intro f₁ f₂ h1 h2 hr _
  simp only [Scheme.row, bind_eq, pure_eq, run_bind, run_pure, expect_bind, expect_pure]
  have back : ∀ R : S.Row, (Vector.ofFn fun ctr : Fin S.c => R.toList.getD ctr 0) = R := fun R => by
    ext1 i hi; simp
  refine Rat.le_trans (this _ (fun l => f₂ (Vector.ofFn fun ctr => l.getD ctr 0)) (fun _ => h1 _) (fun _ => h2 _)
    (fun x ys ⟨e, hg, h₁, h₂⟩ => ?_) nofun) ?_
  · subst e
    refine hr _ _ ⟨rfl, hg, fun ι' μ' ctr => ?_⟩
    split
    · rename_i e; cases e; simpa using h₂ ctr (by simp)
    · exact h₁ _ _ _ (by grind)
  · simp only [expect_bind, expect_pure, back]; exact Rat.le_refl

/-! ### The relation -/

structure Caches (b : Book S) (c₁ c₂ : Scheme.Cache S) : Prop where
  g : c₁.g = c₂.g
  last : ∀ ι μ ctr, c₁.last.lookup (ι, μ, ctr) =
    (b.programmed.lookup (ι, μ)).elim (c₂.last.lookup (ι, μ, ctr)) fun R => some R[ctr]
  called : ∀ ι μ, (ι, μ) ∉ b.called → b.programmed.lookup (ι, μ) = none ∧ ∀ ctr, c₂.last.lookup (ι, μ, ctr) = none
  signed : ∀ ι μ, μ ∉ b.signed → b.programmed.lookup (ι, μ) = none

theorem Caches.of_sameG {b : Book S} {c₁ c₂} (h : Caches b c₁ c₂) {x y : α × Scheme.Cache S} (e : SameG c₁ c₂ x y) :
    Caches b x.2 y.2 :=
  ⟨e.2.1, by simpa [e.2.2.1, e.2.2.2] using h.last, by simpa [e.2.2.2] using h.called, h.signed⟩

theorem call_sim (f : S.Others) (q) {b : Book S} {c₁ c₂} (h : Caches b c₁ c₂) :
    SimLe (fun x y => x.1 = y.1 ∧ y.2.1.signed = b.signed ∧ Caches y.2.1 x.2 y.2.2) (fun _ => False)
      (rom f q c₁) (inRom f (S.callBook q b) c₂) := by
  cases q with
  | other q => exact .pure ⟨rfl, rfl, h⟩
  | g j x =>
    simp only [inRom, Scheme.callBook, run, simulate_query, pure_eq, simulate_pure, bind_assoc', pure_bind']
    rw [← bind_pure' (rom f _ c₁)]
    exact (g_sim f j x h.g).bind (fun x y e => .pure ⟨e.1, rfl, h.of_sameG e⟩) nofun
  | last ι μ ctr =>
    have hl := h.last ι μ ctr
    simp only [inRom, Scheme.callBook]
    split <;> rename_i e <;> simp only [e, Option.elim] at hl
    · rw [rom_last, hl]; exact .pure ⟨rfl, rfl, h⟩
    · simp only [run, simulate_query, pure_eq, simulate_pure, bind_assoc', pure_bind', rom_last, hl]
      cases e' : c₂.last.lookup (ι, μ, ctr) with
      | some y => exact .pure ⟨rfl, rfl, h.g, h.last, fun ι' μ' hn => h.called ι' μ' (by grind), h.signed⟩
      | none =>
        simp only [Option.elim, bind_assoc', pure_bind']
        refine simLe_same _ fun y => .pure ⟨rfl, rfl, h.g, fun ι' μ' ctr' => ?_, fun ι' μ' hn => ?_, h.signed⟩
        · by_cases e'' : (ι', μ', ctr') = (ι, μ, ctr)
          · cases e''; simp [e]
          · simp only [List.lookup_cons, beq_false_of_ne e'', h.last]
        · have ⟨h₁, h₂⟩ := h.called ι' μ' (by grind)
          refine ⟨h₁, fun ctr' => ?_⟩
          have : (ι', μ', ctr') ≠ (ι, μ, ctr) := by grind
          simp only [List.lookup_cons, beq_false_of_ne this, h₂]

theorem fin_sim (f : S.Others) (p : S.Presig) (μ) {b : Book S} {c₁ c₂} (h : Caches b c₁ c₂) :
    SimLe (fun x y => (p.2.1, S.phi x.1.2 p.2.2) = y.1 ∧ y.2.1.signed = μ :: b.signed ∧ Caches y.2.1 x.2 y.2.2)
      (fun y => y.2.1.bad = true) (run f (S.challenge p.1 p.2.1 μ) c₁)
      ((lateRow f p).bind fun u => inRom f (S.finBook u μ b) c₂) := by
  let after (ι : Bits) (R : S.Row) : Book S :=
    { signed := μ :: b.signed, called := (ι, μ) :: b.called, programmed := ((ι, μ), R) :: b.programmed
      bad := b.bad || b.called.contains (ι, μ) }
  refine SimLe.trans_eq (p₂ := (run f (S.inp p.1 p.2.1) c₂).bind fun r => (uniformRow S).bind fun R =>
    (ev f (S.sel R)).bind fun ch => .pure ((p.2.1, S.phi ch p.2.2), after r.1 R, r.2)) ?_ (fun _ => rfl) fun F => ?_
  · simp only [Scheme.challenge, bind_eq, pure_eq, run_bind, run_pure, run_others, bind_assoc', pure_bind']
    refine (inp_sim f _ _ h.g).bind (fun ⟨ι, d₁⟩ ⟨_, d₂⟩ e => ?_) nofun
    have h := h.of_sameG e
    obtain rfl : ι = _ := e.1
    by_cases hc : (ι, μ) ∈ b.called
    · exact .of_bad _ (all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => by
        simp [after, hc]) _)) _))
    have ⟨hp, hm⟩ := h.called ι μ hc
    refine (row_sim f ι μ fun ctr => by simp [h.last, hp, hm]).bind (fun ⟨R, d⟩ _ ⟨e, hg, hl⟩ => ?_) nofun
    obtain rfl : R = _ := e
    refine simLe_same _ fun ch => .pure ⟨rfl, rfl, hg.trans h.g, fun ι' μ' ctr => ?_, fun ι' μ' hn => ?_,
      fun ι' μ' hn => ?_⟩
    · rw [hl]; split
      · rename_i e; simp [after, e]
      · rename_i e; simp only [after, List.lookup_cons, beq_false_of_ne e, h.last]
    · have e : (ι', μ') ≠ (ι, μ) := by grind
      simp only [after, List.lookup_cons, beq_false_of_ne e]
      exact h.called _ _ (by grind)
    · have e : (ι', μ') ≠ (ι, μ) := by grind
      simp only [after, List.lookup_cons, beq_false_of_ne e]
      exact h.signed _ _ (by grind)
  · simp only [lateRow, inRom, Scheme.finBook, bind_eq, pure_eq, run_bind, run_pure, expect_bind, expect_pure]
    rw [expect_comm (run f _ c₂)]
    exact congrArg _ (funext fun R => (expect_comm ..).symm)

theorem check_sim (f : S.Others) (pk σ) {μ : Bits} {c₁ c₂ : Scheme.Cache S} (hg : c₁.g = c₂.g)
    (hl : ∀ ι ctr, c₁.last.lookup (ι, μ, ctr) = c₂.last.lookup (ι, μ, ctr)) :
    SimLe (fun x y => x.1 = y.1) (fun _ => False) (run f (S.check pk μ σ) c₁) (run f (S.check pk μ σ) c₂) := by
  simp only [run, Scheme.check, simulate_lift]
  refine (SimLe.simulate (bad := fun _ => False)
    (R := fun (c₁ c₂ : Scheme.Cache S) => c₁.g = c₂.g ∧ ∀ ι ctr, c₁.last.lookup (ι, μ, ctr) = c₂.last.lookup (ι, μ, ctr))
    nofun (fun q c₁ c₂ ⟨hg, hl⟩ _ => ?_) _ ⟨hg, hl⟩).mono (fun _ _ h => .inl h.1) nofun
  have e (q c) : (ask (S := S.All) q).simulate (rom f) c = rom f q c := simulate_ask ..
  cases q with
  | other q => exact .pure ⟨rfl, hg, hl⟩
  | g j x =>
    refine .trans_eq ?_ (fun _ => congrArg (expect · _) (e ..)) fun _ => congrArg (expect · _) (e ..)
    exact (g_sim f j x hg).mono (fun _ _ ⟨e, hg, h₁, h₂⟩ => .inl ⟨e, hg, by simpa [h₁, h₂] using hl⟩) nofun
  | last ι ctr =>
    refine .trans_eq ?_ (fun _ => congrArg (expect · _) (e ..)) fun _ => congrArg (expect · _) (e ..)
    rw [rom_last, rom_last, hl]
    cases c₂.last.lookup (ι, μ, ctr) with
    | some y => exact .pure ⟨rfl, hg, hl⟩
    | none => exact simLe_same _ fun y => .pure ⟨rfl, hg, fun _ _ => by simp only [List.lookup_cons, hl]⟩

structure States (s : PreState S × Scheme.Cache S) (t : List S.Presig × List (Option S.Presig) × Rest S) : Prop where
  waiting : t.1 = []
  length : t.2.1.length = s.1.presigs.length
  used : ∀ j ∈ s.1.used, j < s.1.presigs.length
  sessions : ∀ j, t.2.1.getD j none = if j ∈ s.1.used then none else s.1.presigs[j]?
  signed : t.2.2.1.signed = s.1.signed
  caches : Caches t.2.2.1 s.2 t.2.2.2

theorem step_sim (f : S.Others) (pk w q s t) (h : States s t) :
    SimLe (fun x y => x.1 = y.1 ∧ States x.2 y.2) (fun y => y.2.2.2.1.bad = true)
      (comp (S.preOracles pk w) (rom f) q s) ((game1 f pk w).serve q t) := by
  obtain ⟨s, c₁⟩ := s
  obtain ⟨_, ss, b, c₂⟩ := t
  obtain ⟨rfl, hn, hu, hs, hb, hc⟩ := h
  dsimp only at hn hu hs hb hc
  cases q with
  | fn q =>
    simp only [comp, Scheme.preOracles, simulate_query, pure_eq, simulate_pure, bind_assoc', pure_bind']
    exact (call_sim f q hc).bind (fun x y ⟨e, e', hc⟩ => .pure ⟨e, rfl, hn, hu, hs, e'.trans hb, hc⟩) nofun
  | pre o =>
    have := run_others f (S.preBy o pk w) c₁
    simp only [run] at this
    simp only [comp, Scheme.preOracles, bind_eq, simulate_bind, this, pure_eq, simulate_pure, bind_assoc', pure_bind']
    refine simLe_same _ fun p => .pure ⟨rfl, rfl, by simp [hn], fun j hj => ?_, fun j => ?_, hb, hc⟩
    · have := hu j hj; simp; omega
    · have := hs j; have := hu j; grind
  | fin j μ =>
    have hj := hs j
    simp only [comp, Scheme.preOracles, Signer.serve]
    split
    · rename_i p hp hu'
      have hu' : j ∉ s.used := by simpa using hu'
      simp only [hj, hu', hp, ite_false, Option.elim, bind_eq, simulate_bind, pure_eq, simulate_pure, bind_assoc',
        pure_bind']
      refine (fin_sim f p μ hc).bind (fun x y ⟨e, e', hc⟩ => .pure
        ⟨congrArg some e, rfl, by simp [hn], fun i hi => ?_, fun i => ?_, by simp [e', hb], hc⟩) fun _ h => h
      · have := hu i; grind
      · have := hs i; grind
    · rename_i hne
      have : ss.getD j none = none := by
        rw [hj]; split
        · rfl
        · cases hp : s.presigs[j]? with
          | none => rfl
          | some p => exact (hne p hp (by simpa)).elim
      rw [this]
      exact .pure ⟨rfl, rfl, hn, hu, hs, hb, hc⟩

theorem call_bad (f : S.Others) (q) {b : Book S} (c) (h : b.bad = true) :
    All (fun r => r.2.1.bad = true) (inRom f (S.callBook q b) c) := by
  refine all_bind.2 (All.simulate (P := fun r : S.All.R q × Book S => r.2.bad = true) ?_ _ _)
  cases q with
  | last ι μ ctr =>
    simp only [Scheme.callBook]; split
    · exact h
    · exact fun _ => h
  | _ => exact fun _ => h

theorem bad_stays (f : S.Others) (pk w q) (t : List S.Presig × List (Option S.Presig) × Rest S)
    (h : t.2.2.1.bad = true) : All (fun r => r.2.2.2.1.bad = true) ((game1 f pk w).serve q t) := by
  cases q with
  | fn q => exact all_bind.2 (call_bad f q _ h)
  | pre => exact all_bind.2 (all_of_forall (fun _ => h) _)
  | fin j μ =>
    simp only [Signer.serve]
    cases t.2.1.getD j none with
    | none => exact h
    | some p =>
      refine all_bind.2 (all_bind.2 (all_of_forall (fun u => all_bind.2
        (All.simulate (P := fun r : _ × Book S => r.2.bad = true) ?_ _ _)) _))
      exact all_bind.2 (all_of_forall (fun _ => by simp [h]) _)

end Program
open Program

theorem pre_le_game1 (f : S.Others) (pk : S.PK) (w : S.Key) (A : Prog S.PreSig (Bits × S.Signature)) :
    (run f (A.simulate (S.preOracles pk w) {}) {}).expect (fun r => win f pk r.1.2.signed r.2 r.1.1) ≤
      (game1 f pk w).value A [] ({}, {}) (winOrBad f pk) := by
  rw [run, simulate_simulate, expect_bind]
  simp only [expect_pure]
  refine SimLe.simulate (bad := fun t => t.2.2.1.bad = true) (bad_stays f pk w) (fun q s t h _ => step_sim f pk w q s t h)
    A (s := ({}, {})) (t := ([], [], {}, {}))
    ⟨rfl, rfl, nofun, fun _ => rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩
    _ _ (fun _ => ⟨expect_nonneg _ fun _ => ind_nonneg _, expect_le _ fun _ => ind_le_one _⟩)
    (fun _ => ⟨expect_nonneg _ fun _ => ind_nonneg _, expect_le _ fun _ => ind_le_one _⟩)
    (fun ⟨out, s⟩ ⟨_, t⟩ ⟨e, h⟩ => ?_) fun t h => ?_
  · obtain rfl : out = _ := e
    simp only [win, winOrBad]
    by_cases hs : out.1 ∈ s.1.signed
    · exact Rat.le_trans (expect_le _ fun _ => by rw [ind_false fun h => h.2 hs]; exact Rat.le_refl)
        (expect_nonneg _ fun _ => ind_nonneg _)
    · refine (check_sim f pk out.2 h.caches.g fun ι ctr => ?_).ind_le (fun _ _ e h' => .inl ⟨e ▸ h'.1, h.signed ▸ hs⟩) nofun
      rw [h.caches.last, h.caches.signed ι _ (h.signed ▸ hs)]; rfl
  · simp only [winOrBad, h, or_true, ind_true trivial, expect_const]

end Selection.Single
