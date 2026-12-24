import Rime.Proof.Box.Guard
import Rime.Proof.Box.OneEarlyBase
open Common.Hop
noncomputable section
namespace Rime.Core.Single
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open scoped ENNReal
variable {ℓ : Line} (W : World ℓ.n) (mark : Place → ℝ) (g : Constants.Table) (O : Bytes → Out) (rho : Key) (A : Mat)

def filled (b : Tries.Bound ℓ) (dv : Pair) (u : Fin ℓ.K → B 8 × B 8) : Bound ℓ := ⟨b.mu, fun k => (b.picks k).map fun p =>
  (p, Tries.result b.P p.c b.N (b.x k) (dither dv (live ℓ.K b.pick k)) (u k).1 (u k).2), false⟩
def pre (b : Tries.Bound ℓ) : PMF (Bound ℓ) := (sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).bind fun dv => (unif _).map (filled b dv)
theorem avg_pre (b : Tries.Bound ℓ) (F : Bound ℓ → ℝ≥0∞) :
    avg (pre b) F = avg (sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)) fun dv => avg (unif _) fun u => F (filled b dv u) := by
  simp only [pre, avg_bind', avg_map']
def Like (b : Tries.Bound ℓ) (b' : Bound ℓ) : Prop := b'.mu = b.mu ∧ b'.signed = b.signed ∧ ∀ k, (b'.out k).map (·.1) = b.picks k
theorem like_filled (b : Tries.Bound ℓ) (h : b.signed = false) (dv u) : Like b (filled b dv u) :=
  ⟨rfl, h.symm, fun k => by simp only [filled, Option.map_map]; exact Option.map_id' ..⟩
def Draws (b : Tries.Bound ℓ) (q : PMF (Bound ℓ)) : Prop := (∀ b' ∈ q.support, Like b b') ∧ (b.signed = false → q = pre b)
theorem fits_pre (b : Tries.Bound ℓ) (h : b.signed = false) : Draws b (pre b) := ⟨fun b' hb => by
  obtain ⟨dv, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact like_filled b h dv u, fun _ => rfl⟩
theorem likes {bs : List (Tries.Bound ℓ)} {L l} (h : List.Forall₂ Draws bs L) (hl : l ∈ (seq L).support) : List.Forall₂ Like bs l := by
  replace hl := seq_support hl
  induction h generalizing l with
  | nil => cases hl; exact .nil
  | cons h _ ih => cases hl with | cons a t => exact .cons (h.1 _ a) (ih t)
def row (ℓ : Line) (E : Pair) (x : ℕ × Pair) : Place × Pair := (ℓ.place x.1, scaled (E + x.2))
def running (k : Start) (key : Option (Vec 6 Fq)) (rows : List (ℕ × Pair)) (l : List (Bound ℓ)) : State ℓ :=
  ⟨k, true, key, rows, false, l, fun _ => none⟩
def Dead (s : Tries.State ℓ) : Prop := s.lost ∨ s.star = some none ∧ s.key = none
inductive Mixed : Tries.State ℓ → ℝ≥0∞ → PMF (State ℓ) → Prop
  | before : Mixed ⟨rho, A, none, none, [], false, []⟩ (.ofReal (1 / passRate (Open.setting ℓ W)))
      (ahead (Open.setting ℓ W) fun r E => ⟨⟨rho, A, g, r, E⟩, false, none, [], false, [], fun _ => none⟩)
  | dead (s p) : Dead s → Mixed s 0 p
  | live (r E key rows bs L) : List.Forall₂ Draws bs L → Mixed ⟨rho, A, some (some (r, E)), key, rows.map (row ℓ E), false, bs⟩ 1
      ((seq L).map (running ⟨rho, A, g, r, E⟩ key rows))
theorem dead_stays (x : Tries.Call ℓ) (s : Tries.State ℓ) (h : Dead s) : Leaves (fun r => Dead r.2) (Tries.answer W x s) := by
  obtain ⟨rho, A, star, key, rows, lost, bs⟩ := s
  cases x with
  | f y => exact leaves_map _ fun _ => h
  | tries =>
    simp only [Tries.answer]; split_ifs with c
    · exact leaves_map _ fun _ => h.elim .inl fun e => by simp [c] at e
    · exact h
  | deal rest => rcases h with h | ⟨rfl, rfl⟩; swap; exact .inr ⟨rfl, rfl⟩; simp only [Tries.answer]; split <;> exact .inl h
  | load j e =>
    rcases h with h | ⟨rfl, rfl⟩; swap; exact .inr ⟨rfl, rfl⟩
    simp only [Tries.answer]; split
    · split_ifs
      · exact .inl h
      · exact .inl rfl
    · exact .inl h
  | bind r mu pick off =>
    simp only [Tries.answer]; split
    · exact leaves_if (leaves_any _ fun _ => leaves_any _ fun _ => leaves_pure h) h
    · exact h
  | sign m =>
    simp only [Tries.answer]; split
    · exact leaves_if h (leaves_any _ fun _ => leaves_any _ fun _ => leaves_pure h)
    · exact h
section Steps
variable {W g rho A} {ρ : Type} {F : ρ × Tries.State ℓ → ℝ≥0∞} {F' : ρ × State ℓ → ℝ≥0∞}
  (H : ∀ r s c p, Mixed W g rho A s c p → F (r, s) ≤ mix c p fun t => F' (r, t))
include H
theorem dead_zero {r s} (h : Dead s) : F (r, s) ≤ 0 := (H r s 0 (.pure (running ⟨rho, A, g, 0, 0⟩ none [] [])) (.dead _ _ h)).trans (by simp [mix])
theorem sure {r E key rows key' rows' bs L} {y : ρ} {law : State ℓ → PMF (ρ × State ℓ)} (h : List.Forall₂ Draws bs L)
    (e : ∀ l, List.Forall₂ Like bs l → law (running ⟨rho, A, g, r, E⟩ key rows l) = .pure (y, running ⟨rho, A, g, r, E⟩ key' rows' l)) :
    avg (.pure (y, ⟨rho, A, some (some (r, E)), key', rows'.map (row ℓ E), false, bs⟩)) F ≤
      mix 1 ((seq L).map (running ⟨rho, A, g, r, E⟩ key rows)) fun t => avg (law t) F' := by
  rw [avg_pure]
  refine (H _ _ _ _ (.live r E key' rows' bs L h)).trans ?_
  simp only [mix, one_mul, avg_map']
  exact avg_le_avg fun l hl => by rw [e l (likes h hl), avg_pure]
theorem idle {y : ρ} {law : State ℓ → PMF (ρ × State ℓ)} (e : ∀ r E, law ⟨⟨rho, A, g, r, E⟩, false, none, [], false, [], fun _ => none⟩ =
      .pure (y, ⟨⟨rho, A, g, r, E⟩, false, none, [], false, [], fun _ => none⟩)) :
    avg (.pure (y, ⟨rho, A, none, none, [], false, []⟩)) F ≤ mix (.ofReal (1 / passRate (Open.setting ℓ W)))
      (ahead (Open.setting ℓ W) fun r E => ⟨⟨rho, A, g, r, E⟩, false, none, [], false, [], fun _ => none⟩) fun t => avg (law t) F' := by
  rw [avg_pure]
  refine (H _ _ _ _ .before).trans ?_
  simp only [mix, avg_ahead, e, avg_pure, le_refl]
end Steps
theorem reads (y : Bytes) (t : State ℓ) (h : t.k.g = g) (h' : t.set = fun _ => none) :
    fixed O (answer W mark .early (.f y) t) = .pure (Mix.laid g O y, t) := by
  simp only [answer, fixed_map, h, h', fixed_read, PMF.pure_map]
theorem step (x : Tries.Call ℓ) (s c p) (F : x.Reply × Tries.State ℓ → ℝ≥0∞) (F' : x.Reply × State ℓ → ℝ≥0∞)
    (rel : Mixed W g rho A s c p) (H : ∀ r s c p, Mixed W g rho A s c p → F (r, s) ≤ mix c p fun t => F' (r, t)) :
    avg (fixed (Mix.laid g O) (Tries.answer W x s)) F ≤ mix c p fun t => avg (fixed O (answer W mark .early x t)) F' := by
  cases rel with
  | dead s p h => exact avg_zero (fun r hr => dead_zero H (leaves_fixed _ (dead_stays W x s h) r hr)) _
  | before =>
    cases x with
    | f y => exact idle H fun r E => reads W mark g O y _ rfl rfl
    | tries =>
      simp only [Tries.answer, if_true, fixed_map, fixed_sample, avg_map']
      refine (avg_piece _ _ (dead_zero H (.inr ⟨rfl, rfl⟩))).trans ?_
      rw [mix, avg_ahead]
      refine mul_le_mul_right (avg_mono _ fun r => avg_mono _ fun E => (H _ _ _ _ (.live r E none [] [] [] .nil)).trans ?_) _
      simp only [mix, one_mul, seq, PMF.pure_map, avg_pure]
      exact (Eq.ge (avg_pure _ _))
    | deal rest => exact idle H fun r E => by simp [answer, fixed_pure]
    | load j e => exact idle H fun r E => rfl
    | bind r mu pick off => exact idle H fun r E => rfl
    | sign m => exact idle H fun r E => rfl
  | live r E key rows bs L h =>
    cases x with
    | f y => exact sure H h fun l _ => reads W mark g O y _ rfl rfl
    | tries => simp only [Tries.answer, reduceCtorEq, if_false]; exact sure H h fun l _ => rfl
    | deal rest => cases key <;> exact sure H h fun l _ => by simp [answer, running, fixed_pure]
    | load j e =>
      cases key with
      | none => exact sure H h fun l _ => rfl
      | some t =>
        simp only [Tries.answer]
        split_ifs with c
        · have e' : rows.map (row ℓ E) ++ [(ℓ.place j, scaled (E + e))] = (rows ++ [(j, e)]).map (row ℓ E) := by
            rw [List.map_append]; rfl
          rw [e']
          exact sure H h fun l _ => by simp [answer, running, fixed_pure, c]
        · exact (avg_pure _ _).le.trans ((dead_zero H (.inl rfl)).trans zero_le)
    | bind n mu pick off =>
      cases key with
      | none => exact sure H h fun l _ => rfl
      | some t =>
        simp only [Tries.answer, List.getElem?_map]
        cases e : rows[n]? with
        | none => exact sure H h fun l _ => by simp only [answer, running, e]; rfl
        | some je =>
          obtain ⟨j, e'⟩ := je
          simp only [Option.map, row]
          split_ifs with c
          swap
          · exact sure H h fun l hl => by simp only [answer, running, e, ← hl.length_eq, c, and_false, if_false]; rfl
          simp only [fixed_sample, fixed_bind, fixed_steers, PMF.pure_bind, fixed_pure, avg_bind', avg_pure]
          refine (avg_mono _ fun x => H _ _ _ _ (.live r E (some t) rows _ _ (List.rel_append h (.cons (fits_pre _ rfl) .nil)))).trans ?_
          simp only [mix, one_mul, avg_map', avg_seq_snoc, avg_pre]
          rw [avg_comm]
          refine avg_le_avg fun l hl => le_of_eq ?_
          have c' : l.length < W.qS := (likes h hl).length_eq ▸ c
          simp only [answer, running, e, c', Bool.false_eq_true, not_false_eq_true, and_self, if_true, draws, reduceCtorEq,
            if_false, fixed_map, fixed_sample, fixed_bind, fixed_calls, PMF.pure_bind, fixed_pure, avg_map', avg_bind', avg_pure,
            or_self, ne_eq, not_true, decide_false]
          simp only [nonces, Bool.false_eq_true, if_false, bind, pure, avg_bind', avg_pure, filled]
    | sign m =>
      simp only [Tries.answer]
      rcases forall_at h m with ⟨e, -⟩ | ⟨b, q, e, e', f⟩
      · rw [e]
        refine sure H h fun l hl => ?_
        rcases forall_at hl m with ⟨-, e'⟩ | ⟨b, _, e', -⟩
        · simp only [answer, running, e']; rfl
        · rw [e] at e'; cases e'
      rw [e]
      have at' {l} (hl : List.Forall₂ Like bs l) : ∃ a, l[m]? = some a ∧ a.signed = b.signed := by
        rcases forall_at hl m with ⟨e', -⟩ | ⟨b', a, e', x, y⟩
        · rw [e] at e'; cases e'
        · obtain rfl : b = b' := Option.some.inj (e.symm.trans e'); exact ⟨a, x, y.2.1⟩
      cases sg : b.signed with
      | true =>
        simp only [sg, if_true]
        refine sure H h fun l hl => ?_
        obtain ⟨a, x, y⟩ := at' hl
        simp only [answer, running, x, y, sg, if_true]; rfl
      | false =>
        obtain rfl := f.2 sg
        simp only [sg, Bool.false_eq_true, if_false, fixed_draw, fixed_pure, avg_bind', avg_pure]
        refine (avg_mono _ fun dv => avg_mono _ fun u => H _ _ _ _ (.live r E key rows _ _ (forall_set h m
          (b := .pure { filled b dv u with signed := true }) ⟨fun a ha => ?_, fun x => Bool.noConfusion x⟩))).trans ?_
        · obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
          exact ⟨rfl, rfl, (like_filled b sg dv u).2.2⟩
        simp only [mix, one_mul, avg_map']
        refine ((avg_pre b fun a => avg (seq (L.set m (.pure { a with signed := true }))) fun l =>
          F' (some a.out, running ⟨rho, A, g, r, E⟩ key rows l)).symm.trans (avg_seq_at L m _ e' _ _)).le.trans ?_
        refine avg_le_avg fun l hl => ?_
        obtain ⟨a, x, y⟩ := at' (likes h hl)
        simp only [answer, running, x, y, sg, Bool.false_eq_true, if_false, Option.elim, fixed_pure, avg_pure, le_refl]
def ends (weak : Bool) (o : Bytes × Bytes) (s : Tries.State ℓ) : P Bool := s.key.elim (pure false) fun t =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Tries.Wins weak s x)) <$> pointOf call ⟨s.rho, s.A, high t⟩ o.1 o.2
def ends' (weak : Bool) (o : Bytes × Bytes) (s : State ℓ) : P Bool := s.key.elim (pure false) fun t =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Wins weak s x)) <$> pointOf (read s.k.g s.set) ⟨s.k.rho, s.k.A, high t⟩ o.1 o.2
theorem last (weak : Bool) (o s c p) (rel : Mixed W g rho A s c p) :
    fixed (Mix.laid g O) (ends weak o s) true ≤ mix c p fun t => fixed O (ends' weak o t) true := by
  have no (s : Tries.State ℓ) (h : s.key = none) (c : ℝ≥0∞) : fixed (Mix.laid g O) (ends weak o s) true ≤ c := by
    simp [ends, h, fixed_pure]
  cases rel with
  | before => exact no _ rfl _
  | dead s p h =>
    rcases h with h | h
    · cases k : s.key with
      | none => exact no _ k _
      | some t => simp [ends, k, h, fixed_map, PMF.map_apply]
    · exact no _ h.2 _
  | live r E key rows bs L h =>
    cases key with
    | none => exact no _ rfl _
    | some t =>
      rw [mix, one_mul, avg_map']
      refine (avg_const (seq L) _).ge.trans (avg_le_avg fun l hl => ?_)
      simp only [ends, ends', running, Option.elim, fixed_map, map_true, fixed_pointOf]
      refine avg_mono _ fun y => ind_le fun ⟨a, x, hx, w⟩ => ⟨a, x, hx, fun b' hb => ?_⟩
      obtain ⟨b, hb, m, sg, pk⟩ := forall_mem (likes h hl) hb
      have := w b hb
      cases weak
      · exact fun s k p hp => this (sg ▸ s) k p.1 (by rw [← pk k, Option.mem_def.1 hp]; rfl)
      · exact m ▸ this
theorem tries_eq (weak : Bool) : triesOpen ℓ W weak = Game.on (fun _ : Bytes => unif Out)
    (sample (unif (Key × Mat)) >>= fun i => pure (i, ⟨i.1, i.2, none, none, [], false, []⟩)) (Tries.answer W) (ends weak) := rfl
theorem stage_eq (φ : Figures) (weak : Bool) : stage ℓ W mark φ .early false weak = Game.on (fun _ : Bytes => unif Out)
    (sample (startLaw (Open.setting ℓ W) false) >>= fun k => pure ((k.rho, k.A), ⟨k, false, none, [], false, [], fun _ => none⟩))
    (answer W mark .early) (ends' weak) := rfl
theorem early (T : Tools) : Early := fun ℓ W φ _ _ mark B weak _ => by
  beta_reduce
  rw [tries_eq, stage_eq]
  exact early_le T _ _ _ _ _ _ _ B fun O g i =>
    val_le_mix (Mixed W g i.1 i.2) (last W g O i.1 i.2 weak) (step W mark g O i.1 i.2) (B i) _ _ _ .before
end Rime.Core.Single
