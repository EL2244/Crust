import Refine.SeedEngine.Proof.Honest.CheckBatch
import Refine.SeedEngine.Proof.Honest.CheckBlinds
import Refine.SeedEngine.Proof.Run.Base
/-! # The check of honest preparers, on the machine -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {v : Mem} {f : Folds} {l : ℕ}

theorem tracked_congr {c c' : ℕ → Option Claimed} {τ} (h : Tracked P v f l c τ) (e : ∀ j ∈ members (preparers P), c j = c' j) :
    Tracked P v f l c' τ := by
  cases τ <;> first | exact h.elim | obtain ⟨r, σ, a, T⟩ := h; exact ⟨r, σ, fun j hj => e j hj ▸ a j hj, T⟩

theorem shares_congr {ring n s S d y y' e} (h : Shares P ring n s S d y e) (ey : ∀ j ∈ members S, y j = y' j) : Shares P ring n s S d y' e :=
  ⟨h.1, fun j hj => ey j hj ▸ h.2.1 j hj, fun i => ⟨(h.2.2 i).1.congr (fun j hj => by rw [ey j hj]) rfl,
    (h.2.2 i).2.1.congr (fun j hj => by rw [ey j hj]) rfl, (h.2.2 i).2.2.congr (fun j hj => by rw [ey j hj]) rfl⟩⟩

/-! ## Weights -/
theorem batch_one (hP : OnFields P) (hc : CheckOk P) (hf : f ∈ P.folds.val) {x : ℕ → Mem} (h : RowsTrue P v f x) (t i) :
    (∀ j, batch P f (x j) t i = none) ∨
      ∃ (c : ℕ → Claimed) (n : ℕ) (τ : Claimed), (∀ j, batch P f (x j) t i = some (c j, n)) ∧ Tracked P v f 0 (fun j => some (c j)) τ := by
  have B := batchTracks_holds P hP hc f hf (preparers P)
  unfold RowsTrue at h
  unfold batch
  by_cases r : f.ring = .K
  · simp only [if_pos r] at B h
    simp only [r]
    have := B x v t i h.1 h.2
    split at this
    · exact .inl fun j => by rw [this j]; rfl
    · obtain ⟨σ, e, T⟩ := this
      exact .inr ⟨fun j => .k (σ j), _, .k _, fun j => by rw [e j]; rfl, r, σ, fun _ _ => rfl, T⟩
  · simp only [if_neg r] at B h
    simp only [(hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) hf)).resolve_left r]
    have := B x v t i h.1 h.2
    split at this
    · exact .inl fun j => by rw [this j]; rfl
    · obtain ⟨σ, e, T⟩ := this
      exact .inr ⟨fun j => .f (σ j), _, .f _, fun j => by rw [e j]; rfl, r, σ, fun _ _ => rfl, T⟩
theorem batch_all {α β : Type} (z : β) (g : ℕ → α → ℕ → Option (β × ℕ)) (T : α → (ℕ → Option β) → β → Prop) :
    ∀ (fs : List α), (∀ a ∈ fs, ∀ i, (∀ j, g j a i = none) ∨ ∃ (c : ℕ → β) (n : ℕ) (τ : β), (∀ j, g j a i = some (c j, n)) ∧ T a (fun j => some (c j)) τ) →
    ∀ i (acc : ℕ → List β), (∀ j, fs.foldlM (fun s a => (g j a s.2).map fun b => (s.1 ++ [b.1], b.2)) (acc j, i) = none) ∨
      ∃ (cs : ℕ → List β) (n : ℕ) (τ : ℕ → β), (∀ j, fs.foldlM (fun s a => (g j a s.2).map fun b => (s.1 ++ [b.1], b.2)) (acc j, i) =
        some (acc j ++ cs j, n) ∧ (cs j).length = fs.length) ∧ ∀ k (h : k < fs.length), T fs[k] (fun j => (cs j)[k]?) (τ k)
  | [], _, i, acc => .inr ⟨fun _ => [], i, fun _ => z, fun j => by simp, fun k h => by simp at h⟩
  | a :: fs, h, i, acc => by
    rcases h a (by simp) i with e | ⟨c, n, τ, e, t⟩
    · exact .inl fun j => by simp [List.foldlM_cons, e j]
    · rcases batch_all z g T fs (fun b hb => h b (by simp [hb])) n (fun j => acc j ++ [c j]) with e' | ⟨cs, n', τ', e', t'⟩
      · exact .inl fun j => by simpa [List.foldlM_cons, e j] using e' j
      · refine .inr ⟨fun j => c j :: cs j, n', fun k => k.casesOn τ τ', fun j => ⟨by simpa [List.foldlM_cons, e j] using (e' j).1, by simp [(e' j).2]⟩,
          fun k hk => ?_⟩
        cases k with
        | zero => exact t
        | succ k => exact t' k (by simpa using hk)
/-- Some claim. -/
def blank : Claimed := .k ⟨fun _ => ⟨[], [], [], [], 0⟩, []⟩
theorem _root_.Refine.SeedEngine.Batch.Proof.weighsTrue_holds : WeighsTrue := fun P v x x' t i hP hc h hx => by
  have run (j) (hj : j ∈ members (preparers P)) : ∃ a, P.folds.val.foldlM (fun (s : List Claimed × ℕ) f =>
      (batch P f (x j).mem t s.2).map fun b => (s.1 ++ [b.1], b.2)) ([], i) = some a ∧ (x' j).claims = a.1 ∧ (x' j).coins = some (t, a.2) := by
    obtain ⟨e1, e2, e3⟩ := hx j hj
    simp only [Party.weighRows, e2, e1] at e3
    obtain ⟨-, e3⟩ := need_bind.1 e3
    obtain ⟨a, e4, e3⟩ := draws_bind.1 e3
    exact ⟨a, e4, by rw [← halts_pure.1 e3], by rw [← halts_pure.1 e3]⟩
  rcases batch_all blank (fun j f i => batch P f (x j).mem t i) (fun f c τ => Tracked P v f 0 c τ) P.folds.val
    (fun f hf i => batch_one hP hc hf (h f hf) t i) i (fun _ => []) with e | ⟨cs, n, τ, e, T⟩
  · obtain ⟨j, hj⟩ := Finset.card_pos.1 (by have := hP.preparers_card; omega : 0 < (members (preparers P)).card)
    obtain ⟨a, ea, -⟩ := run j hj
    rw [e j] at ea; cases ea
  · have c (j) (hj : j ∈ members (preparers P)) : (x' j).claims = cs j ∧ (x' j).coins = some (t, n) := by
      obtain ⟨a, ea, b⟩ := run j hj
      rw [(e j).1] at ea
      obtain rfl := Option.some.inj ea
      exact b
    exact ⟨τ, n, ⟨fun j hj => (congrArg List.length (c j hj).1).trans (e j).2, fun k hk => by
      rw [Nat.zero_min]; exact tracked_congr (T k hk) fun j hj => by simp only [(c j hj).1]⟩, fun j hj => (c j hj).2⟩

/-! ## Levels -/
theorem level_one (hP : OnFields P) (hc : CheckOk P) (hf : f ∈ P.folds.val) (hl : l < f.blocks.val.length) {x : ℕ → Mem} {c : ℕ → Claimed} {τ}
    (T : Tracked P v f l (fun j => some (c j)) τ) (W : Waiting P v f l x) :
    Shares P f.ring (2 * blocks f l - 2) 0 (preparers P) (2 * P.terms.f.val) (fun j => values P f (x j) l (c j)) (values P f v l τ) ∧
    ∀ t i, keptAt P v (nats f.levels.val)[l]! = values P f v l τ → Shares P f.ring (2 * blocks f l - 2) 0 (preparers P) P.terms.f.val
      (fun j => keptAt P (x j) (nats f.levels.val)[l]!) (values P f v l τ) →
      (∀ j ∈ members (preparers P), foldAt P f (x j) l t i (c j) = none) ∨
      (∃ n, ∀ j ∈ members (preparers P), foldAt P f (x j) l t i (c j) = some (none, n)) ∨ ∃ (d : ℕ → Claimed) (n : ℕ) (τ' : Claimed),
        (∀ j ∈ members (preparers P), foldAt P f (x j) l t i (c j) = some (some (d j), n)) ∧ Tracked P v f (l + 1) (fun j => some (d j)) τ' := by
  have B := levelTracks_holds P hP hc f hf (preparers P)
  unfold Waiting at W
  cases τ with
  | two | six | p26 | large | slots => exact T.elim
  | k τ =>
    obtain ⟨r, σ, e, T⟩ := T
    have e (j) (hj) := Option.some.inj (e j hj)
    simp only [if_pos r] at B W
    obtain ⟨a, b⟩ := B l hl x v σ τ T W
    rw [r]
    refine ⟨shares_congr a fun j hj => by rw [e j hj]; rfl, fun t i e1 e2 => ?_⟩
    have := b t i e1 e2
    split at this
    · exact .inl fun j hj => by rw [e j hj, foldAt, this j]; rfl
    · exact .inr (.inl ⟨_, fun j hj => by rw [e j hj, foldAt, this j]; rfl⟩)
    · obtain ⟨σ', e', T'⟩ := this
      exact .inr (.inr ⟨fun j => .k (σ' j), _, .k _, fun j hj => by rw [e j hj, foldAt, e' j]; rfl, r, σ', fun _ _ => rfl, T'⟩)
  | f τ =>
    obtain ⟨r, σ, e, T⟩ := T
    have e (j) (hj) := Option.some.inj (e j hj)
    simp only [if_neg r] at B W
    obtain ⟨a, b⟩ := B l hl x v σ τ T W
    rw [(hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) hf)).resolve_left r]
    refine ⟨shares_congr a fun j hj => by rw [e j hj]; rfl, fun t i e1 e2 => ?_⟩
    have := b t i e1 e2
    split at this
    · exact .inl fun j hj => by rw [e j hj, foldAt, this j]; rfl
    · exact .inr (.inl ⟨_, fun j hj => by rw [e j hj, foldAt, this j]; rfl⟩)
    · obtain ⟨σ', e', T'⟩ := this
      exact .inr (.inr ⟨fun j => .f (σ' j), _, .f _, fun j hj => by rw [e j hj, foldAt, e' j]; rfl, r, σ', fun _ _ => rfl, T'⟩)
theorem fold_all {α β : Type} (z : β) {S : Finset ℕ} (g : ℕ → Bool × List β × ℕ → α × β → Option (Bool × List β × ℕ))
    (T : α → (ℕ → Option β) → β → Prop) : ∀ (fs : List α) (cs : ℕ → List β) b (acc : ℕ → List β) n (r : ℕ → Bool × List β × ℕ),
    (∀ j ∈ S, (cs j).length = fs.length) →
    (∀ k (h : k < fs.length), ∀ c : ℕ → β, (∀ j ∈ S, (cs j)[k]? = some (c j)) → ∀ b (acc : ℕ → List β) n (r : ℕ → Bool × List β × ℕ),
      (∀ j ∈ S, g j (b, acc j, n) (fs[k], c j) = some (r j)) → ∃ (b' : Bool) (n' : ℕ) (τ : β) (d : ℕ → β),
        (∀ j ∈ S, r j = (b', acc j ++ [d j], n')) ∧ (b' = true → b = true ∧ T fs[k] (fun j => some (d j)) τ)) →
    (∀ j ∈ S, (fs.zip (cs j)).foldlM (g j) (b, acc j, n) = some (r j)) →
    ∃ (b' : Bool) (n' : ℕ) (τ : ℕ → β) (ds : ℕ → List β), (∀ j ∈ S, r j = (b', acc j ++ ds j, n') ∧ (ds j).length = fs.length) ∧
      (b' = true → b = true ∧ ∀ k (h : k < fs.length), T fs[k] (fun j => (ds j)[k]?) (τ k))
  | [], cs, b, acc, n, r, _, _, e => ⟨b, n, fun _ => z, fun _ => [], fun j hj => ⟨by simpa using (e j hj).symm, rfl⟩, fun h => ⟨h, fun k h => by simp at h⟩⟩
  | a :: fs, cs, b, acc, n, r, len, step, e => by
    have c (j) (hj : j ∈ S) : cs j = (cs j).headD z :: (cs j).tail := by
      have := len j hj
      cases h : cs j <;> simp_all
    have e1 (j) (hj : j ∈ S) : ∃ s, g j (b, acc j, n) (a, (cs j).headD z) = some s ∧ (fs.zip (cs j).tail).foldlM (g j) s = some (r j) := by
      have := e j hj
      rw [c j hj, List.zip_cons_cons, List.foldlM_cons] at this
      exact Option.bind_eq_some_iff.1 this
    obtain ⟨b1, n1, τ1, d, e2, t1⟩ := step 0 (by simp) (fun j => (cs j).headD z) (fun j hj => by rw [c j hj]; rfl) b acc n
      (fun j => (g j (b, acc j, n) (a, (cs j).headD z)).getD (b, [], n)) fun j hj => by
        obtain ⟨s, e, -⟩ := e1 j hj
        simp only [List.getElem_cons_zero, e, Option.getD_some]
    obtain ⟨b2, n2, τ2, ds, e3, t2⟩ := fold_all z g T fs (fun j => (cs j).tail) b1 (fun j => acc j ++ [d j]) n1 r
      (fun j hj => by simp [len j hj])
      (fun k h c' hc => step (k + 1) (by simpa using h) c' fun j hj => by rw [c j hj]; exact hc j hj)
      fun j hj => by
        obtain ⟨s, e, e'⟩ := e1 j hj
        have := e2 j hj
        simp only [e, Option.getD_some] at this
        rw [← this, e']
    refine ⟨b2, n2, fun k => k.casesOn τ1 τ2, fun j => d j :: ds j, fun j hj => ⟨by simp [(e3 j hj).1], by simp [(e3 j hj).2]⟩, fun h => ?_⟩
    refine ⟨(t1 (t2 h).1).1, fun k hk => ?_⟩
    cases k with
    | zero => exact (t1 (t2 h).1).2
    | succ k => exact (t2 h).2 k (by simpa using hk)
theorem levels_length (hc : CheckOk P) (hf : f ∈ P.folds.val) : f.levels.val.length = f.blocks.val.length := by
  have := hc.2 f (List.mem_append_left _ hf)
  split at this <;> first | exact this.levels.1 | exact this.1.levels.1
theorem _root_.Refine.SeedEngine.Batch.Proof.foldsTrue_holds : FoldsTrue := fun P v l x c τ hP hc T W => by
  refine ⟨fun i hi hl e => ?_, fun t a K hx => ?_⟩
  · have := T.2 i hi
    rw [Nat.min_eq_left hl.le] at this
    exact (level_one hP hc (List.getElem_mem hi) hl (tracked_congr this e) (W _ (List.getElem_mem hi))).1
  obtain ⟨b, n, τ', ds, e, t'⟩ := fold_all blank (S := members (preparers P)) (fun j a (c : Folds × Claimed) =>
      if a.1 ∧ l < c.1.levels.val.length then (foldAt P c.1 (x j).mem l t a.2.2 c.2).map fun b => (b.1.isSome, a.2.1 ++ [b.1.getD c.2], b.2)
      else some (a.1, a.2.1 ++ [c.2], a.2.2))
    (fun f c τ => Tracked P v f (min (l + 1) f.blocks.val.length) c τ) P.folds.val (fun j => (x j).claims) true (fun _ => []) 64 a T.1
    (fun k hk c e b acc n r er => by
      have m := List.getElem_mem hk
      have T := tracked_congr (T.2 k hk) e
      simp only [levels_length hc m] at er
      by_cases h : b = true ∧ l < P.folds.val[k].blocks.val.length
      · simp only [if_pos h] at er
        rw [Nat.min_eq_left h.2.le] at T
        rcases (level_one hP hc m h.2 T (W _ m)).2 t n (K k hk h.2).1 (K k hk h.2).2 with e' | ⟨n', e'⟩ | ⟨d, n', τ', e', T'⟩
        · obtain ⟨j, hj⟩ := Finset.card_pos.1 (by have := hP.preparers_card; omega : 0 < (members (preparers P)).card)
          have := er j hj
          rw [e' j hj] at this; cases this
        · exact ⟨false, n', blank, c, fun j hj => by have := er j hj; rw [e' j hj] at this; exact (Option.some.inj this).symm, fun h => by cases h⟩
        · exact ⟨true, n', τ', d, fun j hj => by have := er j hj; rw [e' j hj] at this; exact (Option.some.inj this).symm,
            fun _ => ⟨h.1, by rwa [Nat.min_eq_left h.2]⟩⟩
      · simp only [if_neg h] at er
        refine ⟨b, n, τ k, c, fun j hj => (Option.some.inj (er j hj)).symm, fun hb => ⟨hb, ?_⟩⟩
        have : P.folds.val[k].blocks.val.length ≤ l := not_lt.1 fun h' => h ⟨hb, h'⟩
        rwa [Nat.min_eq_right this, ← Nat.min_eq_right (this.trans (Nat.le_succ l))] at T)
    fun j hj => by
      obtain ⟨e1, e2, e3⟩ := hx j hj
      simp only [Party.fold, e1, e2, show P.weighed.val + 1 + l - P.weighed.val - 1 = l by omega] at e3
      exact draws_ok.1 (need_bind.1 e3).2
  exact ⟨b, n, τ', fun j hj => by rw [(e j hj).1]; exact ⟨rfl, rfl⟩, fun hb => ⟨fun j hj => by simp only [(e j hj).1]; exact (e j hj).2,
    fun k hk => tracked_congr ((t' hb).2 k hk) fun j hj => by simp only [(e j hj).1]; rfl⟩⟩

/-! ## The end -/
theorem _root_.Refine.SeedEngine.Batch.Proof.opensTrue_holds : OpensTrue := fun P v l x c τ hP hc T i hi hl e => by
  have T := T.2 i hi
  have E := endTracks_holds P hP hc _ (List.getElem_mem hi) (preparers P)
  have wh := hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) (List.getElem_mem hi))
  rw [Nat.min_eq_right hl] at T
  generalize τ i = τ at T
  cases τ with
  | two | six | p26 | large | slots => exact T.elim
  | k τ =>
    obtain ⟨r, σ, e', T⟩ := T
    simp only [if_pos r] at E
    rw [r]
    exact shares_congr (E (fun j => (x j).mem) v σ τ T).1 fun j hj => by rw [Option.some.inj ((e j hj).symm.trans (e' j hj))]; rfl
  | f τ =>
    obtain ⟨r, σ, e', T⟩ := T
    simp only [if_neg r] at E
    rw [wh.resolve_left r]
    exact shares_congr (E (fun j => (x j).mem) v σ τ T).1 fun j hj => by rw [Option.some.inj ((e j hj).symm.trans (e' j hj))]; rfl
theorem vanish_mono {R : Type} [CommRing R] {pt slot : ℕ → R} {S d d' κ n y} (h : Vanish pt slot S d κ n y) (hd : d ≤ d') :
    Vanish pt slot S d' κ n y := by
  obtain ⟨l, Δ, h⟩ := h
  exact ⟨l, Δ, fun i hi => ⟨(h i hi).1, fun s hs => ((h i hi).2 s hs).mono hd⟩⟩
theorem _root_.Refine.SeedEngine.Batch.Proof.endsTrue_holds : EndsTrue := fun aes P v l k x τ ok hP h3 hx T h => by
  refine blindsSilence_holds aes P k x (if P.parties.folds then P.terms.f.val else 2 * P.terms.f.val) ok hP ?_ hx fun i hi => ?_
  · have := ok.plain.parties.2.2.1
    split
    · omega
    · next c => have := h3 (by simpa using c); omega
  obtain ⟨hl, sh, bl, gap⟩ := h i hi
  have T := T.2 i hi
  have E := endTracks_holds P hP ok.check _ (List.getElem_mem hi) (preparers P)
  rw [Nat.min_eq_right hl] at T
  refine ⟨bl, ?_⟩
  generalize τ i = τ at T sh
  cases τ with
  | two | six | p26 | large | slots => exact T.elim
  | k τ =>
    obtain ⟨r, σ, e, T⟩ := T
    simp only [if_pos r] at E ⊢
    exact ⟨fun j => .k (σ j), e, (E (fun j => ((x j).withBlinds aes (k j)).mem) v σ τ T).2 sh⟩
  | f τ =>
    obtain ⟨r, σ, e, T⟩ := T
    simp only [if_neg r] at E ⊢
    exact ⟨fun j => .f (σ j), e, (E (fun j => ((x j).withBlinds aes (k j)).mem) v σ τ T).2 sh,
      fun li => vanish_mono (gap r li) (by split <;> omega)⟩

end Refine.SeedEngine.Batch.Check.Proof
