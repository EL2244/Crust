import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyShape
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyFresh` at the constants of ML-DSA-87.
/-! # Calls that are not stale -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {K : Set Dig} {t t' t'' : LowSt Γ} {y : LowOp Γ} {p : PMF (LowSt Γ × Prop)}

theorem update_some {ι : Type} {V : ι → Type} [DecidableEq ι] {T : (i : ι) → Option (V i)} {z z' : ι} {v : V z} {v' : V z'}
    (e : update T z (some v) z' = some v') : z' ≠ z ∧ T z' = some v' ∨ ∃ h : z = z', h ▸ v = v' := by
  by_cases c : z' = z
  · subst c; exact .inr ⟨rfl, by simpa using e⟩
  · exact .inl ⟨c, by rwa [update_of_ne c] at e⟩
theorem update_kept {ι : Type} {V : ι → Type} [DecidableEq ι] {T : (i : ι) → Option (V i)} {z z' : ι} (n : T z = none) (v : V z) {v' : V z'}
    (e : T z' = some v') : update T z (some v) z' = some v' := by
  rwa [update_of_ne]; rintro rfl; simp [n] at e

/-! ## Digests -/
theorem Is.digs {N Tb M T} (h : Is t N Tb M T) {d : Dig} : d ∈ Digs t ↔ (∃ z, Tb z = some d) ∨ (∃ h x, M h = some (x, d)) ∨
    (∃ z v, T z = some v ∧ digestOf z v = some d) ∨ ∃ n, T (.weights d n) ≠ none := by
  simp only [Digs, h.table, h.made, h.toss, Set.mem_ofPred_eq]
theorem Is.digs_toss {z v} (h : Is t' t.sec.names t.sec.table t.sec.made (update t.toss.table z (some v))) {d : Dig} (m : d ∈ Digs t') :
    d ∈ Digs t ∨ digestOf z v = some d ∨ ∃ n, z = .weights d n := by
  rcases h.digs.1 m with m | m | ⟨z', v', e, m⟩ | ⟨n, m⟩
  · exact .inl (.inl m)
  · exact .inl (.inr (.inl m))
  · rcases update_some e with ⟨-, e⟩ | ⟨rfl, rfl⟩
    · exact .inl (.inr (.inr (.inl ⟨_, _, e, m⟩)))
    · exact .inr (.inl m)
  · by_cases c : .weights d n = z
    · exact .inr (.inr ⟨n, c.symm⟩)
    · exact .inl (.inr (.inr (.inr ⟨n, by rwa [update_of_ne c] at m⟩)))
theorem ncard_one {S S' : Set Dig} (d : Dig) (h : ∀ x ∈ S', x ∈ S ∨ x = d) : S'.ncard ≤ S.ncard + 1 :=
  (Set.ncard_le_ncard (fun x hx => (h x hx).symm) (Set.toFinite _)).trans (Set.ncard_insert_le d S)
theorem Shape.digs (h : Shape K t y p) : ∀ r ∈ p.support, (Digs r.1).ncard ≤ (Digs t).ncard + price y t := by
  intro r hr
  have zero {n} (s : Digs r.1 ⊆ Digs t) : (Digs r.1).ncard ≤ (Digs t).ncard + n :=
    (Set.ncard_le_ncard s (Set.toFinite _)).trans le_self_add
  cases h with
  | still a => exact zero fun d m => (a r hr).1.digs.1 m
  | ask e a =>
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ncard_one d fun x m => ?_
    rcases (a d).1.digs.1 m with ⟨z, m⟩ | m
    · rcases update_some m with ⟨-, m⟩ | ⟨rfl, rfl⟩
      exacts [.inl (.inl ⟨_, m⟩), .inr rfl]
    · exact .inl (.inr m)
  | make a =>
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ncard_one d fun x m => ?_
    rcases (a d).1.digs.1 m with m | ⟨z, _, m⟩ | m
    · exact .inl (.inl m)
    · rcases update_some m with ⟨-, m⟩ | ⟨rfl, ⟨⟩⟩
      exacts [.inl (.inr (.inl ⟨_, _, m⟩)), .inr rfl]
    · exact .inl (.inr (.inr m))
  | shows e m a =>
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine zero fun x m' => ?_
    rcases (a d).1.digs.1 m' with ⟨z, m'⟩ | m'
    · rcases update_some m' with ⟨-, m'⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨_, m'⟩, .inr (.inl ⟨_, _, m⟩)]
    · exact .inr m'
  | @read z g e a =>
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have b := @(a v).1.digs_toss
    cases z
    case weights d n =>
      simp only [price]; split_ifs with c
      · exact zero fun x m => by rcases b m with m | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩ <;> assumption
      · exact ncard_one d fun x m => by rcases b m with m | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩; exacts [.inl m, .inr rfl]
    case toss | checkSeed | view => exact ncard_one v fun x m => by rcases b m with m | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩; exacts [.inl m, .inr rfl]
    all_goals exact zero fun x m => by rcases b m with m | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩; exact m
  | fix a =>
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ncard_one d fun x m => by rcases (a d).1.digs_toss m with m | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩; exacts [.inl m, .inr rfl]

/-! ## Digests stay apart -/
theorem Avoids.refl (K : Set Dig) (t : LowSt Γ) : Avoids K t t :=
  ⟨fun _ _ e => e, fun _ _ _ _ _ e => .inl e, fun _ _ _ _ e => e, fun _ _ e => e, fun _ _ _ _ e => e, fun _ _ e e' => by simp [e] at e'⟩
theorem Avoids.tried_mono (a : Avoids K t t') (h : Name Γ) : Tried t h ⊆ Tried t' h := by
  rintro b (⟨x, e⟩ | ⟨e₁, seed, L, d, e₂, e⟩) <;> obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e
  · exact .inl ⟨x, by simp [a.kept _ _ e]⟩
  · exact .inr ⟨e₁, seed, L, d, e₂, by simp [a.seeds _ _ _ _ e]⟩
theorem Avoids.trans (a : Avoids K t t') (b : Avoids K t' t'') : Avoids K t t'' where
  kept z d e := b.kept z d (a.kept z d e)
  table h x s d m e := (b.table h x s d m e).elim (a.table h x s d m) fun e => .inr ⟨by
    by_contra n; obtain ⟨v, n⟩ := Option.ne_none_iff_exists'.1 n; simp [a.names h v n] at e, a.made h x d m e.2⟩
  made h x d m e := a.made h x d m (b.made h x d m e)
  names h s e := b.names h s (a.names h s e)
  seeds id seed L v e := b.seeds id seed L v (a.seeds id seed L v e)
  tried h s e e'' := by
    rcases e' : t'.sec.names h with _ | s'
    · exact fun m => b.tried h s e' e'' (a.tried_mono h m)
    · obtain rfl : s' = s := by simpa [b.names h s' e'] using e''
      exact a.tried h s' e e'
theorem Is.fresh_toss {z v} (h : Is t' t.sec.names t.sec.table t.sec.made (update t.toss.table z (some v)))
    (new : ∀ d ∈ digestOf z v, d ∉ Digs t) (kept : ∀ id seed L, z = .checkSeed id seed L → t.toss.table z = none) (a : Apart t) :
    Apart t' ∧ Avoids K t t' := by
  refine ⟨⟨by simpa only [h.table] using a.table, by simpa only [h.table, h.made, h.names] using a.made, ?_⟩,
    by simp [h.table], by simp +contextual [h.table], by simp [h.made], by simp [h.names], fun id seed L w e => ?_,
    by simp +contextual [h.names]⟩
  · intro z₁ z₂ v₁ v₂ d e₁ e₂ d₁ d₂
    rw [h.toss] at e₁ e₂
    rcases update_some e₁ with ⟨-, e₁⟩ | ⟨rfl, rfl⟩ <;> rcases update_some e₂ with ⟨-, e₂⟩ | ⟨rfl, e₂⟩
    · exact a.toss _ _ _ _ d e₁ e₂ d₁ d₂
    · cases e₂; exact absurd (.inr (.inr (.inl ⟨_, _, e₁, d₁⟩))) (new d d₂)
    · exact absurd (.inr (.inr (.inl ⟨_, _, e₂, d₂⟩))) (new d d₁)
    · rfl
  · rw [h.toss, update_of_ne, e]; rintro rfl; simp [kept _ _ _ rfl] at e
theorem Shape.fresh (h : Shape K t y p) (a : Apart t) : ∀ r ∈ p.support, ¬ r.2 → Apart r.1 ∧ Avoids K t r.1 := by
  intro r hr new
  cases h with
  | still b =>
    have h := (b r hr).1
    exact ⟨⟨by simpa only [h.table] using a.table, by simpa only [h.table, h.made, h.names] using a.made, by simpa only [h.toss] using a.toss⟩,
      by simp [h.table], by simp +contextual [h.table], by simp [h.made], by simp [h.names], by simp [h.toss], by simp +contextual [h.names]⟩
  | @ask z g e b =>
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨h, c⟩ := b d; rw [c, Set.mem_union, not_or] at new
    refine ⟨⟨fun k x s x' s' d' e₁ e₂ => ?_, fun k x d' x' s e₁ e₂ => ?_, by simpa only [h.toss] using a.toss⟩,
      fun z' d' e' => h.table ▸ update_kept e d e', fun k x s d' m e' => ?_, by simp [h.made], by simp [h.names], by simp [h.toss],
      by simp +contextual [h.names]⟩
    · rw [h.table] at e₁ e₂
      rcases update_some e₁ with ⟨-, e₀⟩ | ⟨rfl, rfl⟩ <;> rcases update_some e₂ with ⟨-, e₂⟩ | ⟨e₃, e₂⟩
      · exact a.table _ _ _ _ _ _ e₀ e₂
      · cases e₃; cases e₂; exact absurd (.inl ⟨_, e₀⟩) new.2
      · exact absurd (.inl ⟨_, e₂⟩) new.2
      · cases e₃; exact ⟨rfl, rfl⟩
    · rw [h.table] at e₂; rw [h.made] at e₁; rw [h.names]
      rcases update_some e₂ with ⟨-, e₂⟩ | ⟨rfl, rfl⟩
      · exact a.made _ _ _ _ _ e₁ e₂
      · exact absurd (.inr (.inl ⟨_, _, e₁⟩)) new.2
    · rw [h.table] at e'
      rcases update_some e' with ⟨-, e'⟩ | ⟨rfl, rfl⟩
      exacts [.inl e', absurd m new.1]
  | @make k x g b =>
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨h, c⟩ := b d; rw [c, Set.mem_union, not_or] at new
    refine ⟨⟨by simpa only [h.table] using a.table, fun k x d' x' s e₁ e₂ => ?_, by simpa only [h.toss] using a.toss⟩,
      by simp [h.table], by simp +contextual [h.table], fun k x d' m e' => ?_, by simp [h.names], by simp [h.toss],
      by simp +contextual [h.names]⟩
    · rw [h.table] at e₂; rw [h.made] at e₁; rw [h.names]
      rcases update_some e₁ with ⟨-, e₁⟩ | ⟨rfl, ⟨⟩⟩
      · exact a.made _ _ _ _ _ e₁ e₂
      · exact absurd (.inl ⟨_, e₂⟩) new.2
    · rw [h.made] at e'
      rcases update_some e' with ⟨-, e'⟩ | ⟨rfl, ⟨⟩⟩
      exacts [e', absurd m new.1]
  | @shows k x d g e m b =>
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨h, c⟩ := b s; rw [c] at new
    have n : t.sec.table (k, x, s) = none := by by_contra n; exact new (.inl ⟨x, n⟩)
    have old {x' s'} (e' : t.sec.table (k, x', s') = some d) : False := by simpa [e] using (a.made _ _ _ _ _ m e').2
    refine ⟨⟨fun k x s x' s' d' e₁ e₂ => ?_, fun k x d' x' s e₁ e₂ => ?_, by simpa only [h.toss] using a.toss⟩,
      fun z' d' e' => h.table ▸ update_kept n d e', fun k x s d' _ e' => ?_, by simp [h.made],
      fun k' s' e' => h.names ▸ update_kept e s e', by simp [h.toss], fun k' s' e₁ e₂ => ?_⟩
    · rw [h.table] at e₁ e₂
      rcases update_some e₁ with ⟨-, e₁⟩ | ⟨⟨⟩, ⟨⟩⟩ <;> rcases update_some e₂ with ⟨-, e₂⟩ | ⟨⟨⟩, e₂⟩
      · exact a.table _ _ _ _ _ _ e₁ e₂
      · cases e₂; exact (old e₁).elim
      · exact (old e₂).elim
      · exact ⟨rfl, rfl⟩
    · rw [h.table] at e₂; rw [h.made] at e₁; rw [h.names]
      rcases update_some e₂ with ⟨-, e₂⟩ | ⟨⟨⟩, ⟨⟩⟩
      · exact (a.made _ _ _ _ _ e₁ e₂).imp_right (update_kept e _)
      · exact ⟨by simp_all, by simp⟩
    · rw [h.table] at e'
      rcases update_some e' with ⟨-, e'⟩ | ⟨⟨⟩, ⟨⟩⟩
      exacts [.inl e', .inr ⟨e, m⟩]
    · rw [h.names] at e₂
      rcases update_some e₂ with ⟨-, e₂⟩ | ⟨rfl, rfl⟩
      exacts [by simp [e₁] at e₂, new]
  | read e b =>
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (b v).1.fresh_toss (fun d m n => new ((b v).2.2 ⟨d, m, .inr n⟩)) (fun _ _ _ _ => e) a
  | fix b =>
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (b v).1.fresh_toss (fun d m n => new ((b v).2.2 (.inr (by cases m; exact n)))) (fun _ _ _ e => by cases e) a
variable {C} {q : Low Γ α} {n : ℕ} {f : Prop}
theorem Ok.digs (h : Ok C q t n) : ∀ r ∈ (lawWith (watched C K) q (t, f)).support, (Digs r.2.1).ncard ≤ (Digs t).ncard + n := fun r hr =>
  let ⟨_, e⟩ := h.inv (Inv := fun m t' _ => (Digs t').ncard + m ≤ (Digs t).ncard + n)
    (fun _ _ _ _ _ sh le i r hr => by have := sh.digs r hr; omega) le_rfl r hr
  le_self_add.trans e
theorem Ok.fresh (h : Ok C q t n) : ∀ r ∈ (lawWith (watched C K) q (t, f)).support, ¬ r.2.2 →
    ¬ f ∧ (Apart t → Apart r.2.1 ∧ Avoids K t r.2.1) := fun r hr =>
  let ⟨_, e⟩ := h.inv (Inv := fun _ t' f' => ¬ f' → ¬ f ∧ (Apart t → Apart t' ∧ Avoids K t t'))
    (fun _ _ _ _ _ sh _ i r hr new => ⟨(i fun c => new (.inl c)).1, fun a =>
      let ⟨a', b⟩ := (i fun c => new (.inl c)).2 a
      (sh.fresh a' r hr fun c => new (.inr c)).imp_right b.trans⟩) (fun c => ⟨c, fun a => ⟨a, .refl ..⟩⟩) r hr
  e

end Glaze.Game.Hybrid.Links
