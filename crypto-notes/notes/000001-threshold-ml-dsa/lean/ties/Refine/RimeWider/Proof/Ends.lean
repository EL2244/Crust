import Refine.RimeWider.Proof.Ends.Sources
/-! # A signature of the coordinator verifies -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
namespace Ends

/-- After a call, the state stands for the old state of the specification or for the one that its step gives. -/
theorem moves_next {α β σ τ : Type} {P : α → β → Prop} {R : σ → τ → Prop} {d : τ} {s : Except Why (β × τ)} {r : Res α} {x : σ}
    (h : Moves P R d s r x) : R x d ∨ ∃ b d', s = .ok (b, d') ∧ R x d' := by
  cases r with
  | Err e => exact .inl (h.2 e rfl)
  | Ok a => obtain ⟨⟨b, d'⟩, e, k⟩ := gives_ok h.1; exact .inr ⟨b, d', e, k.2⟩

/-- A desk under the group g whose Reveal passed on the context and the message m, and whose picks are those of its mu. -/
structure Kept (φ : Fns) (g : Group) (d : Desk) (m : Bytes × Bytes) : Prop where
  row : d.ρ = g.ρ
  mu : 2 ≤ d.stage → g.mu φ m.1 m.2 = .ok d.mu
  picks : ∀ p ∈ d.picks, 4 ≤ d.stage ∧ ∃ w, g.steer φ d.mu w = some p
section
variable {φ : Fns} {g : Group} {d d' : Desk} {m : Bytes × Bytes}
theorem ready_stage {n c : ℕ} {u : Unit} (h : d.ready φ g n c = .ok u) : d.stage = n := (need_ok h).2.1
theorem kept_committed {S v} (e : Desk.committed φ g S v = .ok d) : Kept φ g d ([], []) := by
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  exact ⟨rfl, fun h => absurd h (show ¬ 2 ≤ 1 by decide), nofun⟩
variable (h : Kept φ g d m)
include h
theorem kept_reveal {ctx msg b} (e : d.reveal φ g ctx msg = .ok (b, d')) : Kept φ g d' (ctx, msg) := by
  obtain ⟨_, r, e⟩ := bind_ok e
  obtain ⟨mu, hm, e⟩ := bind_ok e
  cases e
  exact ⟨h.row, fun _ => hm, fun p hp => absurd (h.picks p hp).1 (by rw [ready_stage r]; decide)⟩
theorem kept_revealed {v b} (e : d.revealed φ g v = .ok (b, d')) : Kept φ g d' m := by
  obtain ⟨_, r, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  exact ⟨h.row, fun _ => h.mu (ready_stage r).ge, fun p hp => absurd (h.picks p hp).1 (by rw [ready_stage r]; decide)⟩
theorem kept_flagged {v b} (e : d.flagged φ g v = .ok (b, d')) : Kept φ g d' m := by
  obtain ⟨_, r, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  refine ⟨h.row, fun _ => h.mu (by rw [ready_stage r]; decide), fun p hp => ⟨le_rfl, ?_⟩⟩
  obtain ⟨⟨k, p'⟩, hk, rfl⟩ := List.mem_map.1 hp
  obtain ⟨k', -, hk⟩ := List.mem_filterMap.1 (List.mem_of_mem_take hk)
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hk
  cases e
  exact ⟨_, hy⟩
theorem kept_responded {v b} (e : d.responded φ g v = .ok (b, d')) : Kept φ g d' m ∧ g.mu φ m.1 m.2 = .ok d.mu ∧
    ∀ σ ∈ b, ∃ p ∈ d.picks, ∃ z, g.combine φ p z = some σ := by
  obtain ⟨_, r, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  have hm := h.mu (by rw [ready_stage r]; decide)
  refine ⟨⟨h.row, fun _ => hm, fun p hp => ⟨show 4 ≤ 5 by decide, (h.picks p hp).2⟩⟩, hm, fun σ hσ => ?_⟩
  obtain ⟨o, ho, e⟩ := List.exists_of_findSome?_eq_some hσ
  obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.1 ho
  exact ⟨_, List.getElem_mem hn, _, e⟩
end

theorem kept_reached [rime_wider.Ext] {φ : Fns} {R : Links} {y : group.Group} {g : Group} (D : DeskClaims φ R y g) {s m}
    (h : Reached y s m) : ∃ d, R.desk s d ∧ Kept φ g d m := by
  induction h with
  | committed e =>
    have step := holds_at (D.committed _ _) e
    obtain ⟨d, e, hd⟩ := gives_ok step
    exact ⟨d, hd, kept_committed e⟩
  | reveal _ e ih =>
    obtain ⟨d, hd, k⟩ := ih
    obtain ⟨⟨b, d'⟩, e, hd'⟩ := gives_ok (holds_at ((D.steps _ d hd fun _ => k.row).1 _ _) e).1
    exact ⟨d', hd'.2, kept_reveal k e⟩
  | refused _ e ih =>
    obtain ⟨d, hd, k⟩ := ih
    exact ⟨d, (holds_at ((D.steps _ d hd fun _ => k.row).1 _ _) e).2 _ rfl, k⟩
  | revealed _ e ih =>
    obtain ⟨d, hd, k⟩ := ih
    have step := holds_at ((D.steps _ d hd fun _ => k.row).2 _).1 e
    rcases moves_next step with s | ⟨b, d', e, s⟩
    exacts [⟨d, s, k⟩, ⟨d', s, kept_revealed k e⟩]
  | flagged _ e ih =>
    obtain ⟨d, hd, k⟩ := ih
    have step := holds_at ((D.steps _ d hd fun _ => k.row).2 _).2.1 e
    rcases moves_next step with s | ⟨b, d', e, s⟩
    exacts [⟨d, s, k⟩, ⟨d', s, kept_flagged k e⟩]
  | responded _ e ih =>
    obtain ⟨d, hd, k⟩ := ih
    have step := holds_at ((D.steps _ d hd fun _ => k.row).2 _).2.2 e
    rcases moves_next step with s | ⟨b, d', e, s⟩
    exacts [⟨d, s, k⟩, ⟨d', s, (kept_responded k e).1⟩]

/-- The holder sets and the groups read SHAKE256 alone. -/
theorem fills_standard {φ : Fns} (hs : φ.shake = Fips204.Keccak.shake256) {b : Bytes} (h : Served φ b) :
    Served φ.standard b := by
  have e : φ.standard.shake = φ.shake := hs.symm
  intro ρ hρ
  have := h ρ hρ
  unfold Fills Row.holders Row.groups at this ⊢
  rw [e]; exact this
end Ends

open Ends in
theorem verifies_of (h : Refines) (hb : Bodies) : Verifies := by
  rintro X φ hc hs record named m σ hF ⟨y, s, vs, out, s', h0, h1, h2, rfl⟩
  obtain ⟨R, K, U, -, D, M, -⟩ := @h (bodies X) φ.standard (hb X φ hc hs)
  obtain ⟨ρ, g, hg, hy⟩ := @source _ (bodies X) _ K U M _ _ _ (fun b hb => fills_standard hs (hF b hb)) h0
  obtain ⟨d, hd, k⟩ := @kept_reached (bodies X) _ _ _ _ (D y g hy) _ _ h1
  obtain ⟨⟨b, d'⟩, e, hb, -⟩ :=
    gives_ok (holds_at ((@DeskClaims.steps (bodies X) _ _ _ _ (D y g hy) s d hd fun _ => k.row).2 vs).2.2 h2).1
  obtain ⟨-, hm, made⟩ := kept_responded k e
  cases hb with | some same =>
  obtain ⟨p, hp, z, hz⟩ := made _ rfl
  obtain ⟨w, hw⟩ := (k.picks p hp).2
  have v := combine_verifies hg hm hw hz
  rw [Group.pk, (read_key hg).1, ← same] at v
  exact v
end Refine.RimeWider
