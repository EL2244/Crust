import Rime.Witness.FurtherStatement
import Rime.Witness.Game
/-! # Rime: the further witnesses hold -/
open Rime.Bound Rime.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (chal byte msgOf)
open Rime.Live.Sign.M (F)
theorem part : Partial := each_of fun ρ hρ C h few hh Φ g fo x S i a b j a' b' ne least => by
  have n := members_nodup S; have m := fun i => (mem_members S (i := i)).1
  have mi : i ∈ members S := (mem_members S).2 ⟨a, b⟩
  have sub : ∀ k ∈ [i], k ∈ members S := fun k hk => by rw [List.mem_singleton.1 hk]; exact mi
  obtain ⟨K₁, g₁, e₁, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_offer .all i empty 0⟩) (fun _ => empty) [] fun _ _ => rfl
  obtain ⟨K₂, g₂, e₂, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_commit .all i hρ 1 (update_self ..)⟩) K₁ _ e₁
  obtain ⟨K₃, g₃, e₃, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2,
    step_reveal .all i false 0 (update_self ..) (m i hi).1 fun _ => rfl⟩) K₂ _ e₂
  obtain ⟨K₄, g₄, -⟩ := go_phase (x := x) [i] (List.nodup_singleton _) (fun k hk => ⟨(m k (sub k hk)).2,
    step_sign .all k hρ 0 (update_self ..) fun _ _ => take_zero ..⟩) K₃ _ (fun k hk => e₃ k (sub k hk))
  have go : Go .all x (keyState C h _) (opened S false ++ [(signs 0 false 0).move (at' C i)])
      (now K₄ ([(0, i, .answer 0 (pts ρ false))] ++ bound S false)) := (g₁.append (g₂.append g₃)).append g₄
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  have w := (within_bound (K := K₄) S hh least false).1
  have none (con pts') : (j, Note.answer con pts') ∉ under (G := setting ρ _) (now K₄ ([(0, i, .answer 0 (pts ρ false))] ++ bound S false)).log 0 := by
    intro q
    rcases List.mem_cons.1 (mem_under.1 q) with e | e
    · exact ne (Prod.mk.inj (Prod.mk.inj e).2).1.symm
    · rcases in_bound _ e with e | e | e <;> cases e
  refine ⟨_, _, reach_pos hρ fo go d zero_small ⟨keyed_key rfl, is_opened S fun _ _ => trivial,
    ⟨0, pts ρ false, 0, mem_under.2 (List.mem_append_right _ (List.mem_append_left _
      ((mem_notes S).2 ⟨rfl, mi, List.mem_singleton.2 rfl⟩))), mem_under.2 List.mem_cons_self, ?_⟩, none, is_bound S few, ?_⟩ ?_⟩
  · rw [hinted_none]; exact List.mem_map.2 ⟨⟨0, hρ.pos⟩, List.mem_finRange _, rfl⟩
  · rintro ⟨S', con, k, ⟨j', msg, q⟩, e⟩
    obtain rfl : S' = S := by
      rcases List.mem_cons.1 (mem_under.1 q) with e | e
      · cases e
      · rcases in_bound S e with e | e | e <;> cases e; rfl
    obtain ⟨p, q, -⟩ := e j a' b'
    exact none _ _ q
  · obtain ⟨w₁, w₂, w₃, w₄⟩ := w
    refine ⟨w₁, w₂, w₃, fun gid => ?_⟩
    have := w₄ gid
    by_cases e : (0 : Dig) = gid
    · subst e; exact this
    · simpa [now, under, List.filter_cons, e] using this
theorem law_of {Q α : Type} {R : Q → Type} {m : Q → Bool} {q : Prog Q R α} {n} (k : q.Calls m n) : Law.Calls m q n := by
  induction q generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b (k b)
  | ask x f ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
theorem calls_back {Q α β γ : Type} {R : Q → Type} {m : Q → Bool} (f : α → β) (f' : α → γ) (q : Prog Q R α) (n) :
    Law.Calls m (f <$> q) n → Law.Calls m (f' <$> q) n := by
  induction q generalizing n with
  | ret a => exact id
  | draw q f ih => exact fun k b m => ih b _ (k b m)
  | ask x f ih => exact fun k => ⟨k.1, fun r => ih r _ (k.2 r)⟩
theorem metAfter : MetAfter := each_of fun ρ hρ C h few hh Φ g fo x S least => by
  obtain ⟨-, K, -, go'⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded true zero_small (η := fun _ => false) (by simp)
  obtain ⟨o, a, c⟩ := fo.call
  let l := keyPlay C h (F ρ) ++ (opened S false ++ moves S (signs 0 false 0))
  let s := now K (notes S (signs 0 false 0) ++ bound S false)
  let p := player Φ l (out C h true y) (vk0 C h _)
  have e (i) : (layered (.inl o) p : QuantumAdversary Φ).shadow i = .ask (.inl o) fun _ => p := layered_shadow _ p i
  have z : p.Calls Sum.isLeft 0 := sender_calls _ _
  have one (i) : ((layered (.inl o) p : QuantumAdversary Φ).shadow i).Calls Sum.isLeft 1 := e i ▸ ⟨le_rfl, fun _ => z⟩
  have sends : Law.Calls (!Sum.isLeft ·) p (sent Φ l).length := calls_back _ _ _ _ (script_calls (!Sum.isLeft ·) () (sent Φ l))
  obtain ⟨go, t⟩ := face_goes (x := x) hρ fo go'
  have run : Lifted.OneH.Live.Path g (((layered (.inl o) p : QuantumAdversary Φ).shadow (vk0 C h _)).serve (host x Φ) (st0 C h _)) (out C h true y, s) :=
    e _ ▸ path_bind (a := (a, st0 C h _)) (path_map c) (sender_path _ _ (vk0 C h _) (goes_host go))
  have u₁ (v) : Unbound s (group0 C h _) (out C h true y) v := by
    intro j S' con a
    rcases in_signed S a with e | e | e | e <;> cases e
  have u₂ : Unreleased s (group0 C h _) (out C h true y) (mu true ++ w1Encode (hinted fun _ => false)) := by
    rw [released S few hρ]; exact fun e => absurd (congrArg (·.headD 0) e) (by decide)
  have w := (within_bound (K := K) S hh least false).2
  have last (weak n) (q : n ≤ 1) : Lifted.OneH.Live.Path g ((final (counts ρ) least weak (out C h true y, n) s).via Φ.text) true := by
    rw [final_eq]
    refine t _ _ _ _ _ plain_zero (tested_path d zero_small ?_ w q)
    cases weak
    exacts [u₂, u₁ []]
  obtain ⟨n, q⟩ := tally_in (c := Sum.isLeft) run 0
  have few' : n ≤ 1 := by simpa using (tally_out q).2 1 (one _)
  refine ⟨layered (.inl o) p, (sent Φ l).length, o, l, out C h true y, funext e,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (law_of z)⟩⟩,
    fun k => absurd (k.2 (vk0 C h _)).2.2.1 (by decide), fun i => e i ▸ ⟨Nat.zero_le _, fun _ => sends⟩, fun i => law_of (one i),
    ⟨pos_counted 1, (tools.meets _ _ _ _ _).1 _ 1 fun i => law_of (one i)⟩, ?_, fun weak => ⟨?_, ?_⟩⟩
  · exact chance_pos fo.support ⟨_, _, fo.first _ first_path, q, t _ _ _ _ _ plain_zero (tested_path d zero_small
      ⟨keyed_key rfl, ⟨_, _, ⟨0, hρ.pos⟩, _, is_answered S _⟩, u₁ _, u₂⟩ w few')⟩
  · refine chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_, last weak 0 (Nat.zero_le _)⟩
    rw [serve_map]; exact path_map_iff.2 ⟨_, run, rfl⟩
  · exact chance_pos fo.support ⟨_, _, fo.first _ first_path, q, last weak n few'⟩
theorem bare {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} (hh : h ∉ C) (n8 : ρ.n ≤ 256) (Φ : Face (signer ρ (W0 C h))) (g)
    (fo : Follows Φ (τ0 C h) g) (x least weak) :
    ∃ p f, 0 < printed x Φ ⟨0, 0, 0, 0, 0, 0⟩ least weak (player Φ [⟨.name p, ()⟩] f) := by
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  have e : Goes (τ0 C h) (Controls.answer (W := W0 C h) .all x) (st0 C h (F ρ)) [⟨.name (p0 C h _), ()⟩] (st C h (F ρ) [] []) :=
    goes_one (ev_name .all x n8) (.nil _)
  obtain ⟨a, t⟩ := fo.moves _ .all x _ _ first_path e (fun a m => by cases m)
  obtain ⟨n, p⟩ := tally_in (c := Sum.isLeft) (sender_path (out C h false y) { out C h false y with ctx := .replicate 256 0 }
    (vk0 C h _) (goes_host a)) 0
  have := (tally_out p).2 0 (sender_calls _ _)
  refine ⟨p0 C h (F ρ), out C h false y, ?_⟩
  rw [same]
  refine chance_pos fo.support ⟨_, _, fo.first _ first_path, p, t _ _ _ _ _ plain_zero ?_⟩
  have c := check' (C := C) (h := h) (F := F ρ) (sess := Sign.M.sess) (fips := Sign.hash)
  have k0 : (group0 C h (F ρ)).pk = ⟨0, 0, 0⟩ := by
    simp only [Group.pk, Group.key, group0, sum_const_zero, PK.mk.injEq, true_and]; funext i; simp [high_form, modpm]
  refine path_bind (a := some (group0 C h _)) (path_iff.2 (c ▸ ev_mem _ _)) (path_bind (path_iff.2 (Sign.mem_ev ?_))
    (decide_eq_true ⟨Nat.zero_lt_succ _, ⟨mu false ++ w1Encode (hinted fun _ => false), rfl, ?_⟩, ?_, ?_⟩))
  · rw [k0]; exact ev_point _ _ (fun _ => rfl) _ false d zero_small
  · cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  · exact ⟨le_rfl, ⟨h, hh, .inr rfl, le_rfl⟩, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  · show n ≤ 0; omega
theorem premised : Premised := fun ρ m => ⟨⟨⟨false, true⟩, .inl rfl⟩, fun C h few hh =>
  let ⟨W, a, b, _, _, c⟩ := each_of (P := fun _ _ Φ x => ∀ least weak, ∃ p f,
      0 < printed x Φ ⟨0, 0, 0, 0, 0, 0⟩ least weak (player Φ [⟨.name p, ()⟩] f))
    (fun _ hρ C h _ hh Φ g fo => bare hh ((hρ.fit C h).few.trans (by decide)) Φ g fo) ρ m C h few hh
  ⟨W, a, b, c⟩⟩
set_option maxRecDepth 100000 in
theorem sets : Sets := by unfold Sets; decide +kernel
/-- The witnesses of Rime.Witness.FurtherStatement. -/
theorem further : Further := ⟨part, metAfter, premised, sets⟩
end Rime.Witness
