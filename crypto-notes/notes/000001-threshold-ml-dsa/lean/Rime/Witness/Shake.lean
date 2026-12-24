import Rime.Proof.Bound.Fit
import Rime.Proof.Shake.Relabel
import Rime.Witness.Game.Run
import Rime.Witness.Shake.Run
open Rime.Encoding Rime.Model Rime.Shake Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Whole Rime.Shake.Mk Rime.Bound Rime.Keygen
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos chance_zero chance_one)
open Rime.Witness (rowed Rowed encoded zero_small)
open Rime.Live.Sign.M (F)
theorem binds : Binds := fun _ _ _ _ _ _ => rfl
theorem toy_ok (L : ℕ) : (toy L).Ok 2 :=
  ⟨⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
    ⟨fun _ => ⟨one_le_two, fun _ => trivial⟩, fun _ _ _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ _ _ _ => ⟨one_le_two, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem leaves_path {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) {a}
    (m : Lifted.OneH.Live.Path g p a) : P a := by
  induction p with
  | ret b => cases m; exact h
  | draw q k ih => obtain ⟨b, -, m⟩ := m; exact ih b (h b) m
  | ask z k ih => exact ih _ (h _) m
theorem leaves_then {Z α β : Type} {V : Z → Type} {A : α → Prop} {B : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β}
    (h : Leaves A p) (h' : ∀ a, A a → Leaves B (f a)) : Leaves B (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem opened : Open := fun L VK σ S h y s => chance_one fun g ⟨a, r, first, run, last⟩ => by
  have e : a.2.2.2 = [] := leaves_path (P := fun a : VK × Key × VK × List Rime.Signed => a.2.2.2 = [])
    (leaves_after fun _ => leaves_after fun _ => by exact rfl) first
  cases run
  obtain ⟨b, m, c⟩ := path_map_iff.1 last
  rw [leaves_path (h ..) m, e] at c
  simp at c
section
variable {ρ : Row} {W : World ρ.n} {C : Coding (signer ρ W)} {α β : Type}
theorem fails_first {p : Shake.Step C α} {f : α → Shake.Step C β} (h : Leaves (· = none) p.run) : Leaves (· = none) (p >>= f).run :=
  leaves_then h fun _ e => by subst e; rfl
theorem fails_later {p : Shake.Step C α} {f : α → Shake.Step C β} (h : ∀ a, Leaves (· = none) (f a).run) : Leaves (· = none) (p >>= f).run :=
  leaves_after fun | some a => h a | none => rfl
end
theorem shut : Shut := fun ρ hρ W σ C S h x k least weak A => chance_zero fun g ⟨_, r, _, _, last⟩ => by
  have pass (vk c m s) : Leaves (· = none) (Shake.passes C S vk c m s).run :=
    leaves_then (leaves_then (B := (· = some false)) (h vk (context c) m.bytes s) fun _ e => congrArg some e) fun _ e => by
      subst e
      show Leaves _ (Shake.up C (test (false = true))).run
      rw [Rime.test, if_neg nofun]; rfl
  have fail (p q) : Leaves (· = none) (Shake.check C S p q).run := by
    obtain ⟨j, l, e⟩ := List.exists_cons_of_length_pos (l := parties (setting ρ W))
      (by simpa [parties] using (by decide +kernel : ∀ ρ ∈ allowed, 0 < ρ.n) ρ hρ)
    unfold Shake.check
    rw [e]
    exact fails_later fun _ => fails_later fun _ => fails_first (fails_first (fails_later fun _ => pass ..))
  have : Leaves (· = false) (Shake.final C S k least weak r.1 r.2) := by
    unfold Shake.final
    cases r.2.base.description with
    | none => rfl
    | some p => exact leaves_then (fail p _) fun _ e => by subst e; rfl
  cases leaves_path this last
section
variable {ρ : Row} {W : World ρ.n} {σ : Type} {C : Coding (signer ρ W)} {S : Coded C.L W.identity.VK σ} {g : (z : Shake.Hash) → Ans C.L z} {x : Tests}
theorem player_path {l s s'} (f : Shake.Output ρ W σ) (i) (e : Goes g (Shake.answer x C S) s l s') :
    Lifted.OneH.Live.Path g ((player C.L l f i).serve (Shake.host x C S) s) (f, s') := by
  have go : Goes g (Shake.host x C S) s (sent C.L l) s' := by
    induction e with
    | nil s => exact .nil s
    | cons m _ ih => exact .cons m ih
  rw [player, serve_map]
  exact path_map_iff.2 ⟨_, path_iff.2 go.mem, by simp⟩
theorem player_calls {β : Type} (l : Moves ρ W σ) (f : Live.Play (Shake.Replies ρ W σ C.L) → β) :
    Law.Calls Sum.isLeft (f <$> script (sent C.L l)) 0 ∧ Law.Calls (!Sum.isLeft ·) (f <$> script (sent C.L l)) l.length := by
  induction l generalizing f with
  | nil => exact ⟨trivial, trivial⟩
  | cons c l ih =>
    have e (o) : Law.Calls Sum.isLeft (f <$> (⟨.inr c.1, o⟩ :: ·) <$> script (sent C.L l)) 0 ∧
        Law.Calls (!Sum.isLeft ·) (f <$> (⟨.inr c.1, o⟩ :: ·) <$> script (sent C.L l)) l.length := by rw [Functor.map_map]; exact ih _
    exact ⟨⟨le_rfl, fun o => (e o).1⟩, Nat.succ_pos _, fun o => (e o).2⟩
end
theorem each_of {P} (e : ∀ ρ, Rowed ρ → ∀ C h, h ∉ C → ∀ w : Wire (Gm C h (F ρ)), (code w).Sound → Sizes w → ∀ x least weak,
    P ρ (toyWorld ρ.n C h (F ρ)) (Embedding.refl Key) w x least weak) : Each P := by
  intro ρ m C h few hh
  have hρ := rowed ρ m
  have n : ρ.n ≤ 99 := (hρ.fit C h).few
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by have := (hρ.fit C h).le; simp at this ⊢; omega)
  obtain ⟨ld, q⟩ := lead_some (G := Gm C h (F ρ)) (hρ.fit C h).one (hρ.fit C h).le ⟨D, d⟩
  obtain ⟨w, hw⟩ := wired (C := C) (h := h)
  refine ⟨toyWorld ρ.n C h (F ρ), Embedding.refl Key, rfl, rfl,
    ⟨⟨D, d⟩, ld, hh, s, q, by show 99 ≤ _; norm_num, fun x c m rnd s e => by cases e; exact decide_eq_true rfl⟩,
    ⟨n, ?_, ?_, ?_, ?_⟩, ⟨⟨w.suite, w.pre, fun x => x.bytes ++ .replicate 2560 0, w.ek, w.ct, w.attempts⟩,
      ⟨⟨fun _ _ u => bytes_inj.1 (List.append_cancel_right u), hw.1.ek, hw.1.ct, fun x => by
        rw [List.length_append, bytes_length, List.length_replicate], hw.1.ekLen⟩, hw.2⟩, fun xi => funext fun i =>
        (List.getD_append _ _ _ _ (by rw [bytes_length]; exact i.2)).trans (seedOf_bytes xi i i.2)⟩,
    fun w q => ⟨toy_ok _, e ρ hρ C h hh w (sounds.2 ρ hρ.listed _ w q.1 q.2.2)
      ⟨q.1, q.2.1, (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5) ρ hρ.listed, q.2.2.short⟩⟩⟩ <;> have := hρ.five <;> simp [counts] <;> omega
theorem table_mem {ρ : Row} {C h F} (w : Wire (Gm (ρ := ρ) C h F)) : ∀ z, table w z ∈ (Shake.law (code w).L z).support
  | .inl _ => PMF.mem_support_uniformOfFintype (α := Wide.Stream) _ | .inr _ => PMF.mem_support_uniformOfFintype (α := B _) _
theorem lives : Lives := each_of fun ρ hρ C h hh w S z x least weak => by
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  obtain ⟨b, v, go⟩ := goes_key S z x (hρ.fit C h)
  exact ⟨keyPlay w, out w y, keyed_key, chance_pos (table_mem w) ⟨_, _, path_iff.2 (first_mem S z), player_path _ _ go,
    path_iff.2 (final_mem S z hh d least weak b v ▸ ev_mem _ _)⟩⟩
theorem met : Met := by
  refine ⟨⟨⟨2, 2, 1⟩, le_rfl, le_rfl, by norm_num, le_rfl⟩, fun _ _ => ⟨⟨false, true⟩, .inl rfl⟩,
    each_of fun ρ hρ C h hh w S z x least weak => ?_⟩
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  obtain ⟨b, v, go⟩ := goes_key S z x (hρ.fit C h)
  let p := player (code w).L (keyPlay w) (out w y) vk0
  let A : _root_.Quantum.Attacker (Keys ρ (Wm C h (F ρ))) _ (Shake.Replies ρ (Wm C h (F ρ)) Tag (code w).L) (Shake.Output ρ (Wm C h (F ρ)) Tag) :=
    layered (.inl (.inr [])) p
  have e (i) : A.shadow i = .ask (.inl (.inr [])) fun _ => p := layered_shadow _ p i
  have c := player_calls (C := code w) (keyPlay w) fun r =>
    if r = sent _ (keyPlay w) then out w y else { out w y with ctx := .replicate 256 0 }
  have one (i) : Law.Calls Sum.isLeft (A.shadow i) 1 := e i ▸ ⟨le_rfl, fun _ => c.1⟩
  refine ⟨A, (keyPlay w).length, ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ c.1⟩⟩,
    fun i => e i ▸ ⟨Nat.zero_le _, fun _ => c.2⟩, one, ⟨pos_counted 1, (tools.meets _ _ _ _ _).1 _ 1 one⟩,
    chance_pos (table_mem w) ⟨_, (out w y, st _ b v), path_iff.2 (first_mem S z), ?_, path_iff.2 (final_mem S z hh d least weak b v ▸ ev_mem _ _)⟩⟩
  exact e _ ▸ player_path (out w y) vk0 go
theorem claims : Claims := ⟨binds, lives, met, opened, shut⟩
end Rime.Witness.Shake
