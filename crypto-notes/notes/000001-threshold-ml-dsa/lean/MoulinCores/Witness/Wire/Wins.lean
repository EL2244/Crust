import MoulinCores.Witness.Play
import MoulinCores.Proof.Wire.Ends.Real

/-! # The games on messages can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins each game on messages exactly
as often as the key passes its test. So the claims on messages are no statements about games that cannot be won. -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly Function Classical
open MoulinCores.Witness (steal found zero_valid pr_one keysPass)
variable {p : Profile} {R : Rings p}

namespace Witness.Wins
/-- The forgery under the key that was shown. -/
def rob : Option Public → P (Bytes × Sig) | some k => steal call k | none => pure ([], ⟨[], 0, 0⟩)
/-- The reply of key generation. -/
def shown (key : Key) : Option Public := if KeyTest key.2.1 then some key.pub else none
/-- The last test, on a book that holds this reply and no signed message. -/
def ends (key : Key) : P Prop :=
  rob (shown key) >>= fun a => (fun b => b ∧ shown key ≠ none ∧ a.1 ∉ ([] : List Bytes)) <$> accepts call 55 key.pub.pk a.1 a.2

/-- One call with a sure reply, and then calls of the hash alone. -/
theorem one_call {Q Z σ α : Type} {A : Q → Type} {Y : Z → Type} (ν : (z : Z) → PMF (Y z))
    {h : (x : Bytes ⊕ Q) → σ → Prog (Bytes ⊕ Z) (Two (fun _ => Out) Y) (Two (fun _ => Out) A x × σ)}
    (hh : ∀ z s, h (.inl z) s = (·, s) <$> call (R := Two (fun _ => Out) Y) (.inl z)) {x : Q} {s s' : σ} {r : A x}
    (e : (h (.inr x) s).Same (pure (r, s'))) (f : A x → P α) :
    (aside ν ((call (R := Two (fun _ => Out) A) (.inr x) >>= fun r => (f r).via fun z => call (R := Two (fun _ => Out) A) (.inl z)).serve h s)).Same
      ((·, s') <$> f r) := by
  have served (c : P α) (t : σ) : (c.via fun z => call (R := Two (fun _ => Out) A) (.inl z)).serve h t =
      (·, t) <$> c.via fun z => call (R := Two (fun _ => Out) Y) (.inl z) := by
    rw [serve_via, ← serve_still]
    exact congrArg (fun g => Prog.serve g c t) (funext₂ fun z B => (serve_call ..).trans (hh z B))
  have kept (c : P α) (T) : (c.via fun z => call (R := Two (fun _ => Out) Y) (.inl z)).serve (keeps ν) T = (·, T) <$> c := by
    rw [serve_via]
    conv_rhs => rw [← via_self c, ← serve_still]
    exact congrArg (fun g => Prog.serve g c T) (funext₂ fun z B => serve_call ..)
  rw [serve_seq, serve_call]
  refine (((e.left _).serve _ _).map _).trans (.of_eq ?_)
  simp only [pure_bind, served, serve_map, kept, Functor.map_map]

theorem pr_ends {key : Key} (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) : ENNReal.ofReal (Pr (ends key)) = ind (KeyTest key.2.1) := by
  by_cases hk : KeyTest key.2.1
  · rw [ind_pos hk, pr_one fun H a ha => ?_, ENNReal.ofReal_one]
    have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, h1, h2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    rw [ends, shown, if_pos hk, Threshold.Witness.mem_support_fixed_bind] at ha
    obtain ⟨r, hr, ha⟩ := ha
    obtain rfl : r = ([], ⟨commitment H key.pub.pk [] 0, modq (scale (sampleInBall (H (commitment H key.pub.pk [] 0))) (found key.pub).1),
      fun _ => false⟩) := (PMF.mem_support_pure_iff _ _).1 hr
    rw [Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    refine ⟨?_, Option.some_ne_none _, List.not_mem_nil⟩
    rw [(PMF.mem_support_pure_iff _ _).1 hb]
    exact of_eq_true (Prog.ret.inj v)
  · have : law (ends key) (fun _ => none) True = 0 := by
      rw [PMF.apply_eq_zero_iff, MoulinCores.Witness.mem_law]
      rintro ⟨H, ha⟩
      rw [ends, Threshold.Witness.mem_support_fixed_bind] at ha
      obtain ⟨r, -, ha⟩ := ha
      rw [Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at ha
      obtain ⟨b, -, e⟩ := ha
      exact (of_eq_true e).2.1 (if_neg hk)
    rw [ind_neg hk, Pr, this]; simp

theorem pr_game {G : P Prop} (e : G.Same (sample (ideal Stock.key) >>= ends)) :
    Pr G = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal ∧ 0.6 ≤ Pr G := by
  have e : Pr G = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal := by
    rw [Hash.pr_same e, Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2.1)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

/-- Key generation on the empty book. -/
theorem key_step {Q : Type} {A : Q → Type} (g : Bytes → Prog Q A Out) (C : Finset p.Party) (N : Counts) (key : Key) (V : Vault p) :
    ((Book.step C N .key {}).serve (Outer.early g key) V).Same (pure ((shown key, { key := shown key, keyed := True }), V)) := by
  rw [Book.step, if_neg not_false, serve_map, vault, serve_call, Outer.early, if_pos (show Ask.Ahead (p := p) .key = true from rfl), map_eq_pure_bind]
  exact Prog.Same.sample_pure _ _
end Witness.Wins
open Witness.Wins

/-- The forger on the messages of the second kind. -/
def Witness.thief (R : Rings p) : Player R (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Move.Reply) (.inr (.call .key default fun _ _ => (0, default, 0))) >>= fun r =>
    (rob r.1).via fun z => call (R := Two (fun _ => Out) Move.Reply) (.inl z)
/-- The forger on the messages of the first kind. -/
def First.Witness.thief (R : Rings p) : First.Player R (Bytes × Sig) :=
  call (R := Two (fun _ => Out) First.Move.Reply) (.inr (.call .key (fun _ => {}) 0 0)) >>= fun r =>
    (rob r.1).via fun z => call (R := Two (fun _ => Out) First.Move.Reply) (.inl z)

/-- **The game on the messages of the second kind can be won,** exactly as often as a stock key passes the key test. -/
theorem Witness.winnable (R : Rings p) (C C' : Finset p.Party) (N : Counts) :
    Pr (game C C' N (thief R)) = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal ∧ 0.6 ≤ Pr (game C C' N (thief R)) := by
  refine pr_game ?_
  rw [Outer.game_eq]
  refine Prog.Same.right _ fun key => ?_
  have e : (Outer.wireHost (R := R) C C' N key (.inr (.call .key default fun _ _ => (0, default, 0))) ({}, {}, 0)).Same
      (pure ((shown key, none), { book := { key := shown key, keyed := True } }, {}, 0)) := by
    rw [Outer.wireHost, Outer.move_call, if_pos (by trivial)]
    exact ((key_step _ C N key _).left _).trans (.refl _)
  refine ((one_call Table.law (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl

/-- **The game on the messages of the first kind can be won,** exactly as often as a stock key passes the key test. -/
theorem First.Witness.winnable (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) :
    Pr (First.game panel C C' N (thief R)) = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal ∧
      0.6 ≤ Pr (First.game panel C C' N (thief R)) := by
  refine pr_game ?_
  rw [First.Ends.game_eq]
  refine Prog.Same.right _ fun key => ?_
  have e : (First.Ends.gameHost (R := R) panel C C' N key (.inr (.call .key (fun _ => {}) 0 0)) {}).Same
      (pure ((shown key, none, False), { desk := { book := { key := shown key, keyed := True } } })) := by
    rw [First.Ends.gameHost, First.Ends.move_call, if_pos (by trivial)]
    exact ((key_step _ C N key _).left _).trans (.refl _)
  refine ((one_call First.Table.law (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl

end MoulinCores.Wire
