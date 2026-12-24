import SpongeEnd.JoinCall
import SpongeJoin.Box
/-! The games over the permutation are covered by the games on the program over oracles. -/
namespace Threshold.Moulin.Perm
open Skel Lang Processor Sponge
open E2E (Y)

theorem budget_sum {Q A α : Type} {T : Prog Q A α} {c c₁ c₂ : Q → Nat} {a : Nat} (hc : ∀ q, c q ≤ a * c₁ q + c₂ q) {n m : Nat}
    (h₁ : T.Budget c₁ n) (h₂ : T.Budget c₂ m) (hm : m = 0) : T.Budget c (a * n) := by
  induction T generalizing n m with
  | ret a => trivial
  | coin d g ih => exact fun x hx => ih x (h₁ x hx) (h₂ x hx) hm
  | ask q g ih =>
    have := hc q; have := h₂.1
    have : a * (n - c₁ q) + a * c₁ q = a * n := by rw [← Nat.mul_add, Nat.sub_add_cancel h₁.1]
    exact ⟨by omega, fun x => (ih x (h₁.2 x) (h₂.2 x) (by omega)).mono (by omega)⟩
theorem head_le (q : Cmd XQ) : Ora.isHead q ≤ q.isXof := by unfold Ora.isHead; split; exact Nat.le_refl _; exact Nat.zero_le _
theorem head_first (p : XQ) : Ora.isHead (.xof p) ≤ first p := by
  unfold Ora.isHead; split
  · next e => cases e; exact Nat.le_refl _
  · exact Nat.zero_le _
/-- Both hops, for commands C of the machine and C' of the program; ext and ext' extend costs to these. -/
theorem covered {ι C C' R S : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {ext : (CmdOn ι → Nat) → Nat → C → Nat}
    (ext' : (Cmd XQ → Nat) → Nat → C' → Nat) {f : C → C'} {an : C → R → Option R} {xof : XQ → C'} (ans : Y → R) {get : R → Option Y}
    {st : (Sponge.St → Sponge.St) → S → C → Orc (R × S)} {st' : S → C' → Orc (R × S)} {judge : Forgery → S → Orc Bool} (I flag : S → Prop) {s : S}
    {A : AdvP C R} {z : Size} {l : Nat} (h : Keeps B code ext A z l) (e1 : ∀ k x c, ext' k x (f c) = ext (k ·.1) x c)
    (e2 : ∀ k x p, ext' k x (xof p) = k (.xof p)) (e3 : ∀ c, ext (long ·.1) 0 c ≤ ext (off B code) 0 c + ext (·.1.isXof) 0 c)
    (e4 : ∀ c, ext (Ora.isHead ·.1) 0 c ≤ ext (·.1.isXof) 0 c)
    (hs : ∀ π, Holds pinned π → ∀ s c, ext (off B code) 0 c + ext (·.1.isXof) 0 c = 0 → I s → Covers π I flag (an c) (st π s c) (st' s (f c)))
    (hp : ∀ O s c, I s → ext' long 0 c = 0 → Five.Spends (Five.Upto (depth l)) O (fun r => I r.2) (st' s c) [] (2 ^ 33 * ext' Cmd.isCall 1 c))
    (hx : ∀ s p, st' s (xof p) = .ask p fun y => .ret (ans y, s)) (hg : ∀ y, get (ans y) = some y)
    (hn : ∀ o s, Skel.Asks Narrow (judge o s)) (hf : ∀ s, flag s → judge default s = .ret true)
    (hj : ∀ O o s, o.2.1.length ≤ l → Five.Spends (Five.Upto (depth l)) O (fun _ => True) (judge o s) [] (2 ^ 33 + l / 136)) (h0 : I s) :
    let D := Five.joined (depth l) xof get pinned (wrapP f an A)
    Sponge.wins pinned st s judge A ≤ Processor.wins st' s judge D + term (z.q + 2 ^ 33 * (z.n + 1) + l / 136) ∧
    let b := fun (k : Cmd XQ → Nat) (x n : Nat) => D.Budget (ext' k x) n
    b Cmd.isXof 0 (4 * z.q) ∧ b Ora.isHead 0 z.q ∧ b Cmd.isCall 1 z.n ∧ b Cmd.isMake 0 z.k ∧ b Cmd.isKeyRun 0 z.r ∧ b Cmd.isKeygen 0 z.g ∧
      b Cmd.isFirst 0 z.u := by
  obtain ⟨-, -, q, o, b0, b1, b2, b3, b4, b5, en⟩ := h
  have z0 : A.Budget (onCmd fun c => ext (off B code) 0 c + ext (·.1.isXof) 0 c) 0 :=
    budget_sum (a := 1) (fun c => by cases c <;> simp only [onCmd] <;> omega) o b0 rfl
  have w : ∀ {k x n}, A.Budget (onCmd (ext (k ·.1) x)) n → (wrapP f an A).Budget (onCmd (ext' k x)) n := fun a =>
    wrapP_cmd (fun c => Nat.le_of_eq (e1 ..)) a
  have q' : (wrapP f an A).Budget isPerm z.q := wrapP_budget (k := isPerm) (k' := isPerm) (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 1) q
  obtain ⟨t1, t2⟩ := Five.transfers (depth l) pinned st' s judge xof ans get (fun _ => I) (2 ^ 33 * ext' Cmd.isCall 1 ·) (ext' long 0) (·.2.1.length ≤ l)
    _ (.inr rfl) hx hg (fun _ => h0) (fun _ => hp _) (fun _ s o _ => hj _ o s) (wrapP f an A) z.q (2 ^ 33 * z.n) q'
    (budget_sum (fun c => by cases c <;> simp only [onCmd] <;> omega) (w b1) (w b0) rfl)
    (wrapP_cmd (fun c => Nat.le_trans (Nat.le_of_eq (e1 ..)) (e3 c)) z0) (wrapP_ends (Nat.zero_le _) en)
  have kept : ∀ {k x n}, (∀ p, k (.xof p) = 0) → A.Budget (onCmd (ext (k ·.1) x)) n →
      (Five.joined (depth l) xof get pinned (wrapP f an A)).Budget (ext' k x) n := fun u a =>
    (t2 _ _ 0 (fun p => Nat.le_of_eq ((e2 ..).trans (u p))) (w a)).mono (by omega)
  refine ⟨Rat.le_trans (passes hs hn hf z0 h0) ?_, (t2 _ _ 1 (fun p => Nat.le_of_eq (e2 ..)) (w b0)).mono (by omega),
    joined_first (fun p => e2 .. ▸ head_first p) (wrapP_cmd (fun c => Nat.le_trans (Nat.le_of_eq (e1 ..)) (e4 c)) b0) q',
    kept (fun _ => rfl) b1, kept (fun _ => rfl) b2, kept (fun _ => rfl) b3, kept (fun _ => rfl) b4, kept (fun _ => rfl) b5⟩
  rw [show z.q + 2 ^ 33 * (z.n + 1) + l / 136 = z.q + 2 ^ 33 * z.n + (2 ^ 33 + l / 136) by omega]
  exact t1
theorem call_one {q : Cmd XQ} (h : long q = 0) : 2 ^ 33 ≤ 2 ^ 33 * q.isCall := by
  have : q.isCall = 1 := by cases q <;> first | rfl | cases h
  omega
theorem won_flag {m : Machine XQ Store} {W w v o} (h : w.flag = true) : won m W w v o = .ret true := if_pos h
theorem won_text (code : Entry → Lang.Proc) (W w v o) : won (codeMachine code) W w v o = won (codeMachine (text code)) W w v o :=
  On.won_view rfl ..
theorem succ_eq (m : Machine XQ Store) (W v A) : succ m W v A = Processor.wins (step m W) (start _) (fun o w => won m W w v o) A :=
  (On.wins_eq (step m W) (start _) (fun o w => won m W w v o) A).symm
theorem xof_late (m : Machine XQ Store) (s p) : stepA m s (.base (.xof p)) = .ask p fun y => .ret (.inl (.y y), s) := by
  rw [stepA, adaptive, if_pos nofun]; rfl
theorem drop_last {a b c d e f g h : Prop} (k : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h) : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2.1⟩
open Classical in
theorem corrupted (s : Moulin.State Store Unit) (p : Id) (k : (∀ d, (s.1 d).Fit) ∧ On.Short s.2.1) {r : (Ans ⊕ Loot Store) × Moulin.State Store Unit}
    (e : r = if Corruptible s.1 p then (.inr (s.2.1.loot p), corruption s.1 p, s.2.1.shed p, s.2.2) else (.inl (.seen []), s)) :
    (∀ d, (r.2.1 d).Fit) ∧ On.Short r.2.2.1 := by
  split at e <;> subst e
  · exact ⟨On.fit_corruptible k.1 ‹_›, On.short_shed k.2 p⟩
  · exact k

variable {ι : Type} {B : ι → Binary Entry} {at_ : ι → Nat} {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {z : Size} {l : Nat}
  (hB : ∀ i, InPlaceOn (at_ i) (B i) JCode.entry (· = .make) (tr i)) (hW : ∀ d, (W d).Fit)
include hB hW
theorem fixed_le {A} (h : Keeps B JCode.entry (fun f _ => f) A z l) :
    fixed B JCode.entry at_ W A ≤ succ (codeMachine (text JCode.entry)) W Fips.verify (simS tr l A) + term (z.q + 2 ^ 33 * (z.n + 1) + l / 136) ∧
    (simS tr l A).Budget Cmd.isXof (4 * z.q) ∧ (simS tr l A).Budget Ora.isHead z.q ∧ (simS tr l A).Budget Cmd.isCall z.n ∧
    (simS tr l A).Budget Cmd.isMake z.k ∧ (simS tr l A).Budget Cmd.isKeyRun z.r ∧ (simS tr l A).Budget Cmd.isKeygen z.g := by
  have L := entry_ok
  generalize JCode.entry = code at *
  unfold fixed simS
  simp only [won_text code, succ_eq]
  exact drop_last (covered (fun k _ => k) (f := fun c : CmdOn ι => c.1) (an := answerP tr) (xof := Cmd.xof) Ans.y (get := chunk0)
    (st' := step (codeMachine (text code)) W) (judge := fun o w => won (codeMachine (text code)) W w Fips.verify o) On.Short (·.flag = true) h
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) long_le (fun c => head_le c.1) (fun π hπ w c hc hw => step_covers L hW hw hB hπ hc)
    (fun O w q hw hq => (step_spends L hW hw O hq).mono (call_one hq) fun _ k => k) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => won_narrow ..)
    (fun _ => won_flag) (fun O _ _ => won_spends O _) On.short_start)
theorem falling_le {A} (h : Keeps B JCode.entry Adaptive.cost A z l) :
    falling B JCode.entry at_ W A ≤ chance (stepA (codeMachine (text JCode.entry))) (W, start _, ())
      (fun o s => won (codeMachine (text JCode.entry)) s.1 s.2.1 Fips.verify o) (simA tr l A) + term (z.q + 2 ^ 33 * (z.n + 1) + l / 136) ∧
    let b := fun (f : Cmd XQ → Nat) (x n : Nat) => (simA tr l A).Budget (·.cost f x) n
    b Cmd.isXof 0 (4 * z.q) ∧ b Ora.isHead 0 z.q ∧ b Cmd.isCall 1 z.n ∧ b Cmd.isMake 0 z.k ∧ b Cmd.isKeyRun 0 z.r ∧ b Cmd.isKeygen 0 z.g ∧
      b Cmd.isFirst 0 z.u := by
  have L := entry_ok
  generalize JCode.entry = code at *
  unfold falling simA
  simp only [won_text code]
  refine covered Adaptive.cost (f := On.bare) (an := On.answerL (answerP tr)) (xof := (.base <| .xof ·)) (.inl <| .y ·) (get := chunk1)
    (st' := stepA (codeMachine (text code))) (judge := fun o s => won (codeMachine (text code)) s.1 s.2.1 Fips.verify o)
    (fun s => (∀ d, (s.1 d).Fit) ∧ On.Short s.2.1) (·.2.1.flag = true) h On.cost_bare (fun _ _ _ => rfl)
    (fun | .base c => long_le c | .corrupt _ => Nat.le_refl 0) (fun | .base c => head_le c.1 | .corrupt _ => Nat.le_refl 0)
    (fun π hπ s c hc k g g' h1 h2 h3 => ?_) (fun O s c k hq => ?_) (xof_late _) (fun _ => rfl) (fun _ _ => won_narrow ..)
    (fun _ => won_flag) (fun O _ _ => won_spends O _) ⟨hW, On.short_start⟩
  · cases c with
    | corrupt p =>
      simp only [On.bare, stepA, adaptive, Orc.under_ret]
      exact h2 _ _ _ (corrupted s p k rfl) rfl
    | base c =>
      simp only [On.bare, stepA, adaptive]
      split
      · simp only [step0, Orc.under_map]
        exact step_covers L k.1 k.2 hB hπ hc _ _ (fun _ => h1 _) (fun a a' w z e => h2 _ _ _ ⟨k.1, z⟩ (congrArg (Option.map Sum.inl) e))
          fun a w e z => h3 _ _ (congrArg (Option.map Sum.inl) e) z
      · rw [Orc.under_ret, Orc.under_ret]
        exact h2 _ _ _ k (congrArg (Option.map Sum.inl) answerP_nil)
  · cases c with
    | corrupt p => exact ⟨.nil _, corrupted s p k rfl⟩
    | base c =>
      simp only [stepA, adaptive]
      split
      · exact .map (.map ((step_spends L k.1 k.2 O hq).mono (call_one hq) fun _ z => ⟨k.1, z⟩))
      · exact ⟨.nil _, k⟩
end Threshold.Moulin.Perm
