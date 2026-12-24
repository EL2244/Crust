import SpongeEnd.Join
import SpongeEnd.Clock
import SpongeEnd.TimeRed
import SpongeJoin.TimeTop
/-! The game with the clock over the permutation is covered by the game on the program over oracles. -/
namespace Threshold.Moulin.Perm
open Skel Lang Processor Sponge
open Ora (costT)

/-- As untimed. -/
def widened (k : Cmd XQ → Nat) : Timed XQ → Nat
  | .tick _ => 0
  | .base (.start p e d a b inp seed) => k (.start p e d a b inp (seed ++ .replicate 8 0))
  | .base c => k c
theorem untimed_eq {ι : Type} (f : CmdOn ι → Nat) (c : TimedOn ι) : untimed f c = widened (fun q => f (q, c.2)) c.1 := by
  obtain ⟨_ | c, x⟩ := c
  · rfl
  · cases c <;> rfl
theorem widened_le {k a b : Cmd XQ → Nat} (h : ∀ q, k q ≤ a q + b q) (c) : widened k c ≤ widened a c + widened b c := by
  rcases c with _ | c
  · exact Nat.le_refl 0
  · cases c <;> exact h _
theorem widened_eq {k : Cmd XQ → Nat} (h : ∀ p e d a b i s s', k (.start p e d a b i s) = k (.start p e d a b i s')) (x) :
    Adaptive.cost (widened k) x = costT k x := by
  funext c
  rcases c with (_ | c) | _
  · rfl
  · cases c <;> first | rfl | exact h ..
  · rfl
theorem widened_inner {k : Cmd XQ → Nat} (h : ∀ p e d a b i s s', s.length = s'.length → k (.start p e d a b i s) = k (.start p e d a b i s'))
    {C} {w : World Store} {t c q} (e : inner C w t c = some q) : widened k c = k q := by
  unfold inner at e
  repeat' split at e
  all_goals cases e
  · exact h _ _ _ _ _ _ _ _ (by simp [stamp])
  · rfl
  · next n _ => cases q <;> first | rfl | exact absurd rfl (n _ _ _ _ _ _ _)
open Classical in
theorem corruptedT (s : Moulin.State Store Time) (p : Id) (k : (∀ d, (s.1 d).Fit) ∧ On.Short s.2.1) {r : (Ans ⊕ Loot Store) × Moulin.State Store Time}
    (e : r = if Corruptible s.1 p then (.inr (s.2.1.loot p), corruption s.1 p, s.2.1.shed p, s.2.2) else (.inl (.seen []), s)) :
    (∀ d, (r.2.1 d).Fit) ∧ On.Short r.2.2.1 := by
  split at e <;> subst e
  · exact ⟨On.fit_corruptible k.1 ‹_›, On.short_shed k.2 p⟩
  · exact k
theorem wonT_text (code : Entry → Lang.Proc) (W C v o s) : wonT (codeMachine code) W C v o s = wonT (codeMachine (text code)) W C v o s := rfl
theorem xof_time (m : Machine XQ Store) (C s p) : stepTA m C s (.base (.base (.xof p))) = .ask p fun y => .ret (.inl (.y y), s) := by
  rw [stepTA, adaptive, if_pos nofun]; rfl
variable {ι : Type} {B : ι → Binary Entry} {at_ : ι → Nat} {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {z : Size} {l : Nat}
theorem ticking_le (hB : ∀ i, InPlaceOn (at_ i) (B i) JCode.entry (· = .make) (tr i)) (hW : ∀ d, (W d).Fit) (C : Clock) {A}
    (h : Keeps B JCode.entry (fun f => Adaptive.cost (untimed f)) A z l) :
    ticking B JCode.entry at_ W C A ≤ chance (stepTA (codeMachine (text JCode.entry)) C) (W, start _, {})
      (fun o s => wonT (codeMachine (text JCode.entry)) s.1 C Fips.verify o s.2) (simT tr l A) + term (z.q + 2 ^ 33 * (z.n + 1) + l / 136) ∧
    let b := fun (f : Cmd XQ → Nat) (x n : Nat) => (simT tr l A).Budget (costT f x) n
    b Cmd.isXof 0 (4 * z.q) ∧ b Ora.isHead 0 z.q ∧ b Cmd.isCall 1 z.n ∧ b Cmd.isMake 0 z.k ∧ b Cmd.isKeyRun 0 z.r ∧ b Cmd.isKeygen 0 z.g ∧
      b Cmd.isFirst 0 z.u := by
  have L := entry_ok
  generalize JCode.entry = code at *
  have nil : ∀ c : TimedOn ι, (On.answerT tr c (.seen [])).map mute = some (.seen []) := fun
    | (.tick _, _) => rfl
    | (.base _, _) => answerP_nil
  unfold ticking simT
  simp only [wonT_text code]
  rw [← widened_eq fun _ _ _ _ _ _ _ _ => rfl, ← widened_eq fun _ _ _ _ _ _ _ _ => rfl, ← widened_eq fun _ _ _ _ _ _ _ _ => rfl,
    ← widened_eq fun _ _ _ _ _ _ _ _ => rfl, ← widened_eq fun _ e _ _ _ _ _ _ => by cases e <;> rfl,
    ← widened_eq fun _ e _ _ _ _ _ _ => by cases e <;> rfl, ← widened_eq fun _ _ _ _ _ _ _ _ => rfl]
  refine covered (fun k => Adaptive.cost (widened k)) (f := On.bare) (an := On.answerL fun c a => (On.answerT tr c a).map mute)
    (xof := (.base <| .base <| .xof ·)) (.inl <| .y ·) (get := chunk1) (st' := stepTA (codeMachine (text code)) C)
    (judge := fun o s => wonT (codeMachine (text code)) s.1 C Fips.verify o s.2) (fun s => (∀ d, (s.1 d).Fit) ∧ On.Short s.2.1)
    (·.2.1.flag = true) h (fun k _ => fun | .base c => (untimed_eq (k ·.1) c).symm | .corrupt _ => rfl) (fun _ _ _ => rfl)
    (fun | .base c => by simp only [Adaptive.cost, untimed_eq]; exact widened_le (fun q => long_le (q, c.2)) _ | .corrupt _ => Nat.le_refl 0)
    (fun | .base c => ?_ | .corrupt _ => Nat.le_refl 0) (fun π hπ s c hc k g g' h1 h2 h3 => ?_) (fun O s c k hq => ?_) (xof_time _ C)
    (fun _ => rfl) (fun _ _ => ?_) (fun _ z => if_pos z) (fun O o s z => ?_) ⟨hW, On.short_start⟩
  · obtain ⟨_ | c, x⟩ := c
    · exact Nat.le_refl 0
    · cases c <;> first | exact head_le _ | exact Nat.le_refl 0
  · cases c with
    | corrupt p =>
      simp only [On.bare, stepTA, adaptive, Orc.under_ret]
      exact h2 _ _ _ (corruptedT s p k rfl) rfl
    | base c =>
      simp only [On.bare, stepTA, adaptive]
      split
      · simp only [stepT_eq, Moulin.ticking]
        cases e : inner C s.2.1 s.2.2 c.1 with
        | none => simp only [Orc.under_map, Orc.under_ret]; exact h2 _ _ _ k (congrArg (Option.map Sum.inl) (nil c))
        | some q =>
          have on : ∀ a, (On.answerT tr c a).map mute = answerP tr (q, c.2) a := fun a => by
            rw [answerP, ((On.inner_on (B := B) (code := code)).2 q e).2]
          simp only [Adaptive.cost, untimed_eq] at hc
          rw [widened_inner (fun _ _ _ _ _ _ _ _ z => by simp only [off, unfit, List.all_eq_true, List.forall_mem_cons, z]) e,
            widened_inner (fun _ _ _ _ _ _ _ _ _ => rfl) e] at hc
          simp only [Orc.under_map]
          exact step_covers (c := (q, c.2)) L k.1 k.2 hB hπ hc _ _ (fun _ => h1 _)
            (fun a a' w z v => h2 _ _ _ ⟨k.1, z⟩ (congrArg (Option.map Sum.inl) ((on a).trans v)))
            fun a w v z => h3 _ _ (congrArg (Option.map Sum.inl) ((on a).trans v)) z
      · rw [Orc.under_ret, Orc.under_ret]
        exact h2 _ _ _ k (congrArg (Option.map Sum.inl) (nil c))
  · cases c with
    | corrupt p => exact ⟨.nil _, corruptedT s p k rfl⟩
    | base c =>
      simp only [stepTA, adaptive]
      split
      · simp only [stepT_eq, Moulin.ticking]
        cases e : inner C s.2.1 s.2.2 c with
        | none => exact ⟨.nil _, k⟩
        | some q =>
          simp only [Adaptive.cost] at hq ⊢
          rw [widened_inner (fun _ _ _ _ _ _ _ _ z => by simp only [long, z]) e] at hq
          rw [widened_inner (fun _ _ _ _ _ _ _ _ _ => rfl) e]
          exact .map (.map ((step_spends L k.1 k.2 O hq).mono (call_one hq) fun _ z => ⟨k.1, z⟩))
      · exact ⟨.nil _, k⟩
  · unfold wonT
    repeat' split
    all_goals first | exact LazyTools.asks_map (verify_narrow ..) _ | trivial
  · have b : ∀ x : Octets, IsBytes x.nat := fun x => (On.Upto.nat (Nat.le_refl x.length)).2
    have k := (Full.verify_spends5 (O := O) ⟨b o.1, b o.2.1, b o.2.2⟩ (K := depth l)
      (by rw [Octets.nat, List.length_map, depth]; omega)).mono (m := 2 ^ 33 + l / 136)
      (by rw [Octets.nat, List.length_map]; omega) fun _ z => z
    unfold wonT
    repeat' split
    all_goals first | exact ⟨.nil _, trivial⟩ | exact .map k
end Threshold.Moulin.Perm
