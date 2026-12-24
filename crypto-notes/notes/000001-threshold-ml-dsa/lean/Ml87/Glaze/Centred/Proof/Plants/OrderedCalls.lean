import Ml87.Glaze.Centred.Proof.Plants.OrderedGood
-- A copy of `Glaze.Centred.Proof.Plants.OrderedCalls` at the constants of ML-DSA-87.
/-! # Calls in order: each call keeps the invariant -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
variable {L : Lists Γ} {g : Top π D test} {P : Party Γ.ρ → Run π Γ.ρ → Prop} {s : State π D R R₀} {i : Party Γ.ρ} {run : ℕ} {r : Run π Γ.ρ} {cm kid : Dig}

/-! ## Calls that change no note -/
theorem ok_gives {y : Inner π Γ} {G} {Post} (h : Mid C L g P s) (fits : s.1.Fits C n Qr y)
    (e : ends (W test C n Qr z u X) (answer test C U 0 z X y s.1) s.2 = ends (W test C n Qr z u X) (answer test C U 1 z X y s.1) s.2)
    (gv : Gives test C n Qr z u X (answer test C U 1 z X y s.1) s.2 G)
    (post : ∀ a m w, Grows s.2.1.2 w.1.2 → G (a, m) w.1.2 → Neat C 5 (m.after C y a, w) → Sound C (m.after C y a, w) → Post a (m.after C y a, w)) :
    Ok test C U n Qr z u X (call y) s Post := ok_call h.neat ⟨h.sound.once, fits⟩ e gv fun a m w k => post a m w k.1 k.2
theorem ok_idle {y : Inner π Γ} {G} {A : y.Ans → State π D R R₀ → Prop} (h : Mid C L g P s) (fits : s.1.Fits C n Qr y)
    (e : ends (W test C n Qr z u X) (answer test C U 0 z X y s.1) s.2 = ends (W test C n Qr z u X) (answer test C U 1 z X y s.1) s.2)
    (gv : Gives test C n Qr z u X (answer test C U 1 z X y s.1) s.2 G)
    (idle : ∀ a m w, G (a, m) w.1.2 → Idle s.1 (m.after C y a) ∧ A a (m.after C y a, w)) :
    Ok test C U n Qr z u X (call y) s fun a s' => Mid C L g P s' ∧ Stays s s' ∧ A a s' :=
  ok_gives h fits e gv fun a m w gr k nt so => have := idle a m w k; ⟨h.stays ⟨this.1, gr⟩ nt so, ⟨this.1, gr⟩, this.2⟩
theorem ok_ora (h : Mid C L g P s) (y) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.ora y)) s fun a s' => Mid C L g P s' ∧ Stays s s' ∧ s'.2.1.2 (.pub y) = some a :=
  ok_idle h trivial rfl (gives_pub y) fun _ _ _ k => ⟨by cases k.1; exact idle_note y, k.2⟩
theorem ok_read (h : Mid C L g P s) (hi : i ∉ C) (y) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.ora y))) s
    fun a s' => Mid C L g P s' ∧ Stays s s' ∧ s'.2.1.2 (.pub y) = some a :=
  ok_idle h ⟨hi, trivial⟩ rfl (gives_pub y) fun _ _ _ k => ⟨by cases k.1; exact idle_note y, k.2⟩
theorem ok_hash (h : Mid C L g P s) (y) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.hash y)) s fun _ s' => Mid C L g P s' ∧ Stays s s' ∧ True :=
  ok_idle h trivial rfl (gives_map (G := fun r _ => r.2 = s.1) (.offer _) fun _ _ => rfl) fun _ _ _ k => ⟨by cases k; exact .refl _, trivial⟩
theorem ok_ask (h : Mid C L g P s) {c} (hc : ∀ i ∈ c, i ∈ C) (x) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.ask c x)) s fun _ s' => Mid C L g P s' ∧ Stays s s' ∧ True :=
  ok_idle h hc (by simp only [answer, asking_low le_rfl, asking_low (Nat.zero_le 1)]) (gives_ask c x) fun _ _ _ k =>
    ⟨k.idle.trans (by cases x <;> constructor <;> first | rfl | (constructor <;> rfl)), trivial⟩
theorem ok_describe (h : Mid C L g P s) (hi : i ∉ C) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run .describe)) s fun _ s' => Mid C L g P s' ∧ Stays s s' ∧ True :=
  ok_idle h ⟨hi, trivial⟩ rfl (gives_ask _ .describe) fun _ _ _ k => ⟨k.idle, trivial⟩
theorem ok_deal (h : Mid C L g P s) (hi : i ∉ C) (t : (i, cm) ∈ s.1.tossed) (k keys) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.deal cm k keys))) s
    fun _ s' => Mid C L g P s' ∧ Stays s s' ∧ True :=
  ok_idle h ⟨hi, t⟩ (by simp [answer, acting, stopIf, h.sound.once]) (G := fun r _ => r.2 = s.1)
    (by simp only [answer, acting, stopIf, one_ne_zero, false_and, if_false, pure_bind]; exact gives_map (.call rfl) fun _ _ => rfl) fun _ _ _ k => ⟨by cases k; exact .refl _, trivial⟩
theorem ok_take (h : Mid C L g P s) (hi : i ∉ C) (cms ps) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.take cm cms ps))) s
    fun _ s' => Mid C L g P s' ∧ Stays s s' ∧ True :=
  ok_idle h ⟨hi, trivial⟩ rfl (gives_map (G := fun r _ => r.2 = s.1) (.call rfl) fun _ _ => rfl) fun _ _ _ k => ⟨by cases k; exact .refl _, trivial⟩
theorem ok_meet (h : Mid C L g P s) (hi : i ∉ C) (o : s.1.owner (r.sid, i) = some r.cm) (a) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.meet r a))) s
    fun ok s' => Mid C L g P s' ∧ Stays s s' ∧ (ok → (i, r.cm) ∈ s'.1.met) :=
  ok_idle h ⟨hi, o⟩ rfl (gives_map (G := fun r _ => r.2 = s.1) (.call rfl) fun _ _ => rfl) fun ok _ _ k => by
    cases k
    by_cases e : ok <;> simp only [Mach.after, e, if_true, if_false, Set.mem_insert_iff, true_or, implies_true, and_true, false_imp_iff]
    exacts [⟨by constructor <;> rfl, Set.subset_insert .., rfl, rfl, rfl, rfl, rfl⟩, .refl _]
theorem ok_verify (h : Mid C L g P s) (hi : i ∉ C) (l vk t σ) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.verify l vk t σ))) s
    fun ok s' => Mid C L g P s' ∧ Stays s s' ∧ (ok → l ∉ C → (l, t) ∈ s'.1.signed) :=
  ok_idle (y := .act i run (.verify l vk t σ)) h ⟨hi, trivial⟩ rfl (G := fun (r : Prop × _) _ => r.2 = s.1 ∧ (r.1 → l ∉ C → (l, t) ∈ s.1.signed))
    (.pure ⟨.refl _, rfl, fun a hl => by simp only [if_neg hl] at a; exact a.2⟩)
    fun _ _ _ k => by cases k.1; exact ⟨.refl _, k.2⟩
theorem ok_certified (h : Mid C L g P s) (sigs) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.certified kid sigs)) s
    fun ok s' => Mid C L g P s' ∧ Stays s s' ∧ (ok → ∀ l ∉ C, (l, text kid l) ∈ s'.1.signed) :=
  ok_idle (y := .certified kid sigs) h trivial rfl (G := fun (r : Prop × _) _ => r.2 = s.1 ∧ (r.1 → ∀ l ∉ C, (l, text kid l) ∈ s.1.signed))
    (.pure ⟨.refl _, rfl, fun a l hl => by have := a l; simp only [if_neg hl] at this; exact this.2⟩) fun _ _ _ k => by cases k.1; exact ⟨.refl _, k.2⟩

/-! ## The first two rounds -/
theorem tossed_of (h : Neat C 5 s) {sid} (o : s.1.owner (sid, i) = some cm) : (i, cm) ∈ s.1.tossed := h.1.tossed _ _ (by
  have := (h.2.stage i cm).2.1 (by rw [(h.2.owner ..).1 (h.1.owner ▸ o)]; simp); omega)
theorem ok_toss (h : Mid C L g P s) (hi : i ∉ C) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run .toss)) s
    fun cm s' => Mid C L g P s' ∧ (i, cm) ∈ s'.1.tossed ∧ (∀ r, P i r → r.cm ≠ cm) ∧ ∀ sid, s'.1.owner (sid, i) ≠ some cm := by
  refine ok_gives h ⟨hi, trivial⟩ rfl (gives_toss (U := U) (run := run)) fun cm m w gr ⟨c, e, k⟩ nt so => ?_
  dsimp only at e k; subst e
  have new : (i, cm) ∉ s.1.tossed := fun a => so.once (.inr a)
  have b := h.base.grows gr
  refine ⟨⟨nt, so, ⟨fun l x a => ?_, b.opened, b.greeted, b.coins, b.full, b.seed, fun sid l com x a o => ?_, b.parts, b.record⟩,
    h.rest.frame (o := none) h.neat.1 (by constructor <;> simp [Mach.after]) gr (by simp) (fun _ _ => rfl) (fun _ _ => .inl) fun _ _ => .inl, h.tie.same rfl rfl⟩,
    Set.mem_insert .., fun r p e => new (e ▸ (h.rest.live i r p).tossed), fun sid o => new (tossed_of h.neat o)⟩
  · by_cases e : (l, x) = (i, cm)
    · cases e; rwa [← show (update s.1.secrets (i, cm) { coin := c } (i, cm)).coin = c by rw [update_self]] at k
    · have := b.coin l x (a.resolve_left e)
      rwa [← update_of_ne e { coin := c } s.1.secrets] at this
  · have := b.made sid l com x a o
    rwa [← update_of_ne (fun e : (l, x) = (i, cm) => new (e ▸ tossed_of h.neat o)) { coin := c } s.1.secrets] at this
theorem ok_greet (h : Mid C L g P s) (hi : i ∉ C) (t : (i, r.cm) ∈ s.1.tossed) (new : ∀ sid, s.1.owner (sid, i) ≠ some r.cm) (own : r.cms i = r.cm)
    (view : s.2.1.2 (.pub (.view r.cms)) = some r.sid) (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (three : r.round = 3) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.greet r.cm r.sid))) s fun _ s₁ =>
      Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.coin r))) s₁ fun _ s' => Mid C L g P s' ∧ Held L s'.1 i r := by
  have same (l y) (a : s.1.opened r.sid l = some y) : y.2.cms = r.cms := by
    have := h.sound.apart (.view _) (.view _) _ (h.base.opened _ _ _ a).2 view; injection this
  have free : s.1.owner (r.sid, i) = none := by
    by_contra c
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.base.greeted _ _ c)
    obtain ⟨-, a, b, -⟩ := h.neat.1.opened _ _ _ hy
    exact new _ (by rw [a, ← b, same _ _ hy, own])
  have shut : s.1.opened r.sid i = none := by
    by_contra c
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 c
    simpa [free] using (h.neat.1.opened _ _ _ hy).2.1
  refine ok_gives h ⟨hi, free, t, new⟩ (by simp [answer, acting, stopIf, free]) (G := fun r _ => r.2 = s.1)
    (by simp only [answer, acting, stopIf, one_ne_zero, false_and, if_false, pure_bind]; exact gives_map (.call rfl) fun _ _ => rfl) fun a m w gr e nt so => ?_
  cases e
  refine ok_call nt ⟨so.once, hi, update_self .., shut, own, same⟩ (by simp only [answer, coin_low le_rfl, coin_low (Nat.zero_le 1)]) (gives_coin (run := run) r)
    fun c m w' ⟨gr', e⟩ nt' so' => ?_
  have b := h.base.grows (gr.trans gr')
  have op (sid l y) (a : update s.1.opened r.sid (update (s.1.opened r.sid) i (some ((s.1.secrets (i, r.cm)).coin, r))) sid l = some y) :
      s.1.opened sid l = some y ∧ (sid, l) ≠ (r.sid, i) ∨ sid = r.sid ∧ l = i ∧ y = ((s.1.secrets (i, r.cm)).coin, r) := by
    by_cases e : sid = r.sid
    · subst e; by_cases e : l = i
      · subst e; simp_all
      · simp_all
    · simp_all
  have keep (sid l) (a : s.1.opened sid l ≠ none ∨ (sid, l) = (r.sid, i)) :
      update s.1.opened r.sid (update (s.1.opened r.sid) i (some ((s.1.secrets (i, r.cm)).coin, r))) sid l ≠ none := by
    by_cases e : sid = r.sid
    · subst e; by_cases e : l = i <;> simp_all
    · simp_all
  have unseeded (e : s.1.number r.sid = none) : s.1.seed r.sid = none := by_contra fun c => h.neat.1.seed _ c e
  have undrawn : (r.sid, i) ∉ s.1.drawn := fun c => by simpa [free] using (h.neat.1.drawn _ _ c).2
  have made (sid l com x) (a : s.1.made (sid, l) = some com) (o : update s.1.owner (r.sid, i) (some r.cm) (sid, l) = some x) : s.1.owner (sid, l) = some x := by
    rwa [update_of_ne fun e => undrawn (by rw [← e]; exact h.neat.1.passed (h.neat.1.made _ (by simp [a])))] at o
  have rest (m : Mach π D R) (f : Frame (some (r.sid, i)) s.1 m) (o : m.owner (r.sid, i) = some r.cm) (a : m.signed = s.1.signed) (e : m.echo = s.1.echo) : Rest C L P m w'.1.2 :=
    h.rest.frame h.neat.1 f (gr.trans gr') (fun y hy r' p => by cases hy; simpa [free, o] using (apart r' p).symm) (fun _ _ => rfl) (fun _ _ x => .inl (a ▸ x)) fun _ _ x => .inl (e ▸ x)
  have opened (sid l) (y : Dig × Run π Γ.ρ) (a : update s.1.opened r.sid (update (s.1.opened r.sid) i (some ((s.1.secrets (i, r.cm)).coin, r))) sid l = some y) : w'.1.2 (.pub (.coin l y.1)) = some y.2.cm ∧ w'.1.2 (.pub (.view y.2.cms)) = some sid := by
    obtain a | ⟨rfl, rfl, rfl⟩ := op sid l y a
    exacts [b.opened _ _ _ a.1, ⟨b.coin _ _ t, gr.trans gr' _ _ view⟩]
  have greeted (sid l) (a : update s.1.owner (r.sid, i) (some r.cm) (sid, l) ≠ none) := keep sid l (by
    by_cases e : (sid, l) = (r.sid, i)
    exacts [.inr e, .inl (b.greeted _ _ (by rwa [update_of_ne e] at a))])
  have off (sid l) (e : some (sid, l) ≠ some (r.sid, i)) :
      update s.1.opened r.sid (update (s.1.opened r.sid) i (some ((s.1.secrets (i, r.cm)).coin, r))) sid l = s.1.opened sid l := by
    by_cases c : sid = r.sid
    · subst c; rw [update_self, update_of_ne (by simpa using e)]
    · rw [update_of_ne c]
  obtain ⟨e, no⟩ | ⟨none', k, coins, co, e⟩ := e <;> cases e
  · refine ⟨⟨nt', so', ⟨b.coin, opened, greeted, fun sid a l hl y hy => ?_, fun sid a => ?_, b.seed, fun _ _ _ _ a o => b.made _ _ _ _ a (made _ _ _ _ a o), b.parts, b.record⟩,
      rest _ (by constructor <;> first | exact off | simp +contextual [Mach.after, update_of_ne]) (update_self ..) rfl rfl, h.tie.same rfl rfl⟩,
      t, by omega, fun _ => ⟨update_self .., ⟨((s.1.secrets (i, r.cm)).coin, r), by simp [Mach.after], rfl⟩, undrawn⟩, by omega, by omega⟩
    · obtain c | ⟨rfl, rfl, -⟩ := op _ _ _ hy
      · exact b.coins _ a l hl y c.1
      · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 a
        exact ((h.neat.1.number _ _ hk).2.1 _ hi shut).elim
    · by_cases e : sid = r.sid
      · subst e
        refine fun c => no ⟨fun l hl => ?_, c⟩
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (a l hl)
        obtain c | ⟨-, -, rfl⟩ := op _ _ _ hy
        exacts [⟨y, hy, same _ _ c.1⟩, ⟨_, hy, rfl⟩]
      · exact b.full _ fun l hl => by simpa [Mach.after, e] using a l hl
  · refine ⟨⟨nt', so', ⟨b.coin, opened, greeted, fun sid a l hl y hy => ?_, fun sid a => ?_, fun sid x a => ?_, fun _ _ _ _ a o => b.made _ _ _ _ a (made _ _ _ _ a o), b.parts, b.record⟩,
      rest _ (by constructor <;> first | exact off | simp +contextual [Mach.after, update_of_ne]) (update_self ..) rfl rfl, h.tie.same rfl rfl⟩,
      t, by omega, fun _ => ⟨update_self .., ⟨((s.1.secrets (i, r.cm)).coin, r), by simp [Mach.after], rfl⟩, undrawn⟩, by omega, by omega⟩
    · by_cases e : sid = r.sid
      · subst e; simpa only [Mach.after, update_self] using co l y hy
      · simp only [Mach.after, update_of_ne e] at a hy ⊢; exact b.coins _ a l hl y hy
    · by_cases e : sid = r.sid
      · subst e; simp [Mach.after]
      · simp only [Mach.after, update_of_ne e] at a ⊢; exact b.full _ a
    · have e : sid ≠ r.sid := fun e => by subst e; simpa [Mach.after, unseeded none'] using a
      have := b.seed sid x a
      rwa [← update_of_ne e coins s.1.coins] at this

end Glaze.Game.Generated.Plants.Order
