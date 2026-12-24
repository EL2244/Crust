import Gyre.Records.Proof.ConcealHost
/-! # Shifting hidden keys: whole runs, and counts of guesses -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay coupled_on card_key count_le)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β ι Ω : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- If each shift of a secret carries a chance into the chance that a run names the old secret, or that the first run names the new
secret, the chance is small. -/
theorem per_index₂ [Fintype Ω] [Nonempty Ω] (e : Key → Ω ≃ Ω) (s : Ω → Key) (hs : ∀ d w, s (e d w) = s w + d) (P : Ω → PMF β)
    (Ev Ev' : Key → β → Prop) (f : Ω → ℝ≥0∞)
    (h : ∀ d w, f w ≤ mean (P (e d w)) (fun r => ind (Ev (s w) r)) + mean (P w) fun r => ind (Ev' (s w + d) r)) :
    2 ^ 256 * mean (unif Ω) f ≤ mean (unif Ω) fun w => mean (P w) fun r => ∑ a, ind (Ev a r) + ∑ a, ind (Ev' a r) := by
  calc _ = ∑ _d : Key, mean (unif Ω) f := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_key]
    _ ≤ ∑ d : Key, mean (unif Ω) fun w => mean (P w) fun r => ind (Ev (s w - d) r) + ind (Ev' (s w + d) r) := Finset.sum_le_sum fun d _ => by
        simp only [mean_add]
        rw [← mean_unif_equiv (e d) fun w => mean (P w) fun r => ind (Ev (s w - d) r), ← mean_add]
        exact mean_mono _ fun w _ => by simpa [hs] using h d w
    _ = _ := by
        rw [← mean_sum]
        refine mean_congr _ fun w _ => ?_
        rw [← mean_sum]
        refine mean_congr _ fun r _ => ?_
        rw [Finset.sum_add_distrib]
        exact congrArg₂ _ ((Equiv.subLeft (s w)).sum_comp fun a => ind (Ev a r)) (Equiv.sum_comp (Equiv.addLeft (s w)) fun a => ind (Ev' a r))
theorem met_run {z' z''} (𝒜 : Player p π α) {u : Run p π} (h : δ.Met z z' u.1.1.book) :
    ∀ r ∈ (lawWith (logged z'' keys ω enc Γ H E) 𝒜 u).support, δ.Met z z' r.2.1.1.book :=
  lawWith_inv (Inv := fun u : Run p π => δ.Met z z' u.1.1.book)
    (h := logged z'' keys ω enc Γ H E) (fun x _ h _ hr => host_book (I := δ.Met z z') (fun x b => service_met δ z x b) 1 x h (logged_step hr).1) 𝒜 h
theorem dead_stays {m m' : Mem p π} (l : m.state.Later m'.state) (o : ∀ n ∈ m.opened, n ∈ m'.opened) (h : δ.Live m') : δ.Live m := by
  refine ⟨fun n j ⟨x, a, b, c⟩ => ?_, fun sid i j ⟨y, a, c⟩ => ?_⟩
  · obtain ⟨y, d, -, k, -, -, e⟩ := l.procs n x a
    exact h.1 n j ⟨y, d, (e b).1 ▸ b, k ▸ c.imp_right (o n)⟩
  · obtain ⟨y', d, e, -⟩ := l.dealer a
    exact h.2 sid i j ⟨y', d, c.imp_right fun k => e ▸ o _ k⟩
theorem live_start (δ : Shift p π) : δ.Live (Mem.start (p := p) (π := π)).1 :=
  ⟨fun _ _ ⟨_, h, _⟩ => by simp [Mem.start] at h, fun _ _ _ ⟨⟨_, _⟩, h, _⟩ => by simpa [Mem.start] using (State.dealer_iff.1 h).2.1⟩
/-- A guess that counts is logged while the shift is still hidden, so the run on shifted keys logs it too, unless an encapsulation outside
the links has met the old or the new key. -/
theorem shift_run (inj : Injective enc) (ok : δ.Ok) (A : In p π × Prop → Prop)
    (B N : State p π → In p π → Prop) (hN : ∀ s s' x, s.Later s' → N s x → N s' x) (hB : ∀ s x, N s x → ¬ B s x)
    (frozen : ∀ (m : Mem p π) x, ¬ δ.Live m → ¬ m.Opens x → A (x, m.First x) → N m.state x)
    (𝒜 : Player p π α) {m : Mem p π} {T : Tab₂ p π} (L) (s : Sound z keys enc (m, back δ z T)) (h : δ.Live m) :
    mean (lawWith (logged z keys ω enc Γ H E) 𝒜 ((m, back δ z T), L)) (fun r =>
        ind ((∃ e ∈ r.2.2, A e ∧ B r.2.1.1.state e.1) ∧ ¬ δ.Met z (δ.seeds z) r.2.1.1.book)) ≤
      mean (lawWith (logged (δ.seeds z) (δ.drawn keys) ω enc Γ H E) 𝒜 ((δ.mem m, T), L)) fun r =>
        ind ((∃ e ∈ r.2.2, A e) ∨ δ.Met z z r.2.1.1.book) := by
  induction 𝒜 generalizing m T L with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono fun ⟨⟨e, a, b, _⟩, _⟩ => .inl ⟨e, a, b⟩
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b L s h
  | ask x k ih =>
    simp only [lawWith, mean_bind, logged, mean_map, note_shift]
    refine (coupled_on (move_shift inj ok x s h) _ _ (fun _ => mean_ind_le_one ..) ?_).trans (le_of_eq (by rw [one_mul, add_zero]))
    rintro r r' ⟨c, hr⟩
    have s' := (sound_step inj 1 x s hr).1
    by_cases lv : δ.Live r.2.1
    · obtain ⟨r1, m1, T1⟩ := r
      obtain ⟨r1', m1', T1'⟩ := r'
      rcases c.resolve_left fun h => h lv with (k | k) | ⟨e1, e2, e3⟩
      · exact (mean_ind_le_one ..).trans (le_mean _ fun y hy => (ind_pos (.inr (met_run _ (by exact k) y hy))).symm.le)
      · exact le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun y hy h => h.2 (met_run _ (by exact k) y hy))) zero_le
      dsimp only at e1 e2 e3
      subst e1 e2 e3
      exact ih r1 _ s' lv
    · by_cases hA : ∃ e ∈ m.note x L, A e
      · refine (mean_ind_le_one ..).trans (le_mean _ fun y hy => (ind_pos ?_).symm.le)
        obtain ⟨e, a, b⟩ := hA
        exact .inl ⟨e, lawWith_inv (Inv := fun u : Run p π => e ∈ u.2) (fun x u h r hr => (logged_step hr).2 ▸ note_sub _ _ _ e h) _ a y hy, b⟩
      · refine le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun y hy ⟨⟨e, a, b, c⟩, _⟩ => ?_)) zero_le
        have := lawWith_inv (Inv := fun u : Run p π => Sound z keys enc u.1 ∧ ¬ δ.Live u.1.1 ∧ ∀ e ∈ u.2, A e → N u.1.1.state e.1)
          (fun x u ⟨a, b, c⟩ r hr => by
            obtain ⟨d, e⟩ := logged_step hr
            obtain ⟨f1, f2, f3, -⟩ := sound_step inj 1 x a d
            refine ⟨f1, mt (dead_stays f2 f3) b, fun y hy hA => hN _ _ _ f2 ?_⟩
            rcases note_new (e ▸ hy) with h | ⟨h, h'⟩
            · exact c y h hA
            · exact frozen _ _ b h (h' ▸ hA)) _ (s := (r.2, m.note x L)) ⟨s', lv, fun e h a => (hA ⟨e, h, a⟩).elim⟩ y hy
        exact hB _ _ (this.2.2 e a b) c
/-- The same where the link keys stay. -/
theorem shift_run₀ (ap : z.Apart) (h0 : δ.du = 0) (inj : Injective enc) (ok : δ.Ok) (A : In p π × Prop → Prop)
    (B N : State p π → In p π → Prop) (hN : ∀ s s' x, s.Later s' → N s x → N s' x) (hB : ∀ s x, N s x → ¬ B s x)
    (frozen : ∀ (m : Mem p π) x, ¬ δ.Live m → ¬ m.Opens x → A (x, m.First x) → N m.state x) (𝒜 : Player p π α) (T : Tab₂ p π) :
    mean (runFrom z keys ω enc Γ H E 𝒜 (back δ z T)) (fun r => ind (∃ e ∈ r.2.2, A e ∧ B r.2.1.1.state e.1)) ≤
      mean (runFrom z (δ.drawn keys) ω enc Γ H E 𝒜 T) fun r => ind (∃ e ∈ r.2.2, A e) := by
  have no (z' b) : ¬ δ.Met z z' b := fun ⟨_, ek, y, _, h, _⟩ => h (by unfold Shift.U; cases spot z ek y.1 <;> simp [h0])
  have := shift_run (keys := keys) (ω := ω) (Γ := Γ) (H := H) (E := E) inj ok A B N hN hB frozen 𝒜 (T := T) [] (sound_any ap _) (live_start δ)
  simp only [no, not_false_eq_true, and_true, or_false] at this
  rwa [show δ.seeds z = z by simp [Shift.seeds, h0]] at this
/-- The link and the key that the encapsulation from slot `j.1` to the key of slot `j.2` meets. -/
def tagW (z : Seeds p.N π) (b : Book p.N π) (j : Slot π × Slot π) : Option ((Tag π.seats × Slot π) × Key) :=
  (b.made j.1 (z.kem j.2).1).bind fun y => (spot z (z.kem j.2).1 y.1).map (·, y.2)
theorem tagW_count (b : Book p.N π) : ∑' i, ∑ a, ind (∃ j, tagW z b j = some (i, a)) ≤ (π.slots ^ 2 : ℕ) := by
  simpa [sq] using count_le (tagW z b) Finset.univ.toList
theorem spot_key {ek ct i} (h : spot z ek ct = some i) : (z.kem i.2).1 = ek := by
  obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simpa using List.find?_some e
theorem met_tag {u : Tag π.seats → Slot π → Key} {i : Tag π.seats × Slot π} {d} (hd : δ.du = Pi.single i.1 (Pi.single i.2 d)) {v b}
    (h : δ.Met { z with uniform := u } { z with uniform := v } b) : ∃ j, tagW z b j = some (i, v i.1 i.2) := by
  obtain ⟨a, ek, y, c, h1, h2⟩ := h
  rw [secret_spot] at h2
  obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h2
  obtain rfl : k = i := by
    by_contra n
    refine h1 ?_
    rw [Shift.U, show spot { z with uniform := u } ek y.1 = some k from hk, hd]
    by_cases n1 : k.1 = i.1
    · simp [n1, show k.2 ≠ i.2 from fun n2 => n (Prod.ext n1 n2)]
    · simp [n1]
  exact ⟨(a, k.2), by simp [tagW, spot_key hk, show _ = _ from c, hk, e]⟩
end Gyre.Records
