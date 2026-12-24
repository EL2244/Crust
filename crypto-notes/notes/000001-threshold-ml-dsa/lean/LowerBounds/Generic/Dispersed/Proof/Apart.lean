import LowerBounds.Generic.Dispersed.Proof.Unseen
/-! # Lemma 3 along a run: the step that gives the number, and the whole run -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ α : Type}
variable (C : Finset (Fin ω.N)) (ks : Fin ω.N → Key F) (sg : Signs S τ) (pk : S.Γ.PK)

/-- The call gives the number `j`. -/
def Numbers (j : ℕ) (x : ω.Call) (bk : ω.Book) : Prop :=
  ∃ msg B, x = .inl (msg, B) ∧ (ω.formed msg ∧ ω.Names B) ∧ bk.kept (S.rep pk msg) = none ∧ bk.count = j

theorem not_hidden {j} {s : ω.St τ} (hs : ω.Pre C pk j s) {msg B} (h : ω.formed msg ∧ ω.Names B)
    (hn : ¬ ω.Numbers pk j (.inl (msg, B)) s.1) : ¬ some j = some (num s.1 (S.rep pk msg)) := by
  intro e
  have e := Option.some.inj e
  rcases he : s.1.kept (S.rep pk msg) with _ | en
  · exact hn ⟨msg, B, rfl, h, he, by simpa [num, he] using e.symm⟩
  · have := hs.sound.below _ _ he
    have := hs.count
    simp [num, he] at e; omega
theorem quiet_eq {j} {s : ω.St τ} (hs : ω.Pre C pk j s) {x} (hn : ¬ ω.Numbers pk j x s.1) (bl : Blocks F τ) (cl : ω.CellHost) :
    ω.top C ks sg bl cl (some j) pk x s = ω.top C ks sg noBlocks cl none pk x s := by
  rcases x with ⟨msg, B⟩ | x
  · by_cases h : ω.formed msg ∧ ω.Names B
    · have n1 : ¬ (none : Option ℕ) = some (num s.1 (S.rep pk msg)) := by simp
      have n2 := ω.not_hidden C pk hs h hn
      refine ext_mean fun ψ => ?_
      rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h, ω.dataOf_neg n1, ω.dataOf_neg n2]
      simp only [ω.blocks_off _ n1, ω.blocks_off _ n2]
    · rw [top_refuse _ _ _ _ _ _ _ _ h, top_refuse _ _ _ _ _ _ _ _ h]
  · by_cases h : ω.Gives C x
    · rw [top_token _ _ _ _ _ _ _ _ h, top_token _ _ _ _ _ _ _ _ h]
    · rw [top_deny _ _ _ _ _ _ _ _ h, top_deny _ _ _ _ _ _ _ _ h]

theorem own_other {c : ω.Cell} {T : ω.Cells} {r} (hr : r ∈ (ω.own C ks (fresh _ _) c T).support) {y} (hy : y ≠ c) : r.2 y = T y := by
  rcases c with mu | ⟨i, x⟩ | ⟨B, e⟩
  · exact fresh_other hr hy
  · simp only [own] at hr
    split_ifs at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    · exact fresh_other hr hy
  · exact fresh_other hr hy
theorem data_other {hidden : Prop} (hh : ¬ hidden) {mu B} {T : ω.Cells} {d}
    (hd : d ∈ (lawWith (ω.own C ks (fresh _ _)) (ω.dataOf hidden mu B) T).support) {y} (h1 : y ≠ .wrap mu)
    (h2 : ∀ i, y ≠ .token i (mu, B)) : d.2 y = T y := by
  rw [ω.dataOf_neg hh, mem_lawWith_seq] at hd
  obtain ⟨a, ha, hd⟩ := hd
  rw [lawWith_call] at ha
  obtain ⟨b, hb, hd⟩ := mem_lawWith_seq.1 hd
  rw [mem_lawWith_pure.1 hd]
  exact each_inv (Inv := fun T' : ω.Cells => T' y = T y) (fun i s hs r hr => (ω.own_other C ks hr (h2 i)).trans hs)
    (ω.own_other C ks ha h1) b hb

theorem quiet_pre {j} {s : ω.St τ} (hs : ω.Pre C pk j s) {x} (hn : ¬ ω.Numbers pk j x s.1) :
    ∀ r ∈ (ω.top C ks sg noBlocks (fresh _ _) none pk x s).support, ω.Pre C pk j r.2 := by
  intro r hr
  have m := ω.top_move C ks sg _ _ _ pk x s r hr
  have kn : ∀ mu z, ω.known C pk mu s z → ω.known C pk mu r.2 z := fun mu z hz => hz.imp id fun ⟨m', h1, h2⟩ => ⟨m', h1, m.given h2⟩
  have back : ∀ mu, r.2.1.kept mu = none → s.1.kept mu = none := fun mu h => by
    rcases e : s.1.kept mu with _ | en
    · rfl
    · rw [m.kept e] at h; cases h
  rcases x with ⟨msg, B⟩ | x
  · by_cases h : ω.formed msg ∧ ω.Names B
    · have n1 : ¬ (none : Option ℕ) = some (num s.1 (S.rep pk msg)) := by simp
      obtain ⟨d, hd, eT, hb⟩ := ω.top_out_support C ks sg _ _ _ pk h s r hr
      have ne : ∀ mu, r.2.1.kept mu = none → mu ≠ S.rep pk msg := by
        rintro mu hk rfl
        rcases hb with ⟨e, e', -⟩ | ⟨-, a, -, b, -, e', -⟩
        · exact e (back _ hk)
        · simp [e', Book.record] at hk
      refine ⟨m.sound hs.sound, ?_, fun mu hk => ?_, fun mu hk i B' ht => kn _ _ (hs.token mu (back mu hk) i B' ?_), fun B' e => ?_⟩
      · rcases hb with ⟨-, e', -⟩ | ⟨e, a, -, b, -, e', -⟩
        · rw [e']; exact hs.count
        · rw [e']; exact Nat.succ_le_of_lt (lt_of_le_of_ne hs.count fun hc => hn ⟨msg, B, rfl, h, e, hc⟩)
      · rw [eT, ω.data_other C ks n1 hd (by simp [ne mu hk]) (by simp)]; exact hs.wrap mu (back mu hk)
      · rwa [eT, ω.data_other C ks n1 hd (by simp) (by simp [ne mu hk])] at ht
      · rw [eT, ω.data_other C ks n1 hd (by simp) (by simp)]; exact hs.helper B' e
    · rw [top_refuse _ _ _ _ _ _ _ _ h] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  · by_cases h : ω.Gives C x
    · rw [top_token _ _ _ _ _ _ _ _ h] at hr
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨m.sound hs.sound, hs.count, fun mu hk => ?_, fun mu hk i B ht => ?_, fun B e => ?_⟩
      · exact (fresh_other ha (by simp)).trans (hs.wrap mu hk)
      · by_cases hc : Cell.token i (mu, B) = .token x.1 (S.rep pk x.2.1, x.2.2)
        · obtain ⟨rfl, rfl, rfl⟩ : i = x.1 ∧ mu = S.rep pk x.2.1 ∧ B = x.2.2 := by simpa using hc
          exact .inr ⟨x.2.1, rfl, List.mem_cons_self⟩
        · exact kn _ _ (hs.token mu hk i B (by rwa [← fresh_other ha hc]))
      · exact (fresh_other ha (by simp)).trans (hs.helper B e)
    · rw [top_deny _ _ _ _ _ _ _ _ h] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs

theorem numbers_post {j} {s : ω.St τ} (hs : ω.Sound s.1) {msg B} (h : ω.formed msg ∧ ω.Names B)
    (e : s.1.kept (S.rep pk msg) = none) (hc : s.1.count = j) (bl cl hide) :
    ∀ r ∈ (ω.top C ks sg bl cl hide pk (.inl (msg, B)) s).support, Post j (S.rep pk msg) r.2.1 := by
  intro r hr
  obtain ⟨d, -, -, ⟨e', -⟩ | ⟨-, a, -, b, -, e', -⟩⟩ := ω.top_out_support C ks sg _ _ _ pk h s r hr
  · exact absurd e e'
  · rw [e', ← hc]; exact post_enter hs h e _ _

/-- The step that gives the number `j`, with all that follows it. -/
theorem number_step (hω : ω.Sized) {Λ : Stock S} {j} {s : ω.St τ} (hs : ω.Pre C pk j s) {x} (hn : ω.Numbers pk j x s.1)
    (φ : (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞) (hφ : ∀ r, ¬ Event Λ C pk j r → φ r = 0)
    (k : ω.Reply x → Prog ω.Call ω.Reply (Bytes × S.Γ.Sig)) :
    (mean (lawWith (ω.top C ks sg noBlocks (fresh _ _) none pk) (.ask x k) s) fun r => φ (r.1, r.2.1)) =
      mean (unif (Key F)) fun wk =>
        mean (lawWith (ω.top C ks sg (ω.keyBlocks wk) (fresh _ _) (some j) pk) (.ask x k) s) fun r => φ (r.1, r.2.1) := by
  obtain ⟨msg, B, rfl, h, e, hc⟩ := hn
  set mu := S.rep pk msg with hmu
  let K : ω.Place → Prop := fun z => z.1 ∈ C ∨ s.2.1 (.token z.1 (mu, z.2)) ≠ none
  let t : ω.Place → Key F := fun z => if z.1 ∈ C then ω.token (ks z.1) (mu, z.2) else (s.2.1 (.token z.1 (mu, z.2))).getD 0
  have htk : ∀ v, ∀ i ∈ C, ∀ B, merge K t v (i, B) = ω.token (ks i) (mu, B) := fun v i hi B => by simp [merge, K, t, hi]
  have hv : ∀ (v : ω.Place → Key F) z, (s.2.1 (.token z.1 (mu, z.2))).getD (v z) = merge K t v z ∨
      ∃ k ∈ C, ∃ x, Cell.token z.1 (mu, z.2) = .token k x := fun v z => by
    by_cases hz : z.1 ∈ C
    · exact .inr ⟨z.1, hz, _, rfl⟩
    · left; rcases e' : s.2.1 (.token z.1 (mu, z.2)) with _ | w <;> simp [merge, K, t, hz, e']
  let G : Key F × ω.Data → (ω.Place → Key F) → ℝ≥0∞ := fun a tk =>
    mean (lawWith (ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu tk a.2) (some j) pk) (.ask (.inl (msg, B)) k) s) fun r => φ (r.1, r.2.1)
  have p2 : some j = some (num s.1 mu) := by simp [num, e, hc]
  have left : (mean (lawWith (ω.top C ks sg noBlocks (fresh _ _) none pk) (.ask (.inl (msg, B)) k) s) fun r => φ (r.1, r.2.1)) =
      mean (unif (ω.Place → Key F)) fun v => mean (unif (Key F)) fun w => G (ω.link w (merge K t v)) (merge K t v) := by
    rw [ω.top_fill C ks sg pk (ω.famOne_inj mu), mean_unif_sum, mean_comm]
    refine congrArg _ (funext fun v => ?_)
    rw [← mean_unif_congr (Equiv.funUnique Unit (Key F)).symm]
    refine congrArg _ (funext fun w => ?_)
    rw [ω.top_congr C ks sg pk (cl' := ω.clOne mu w (merge K t v)) (ω.own_reads C ks (by
      rintro (a | z)
      · left; simp [famOne, hs.wrap mu e]
      · exact hv v z))]
    simp only [G, lawWith, mean_bind]
    rw [ω.step_eq C ks sg pk (j := j) (htk v) _ s (by rintro _ _ ⟨⟩; simp [← hmu, Option.some.inj p2])]
    refine mean_congr _ fun r hr => ?_
    rw [lawWith_congr (Inv := fun s : ω.St τ => Post j mu s.1) (fun x s hs => ω.step_eq C ks sg pk (htk v) x s fun _ _ _ => hs.num_iff _)
      (fun x s hs r hr => (ω.top_move C ks sg _ _ _ pk x s r hr).post hs) _ (ω.numbers_post C ks sg pk hs.sound h e hc _ _ _ r hr)]
  have right : (mean (unif (Key F)) fun wk =>
      mean (lawWith (ω.top C ks sg (ω.keyBlocks wk) (fresh _ _) (some j) pk) (.ask (.inl (msg, B)) k) s) fun r => φ (r.1, r.2.1)) =
      mean (unif (Key F × ω.Data)) fun a => mean (unif (ω.Place → Key F)) fun v => G a (merge K t v) := by
    rw [mean_unif_prod]
    refine congrArg _ (funext fun wk => ?_)
    rw [ω.top_fill C ks sg pk (ω.famTwo_inj mu), mean_unif_sum, mean_comm,
      ← mean_unif_congr (Equiv.curry {A // ω.Names A} (Fin ω.extra) (Key F)).symm]
    refine congrArg _ (funext fun y => congrArg _ (funext fun v => ?_))
    rw [ω.top_congr C ks sg pk (cl' := ω.clTwo mu (merge K t v) y) (ω.own_reads C ks (by
      rintro (z | a)
      · exact hv v z
      · left; simp [famTwo, hs.helper]; rfl))]
  rw [left, right, show ∀ g, mean (unif (Key F × ω.Data)) g = ∑ a, unif (Key F × ω.Data) a * g a from fun g => tsum_fintype _]
  simp only [fun v => mean_cut (unif (Key F)) (fun w => ω.link w (merge K t v)) fun a _ => G a (merge K t v), mean_sum,
    mean_mul_const]
  refine sum_congr rfl fun a _ => ?_
  have one : ∀ v, ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu v a.2) (some j) pk (.inl (msg, B)) s =
      ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu 0 a.2) (some j) pk (.inl (msg, B)) s := fun v => by
    refine ext_mean fun ψ => ?_
    rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h, ω.data_two C ks p2 _ _ _ h.2, ω.data_two C ks p2 _ _ _ h.2]
  simp only [G, lawWith, mean_bind, one]
  simp only [← mean_mul _ (mean _ _)]
  rw [mean_comm, mean_comm (unif (ω.Place → Key F)), ← mean_mul]
  refine mean_congr _ fun r hr => ?_
  simp only [mean_mul]
  have m := ω.top_move C ks sg _ _ _ pk _ s r hr
  exact ω.after_number C ks sg pk hω a φ hφ _ (ω.numbers_post C ks sg pk hs.sound h e hc _ _ _ r hr) t fun z hz =>
    (hz.elim .inl fun hz => hs.token mu e z.1 z.2 hz).imp id fun ⟨m', h1, h2⟩ => ⟨m', h1, m.given h2⟩

theorem pre_start (j : ℕ) (t : τ) : ω.Pre C pk j (ω.start, fun _ => none, t) :=
  ⟨ω.sound_start, Nat.zero_le _, fun _ _ => rfl, fun _ _ _ _ h => absurd rfl h, fun _ _ => rfl⟩
theorem Pre.no_event {ω : Wrap S F} {C pk j} {s : ω.St τ} (hs : ω.Pre C pk j s) {Λ : Stock S} (a) : ¬ Event Λ C pk j (a, s.1) := by
  rintro ⟨-, ⟨sg, x, hx⟩, -⟩
  have := hs.sound.below _ _ hx
  have := hs.count
  simp only at *; omega

/-- **Lemma 3.** A test that vanishes off `E_j` has one mean in G5 and in the game with a wrap key of its own at `j`. -/
theorem apart (hω : ω.Sized) {Λ : Stock S} (j : ℕ) (φ : (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞)
    (hφ : ∀ r, ¬ Event Λ C pk j r → φ r = 0) (p : Prog ω.Call ω.Reply (Bytes × S.Γ.Sig)) (t : τ) :
    (mean (lawWith (ω.top C ks sg noBlocks (fresh _ _) none pk) p (ω.start, fun _ => none, t)) fun r => φ (r.1, r.2.1)) =
      mean (unif (Key F)) fun wk => mean (lawWith (ω.top C ks sg (ω.keyBlocks wk) (fresh _ _) (some j) pk) p
        (ω.start, fun _ => none, t)) fun r => φ (r.1, r.2.1) := by
  refine le_antisymm ?_ ?_
  · have := two_phase (ω.Pre C pk j) (.pure ()) (fun _ => ω.top C ks sg noBlocks (fresh _ _) none pk) (unif (Key F))
      (fun wk => ω.top C ks sg (ω.keyBlocks wk) (fresh _ _) (some j) pk) (fun _ r => φ (r.1, r.2.1)) (fun _ r => φ (r.1, r.2.1))
      (fun x s hs => ?_) (fun a s hs => by simp [hφ _ (hs.no_event a)]) p (ω.pre_start C pk j t)
    · simpa using this
    · by_cases hn : ω.Numbers pk j x s.1
      · exact .inr fun k => by rw [mean_pure]; exact (ω.number_step C ks sg pk hω hs hn φ hφ k).le
      · exact .inl ⟨_, fun _ => rfl, fun _ => ω.quiet_eq C ks sg pk hs hn _ _, ω.quiet_pre C ks sg pk hs hn⟩
  · have := two_phase (ω.Pre C pk j) (unif (Key F)) (fun wk => ω.top C ks sg (ω.keyBlocks wk) (fresh _ _) (some j) pk) (.pure ())
      (fun _ => ω.top C ks sg noBlocks (fresh _ _) none pk) (fun _ r => φ (r.1, r.2.1)) (fun _ r => φ (r.1, r.2.1))
      (fun x s hs => ?_) (fun a s hs => by simp [hφ _ (hs.no_event a)]) p (ω.pre_start C pk j t)
    · simpa using this
    · by_cases hn : ω.Numbers pk j x s.1
      · exact .inr fun k => by rw [mean_pure]; exact (ω.number_step C ks sg pk hω hs hn φ hφ k).ge
      · exact .inl ⟨_, fun _ => ω.quiet_eq C ks sg pk hs hn _ _, fun _ => rfl, ω.quiet_pre C ks sg pk hs hn⟩
end Wrap

end LowerBounds.Generic.Dispersed
