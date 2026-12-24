import LowerBounds.Generic.Dispersed.Proof.Apart
/-! # Lemma 4 under a uniform stream: a hidden signature is hit no more often than another is forged -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

theorem hit_le {α : Type} (l : PMF α) (b : α) {ε : ℝ} (hε : 0 < ε) :
    (mean l fun a => ind (a = b)) ≤ .ofReal ε * (mean l fun a => ind (¬ a = b)) +
      .ofReal (Wrap.factor ε) * (mean l fun a => ind (a = b)) ^ 2 := by
  have h1 := mean_ind_add_not l (· = b)
  have hp := mean_ind_ne_top l (· = b)
  have hq := mean_ind_ne_top l fun a => ¬ a = b
  set p := mean l fun a => ind (a = b)
  set q := mean l fun a => ind (¬ a = b)
  have hc : 0 ≤ Wrap.factor ε := by unfold Wrap.factor; positivity
  have h2 : p.toReal + q.toReal = 1 := by rw [← ENNReal.toReal_add hp hq, h1, ENNReal.toReal_one]
  rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show q.toReal = 1 - p.toReal by linarith, Wrap.factor]
  set x := p.toReal
  have : ε * (1 - x) + (1 + ε) ^ 2 / (4 * ε) * x ^ 2 - x = ((1 + ε) * x - 2 * ε) ^ 2 / (4 * ε) := by field_simp; ring
  have : 0 ≤ ((1 + ε) * x - 2 * ε) ^ 2 / (4 * ε) := by positivity
  linarith

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ τ' α : Type}

theorem pad_shift (x : Fin 3309 → F) (g : (Fin 3309 → F) → ℝ≥0∞) :
    (mean (unif (Fin 25 → Fin 136 → F)) fun u => g (x + pad u)) = mean (unif (Fin 25 → Fin 136 → F)) fun u => g (pad u) := by
  let y : Fin 25 → Fin 136 → F := fun t b => if h : 136 * t.val + b.val < 3309 then x ⟨_, h⟩ else 0
  rw [← mean_unif_equiv (Equiv.addLeft y) fun u => g (pad u)]
  refine congrArg _ (funext fun u => congrArg g (funext fun i => ?_))
  have h : 136 * (i.val / 136) + i.val % 136 < 3309 := by omega
  simp only [pad, Equiv.coe_addLeft, Pi.add_apply, y, dif_pos h]
  congr 2
  exact Fin.ext (Nat.div_add_mod _ _).symm

/-- Signatures drawn from a law that reads `μ` alone. -/
def drawn (pk : S.Γ.PK) (l : Bytes → PMF (Option S.Γ.Sig)) : Signs S τ := fun m t => (l (S.rep pk m)).map (·, t)
/-- The book with another signature in the entry of `μ`. -/
def Book.swap {ω : Wrap S F} (bk : ω.Book) (mu : Bytes) (e : Entry S F) : ω.Book := { bk with kept := update bk.kept mu (some e) }

variable (C : Finset (Fin ω.N)) (ks : Fin ω.N → Key F) (pk : S.Γ.PK) (l : Bytes → PMF (Option S.Γ.Sig)) (cl : ω.CellHost)

/-- After the number `j` is given, the run reads neither the signature there nor any block. -/
theorem blind_le (bl : Blocks F τ) (bl' : Blocks F τ') {j mu msg x} (a a' : Option S.Γ.Sig) {φ φ' : α × ω.Book → ℝ≥0∞}
    (hφ : ∀ out bk, Post j mu bk → bk.kept mu = some ⟨j, msg, a, x⟩ → φ (out, bk) ≤ φ' (out, bk.swap mu ⟨j, msg, a', x⟩))
    (p : Prog ω.Call ω.Reply α) {bk : ω.Book} (hp : Post j mu bk) (hk : bk.kept mu = some ⟨j, msg, a, x⟩) (T : ω.Cells)
    (t : τ) (t' : τ') :
    (mean (lawWith (ω.top C ks (drawn pk l) bl cl (some j) pk) p (bk, T, t)) fun r => φ (r.1, r.2.1)) ≤
      mean (lawWith (ω.top C ks (drawn pk l) bl' cl (some j) pk) p (bk.swap mu ⟨j, msg, a', x⟩, T, t')) fun r => φ' (r.1, r.2.1) := by
  refine mean_rel_le (fun (s : ω.St τ) (s' : ω.St τ') => s.2.1 = s'.2.1 ∧ Post j mu s.1 ∧ s.1.kept mu = some ⟨j, msg, a, x⟩ ∧
    s'.1 = s.1.swap mu ⟨j, msg, a', x⟩) ?_ (fun out s s' h => by rw [h.2.2.2]; exact hφ out _ h.2.1 h.2.2.1) p ⟨rfl, hp, hk, rfl⟩
  rintro c ⟨bk, T, t⟩ ⟨_, _, t'⟩ ⟨rfl, hp, hk, rfl⟩ ψ ψ' hψ
  dsimp only at hp hk
  rcases c with ⟨m, B⟩ | y
  · by_cases h : ω.formed m ∧ ω.Names B
    · rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h]
      by_cases hm : S.rep pk m = mu
      · have e1 : num bk mu = j := by simp [num, hk]
        have e2 : num (bk.swap mu ⟨j, msg, a', x⟩) mu = j := by simp [num, Book.swap]
        have e3 : (bk.swap mu ⟨j, msg, a', x⟩).kept mu = some ⟨j, msg, a', x⟩ := by simp [Book.swap]
        simp only [hm, e1, e2, e3, hk]
        exact mean_mono _ fun d _ => hψ _ _ _ ⟨rfl, (Move.see (C := C) (pk := pk) h (by simp [hm, hk])).post hp, hk, rfl⟩
      · have e2 : (bk.swap mu ⟨j, msg, a', x⟩).kept (S.rep pk m) = bk.kept (S.rep pk m) := by simp [Book.swap, update_of_ne hm]
        have e1 : num (bk.swap mu ⟨j, msg, a', x⟩) (S.rep pk m) = num bk (S.rep pk m) := by simp only [num, e2]; rfl
        have n2 : ¬ some j = some (num bk (S.rep pk m)) := fun e => hm ((hp.num_iff _).2 (Option.some.inj e).symm)
        simp only [e1, e2, ω.blocks_off _ n2, drawn, mean_map, mean_pure]
        refine mean_mono _ fun d _ => ?_
        rcases e : bk.kept (S.rep pk m) with _ | en
        · refine mean_mono _ fun b _ => hψ _ _ _ ⟨rfl, (Move.enter (C := C) h e _ _).post hp, (Move.enter (C := C) h e _ _).kept hk, ?_⟩
          simp only [Book.record, Book.swap, update_comm hm]
        · exact hψ _ _ _ ⟨rfl, (Move.see (C := C) (pk := pk) h (by simp [e])).post hp, hk, rfl⟩
    · rw [top_refuse _ _ _ _ _ _ _ _ h, top_refuse _ _ _ _ _ _ _ _ h, mean_pure, mean_pure]
      exact hψ _ _ _ ⟨rfl, hp, hk, rfl⟩
  · by_cases h : ω.Gives C y
    · rw [top_token _ _ _ _ _ _ _ _ h, top_token _ _ _ _ _ _ _ _ h, mean_map, mean_map]
      exact mean_mono _ fun d _ => hψ _ _ _ ⟨rfl, (Move.give (pk := pk) h).post hp, hk, rfl⟩
    · rw [top_deny _ _ _ _ _ _ _ _ h, top_deny _ _ _ _ _ _ _ _ h, mean_pure, mean_pure]
      exact hψ _ _ _ ⟨rfl, hp, hk, rfl⟩

variable {ω} (Λ : Stock S)
/-- The tests `Same_j`, `Other_j` and `Twice_j`, the last in the mean over the two fresh runs of the signer. -/
def same (j : ℕ) (r : (Bytes × S.Γ.Sig) × ω.Book) : ℝ≥0∞ := ind (Event Λ C pk j r ∧ r.2.Holds pk r.1.1 j (some r.1.2))
def other (j : ℕ) (r : (Bytes × S.Γ.Sig) × ω.Book) : ℝ≥0∞ := ind (Event Λ C pk j r ∧ ¬ r.2.Holds pk r.1.1 j (some r.1.2))
def twice (j : ℕ) (r : (Bytes × S.Γ.Sig) × ω.Book) : ℝ≥0∞ :=
  ind (Event Λ C pk j r) * (mean (l (S.rep pk r.1.1)) fun a => ind (a = some r.1.2)) ^ 2

variable {C pk}
theorem event_swap {j mu msg a x out} {bk : ω.Book} (hk : bk.kept mu = some ⟨j, msg, a, x⟩) (a') :
    Event Λ C pk j (out, bk.swap mu ⟨j, msg, a', x⟩) ↔ Event Λ C pk j (out, bk) := by
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  by_cases hm : S.rep pk out.1 = mu
  · simp [Book.Holds, Book.swap, hm, hk]
  · simp [Book.Holds, Book.swap, update_of_ne hm]
theorem holds_iff {j mu msg a x out} {bk : ω.Book} (hp : Post j mu bk) (hk : bk.kept mu = some ⟨j, msg, a, x⟩)
    (e : Event Λ C pk j (out, bk)) : bk.Holds pk out.1 j (some out.2) ↔ a = some out.2 := by
  have hm : S.rep pk out.1 = mu := hp.event_mu (r := (out, bk)) e
  obtain ⟨-, ⟨sg, y, hy⟩, -⟩ := e
  simp only [hm, hk, Option.some.injEq, Entry.mk.injEq] at hy
  simp [Book.Holds, hm, hk, hy.2.1]
theorem post_swap {j mu msg a x} {bk : ω.Book} (hp : Post j mu bk) (hk : bk.kept mu = some ⟨j, msg, a, x⟩) (a') :
    Post j mu (bk.swap mu ⟨j, msg, a', x⟩) := by
  have back : ∀ m e, (bk.swap mu ⟨j, msg, a', x⟩).kept m = some e → ∃ e', bk.kept m = some e' ∧ e'.number = e.number := fun m e h => by
    by_cases hm : m = mu
    · subst hm; simp [Book.swap] at h; exact ⟨_, hk, h ▸ rfl⟩
    · simp [Book.swap, update_of_ne hm] at h; exact ⟨e, h, rfl⟩
  refine ⟨⟨fun m e h => ?_, fun m m' e e' h h' hn => ?_, hp.1.seen, hp.1.formed⟩, ⟨j, msg, a', x⟩, by simp [Book.swap], rfl⟩
  · obtain ⟨e', h1, h2⟩ := back m e h; exact h2 ▸ hp.1.below m e' h1
  · obtain ⟨f, h1, h2⟩ := back m e h; obtain ⟨f', h1', h2'⟩ := back m' e' h'
    exact hp.1.once m m' f f' h1 h1' (by rw [h2, h2', hn])
theorem swap_swap {bk : ω.Book} {mu e} (hk : bk.kept mu = some e) (e') : (bk.swap mu e').swap mu e = bk := by
  simp [Book.swap, ← hk]
theorem enter_swap (bk : ω.Book) (mu msg a x a') :
    (bk.record mu msg a x).swap mu ⟨bk.count, msg, a', x⟩ = bk.record mu msg a' x := by simp [Book.swap, Book.record]

variable (ω C pk)
abbrev BlockTable (F : Type) := Table (Bytes × Fin 25) (Fin 136 → F)

/-- **In the game `H_j`**, the mean of `Z_j` is at most zero. -/
theorem hit {ε : ℝ} (hε : 0 < ε) (j : ℕ) (p : Prog ω.Call ω.Reply (Bytes × S.Γ.Sig)) :
    (mean (lawWith (ω.top C ks (drawn pk l) (fresh _ _) (fresh _ _) (some j) pk) p (ω.start, fun _ => none, fun _ => none))
      fun r => same C pk Λ j (r.1, r.2.1)) ≤
    mean (lawWith (ω.top C ks (drawn pk l) (fresh _ _) (fresh _ _) (some j) pk) p (ω.start, fun _ => none, fun _ => none))
      fun r => .ofReal ε * other C pk Λ j (r.1, r.2.1) + .ofReal (factor ε) * twice C pk l Λ j (r.1, r.2.1) := by
  let H := ω.top C ks (drawn pk l) (fresh _ _ : Blocks F (BlockTable F)) (fresh _ _) (some j) pk
  let φ' : (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞ := fun r => .ofReal ε * other C pk Λ j r + .ofReal (factor ε) * twice C pk l Λ j r
  have := two_phase (fun s : ω.St (BlockTable F) => ω.Pre C pk j s ∧ s.2.2 = fun _ => none) (.pure ()) (fun _ => H) (.pure ())
    (fun _ => H) (fun _ r => same C pk Λ j (r.1, r.2.1)) (fun _ r => φ' (r.1, r.2.1)) (fun x s hs => ?_)
    (fun a s hs => by simp [same, ind_neg, hs.1.no_event a]) p ⟨ω.pre_start C pk j _, rfl⟩
  · simpa using this
  by_cases hn : ω.Numbers pk j x s.1
  swap
  · refine .inl ⟨_, fun _ => rfl, fun _ => rfl, fun r hr => ?_⟩
    simp only [H] at hr
    rw [ω.quiet_eq C ks _ pk hs.1 hn] at hr
    refine ⟨ω.quiet_pre C ks _ pk hs.1 hn r hr, ?_⟩
    rcases x with ⟨msg, B⟩ | x
    · by_cases h : ω.formed msg ∧ ω.Names B
      · obtain ⟨d, -, -, ⟨-, -, e⟩ | ⟨-, a, ha, b, hb, -, e⟩⟩ := ω.top_out_support C ks _ _ _ _ pk h s r hr
        · exact e.trans hs.2
        · rw [ω.blocks_off _ (by simp)] at hb
          obtain ⟨a', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
          rw [e, (PMF.mem_support_pure_iff _ _).1 hb]; exact hs.2
      · rw [top_refuse _ _ _ _ _ _ _ _ h] at hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs.2
    · by_cases h : ω.Gives C x
      · rw [top_token _ _ _ _ _ _ _ _ h] at hr
        obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact hs.2
      · rw [top_deny _ _ _ _ _ _ _ _ h] at hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs.2
  refine .inr fun k => ?_
  obtain ⟨msg, B, rfl, h, e, hc⟩ := hn
  obtain ⟨bk, T, t⟩ := s
  obtain ⟨hs, rfl⟩ := hs
  dsimp only at e hc
  subst hc
  have p2 : some bk.count = some (num bk (S.rep pk msg)) := by simp [num, e]
  simp only [mean_pure, lawWith, mean_bind, H]
  rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h]
  simp only [e, drawn, mean_map, ω.blocksOf_pos p2]
  refine mean_mono _ fun d _ => ?_
  set mu := S.rep pk msg
  let V : (Fin 3309 → F) → ((Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞) → ℝ≥0∞ := fun x φ =>
    mean (lawWith (ω.top C ks (drawn pk l) (noBlocks (τ := Unit)) (fresh _ _) (some bk.count) pk) (k (some (x, d.1.2)))
      (bk.record mu msg none x, d.2, ())) fun r => φ (r.1, r.2.1)
  have post : ∀ a x, Post bk.count mu (bk.record mu msg a x) := fun a x => post_enter hs.sound h e a x
  have kept : ∀ a x, (bk.record mu msg a x).kept mu = some ⟨bk.count, msg, a, x⟩ := fun a x => by simp [Book.record]
  have fr : ∀ g : (Fin 25 → Fin 136 → F) → ℝ≥0∞, (mean (lawWith (fresh _ _) (each 25 fun t => call (R := fun _ => Fin 136 → F) (mu, t))
      (fun _ => none : BlockTable F)) fun r => g r.1) = mean (unif _) g := fun g =>
    each_empty (fun i j e => (Prod.ext_iff.1 e).2) _ (fun _ => rfl) g
  let one : Option S.Γ.Sig → (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞ := fun a r => ind (Event Λ C pk bk.count r) * ind (a = some r.1.2)
  let two : Option S.Γ.Sig → (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞ := fun a r =>
    .ofReal ε * (ind (Event Λ C pk bk.count r) * ind (¬ a = some r.1.2)) + .ofReal (factor ε) * twice C pk l Λ bk.count r
  calc _ ≤ mean (l mu) fun a => mean (unif (Fin 25 → Fin 136 → F)) fun u => V (ω.encode a + pad u) (one a) := by
        refine mean_mono _ fun a _ => ?_
        rw [← fr]
        refine mean_mono _ fun b _ => ?_
        refine (ω.blind_le C ks pk l _ _ noBlocks a none (φ' := one a) (fun out bk' hp hk => ?_) _ (post _ _) (kept _ _) _ _ ()).trans_eq
          (by rw [enter_swap])
        simp only [same, one, event_swap Λ hk, ← ind_and]
        exact ind_mono fun ⟨e, hh⟩ => ⟨e, (holds_iff Λ hp hk e).1 hh⟩
    _ = mean (unif (Fin 25 → Fin 136 → F)) fun u => V (pad u) fun r => mean (l mu) fun a => one a r := by
        simp only [fun a => pad_shift (ω.encode a) fun x => V x (one a)]
        rw [mean_comm]; exact congrArg _ (funext fun u => mean_comm _ _ _)
    _ ≤ mean (unif (Fin 25 → Fin 136 → F)) fun u => V (pad u) fun r => mean (l mu) fun a => two a r := by
        refine mean_mono _ fun u _ => mean_mono _ fun r hr => ?_
        have hp : Post bk.count mu r.2.1 := lawWith_inv (Inv := fun s : ω.St Unit => Post bk.count mu s.1)
          (fun x s hs r hr => (ω.top_move C ks _ _ _ _ pk x s r hr).post hs) _ (post _ _) r hr
        simp only [one, two, mean_add, mean_mul, mean_const, twice]
        by_cases ev : Event Λ C pk bk.count (r.1, r.2.1)
        · rw [ind_pos ev, one_mul, one_mul, one_mul, hp.event_mu (r := (r.1, r.2.1)) ev]; exact hit_le _ _ hε
        · simp [ind_neg ev]
    _ = mean (l mu) fun a => mean (unif (Fin 25 → Fin 136 → F)) fun u => V (ω.encode a + pad u) (two a) := by
        simp only [fun a => pad_shift (ω.encode a) fun x => V x (two a)]
        rw [mean_comm (l mu)]; exact congrArg _ (funext fun u => (mean_comm _ _ _).symm)
    _ ≤ _ := by
        refine mean_mono _ fun a _ => ?_
        rw [← fr]
        refine mean_mono _ fun b _ => ?_
        refine (ω.blind_le C ks pk l _ noBlocks _ none a (φ' := φ') (fun out bk' hp hk => ?_) _ (post _ _) (kept _ _) _ () _).trans_eq
          (by rw [enter_swap])
        have hp' := post_swap hp hk a
        have hk' : (bk'.swap mu ⟨bk.count, msg, a, ω.encode a + pad b.1⟩).kept mu = some ⟨bk.count, msg, a, ω.encode a + pad b.1⟩ := by
          simp [Book.swap]
        simp only [two, φ', other, twice, event_swap Λ hk, ← ind_and]
        refine add_le_add (mul_le_mul_right (ind_mono fun ⟨e, hh⟩ => ⟨e, fun h' => hh ?_⟩) _) le_rfl
        exact (holds_iff Λ hp' hk' ((event_swap Λ hk a).2 e)).1 h'
end Wrap

end LowerBounds.Generic.Dispersed
