import LargeRobust.Proof.Late
import LargeRobust.Proof.Keeps
import LargeFew.Proof.Ideal.Ruled
import Common.Tools.Coupled

/-! # The adapter on the vault for large groups is the true vault, for code that keeps the rules -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item KeyTest)
open LargeTables (Profile Listing Long Kit statistic)
open LargeTables.Signer.Ruled (withHash look_mem lookUp_eq)
open OutsideTables (After Runs)
open scoped ENNReal
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {key : Key} {α σ τ : Type}
attribute [local irreducible] statistic MoulinTables.pickAt LargeTables.index

theorem sim {h : (x : Bytes ⊕ Ask W) → σ → PMF (Two (fun _ => Out) Ask.Reply x × σ)} {h' : (x : Bytes ⊕ Ask W) → τ → PMF (Two (fun _ => Out) Ask.Reply x × τ)}
    (Rel : Used W → σ → τ → Prop) (a : ∀ z s, h (.inl z) s = .pure (H z, s)) (b : ∀ z t, h' (.inl z) t = .pure (H z, t))
    (step : ∀ x u s t, u.Tidy (H := H) (k := key.pub) → Rel u s t → u.Allows Q H key.pub x →
      Coupled (fun r r' => r.1 = r'.1 ∧ ∃ u', u.Gives key.pub x r.1 u' ∧ Rel u' r.2 r'.2) 1 0 (h (.inr x) s) (h' (.inr x) t))
    {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) {Φ} {c : Code W α} {u s t} (r : Runs (ruled W Q H key.pub) Φ c u) (td : u.Tidy (H := H) (k := key.pub)) (rel : Rel u s t) :
    mean (lawWith h c s) (φ ·.1) ≤ mean (lawWith h' c t) (φ ·.1) := by
  induction c generalizing u s t with
  | ret x => simp only [lawWith, mean_pure, le_refl]
  | draw q k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun y _ => ih y (r y) td rel
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with x | x
    · rw [a, b, mean_pure, mean_pure]; exact ih _ r td rel
    · have := step x u s t td rel r.1 (fun y => mean (lawWith h (k y.1) y.2) (φ ·.1)) (fun y => mean (lawWith h' (k y.1) y.2) (φ ·.1))
        (fun _ => mean_le _ fun _ _ => one _) fun y y' ⟨e, u', g, z⟩ => e ▸ ih _ (r.2 _ _ g) (td.next r.1 g) z
      rwa [one_mul, add_zero] at this
theorem coupled_of {β γ : Type} {Rel : β → γ → Prop} {l : PMF β} {l' : PMF γ} (h : ∀ F F', (∀ a b, Rel a b → F a ≤ F' b) → mean l F ≤ mean l' F') : Coupled Rel 1 0 l l' :=
  fun F F' _ e => by rw [one_mul, add_zero]; exact h F F' e
theorem coupled_left {β γ : Type} {Rel Rel' : β → γ → Prop} {l : PMF β} {l' : PMF γ} (c : Coupled Rel 1 0 l l') (h : ∀ a ∈ l.support, ∀ b, Rel a b → Rel' a b) :
    Coupled Rel' 1 0 l l' := fun F F' h1 hF => by
  rw [mean_congr _ (g' := fun a => if a ∈ l.support then F a else 0) fun a ha => (if_pos ha).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le, hF a b (h a e b r), zero_le]
/-- The cells hold the kits and coins of a vault, where they can still be read. -/
structure Celled (u : Used W) (m : Item → Cell W) (B : LargeTables.Vault p) : Prop where
  kits : ∀ κ, .kit κ ∈ u.made → (∀ z ∈ u.values κ, z.2.2.2 = true) → (m (.kit κ)).1 = B.kits κ
  coins : ∀ n, .coin n ∈ u.made → u.coins n = none → (m (.coin n)).2.2 = B.coins n
namespace Celled
variable {u u' : Used W} {m : Item → Cell W} {B B' : LargeTables.Vault p} (h : Celled u m B)
include h
theorem same (a : ∀ κ, .kit κ ∈ u'.made → .kit κ ∈ u.made) (a' : ∀ κ, .coin κ ∈ u'.made → .coin κ ∈ u.made) (b : u'.values = u.values) (c : u'.coins = u.coins)
    (d : B'.kits = B.kits) (e : B'.coins = B.coins) {y : Item} : Celled u' (update m y (m y)) B' := by
  rw [update_eq_self]; exact ⟨fun κ z => b ▸ d ▸ h.kits κ (a κ z), fun n z => c ▸ e ▸ h.coins n (a' n z)⟩
theorem kit {κ} (c : Cell W) : Celled { u with made := insert (.kit κ) u.made } (update m (.kit κ) c) { B with kits := update B.kits κ c.1 } :=
  ⟨fun κ' a b => by by_cases e : κ' = κ; exacts [by simp [e], by simpa [e] using h.kits κ' (by simpa [e] using a) b],
    fun n a b => by simpa using h.coins n (by simpa using a) b⟩
theorem coin {n} (c : Cell W) : Celled { u with made := insert (.coin n) u.made } (update m (.coin n) c) { B with coins := update B.coins n c.2.2 } :=
  ⟨fun n a b => by simpa using h.kits n (by simpa using a) b,
    fun n' a b => by by_cases e : n' = n; exacts [by simp [e], by simpa [e] using h.coins n' (by simpa [e] using a) b]⟩
theorem shown {n t c} (a : u'.made = u.made) (b : u'.values = u.values) (d : u'.coins = update u.coins n (some t)) : Celled u' (update m (.coin n) c) B :=
  ⟨fun κ x y => by simpa using h.kits κ (a ▸ x) (b ▸ y), fun n' x y => by
    have e : n' ≠ n := by rintro rfl; simp [d] at y
    simpa [e] using h.coins n' (a ▸ x) (by simpa [d, e] using y)⟩
theorem valued {a κ c y d} (e : u.values κ = none) : Celled (u.valued a κ c y d) (update m (.kit κ) (if d then ((m (.kit κ)).1, 0, default) else blank)) B :=
  ⟨fun κ' x z => by
    by_cases w : κ' = κ
    · subst w; obtain rfl : d = true := z (a, c, y, d) (by simp [Used.valued, e])
      simpa using h.kits κ' x (by simp [e])
    · simpa [w] using h.kits κ' x (by simpa [Used.valued, w] using z), fun n x z => by simpa using h.coins n x z⟩
theorem live (td : u.Tidy (H := H) (k := key.pub)) {a κ c D} (l : u.Live H key.pub a κ c D) : (m (.kit κ)).1 = B.kits κ :=
  h.kits κ (l.made td).2 (let ⟨_, _, _, _, _, _, e, _⟩ := l; fun _ z => by cases e.symm.trans z; rfl)
end Celled

variable (H key) in
structure First (u : Used W) (V : Vault W) (s : Pub W × (Item → Cell W)) : Prop where
  (now : s.1.1 = u) (agrees : Agrees H key u V) (nonces : s.1.2.nonces = V.base.nonces) (masks : s.1.2.masks = V.base.masks) (celled : Celled u s.2 V.base)
  fill : ∀ κ, .kit κ ∈ u.made → u.values κ = none → (s.2 (.kit κ)).2.1 = V.fill κ
theorem Used.Gives.unique {u u₁ u₂ : Used W} {k x r} (a : u.Gives k x r u₁) (b : u.Gives k x r u₂) (hx : ∀ a κ c D, x ≠ .bit a κ c D) : u₁ = u₂ := by
  cases x <;> first | exact (hx _ _ _ _ rfl).elim | exact a.2.trans b.2.symm | exact a.trans b.symm
theorem first_step (x : Ask W) (u V s) (td : u.Tidy (H := H) (k := key.pub)) (h : First H key u V s) (al : u.Allows Q H key.pub x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ u', u.Gives key.pub x r.1 u' ∧ First H key u' r.2 r'.2) 1 0 (Vault.answer key x V) (eager Q H key false x s) := by
  obtain ⟨⟨_, b⟩, m⟩ := s
  obtain ⟨rfl, ag, hn, hm, hc, hf⟩ := h
  dsimp only at al td ag hn hm hc hf
  rename_i u
  have jd {a κ c D} (l : u.Live H key.pub a κ c D) : judged key (u, b) (m (.kit κ)).1 a c D = judge key (V.base.kits κ) (V.base.masks a) c D := by
    rw [judged, hc.live td l, hm]
    rcases e : u.verdicts a with _ | z; exacts [rfl, ag.verdicts a z κ c D e l]
  refine coupled_left (Rel := fun r r' => r.1 = r'.1 ∧ u.Gives key.pub x r.1 r'.2.1.1 ∧ (Agrees H key r'.2.1.1 r.2 → First H key r'.2.1.1 r.2 r'.2) ∧
    ∀ a κ c D, x = .bit a κ c D → Agrees H key r'.2.1.1 r.2) (coupled_of fun F F' e => ?_) fun r hr r' ⟨e₁, e₂, e₃, e₄⟩ => ⟨e₁, _, e₂, e₃ ?_⟩
  swap
  · by_cases w : ∃ a κ c D, x = .bit a κ c D
    · obtain ⟨a, κ, c, D, w⟩ := w; exact e₄ a κ c D w
    · obtain ⟨u', g, a⟩ := ag.step td al r hr
      exact g.unique e₂ (fun a κ c D z => w ⟨a, κ, c, D, z⟩) ▸ a
  have keep {u' : Used W} {V' : Vault W} {b' y} (a : ∀ κ, .kit κ ∈ u'.made → .kit κ ∈ u.made) (a' : ∀ κ, .coin κ ∈ u'.made → .coin κ ∈ u.made) (c₁ : u'.values = u.values)
      (c₂ : u'.coins = u.coins) (d₁ : V'.base.kits = V.base.kits) (d₂ : V'.base.coins = V.base.coins) (d₃ : V'.fill = V.fill) (n₁ : b'.nonces = V'.base.nonces)
      (n₂ : b'.masks = V'.base.masks) (z : Agrees H key u' V') : First H key u' V' ((u', b'), update m y (m y)) :=
    ⟨rfl, z, n₁, n₂, hc.same a a' c₁ c₂ d₁ d₂, fun κ x w => by rw [update_eq_self, d₃]; exact hf κ (a κ x) (c₁ ▸ w)⟩
  rw [eager, guardedCell, if_pos al]
  cases x <;> simp only [Vault.answer, Vault.below, LargeTables.Vault.answer, onCell, plain, Ask.cell, mean_bind', mean_pure', PMF.monad_map_eq_map, mean_map, mean_pure,
    lookUp_eq, Bool.false_eq_true, if_false]
  case key => exact e _ _ ⟨rfl, ⟨by dsimp only; split_ifs <;> simp, rfl⟩, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case nonce a => exact mean_mono _ fun x _ => mean_mono _ fun μ _ => e _ _ ⟨rfl, rfl, keep (by simp) (by simp) rfl rfl rfl rfl rfl (by simp [hn]) (by simp [hm]), nofun⟩
  case kit κ =>
    simp only [cells, mean_bind, mean_map]; rw [mean_comm]
    refine mean_mono _ fun K _ => mean_mono _ fun y _ => (mean_const ..).ge.trans (mean_mono _ fun t _ => e _ _ ⟨rfl, rfl, fun z => ⟨rfl, z, hn, hm, hc.kit (K, y, t), fun κ' x w => ?_⟩, nofun⟩)
    by_cases v : κ' = κ; exacts [by simp [v], by simpa [v] using hf κ' (by simpa [v] using x) w]
  case coin n =>
    simp only [cells, mean_bind, mean_map]
    exact (mean_const ..).ge.trans (mean_mono _ fun K _ => (mean_const ..).ge.trans (mean_mono _ fun y _ => mean_mono _ fun t _ =>
      e _ _ ⟨rfl, rfl, fun z => ⟨rfl, z, hn, hm, hc.coin (K, y, t), fun κ' x w => by simpa using hf κ' (by simpa using x) w⟩, nofun⟩))
  case commit => rw [hn, hm]; exact mean_mono _ fun _ _ => e _ _ ⟨rfl, rfl, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case plus => rw [← ag.shifts]; exact mean_mono _ fun _ w => e _ _ ⟨rfl, ⟨look_mem w, rfl⟩, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case complete l =>
    have t : (u.coins l.coin).getD (m (.coin l.coin)).2.2 = V.base.coins l.coin := by
      rcases w : u.coins l.coin with _ | t; exacts [hc.coins _ (al.2.2.1 _ (coin_mem l)) w, (ag.coins _ t w).symm]
    rw [t]; exact e _ _ ⟨rfl, ⟨ag.coins _, rfl⟩, fun z => ⟨rfl, z, hn, hm, hc.shown rfl rfl rfl, fun κ x w => by simpa using hf κ x w⟩, nofun⟩
  case toss n =>
    have t : (u.coins n).elim (PMF.pure (m (.coin n)).2.2) PMF.pure = PMF.pure (V.base.coins n) := by
      rcases w : u.coins n with _ | t; exacts [congrArg PMF.pure (hc.coins _ al w), congrArg PMF.pure (ag.coins _ t w).symm]
    rw [t, mean_pure]; exact e _ _ ⟨rfl, ⟨ag.coins _, rfl⟩, fun z => ⟨rfl, z, hn, hm, hc.shown rfl rfl rfl, fun κ x w => by simpa using hf κ x w⟩, nofun⟩
  case number a κ c d =>
    rcases w : u.values κ with _ | z
    · simp only [Option.elim, mean_map, mean_pure, Bool.not_false, Bool.or_true, if_true, hn, hc.kits κ al.2.1 (by simp [w]), hf κ al.2.1 w]
      refine e _ _ ⟨rfl, ⟨by simp [w], rfl⟩, fun z => ⟨rfl, z, hn, hm, hc.kits κ al.2.1 (by simp [w]) ▸ hc.valued w, fun κ' x v => ?_⟩, nofun⟩
      have ne : κ' ≠ κ := by rintro rfl; simp [Used.valued] at v
      simpa [ne] using hf κ' x (by simpa [Used.valued, ne] using v)
    · have v : V.value key a κ c = z.2.2.1 := by rw [← ag.values κ z w, (al.2.2.1 z w).1, (al.2.2.1 z w).2]
      rw [Option.elim, mean_pure]
      exact e _ _ ⟨v, ⟨fun _ y => by cases w.symm.trans y; exact v, (valued_same w).symm⟩, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case verdict a κ c D =>
    rw [jd al]; exact e _ _ ⟨rfl, ⟨fun z w => (ag.verdicts a z κ c D w al).symm, rfl⟩, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case bit a κ c D =>
    rw [jd al]
    have t : V.Bit κ D ↔ judge key (V.base.kits κ) (V.base.masks a) c D ≠ none := by rw [judge_ne, Vault.Bit, passes_cell]
    refine e _ _ ⟨propext t, ⟨_, fun z w => (ag.verdicts a z κ c D w al).symm, t, rfl⟩, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, fun _ _ _ _ _ => ?_⟩
    obtain ⟨u', g, z⟩ := ag.step (Q := Q) (x := .verdict a κ c D) td al (judge key (V.base.kits κ) (V.base.masks a) c D, V) (by
      simp only [Vault.answer, Vault.below, LargeTables.Vault.answer, map_pure]; exact (PMF.mem_support_pure_iff ..).2 rfl)
    exact g.2 ▸ z
  case response a c =>
    obtain ⟨κ, D, z, l, w⟩ := al
    have := ag.verdicts a _ κ c D w l
    rw [judge] at this; split_ifs at this
    exact e _ _ ⟨by rw [w, this]; rfl, rfl, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case onP j a κ c G P =>
    obtain ⟨y, d, w⟩ := al
    have v : V.value key a κ c = y := ag.values κ _ w
    exact e _ _ ⟨by rw [w, v]; rfl, ⟨fun z t => by cases w.symm.trans t; rw [v], rfl⟩, keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩
  case onB j a κ D G R =>
    obtain ⟨⟨c, l⟩, w⟩ := al
    obtain ⟨z, w⟩ := Option.ne_none_iff_exists'.1 w
    have t : V.Bit κ D ↔ z ≠ none := by rw [ag.verdicts a z κ c D w l, judge_ne, Vault.Bit, passes_cell]
    exact e _ _ ⟨by simp only [w, t, Option.join_some], ⟨fun z' y => by cases w.symm.trans y; simp only [t], rfl⟩,
      keep (fun _ => id) (fun _ => id) rfl rfl rfl rfl rfl hn hm, nofun⟩

variable (key) in
structure Second (u : Used W) (s : Pub W × (Item → Cell W)) (t : Link W × LargeTables.Vault p) : Prop where
  (now : s.1.1 = u) (holds : Holds u t.1) (nonces : s.1.2.nonces = t.2.nonces) (masks : s.1.2.masks = t.2.masks) (shifts : u.shifts = t.2.shifts) (celled : Celled u s.2 t.2)
  numbers : ∀ κ a c y, u.values κ = some (a, c, y, true) → .attempt a ∈ u.made
theorem second_step (x : Ask W) (u s t) (td : u.Tidy (H := H) (k := key.pub)) (h : Second u s t) (al : u.Allows Q H key.pub x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ u', u.Gives key.pub x r.1 u' ∧ Second u' r.2 r'.2) 1 0 (eager Q H key true x s)
      (under (withHash H (LargeTables.Vault.answer key)) adapt (.inr x) t) := by
  obtain ⟨⟨_, b⟩, m⟩ := s; obtain ⟨t, V⟩ := t
  obtain ⟨rfl, ht, hn, hm, hs, hc, -⟩ := h
  dsimp only at al td ht hn hm hs hc
  rename_i u
  refine coupled_of fun F F' e => ?_
  have go {r r' u' b' m' t' V'} (e₁ : r = r') (g : u.Gives key.pub x r u') (a : Holds u' t') (n₁ : b'.nonces = V'.nonces) (n₂ : b'.masks = V'.masks)
      (n₃ : u'.shifts = V'.shifts) (c : Celled u' m' V') : F (r, (u', b'), m') ≤ F' (r', t', V') :=
    e _ _ ⟨e₁, u', g, rfl, a, n₁, n₂, n₃, c, fun κ _ _ _ z => ((td.next al g).values κ _ z).1⟩
  have jd {a κ c D} (l : u.Live H key.pub a κ c D) (ψ : (Option (Vec 5 Fq) × Link W) × LargeTables.Vault p → ℝ≥0∞) :
      ∃ t', Holds (u.judged a (judged key (u, b) (m (.kit κ)).1 a c D)) t' ∧
        mean (lawWith (withHash H (LargeTables.Vault.answer key)) (t.verdict a κ c D) V) ψ = ψ ((judged key (u, b) (m (.kit κ)).1 a c D, t'), V) := by
    rw [Link.verdict, judged, hc.live td l, hm, ht.verdicts]
    rcases w : u.verdicts a with _ | z
    · exact ⟨{ t with verdicts := update u.verdicts a (some (judge key (V.kits κ) (V.masks a) c D)) }, ⟨ht.coins, ht.values, rfl⟩, by simp only [Option.elim, mean_lawWith_map, LargeTables.vault, lawWith_call, withHash, LargeTables.Vault.answer, mean_pure']; rfl⟩
    · exact ⟨t, (judged_old w).symm ▸ ht, mean_pure ..⟩
  rw [eager, guardedCell, if_pos al, under]
  cases x <;> simp only [adapt, onCell, plain, Ask.cell, mean_map, mean_pure, mean_lawWith_map, mean_lawWith_pure, LargeTables.vault, lawWith_call, withHash,
    LargeTables.Vault.answer, mean_bind', mean_pure', PMF.monad_map_eq_map, lookUp_eq, if_true]
  case key => exact go rfl ⟨by split_ifs <;> simp, rfl⟩ ht hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
  case nonce a => exact mean_mono _ fun x _ => mean_mono _ fun μ _ => go rfl rfl { ht with } (by simp [hn]) (by simp [hm]) hs (by refine hc.same (by simp) (by simp) ?_ ?_ ?_ ?_ <;> rfl)
  case kit κ =>
    simp only [cells, mean_bind, mean_map]
    exact mean_mono _ fun K _ => mean_le _ fun y _ => mean_le _ fun z _ => go rfl rfl { ht with } hn hm hs (hc.kit (K, y, z))
  case coin n =>
    simp only [cells, mean_bind, mean_map]
    exact mean_le _ fun K _ => mean_le _ fun y _ => mean_mono _ fun z _ => go rfl rfl { ht with } hn hm hs (hc.coin (K, y, z))
  case commit => rw [hn, hm]; exact mean_mono _ fun _ _ => go rfl rfl { ht with } hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
  case plus => rw [← hs]; exact mean_mono _ fun _ w => go rfl ⟨look_mem w, rfl⟩ { ht with } hn hm rfl (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
  case complete l =>
    rw [ht.coins]
    rcases w : u.coins l.coin with _ | y
    · simp only [Option.elim, mean_lawWith_map, lawWith_call, withHash, LargeTables.Vault.answer, mean_pure', Option.getD_none, hc.coins _ (al.2.2.1 _ (coin_mem l)) w]
      exact go rfl ⟨by simp [w], rfl⟩ ⟨rfl, ht.values, ht.verdicts⟩ hn hm hs (hc.shown rfl rfl rfl)
    · simp only [Option.elim, mean_lawWith_pure]
      exact go rfl ⟨fun _ z => Option.some.inj (w.symm.trans z), rfl⟩ ⟨by rw [ht.coins, Used.completed, Option.getD_some, ← w, update_eq_self], ht.values, ht.verdicts⟩ hn hm hs
        (hc.shown rfl rfl rfl)
  case toss n =>
    rw [ht.coins]
    rcases w : u.coins n with _ | y
    · simp only [Option.elim, mean_lawWith_map, mean_lawWith_sample]
      exact mean_mono _ fun _ _ => go rfl ⟨by simp [w], rfl⟩ ⟨rfl, ht.values, ht.verdicts⟩ hn hm hs (hc.shown rfl rfl rfl)
    · simp only [Option.elim, mean_pure, mean_lawWith_pure]
      exact go rfl ⟨fun _ z => Option.some.inj (w.symm.trans z), rfl⟩ ((tossed_old w).symm ▸ ht) hn hm hs (hc.shown rfl rfl rfl)
  case number a κ c d =>
    rw [show t.values κ = _ from congrFun ht.values κ]
    rcases w : u.values κ with _ | z
    · simp only [Option.map_none, Option.elim, mean_map, mean_lawWith_sample_seq]
      refine mean_mono _ fun y _ => ?_
      cases d
      · simp only [Bool.false_eq_true, if_false, pure_bind, mean_lawWith_pure, Bool.not_true, Bool.or_false]
        exact go rfl ⟨by simp [w], rfl⟩ (ht.valued w) hn hm hs (hc.valued (d := false) w)
      · simp only [if_true, mean_lawWith_seq, mean_lawWith_map, lawWith_call, withHash, LargeTables.Vault.answer, mean_pure', mean_lawWith_pure, Bool.true_or, hn,
          ← hc.kits κ al.2.1 (by simp [w])]
        exact go rfl ⟨by simp [w], rfl⟩ (ht.valued w) hn hm hs (hc.valued w)
    · simp only [Option.map_some, Option.elim, mean_pure, mean_lawWith_pure]
      exact go rfl ⟨fun _ y => by cases w.symm.trans y; rfl, (valued_same w).symm⟩ ht hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
  case verdict a κ c D =>
    obtain ⟨t', x, y⟩ := jd al fun r => F' (r.1.1, r.1.2, r.2)
    exact (go rfl ⟨judged_old' (s := (u, b)), rfl⟩ x hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)).trans_eq y.symm
  case bit a κ c D =>
    obtain ⟨t', x, y⟩ := jd al fun r => F' (r.1.1 ≠ none, r.1.2, r.2)
    exact (go rfl ⟨_, judged_old' (s := (u, b)), .rfl, rfl⟩ x hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)).trans_eq y.symm
  case response => exact go (by rw [ht.verdicts]) rfl ht hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
  case onP => exact go (by rw [ht.values]) ⟨fun z y => by simp only [show _ = some z from y]; rfl, rfl⟩ ht hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
  case onB => exact go (by rw [ht.verdicts]) ⟨fun z y => by simp only [show _ = some z from y]; rfl, rfl⟩ ht hn hm hs (by refine hc.same ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact fun _ => id)
theorem adapt_le (ok : W.Ok) {Φ} {c : Code W α} (r : Runs (ruled W Q H key.pub) Φ c {}) {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) :
    mean (lawWith (withHash H (Vault.answer key)) c {}) (φ ·.1) ≤ mean (lawWith (withHash H (LargeTables.Vault.answer key)) (c.serve adapt {}) {}) (φ ·.1.1) := by
  refine (sim (h' := withHash H (eager Q H key false)) (First H key) (fun _ _ => rfl) (fun _ _ => rfl) first_step one r .first (t := (({}, {}), fun _ => blank))
    ⟨rfl, .first, rfl, rfl, ⟨nofun, nofun⟩, nofun⟩).trans ((eager_eq ok.one c φ).trans_le ?_)
  rw [mean_lawWith_serve]
  exact sim (h := withHash H (eager Q H key true)) Second (fun _ _ => rfl)
    (fun _ _ => by simp only [under, adapt, LargeTables.hash, lawWith_map, lawWith_call, withHash, PMF.pure_map]) second_step one r .first
    ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ⟨nofun, nofun⟩, nofun⟩
/-- **The game is the game of the adapted program.** -/
theorem game_le (ok : Bounded W C C') (A : Adversary W (Bytes × Sig)) : Pr (game C C' Q A) ≤ Pr (LargeFew.flagged (adapted C C' Q A)) := by
  have z := Whole.lift (fun _ : Bytes => unif Out) (game C C' Q A) (LargeFew.flagged (adapted C C' Q A)) (pure False) (pure False) 1 0 fun g => by
    rw [one_mul, LargeFew.Ideal.fixed_flagged]
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
    simp only [game, fixed_bind, fixed_sample, bind_true, MoulinCores.Hash.fixed_served, keeper_fixed,
      fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl), PMF.pure_bind, fixed_pure, pure_true, adapted, mean_lawWith_map]
    exact mean_mono _ fun key _ => adapt_le ok.ok (around_ruled ok A)
      (φ := fun r => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)) fun _ => ind_le_one _
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at z
  simp only [← law_eq_lazy] at z
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) z

end LargeRobust
