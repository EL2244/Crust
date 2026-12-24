import Glaze.Game.Proof.RimeKeys.RunsFrame
import Glaze.Game.Proof.RimeKeys.SimulatedBase
import Glaze.Game.Proof.Generated.Runs
/-! # Rime's key generation: the honest run, and the controls -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Generated (PairKeys begun₃ begun shift)
namespace Runs
open Generated.Runs (Sat Via base sat_pure sat_map sat_bind sat_true anyOf_eq le_of_not)
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {runs : Party Γ.ρ → ℕ} {Qa Qs Qr p : ℕ} {z : Outer Γ tests hides u} {r : Turn Γ tests hides}
  {salt : Dig} {a : Rho × Mat} {d : Party Γ.ρ → Samples}

theorem two_le {ρ : Row} (row : ρ ∈ rows) : 2 ≤ ρ.N := (by decide : ∀ ρ ∈ rows, 2 ≤ ρ.N) ρ row
theorem process_zero : process 0 = 0 := by simp [process]
theorem process_pair (p k : ℕ) : process (Nat.pair p k) = p := by simp [process]
/-- Recover loads nothing at a party whose samples miss the listed image. -/
theorem last_none {st l} {X : Data Γ.ρ} (tied : Tied st z.1) (log : Logged z.1.log) (new : (full st z.1 l).2.2 = fun _ => none)
    (miss : ((full st z.1 l).2.1 X).bind (X.load (tests (process (Nat.pair p 1))) l) = none) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone (Nat.pair p 1) (.inl (.other X)) st) z fun r y => (full r.2 y.1 l).2.2 = fun _ => none := by
  refine (round (· = 9) (fun i _ q _ => i = l → q.2.2 = fun _ => none) tied (lets_other log).1 (lets_other log).2 (fun _ => only_other)
    (fun _ _ _ _ _ _ _ _ => id) fun i bad w g _ => ?_).mono fun _ _ c => c.2 l rfl
  by_cases c : i = l
  swap; · exact sat_true.mono fun _ _ _ e => (c e).elim
  subst c
  refine sat_turn (P := fun _ _ q _ => i = i → q.2 = fun _ => none) (does_bind (does_checks ?_))
  dsimp only
  split
  · refine does_bind (does_op ?_)
    rw [operate₇, miss]
    exact sat_pure.2 (sat_pure.2 fun _ => new)
  · exact sat_pure.2 fun _ => new
/-- All parties found pieces, opened their pads and signed the data. -/
theorem sat_signed {es : Entries Γ.ρ → Entries Γ.ρ} {G : Party Γ.ρ → Prop} (h : Hidden bad salt a d r z) (all : ∀ i, piece (tests (process 0)) (d i) ≠ none)
    (same : ∀ e i, G i → es e i = e i) (digest : ∀ e i, (es e i).digest = (e i).digest) {β} {f : Turn Γ tests hides → Net Γ tests hides β} {P}
    (op : Held₇ Γ tests hides → Entries Γ.ρ → Entries Γ.ρ) (hop : ∀ (sec : Party Γ.ρ → Secrets) (e : Entries Γ.ρ), (∀ i, ((full r.2 z.1 i).1 0).2 = sec i) →
      (∀ i, G i → (e i).bytes = (sec i).op) → (∀ i, (op r.2 e i).bytes = (sec i).op) ∧ ∀ i, G i → op r.2 e i = e i)
    (ok : ∀ (X : Data Γ.ρ) r' z', X.salt = salt → X.a = a → (∀ i, G i → X.images i = image a.2 ((piece (tests (process 0)) (d i)).getD 0)) →
      (¬ hides → X.images = fun i => (es (entries r.1) i).hidden) → Tied r'.2 z'.1 → Logged z'.1.log → z'.1.log.Corrupt = bad → z'.1.shared.keys = z.1.shared.keys →
      (∀ i, ∃ g, (G i → g) ∧ Ends i X g (d i) (r'.1 i) (full r'.2 z'.1 i).2 z'.around) → Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (f r') z' P) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next (es (entries r.1)))) r.2 >>= fun r₃ =>
      everyone 0 (.inr (.next (op r.2 (entries r₃.1)))) r₃.2 >>= f) z P := by
  obtain ⟨e₁, e₂, e₃, sec, at₃, holds, veiled⟩ := h
  obtain rfl : entries r.1 = e₃ := funext fun i => at₃.entry (all i)
  choose drawn pads table pre hid using fun i => veiled i (all i)
  refine (fourth_step at₃ _).bind fun r₃ z₃ ⟨e₄, at₄, k, ops⟩ => ?_
  obtain ⟨o₁, o₂⟩ := hop sec (entries r₃.1) (fun i => by rw [at₃.run i (all i)]) fun i g => by
    rw [at₄.entry ⟨all i, same _ i g⟩]; exact ops i ⟨all i, same _ i g⟩
  have img (i) (e : es (entries r.1) i = entries r.1 i) : (dataOf hides e₁ e₂ (es (entries r.1)) (op r.2 (entries r₃.1)) salt a pads).images i =
      image a.2 ((piece (tests (process 0)) (d i)).getD 0) := by simp only [dataOf, e, hid, add_sub_cancel_right]
  refine (fifth_step at₄ (holds.mono k) _ pads (fun l => ⟨o₁ l ▸ k _ _ (table l), (pre l).trans (digest _ l).symm⟩) fun i c => ?_).bind
    fun r₄ z₄ ⟨s, ends⟩ => ok _ r₄ z₄ rfl rfl (fun i g => img i (same _ i g)) (fun n => by simp only [dataOf, n, if_false, sub_zero]) s.tied
      (s.logged at₄.logged nofun) (s.corrupt.trans at₄.corrupt) ((s.grows.still (by simp)).trans (at₄.keys.trans at₃.keys.symm)) fun i =>
      ⟨_, fun g => ⟨⟨all i, same _ i g⟩, (o₂ i g).trans (at₄.entry ⟨all i, same _ i g⟩)⟩, drawn i ▸ ends i⟩
  obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 c.1
  rw [Data.load, img i c.2, drawn, e]
  simp [dataOf]
theorem signed_eq {X : Data Γ.ρ} {o : Party Γ.ρ → Said₇ Γ} (any : ∃ i, o i = .signed X) (one : ∀ i, o i = .quiet ∨ o i = .signed X) : signedData o = X := by
  rw [signedData, anyOf_eq (P := fun z => ∃ i, o i = .signed z) any fun x ⟨i, e⟩ => ?_, Option.getD_some]
  rcases one i with c | c <;> cases c.symm.trans e; rfl

/-- The states at the end, for the draws. -/
def result (tests : ℕ → Pair → Prop) (p : ℕ) (a : Rho × Mat) (x : Party Γ.ρ → Samples) (K : PairKeys Γ.ρ) : Option (Party Γ.ρ → (scheme₃ Γ).State) :=
  if ∀ i, ∃ s ∈ piece (tests 0) (x i), ∃ s' ∈ piece (tests p) (x i), image a.2 s' = image a.2 s then
    some (begun₃ (a, Pieces.deal fun i => piece (tests p) (x i), K) 0).2.1 else none
/-- Rounds 4, the certification and Recover. -/
def finish (p : ℕ) (r : Turn Γ tests hides) : Net Γ tests hides (Data Γ.ρ × Held₇ Γ tests hides) :=
  everyone 0 (.inr (.next (entries r.1))) r.2 >>= fun r₃ => everyone 0 (.inr (.next (entries r₃.1))) r₃.2 >>= fun r₄ =>
    (signedData r₄.1, ·.2) <$> everyone (Nat.pair p 1) (.inl (.other (signedData r₄.1))) r₄.2
theorem relay_eq : relay (Γ := Γ) (tests := tests) (hides := hides) p = fun x => relayed x.2 2 >>= finish p := funext fun x => by
  rw [relay, relayed, relayed, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; rfl
theorem sat_finish (sq : Square Γ) {r : Turn Γ tests True} {z : Outer Γ tests True u} (h : Hidden bad salt a d r z) :
    Sat (net H (model₇ Γ tests True runs Qa Qs Qr)) (finish p r) z fun y z' => ∀ K, ended p y.2 z'.1 = result tests p a d (filled salt z'.1.shared.keys K) := by
  by_cases all : ∀ i, piece (tests (process 0)) (d i) ≠ none
  swap
  · obtain ⟨l, hl⟩ := not_forall.1 all
    obtain ⟨e₁, e₂, e₃, sec, at₃, -⟩ := h
    refine (Dead.next (l := l) ⟨at₃.tied, at₃.logged, at₃.dead l hl, at₃.unsigned l⟩ _).bind fun _ _ c => (c.next _).bind fun _ _ c =>
      sat_map.2 (c.last.mono fun _ _ c K => ?_)
    rw [result, if_neg fun b => hl (by obtain ⟨s, e, -⟩ := b l; rw [process_zero, e]; nofun)]
    exact dif_neg fun ⟨_, x, m, _⟩ => c x (m l)
  refine sat_signed (es := id) (G := fun _ => True) h all (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ e => e) (fun _ _ _ c => ⟨fun i => c i trivial, fun _ _ => rfl⟩)
    fun X r₄ z₄ xs xa img _ tied log _ _ ends => sat_map.2 ?_
  choose g hg ends using ends
  have pass (i) := (ends i).pass (hg i trivial)
  obtain ⟨i₀⟩ : Nonempty (Party Γ.ρ) := ⟨⟨0, lt_of_lt_of_le (by norm_num) (two_le sq.1)⟩⟩
  rw [signed_eq ⟨i₀, (pass i₀).1⟩ fun i => (ends i).said]
  have load (i) : X.load (tests (process (Nat.pair p 1))) i (d i) = (piece (tests p) (d i)).filter
      (image a.2 · = image a.2 ((piece (tests 0) (d i)).getD 0)) := by rw [Data.load, process_pair, img i trivial, xa, process_zero]
  by_cases fit : ∀ i, ∃ s ∈ piece (tests 0) (d i), ∃ s' ∈ piece (tests p) (d i), image a.2 s' = image a.2 s
  · choose s₀ h₀ s hs e using fit
    refine (last_step (s := s) tied log (fun i => (pass i).2.2) (fun i => (pass i).2.1) (fun i => (ends i).loaded) fun i => ?_).mono fun y z₅ ⟨k, c⟩ K => ?_
    · rw [load, hs i, h₀ i]; simp [e i]
    rw [result, if_pos fun i => ⟨_, h₀ i, _, hs i, e i⟩]
    have st (i) : (full y.2 z₅.1 i).2.2 (X, p) = some ((begun₃ (a, Pieces.deal fun i => piece (tests p) (d i), filled salt z₅.1.shared.keys K) 0).2.1 i) := by
      obtain ⟨pair, b, keys⟩ := c i
      have dl : (Pieces.deal fun i => piece (tests p) (d i)) = dealOf s := congrArg dealOf (funext fun i => by beta_reduce; rw [hs i]; rfl)
      have sh : shift (dealOf s) 0 = dealOf s := by simp [shift, dealOf]
      have key : X.k = (a, image a.2 (dealOf s).secret) := by
        rw [Data.k, xa, Plant.Simulating.secret_dealOf sq.2.1, image_sum]
        exact congrArg _ (sum_congr rfl fun l _ => by rw [img l trivial, process_zero, h₀ l, e l]; rfl)
      have pr : pair = fun l => filled salt z₅.1.shared.keys K (min i l) (max i l) := funext fun l => by rw [filled, ← xs, keys l]; rfl
      rw [b, dl]
      simp only [Data.start, begun₃, begun, dealt, sh, key, Plant.Simulating.heldBy_single sq.2.1, pr]
    refine anyOf_eq ⟨X, fun l => k.signed l (pass l).2.2, st⟩ fun t ⟨x, m, b⟩ => funext fun i => ?_
    obtain rfl := (ends i).only x (k.unsigned (by simp) i x (m i))
    exact Option.some.inj ((b i).symm.trans (st i))
  · obtain ⟨l, hl⟩ := not_forall.1 fit
    refine (last_none (l := l) tied log (ends l).loaded ?_).mono fun y z₅ c K => ?_
    · rw [(pass l).2.1, Option.bind_some, load, Option.filter_eq_none_iff]
      obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 (process_zero ▸ all l)
      exact fun s' e' b => hl ⟨s, e, s', e', by simpa [e] using b⟩
    rw [result, if_neg fit]
    exact dif_neg fun ⟨_, x, _, b⟩ => by have := b l; rw [c] at this; cases this
theorem each_indep {β : Type} (L : PMF β) : (each Γ.ρ.N fun _ => L) = indep fun _ : Party Γ.ρ => L := by
  rw [indep_eq_pi, Subgaussian.pi_eq_each]

/-! ## Without the pads -/
theorem sat_countersign {M : Model (scheme₇ Γ tests hides)} {x} (c : z.1.log.Corrupt i) : Sat (net H M) (call (.ideal (some i) (.sign x))) z fun _ z' =>
    z'.1.log = z.1.log ∧ z'.2 = z.2 ∧ ∀ l a, a ∈ z'.1.shared.signed l ↔ l = i ∧ a = x ∨ a ∈ z.1.shared.signed l :=
  (sat_ideal c (sat_sign (P := fun _ w => w.2 = z.2 ∧ ∀ l a, a ∈ w.1.signed l ↔ l = i ∧ a = x ∨ a ∈ z.1.shared.signed l) ⟨rfl, fun l a => by
    by_cases e : l = i
    · subst e; simp
    · simp [e]⟩)).mono fun _ _ ⟨_, h⟩ => ⟨h.2.1, h.2.2.2⟩
/-- What `rush` does after round 3. -/
def rushed (l : Party Γ.ρ) (τ : Image) (r : Turn Γ tests hides) : Net Γ tests hides (Party Γ.ρ → Said₇ Γ) :=
  everyone 0 (.inr (.next (update (entries r.1) l { entries r.1 l with hidden := τ - ∑ i ∈ univ.erase l, (entries r.1 i).hidden }))) r.2 >>= fun r₃ =>
    everyone 0 (.inr (.next (update (entries r₃.1) l { bytes := (r.2 l).elim 0 fun s => (s.1 0).2.op }))) r₃.2 >>= fun r₄ =>
      call (Q := Move (scheme₇ Γ tests hides)) (R := Move.Reply) (.ideal (some l) (.sign (.inr (signedData r₄.1)))) >>= fun _ => pure r₄.1
theorem rush_eq (l τ) : rush (tests := tests) (hides := hides) l τ = fun x => relayed (Γ := Γ) x.2 2 >>= rushed l τ := rfl
theorem sat_rushed {l τ} {r : Turn Γ tests False} {z : Outer Γ tests False u} (sq : Square Γ) (h : Hidden (· ∈ ({l} : Finset _)) salt a d r z)
    (all : ∀ i, piece (tests (process 0)) (d i) ≠ none) : Sat (net H (model₇ Γ tests False runs Qa Qs Qr)) (rushed l τ r) z fun o z' =>
      z'.1.shared.Certified (signedData o) ∧ (signedData o).k.2 = τ ∧ Logged z'.1.log := by
  have tied : Tied r.2 z.1 ∧ z.1.log.Corrupt l := let ⟨_, _, _, _, b, _⟩ := h; ⟨b.tied, by rw [b.corrupt]; exact mem_singleton_self l⟩
  refine sat_signed (es := fun e => update e l { e l with hidden := τ - ∑ i ∈ univ.erase l, (e i).hidden }) (G := (· ≠ l)) h all
    (fun _ _ n => update_of_ne n ..) (fun e i => ?_) (fun st e => update e l { bytes := (st l).elim 0 fun s => (s.1 0).2.op })
    (fun sec e b c => ⟨fun i => ?_, fun _ n => update_of_ne n ..⟩) fun X r₄ z₄ _ _ _ img _ log cor _ ends => ?_
  · by_cases c : i = l
    · subst c; rw [update_self]
    · rw [update_of_ne c]
  · by_cases n : i = l
    · subst n
      obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 (mt (tied.1 i).1 (not_not.2 tied.2))
      rw [update_self, ← b i, full, e]; rfl
    · rw [update_of_ne n]; exact c i n
  choose g hg ends using ends
  have two : 2 ≤ Γ.ρ.N := two_le sq.1
  obtain ⟨j, ne⟩ : ∃ j, j ≠ l := (Fin.nontrivial_iff_two_le.2 two).exists_pair_ne.elim fun a ⟨b, n⟩ =>
    if e : a = l then ⟨b, fun c => n (e.trans c.symm)⟩ else ⟨a, e⟩
  have eq := signed_eq ⟨j, ((ends j).pass (hg j ne)).1⟩ fun i => (ends i).said
  refine (sat_countersign (by rw [cor]; exact mem_singleton_self l)).bind fun _ z₅ ⟨lg, _, sg⟩ => sat_pure.2 ⟨fun i => (sg ..).2 ?_, ?_, lg ▸ log⟩
  · by_cases e : i = l
    exacts [.inl ⟨e, rfl⟩, .inr (eq ▸ ((ends i).pass (hg i e)).2.2)]
  · rw [eq, Data.k, img id]
    dsimp only
    rw [← add_sum_erase _ _ (mem_univ l), update_self]
    refine (congrArg _ (sum_congr rfl fun i m => ?_)).trans (sub_add_cancel τ (∑ i ∈ univ.erase l, (entries r.1 i).hidden))
    rw [update_of_ne (ne_of_mem_erase m)]
/-- A network that wins whenever all parties find pieces. -/
theorem find_le {test} (C : Finset (Party Γ.ρ)) (pos : ∀ i, 0 < runs i) (tail : Turn Γ (fun _ => test) hides → Net Γ (fun _ => test) hides α)
    (win : Goal (scheme₇ Γ (fun _ => test) hides) α) (h : ∀ salt a d r z, Hidden (· ∈ C) salt a d r z → (∀ i, piece test (d i) ≠ none) →
      Sat (net (world₃ Γ).env.answer (model₇ Γ (fun _ => test) hides runs Qa Qs Qr)) (tail r) z fun a z' =>
        Sat (base Ora₇.law (world₃ Γ).env.answer) (win a z'.1) z'.2 fun b _ => b) :
    allFind test Γ.ρ ≤ (world₃ Γ).Pr (aside Ora₇.law ((model₇ Γ (fun _ => test) hides runs Qa Qs Qr).game C win fun x => relayed x.2 2 >>= tail)) := by
  rw [allFind, ← mean_ind, World.Pr, Env.Pr, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ id) (le_of_not (E := id) ?_)
  rw [Env.mean_law]
  refine mean_le _ fun s _ => (frame C pos tail (fun r => win r.1 r.2) s (fun b => ind ¬ b) (fun _ d => ind ¬ ∀ i, piece test (d i) ≠ none)
    fun salt a d r z c => ?_).trans (le_of_eq ?_)
  · by_cases all : ∀ i, piece test (d i) ≠ none
    · exact mean_le _ fun y hy => mean_le _ fun b hb => (ind_neg (not_not.2 (h salt a d r z c all y hy b hb))).le.trans zero_le
    · rw [ind_pos all]; exact mean_le_one _ fun _ => mean_ind_le_one ..
  · rw [mean_const, redrawn, ← each_indep, ← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map, mean_map]
end Runs
open Runs
open Generated.Runs (Sat base sat_pure sat_map sat_under pmf_eq ro_keeps sat_forge sat_accepts)

theorem recovers (Γ : Setting) (tests C runs Qa Qs Qr p) (sq : Square Γ) (pos : ∀ i, 0 < runs i) : outcome (Γ := Γ) tests C runs Qa Qs Qr p = (do
    let a : Rho × Mat ← Common.unif _; let x ← indep fun _ : Party Γ.ρ => samples; let K ← Common.unif _
    pure (result tests p a x K)) := by
  refine pmf_eq fun b => ?_
  rw [← mean_ind_eq, ← mean_ind_eq, RimeKeys.outcome, Env.mean_law, Runs.relay_eq]
  simp only [mean_bind', mean_pure', ← each_indep]
  refine mean_le _ fun s _ => Runs.frame C pos (Runs.finish p) (fun r => pure (ended p r.1.2 r.2)) s (fun o => ind (o = b)) _ fun salt a d r z h => ?_
  have start : z.1.shared.keys = fun _ => none := let ⟨_, _, _, _, c, _⟩ := h; c.keys
  refine le_trans (mean_mono _ fun y hy => ?_) ((worth_net (salt := salt) (G := fun K => ind (result tests p a d K = b)) _ _ z).trans (le_of_eq ?_))
  · rw [mean_lawWith_pure]
    exact le_mean _ fun K _ => (Runs.sat_finish sq h y hy K ▸ le_rfl)
  · rw [start]; rfl
theorem completes : Completes := fun Γ test C runs Qa Qs Qr p sq pos => by
  rw [recovers Γ _ C runs Qa Qs Qr p sq pos]
  refine ext_mean fun φ => ?_
  simp only [result, making, redrawn, indep_eq_pi, Subgaussian.pi_map, mean_map, mean_bind', mean_pure']
  refine mean_congr _ fun a _ => mean_congr _ fun x _ => mean_congr _ fun K _ => congrArg φ (if_congr (forall_congr' fun i => ?_) rfl rfl)
  cases piece test (x i) <;> simp
theorem rushes : Rushes := fun Γ test runs Qa Qs Qr l τ sq pos => by
  rw [Runs.rush_eq]
  exact find_le _ pos _ _ fun _ _ _ r z h all => (Runs.sat_rushed sq h all).mono fun _ _ c => sat_pure.2 ⟨_, c.1, c.2.1⟩
theorem usurps : Usurps := fun Γ test runs Qa Qs Qr l M sq pos => by
  unfold usurp
  simp only [Runs.rush_eq, LawfulMonad.bind_assoc]
  refine find_le _ pos _ _ fun _ _ _ r z h all => (Runs.sat_rushed sq h all).bind fun o z₁ ⟨cert, t, log⟩ => ?_
  have look (b) (s : (world₃ Γ).env.σ × Cells Γ) : Sat (base Ora₇.law (world₃ Γ).env.answer) (call (.inl (.inl b))) s
      fun o s' => True ∧ Generated.Runs.Keeps s.1 s'.1 ∧ s'.1 (.inl b) = some o :=
    sat_under.2 fun r hr => by
      obtain ⟨hr, e⟩ := mem_lawWith_sample.1 hr
      exact ⟨trivial, (ro_keeps hr).1, (ro_keeps hr).2.1⟩
  refine sat_forge (Γ := Γ) (tab := fun z : Runs.Outer Γ (fun _ => test) False _ => z.2.1) (I := fun z => z.1 = z₁.1)
    (fun b s i => sat_under.2 (sat_map.2 ((look b s.2).mono fun _ _ c => ⟨i, c.2⟩))) rfl fun c z₂ e zero => sat_pure.2 ?_
  rw [e, forged, onOracles]
  erw [via_accepts']
  refine (sat_accepts (Γ := Γ) (tab := fun s : (world₃ Γ).env.σ × Cells Γ => s.1) (I := fun _ => True) (fun b s _ => look b s) trivial ?_ zero).bind
    fun _ _ ok => sat_pure.2 ⟨ok, cert, fun i run q ⟨_, _, m⟩ => ((log _ _ _ _ _ m).2 q rfl).elim⟩
  rw [Public.pk, PK.of, t]
  funext i; simp [high_form, modpm]

end Glaze.Game.RimeKeys
