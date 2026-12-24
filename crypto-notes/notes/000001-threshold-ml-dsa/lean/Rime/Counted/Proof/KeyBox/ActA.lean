import Rime.Counted.Proof.KeyBox.Keys
import Rime.Counted.Proof.KeyBox.Step
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

theorem act_own (i y) : act (T := x.T) x.U x.dl lv s (.own i y) = (runOf y).elim ((macOf y).elim ((boxOf y).elim (pure s) fun d =>
      must (∀ c ∈ s.closed, ¬ (c.1, c.2.2) = (i, d)) >>= fun _ => pure { s with pads := (i, d) :: s.pads }) fun d =>
      must (∀ c ∈ s.closed, ¬ (c.1, c.2.1) = (i, d)) >>= fun _ => pure { s with macs := (i, d) :: s.macs }) (fun d =>
      must (¬ s.pid = some d) >>= fun _ => pure { s with roots := d :: s.roots }) >>= fun s => (·, s) <$> up (typed (y.Ans x.G) (call (Sum.inr (Cell.seed i y)))) := by
  cases y <;> first | exact (LawfulMonad.bind_assoc ..).symm | rfl
abbrev Passes (x : Caps) {γ : β → Type} [_root_.Cost.Data β] [∀ y, _root_.Cost.Data (γ y)] (p : Box' x.T → (y : β) → Act x.T (γ y × Box' x.T)) (ok : β → Prop) (n : Price)
    (c : Code) : Prop := ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s y t, j < 2 ^ 290 → ok y → boxAt a j s t →
  _root_.Cost.Ex E δ (lowPort θ φ) (pair (code y) t) (p s y).run (maybe (both (coded fun _ => True) (boxAt a (j + 1)))) c (n.at φ)
theorem own_made (x : Caps) : Made 2500 fun c => ∀ lv, Passes x (γ := fun y : Party x.G × SeedUse => (Keygen.Op.own (T := x.T) y.1 y.2).Value)
    (fun s y => act (T := x.T) x.U x.dl lv s (.own y.1 y.2)) (fun y => (code y.2).size ≤ 2 ^ 14) { a := 30000, cell := 40 } c := by
  apply Exists.intro; refine ⟨fun lv E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both party (sized (2 ^ 14))) z (code z) := ⟨tight rfl, rfl, ok⟩
    simp only [act_own]
    exact ex_pass inferInstance (by simp only [Price.at, sizes, wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem act_draw (m V y) : act (T := x.T) x.U x.dl lv s (.draw m V y) = (if nameTag y = 3 then pure s else (partyOf y).elim failure fun k =>
      must (∀ ms ∈ s.star, (∃ a, Honest a ∧ ms a = m) → ∀ b : Party x.G, Honest b → ¬ number b = k) >>= fun _ => pure { s with past := m :: s.past }) >>=
      fun s => (·, s) <$> drawOf lv s m V y := by
  cases y
  case m k e =>
    have q : (∀ ms ∈ s.star, ∀ a b : Party x.G, Honest a → Honest b → ms a = m → number b ≠ k) =
        ∀ ms ∈ s.star, (∃ a, Honest a ∧ ms a = m) → ∀ b : Party x.G, Honest b → ¬ number b = k :=
      propext (forall₂_congr fun ms _ => ⟨fun h ⟨a, p, q⟩ b r => h a b p r q, fun h a b p r q => h ⟨a, p, q⟩ b r⟩)
    exact (congrArg (must · >>= _) q).trans (LawfulMonad.bind_assoc ..).symm
  all_goals rfl
theorem draw_made (x : Caps) : Made 2500 fun c => ∀ lv [Level lv], Passes x (γ := fun y : ℕ × Dig × DrawName x.G => (Keygen.Op.draw (T := x.T) y.1 y.2.1 y.2.2).Value)
    (fun s y => act (T := x.T) x.U x.dl lv s (.draw y.1 y.2.1 y.2.2)) (fun y => y.1 < 2 ^ 300 ∧ (code y.2.2).size ≤ 2 ^ 14) { a := 120000, cell := 40 } c := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩
    have : Has (both cnt (both dig (sized (2 ^ 14)))) z (code z) := ⟨⟨rfl, below_size ok.1⟩, tight rfl, rfl, ok.2⟩
    simp only [act_draw]
    exact ex_pass inferInstance (by simp only [Price.at, sizes, wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem late_iff (y : Deal x.G) : (Late (G := x.G) x.U y ↔ ¬ dealTag y = 0 ∧ ∀ C ∈ partOf y, C = x.U) ∧ (y = .coin ↔ dealTag y = 0) ∧ (y = .root ↔ dealTag y = 1) ∧
    (y = .seed x.U ↔ partOf y = some x.U) := by cases y <;> simp [Late, dealTag, partOf]
instance {y : Deal x.G} [h : Ev E v (¬ dealTag y = 0 ∧ ∀ C ∈ partOf y, C = x.U) (sized b) c n] : Ev E v (Late (G := x.G) x.U y) (sized 2) c n := h.test (late_iff y).1.symm
instance {y : Deal x.G} [h : Ev E v (dealTag y = 0) (sized b) c n] : Ev E v (y = .coin) (sized 2) c n := h.test (late_iff y).2.1.symm
instance {y : Deal x.G} [h : Ev E v (dealTag y = 1) (sized b) c n] : Ev E v (y = .root) (sized 2) c n := h.test (late_iff y).2.2.1.symm
instance {y : Deal x.G} [h : Ev E v (partOf y = some x.U) (sized b) c n] : Ev E v (y = .seed x.U) (sized 2) c n := h.test (late_iff y).2.2.2.symm
theorem show_made (x : Caps) : Made 2000 fun c => ∀ lv [Level lv] E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) m u t, cnt m u → boxAt a j s t →
    m ∉ s.shown.map (·.1) → _root_.Cost.Ex E δ (lowPort θ φ) (pair u t) ((fun k => { s with shown := s.shown ++ [(m, k)] }) <$> dealOf lv s m (.seed x.U)).run
      (maybe (boxAt a (j + 1))) c (6000 + 40 * φ.cell) := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s m u t h g l => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has _ m u := ⟨h⟩
    have e : (fun k => ({ s with shown := s.shown ++ [(m, k)] } : Box' x.T)) <$> dealOf lv s m (.seed x.U) = got (s.made m) >>= fun _ =>
        dealOf lv s m (.seed x.U) >>= fun k => pure { s with shown := s.shown ++ [(m, k)] } := by
      rw [dealOf_eq]; cases s.made m <;> rfl
    rw [e]
    apply Ex.mono (hr := fun _ _ => id)
    · apply ex_got inferInstance; intro z q
      apply ex_bind inferInstance; intro k
      exact ex_pure (set_shown inferInstance inferInstance inferInstance (g.made q) l)
    · omega
  · exact Sized.out.trans (by decide +kernel)
theorem act_deal (m y) : act (T := x.T) x.U x.dl lv s (.deal m y) = must ((y = .coin → ¬ s.mine = some m) ∧ ∀ ms ∈ s.star, ∀ a, Honest a → ms a = m →
    Late (G := x.G) x.U y → ¬ a = x.dl ∧ ¬ y = .root) >>= fun _ => once (if Late (G := x.G) x.U y then { s with past := m :: s.past } else s)
      fun s : Box' x.T => if y = .seed x.U ∧ m ∉ s.shown.map (·.1) then
      ((fun k => { s with shown := s.shown ++ [(m, k)] }) <$> dealOf lv s m (.seed x.U)) >>= fun s => (·, s) <$> dealOf lv s m y
      else pure s >>= fun s => (·, s) <$> dealOf lv s m y := rfl
theorem deal_made (x : Caps) : Made 5000 fun c => ∀ lv [Level lv], Passes x (γ := fun y : ℕ × Deal x.G => (Keygen.Op.deal (T := x.T) y.1 y.2).Value)
    (fun s y => act (T := x.T) x.U x.dl lv s (.deal y.1 y.2)) (fun y => y.1 < 2 ^ 300) { a := 40000, cell := 80 } c := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both cnt (sized 530)) z (code z) := ⟨⟨rfl, below_size ok⟩, rfl, deal_size _⟩
    dsimp only; rw [act_deal]
    apply ex_pass (r := exact) (S := boxAt a (j + 1)) (g := fun _ _ e => ⟨e, trivial⟩)
    · apply ex_must inferInstance; intro _
      apply ex_once (r' := boxAt a j) inferInstance; intro y _
      apply ex_ite inferInstance
      · intro e
        apply ex_bind (Ex.from (Ev.two (x := z.1) (y := y.a) (r := cnt) (r' := boxAt a j) inferInstance inferInstance) (by
          rintro _ ⟨p, q, rfl, h, h'⟩; exact (show_made x).spec lv E φ θ δ a j y.a z.1 p q h h' e.2))
        exact fun _ => inferInstance
      · intro _
        apply ex_bind (ex_pure (Ev.into (r' := boxAt a (j + 1)) inferInstance))
        exact fun _ => inferInstance
    · simp only [Price.at, sizes, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem act_make (m i d b) : act (T := x.T) x.U x.dl lv s (.make m i d b) = must (s.made m = none ∧ m < x.W.qRun ∧ d ∉ s.roots ∧ (∀ p ∈ s.pid, p = d) ∧
    (b → s.mine = none ∧ i = x.W.h)) >>= fun _ => up (sample (unif Key)) >>= fun r => once { s with made := update s.made m (some (i, r)) } fun s : Box' x.T =>
      once { s with pid := some d } fun s : Box' x.T => once { s with mine := if b then some m else s.mine } fun s : Box' x.T =>
      drawOf lv s m d .nonce >>= fun k : Key => once { s with won := s.won || (lv < 13 ∧ k ∈ s.watched) } fun s : Box' x.T =>
        pure (k, { s with watched := k :: s.watched }) := rfl
theorem make_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 5000 (Step x (α := Key) (β := ℕ × Party x.G × Dig × Bool)
    (fun s y => act (T := x.T) x.U x.dl lv s (.make y.1 y.2.1 y.2.2.1 y.2.2.2)) (fun _ y => y.1 < 2 ^ 300) (fun _ _ => True) { a := 30000, cell := 40 }) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both cnt (both party (both dig (sized 2)))) z (code z) := ⟨⟨rfl, below_size ok⟩, tight rfl, tight rfl, tight rfl⟩
      dsimp only; rw [act_make]
      simp only [Nat.reduceLT, true_and, false_and]
      apply ex_same (r := key) (S := boxAt a j) (g := fun _ _ _ => trivial)
      · apply ex_must inferInstance; intro q
        apply ex_bind inferInstance; intro r
        apply ex_once (set_made inferInstance inferInstance q.2.1); intro _ _
        apply ex_once inferInstance; intro _ _
        apply ex_once inferInstance; intro _ _
        apply ex_bind (r' := key)
        · rw [drawOf_eq]; refine Ex.mono inferInstance ?_ le_rfl; exact maybe_mono fun _ _ => tight
        · exact fun _ => inferInstance
      · simp only [Price.at, sizes, wd_eq]; omega
    · exact Sized.out.trans (by decide +kernel)
theorem watch_made (x : Caps) : Made 300 fun c => ∀ lv, Step x (α := Unit) (β := Key) (fun s y => act (T := x.T) x.U x.dl lv s (.watch y)) (fun _ _ => True) (fun _ _ => True)
    { a := 1000 } c := by
  apply Exists.intro; refine ⟨fun lv E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have : Has _ s t := ⟨g⟩; have : Has key z (code z) := ⟨tight rfl⟩
    simp only [act]
    exact ex_same inferInstance (by simp only [Price.at]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem named_made (x : Caps) : Made 2000 fun c => ∀ lv, Step x (α := Unit) (β := Party x.G → ℕ) (fun s y => act (T := x.T) x.U x.dl lv s (.star y)) (fun _ y => ∀ i, y i < 2 ^ 300)
    (fun _ _ => True) { a := 12000 } c := by
  apply Exists.intro; refine ⟨fun lv E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩
    have A : Ev E (pair (code z) t) z (table cnt) _ _ := Ev.load (r := cnt) ⟨_, 1, (rfl : run E .fst _ = _), Protocol.listed_code fun i => ⟨rfl, below_size (ok i)⟩, le_rfl⟩
      fun z => ev_id z.ok
    apply ex_same (r := sized 1) (S := boxAt a j) (g := fun _ _ _ => trivial)
    · change _root_.Cost.Ex _ _ _ _ (once (α := Unit × Box' x.T) z fun z => act (T := x.T) x.U x.dl lv s (.star z)).run _ _ _
      apply ex_once A; intro z _
      simp only [act]; infer_instance
    · simp only [Price.at, sizes, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
