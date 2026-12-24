import Seed.Proof.EpochKept
import Seed.Proof.EpochEnv
/-! # From the phase to its simulator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}
open Seed.Go

/-- Before the start no answer reads the phase's draws or world. -/
theorem host_pre {real real' seeds : Bool} {z : w.seed.Draws Y} {e e' : w.keys.Draws} {c : Sender Lb C} (x : w.Call Lb)
    {σ : w.State Lb} (h : σ.named = none) : host real seeds (z, e, c) x σ = host real' seeds (z, e', c) x σ := by
  cases x with
  | keys y => simp only [host, h]
  | «seal» y => cases y <;> rfl
  | _ => rfl
theorem host_named {real seeds : Bool} {d : w.Draws Y Lb} {x : w.Call Lb} {σ : w.State Lb} (h : σ.named = none) {n}
    (h' : (host real seeds d x σ).2.named = some n) : x = .start n.1 n.2.1 ∧ n.2.2 = left d.1 σ.seed n.1 ∧
      (host real seeds d x σ).2.keys = (w.game n.2.2).init ∧ p.f n.1.1 = f ∧ (n.1, w.row n.2.1) ∈
        (Session.Frame.step d.1 σ.seed Session.Frame.Safe (.testTail n.1 (w.row n.2.1))).book.tailTests := by
  cases x with
  | keys y => simp only [host, h] at h'; cases h'
  | «seal» y => cases y <;> (simp only [host, h] at h'; cases h')
  | seed y => simp only [host, onSeed] at h'; split_ifs at h' <;> (rw [h] at h'; cases h')
  | start r u =>
    simp only [host, start] at h' ⊢
    split_ifs at h' ⊢ with a
    · cases h'
      exact ⟨rfl, rfl, rfl, a.2.2.1, a.2.2.2.2.1⟩
    · rw [h] at h'; cases h'

/-- The chance that the start is taken on tails that are not of degree f. -/
def loose (h : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb) : w.Adversary Y Lb → w.State Lb → ℝ≥0∞
  | .ret _, _ => 0
  | .draw q k, σ => ∑' b, q b * loose h (k b) σ
  | .ask x k, σ => match (h x σ).2.named with
    | some n => if Low f n.2.2.2.1 then 0 else 1
    | none => loose h (k (h x σ).1) (h x σ).2
theorem before_start (hw : w.Ok N B B' ε η η') (seeds : Bool) (z : w.seed.Draws Y) (e₀ : w.keys.Draws) (c : Sender Lb C)
    (E : Bool → Prop) (real : Bool) {L M : ℕ} (𝒜 : w.Adversary Y Lb) {l' n' : ℕ} (hL : l' ≤ L) (hM : n' ≤ M)
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') {σ : w.State Lb}
    (hn : σ.named = none) :
    mean _ (fun e => go (host real seeds (z, e, c)) (fun a _ => if E a then 1 else 0) 𝒜 σ) ≤
      mean _ (fun e => go (host (!real) seeds (z, e, c)) (fun a _ => if E a then 1 else 0) 𝒜 σ) +
        (ENNReal.ofReal (Game.split N B' η' L M) + loose (host true seeds (z, e₀, c)) 𝒜 σ) := by
  induction 𝒜 generalizing σ l' n' with
  | ret a => exact le_self_add
  | draw q k ih =>
    simp only [go, loose, mean_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b hL hM (hl' b) (hn' b) hn) _).trans (le_of_eq ?_)
    simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    have pre : ∀ real e, host real seeds (z, e, c) x σ = host true seeds (z, e₀, c) x σ := fun _ _ => host_pre x hn
    simp only [go, loose, pre]
    have hl : ∀ {a}, l' - a ≤ L := (Nat.sub_le _ _).trans hL
    have hm : ∀ {a}, n' - a ≤ M := (Nat.sub_le _ _).trans hM
    split
    · rename_i n e
      split_ifs with lo
      · obtain ⟨-, -, a, -⟩ := host_named hn e
        exact (after_start hw seeds z c E lo e a _ (calls_mono (hl'.2 _) hl) (calls_mono (hn'.2 _) hm) real).trans
          (by rw [add_zero])
      · exact (mean_le fun _ => go_ind_le (fun a _ => E a) _ _).trans (le_add_left le_add_self)
    · rename_i e
      exact ih _ hl hm (hl'.2 _) (hn'.2 _) e

/-- Outside Split the tails that the session leaves have degree f. -/
theorem left_low (hw : w.Ok N B B' ε η η') {z : w.seed.Draws Y} {xs} {r} {v : V} (hf : p.f r.1 = f)
    (ht : (r, v) ∈ (Session.Frame.step z (Session.Frame.after Session.Frame.Safe z xs) Session.Frame.Safe
      (.testTail r v)).book.tailTests) (fit : Session.Frame.Fit (Session.Frame.after Session.Frame.Safe z xs)) :
    Low f (left z (Session.Frame.after Session.Frame.Safe z xs) r).2.1 := by
  have few : #(w.seed.exposedIn (Session.Frame.after Session.Frame.Safe z xs).book.exposed r) ≤ p.f r.1 := by
    rw [← Session.Frame.after_cons, Session.Frame.book_after] at ht
    have a := Session.Frame.few_tail ht
    rw [← Session.Frame.book_after (z := z)] at a
    have b := Session.Frame.exposedIn_mono (r := r) (Session.Frame.le_after (rule := Session.Frame.Safe) (z := z)
      (List.suffix_cons (.testTail r v) xs)).exposed
    exact (card_le_card b).trans (by convert a)
  generalize hs : Session.Frame.after Session.Frame.Safe z xs = s at *
  have e : (left z s r).2.1 = trueTails s r := funext fun j => by
    change ((kept z s r j).map w.tails).getD _ = _
    cases hk : kept z s r j with
    | none => rfl
    | some y =>
      obtain ⟨π, a1, a2, a3, hk⟩ := kept_some hk
      have er : (w.seed.attempt π, (s.mem π).joins) = r := Prod.ext a1 a3
      have nc := Session.Frame.not_falseCarry (z := z) (xs := xs) hw.seed (hs ▸ fit)
      rw [hs] at nc
      obtain ⟨D, hD, hy⟩ := not_not.1 fun b => nc ⟨π, y, hk, by rw [er, a1]; exact few, b⟩
      rw [er] at hD hy
      rw [trueTails, Option.mem_def.1 hD, funext hy, a2]
      rfl
  rw [e]
  unfold trueTails
  cases s.record r with
  | none => exact low_const 0
  | some D =>
    refine low_pi fun q => ?_
    simp only [Option.map_some, Option.getD_some, tails, Setup.tail205]
    split_ifs
    · exact Low.mono (d := p.f r.1) (Session.poly_apply (Session.poly_snd (Session.poly_fst (Session.poly_apply
        (Session.Frame.poly_column (σ := s) (r := r) (D := D) 0) _))) _) hf.le
    · exact low_const 0

/-- The session's adversary that plays the epoch as if no start were taken. -/
def never (d : w.Draws Y Lb) : (x : w.Call Lb) → w.State Lb → Prog w.seed.Call (Session.Frame.Call.Reply Y)
    (x.Reply Y × w.State Lb)
  | .seed y, σ => if y matches .testTail .. then .ret (none, σ) else .ask y fun a => .ret (some a, σ)
  | .start .., σ => .ret (false, σ)
  | x, σ => .ret (host true true d x σ)
theorem loose_le (hw : w.Ok N B B' ε η η') (seeds : Bool) (z z₀ : w.seed.Draws Y) (e₀ : w.keys.Draws) (c : Sender Lb C)
    (𝒜 : w.Adversary Y Lb) {σ σ' : w.State Lb} {xs} (hn : σ.named = none) (hs : σ.seed = Session.Frame.after
      Session.Frame.Safe z xs) (hr : σ' = { σ with seed := σ'.seed }) :
    loose (host true seeds (z, e₀, c)) 𝒜 σ ≤ go (fun x s => (Session.Frame.reply z s seeds
      (Session.Frame.step z s Session.Frame.Safe x) x, Session.Frame.step z s Session.Frame.Safe x))
      (fun _ s => ind (¬ Session.Frame.Fit s)) (𝒜.serve (never (z₀, e₀, c)) σ') σ.seed := by
  induction 𝒜 generalizing σ σ' xs with
  | ret a => exact zero_le
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b hn hs hr) _
  | ask x k ih =>
    unfold loose
    split
    · rename_i n e
      split_ifs with lo
      · exact zero_le
      obtain ⟨-, a, -, b, t⟩ := host_named hn e
      refine (go_one (I := fun s => ∃ ys, s = Session.Frame.after Session.Frame.Safe z ys ∧ ¬ Session.Frame.Fit s)
        (fun y s ⟨ys, e1, e2⟩ => ⟨y :: ys, by rw [e1]; rfl, fun g => e2 (g.of_le (e1 ▸ Session.Frame.inv_after hw.seed)
          (Session.Frame.le_step y))⟩) (fun _ _ ⟨_, _, g⟩ => if_pos g) _ _ ⟨xs, hs, fun g => lo ?_⟩).ge
      rw [a]
      rw [hs] at t g ⊢
      exact left_low hw b t g
    rename_i e
    rw [Prog.serve, go_bind]
    cases x with
    | seed y =>
      have hb := barred_none hn y
      by_cases t : ∃ r v, y = .testTail r v
      · obtain ⟨r, v, rfl⟩ := t
        rw [show host true seeds (z, e₀, c) (.seed (.testTail r v)) σ = (none, σ) from if_pos (hb.2 ⟨r, v, rfl⟩)]
        exact ih _ hn hs hr
      · rw [show host true seeds (z, e₀, c) (.seed y) σ = (some (Session.Frame.reply z σ.seed seeds
            (Session.Frame.step z σ.seed Session.Frame.Safe y) y),
            { σ with seed := Session.Frame.step z σ.seed Session.Frame.Safe y }) from if_neg (mt hb.1 t),
          show never (z₀, e₀, c) (.seed y) σ' = .ask y fun a => .ret (some a, σ') by
            cases y <;> first | rfl | exact absurd ⟨_, _, rfl⟩ t]
        exact ih _ (xs := y :: xs) hn (congrArg (Session.Frame.step z · Session.Frame.Safe y) hs) hr
    | start r u =>
      simp only [host, start] at e ⊢
      split_ifs at e ⊢
      exact ih _ hn hs hr
    | keys y =>
      have hn' : σ'.named = none := by rw [hr]; exact hn
      simp only [host, never, hn, hn', go]
      exact ih _ hn hs hr
    | «seal» y =>
      have hv : values σ' = values σ := by rw [hr]; rfl
      have hh : σ'.held = σ.held := by rw [hr]
      cases y <;> simp only [host, never, go, hv, hh] <;> exact ih _ hn hs (by rw [hr])
theorem never_calls {d : w.Draws Y Lb} (o : w.seed.Call → Bool) (x σ) :
    (never d x σ).Calls o (w.on o (fun _ => false) (fun _ => false) x).toNat := by
  cases x <;> try trivial
  simp only [never]
  split_ifs
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩

instance : Fintype (Sender Lb C) :=
  have : Finite (Timelock.Tables Lb C) := inferInstance
  .ofFinite _
theorem split_nonneg (hw : w.Ok N B B' ε η η') (l n : ℕ) : 0 ≤ Game.split N B' η' l n :=
  mul_nonneg (by positivity) (hw.keys (∅, 0, ∅) (low_const 0)).check.1
theorem loose_mean (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (s : Bool) (l : ℕ)
    (hl : 𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l) (e₀ : w.keys.Draws)
    (c : Sender Lb C) : mean _ (fun z : w.seed.Draws Y => loose (host true s (z, e₀, c)) 𝒜 {}) ≤
      ENNReal.ofReal (Session.Frame.split (Pr := Pr) N B η l) := by
  obtain ⟨z₀⟩ : Nonempty (w.seed.Draws Y) := inferInstance
  have s0 : 0 ≤ Session.Frame.split (Pr := Pr) N B η l := mul_nonneg (by positivity) hw.seed.check.1
  refine (mean_mono fun z => loose_le hw s z z₀ e₀ c 𝒜 (σ' := {}) (xs := []) rfl rfl rfl).trans ?_
  have := Session.Frame.split_le (rule := Session.Frame.Safe) hw.seed s (𝒜.serve (never (z₀, e₀, c)) {}) l
    (calls_congr (calls_serve (never_calls _) hl _) fun x => by cases x <;> rfl)
  rw [← Session.Frame.play_eq s _ fun _ _ σ => ¬ Session.Frame.Fit σ, Session.Frame.play, chance_mean] at this
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le fun _ => go_ind_le (fun _ σ => ¬ Session.Frame.Fit σ) _ _)) s0).2 this
theorem phase_close (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (s : Bool) (E) (l l' n' : ℕ)
    (hl : 𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l)
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') :
    |play true s 𝒜 E - play false s 𝒜 E| ≤ Session.Frame.split (Pr := Pr) N B η l + Game.split N B' η' l' n' := by
  obtain ⟨e₀⟩ : Nonempty w.keys.Draws := inferInstance
  have s0 : 0 ≤ Session.Frame.split (Pr := Pr) N B η l := mul_nonneg (by positivity) hw.seed.check.1
  have bad := loose_mean hw 𝒜 s l hl e₀
  have one : ∀ real, mean _ (fun d : w.Draws Y Lb =>
      go (host real s d) (fun a _ => if E a d.2.2.2.1 then 1 else 0) 𝒜 {}) ≤ 1 :=
    fun _ => mean_le fun d => go_ind_le (fun a _ => E a d.2.2.2.1) _ _
  have main : ∀ real, mean _ (fun d : w.Draws Y Lb =>
      go (host real s d) (fun a _ => if E a d.2.2.2.1 then 1 else 0) 𝒜 {}) ≤ mean _ (fun d : w.Draws Y Lb =>
      go (host (!real) s d) (fun a _ => if E a d.2.2.2.1 then 1 else 0) 𝒜 {}) +
      ENNReal.ofReal (Session.Frame.split (Pr := Pr) N B η l + Game.split N B' η' l' n') := fun real => by
    rw [mean_three (Z := Sender Lb C), mean_three (Z := Sender Lb C), ← mean_const (T := Sender Lb C) (ENNReal.ofReal
        _), ←
        mean_add]
    refine mean_mono fun c => ?_
    refine (mean_mono fun z => before_start hw s z e₀ c (E · c.2.1) real 𝒜 le_rfl le_rfl hl' hn' rfl).trans ?_
    rw [mean_add, mean_add, mean_const, add_comm (Session.Frame.split N B η l),
      ENNReal.ofReal_add (split_nonneg hw _ _) s0]
    exact add_le_add le_rfl (add_le_add le_rfl (bad c))
  rw [play, play, chance_mean, chance_mean]
  exact abs_le_of (one _) (one _) (add_nonneg s0 (split_nonneg hw _ _)) le_rfl (main true) (main false)
end Seed.Epoch.Frame
