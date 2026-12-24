import Gyre.Async.Quantum.Proof.Rule.ScanDist
import Common.OracleGames.Proof.CoinCountPure
open Common Common.Ahead
noncomputable section
namespace Gyre.Async.Ahead.Scan
open Classical Function
open scoped ENNReal
variable {X Q σ α : Type} {Y : X → Type} {R : Q → Type} {ν : (x : X) → PMF (Y x)}

abbrev St (Y : X → Type) (σ : Type) := (((x : X) → Y x) × ((x : X) → Y x)) × σ × List X
variable (D : Scan X Y Q R σ) (o : Q → Bool) (L : List X)
def mix (t : ((x : X) → Y x) × ((x : X) → Y x)) (y : X) : Y y := if D.Rare L t y then t.1 y else t.2 y
def host (b : Bool) (x : Q) (z : St Y σ) : R x × St Y σ :=
  if o x then ((D.h (if b then D.mix L z.1 else z.1.2) x z.2.1).1, z)
  else ((D.h z.1.2 x z.2.1).1, z.1, (D.h z.1.2 x z.2.1).2, D.reads z.1.2 x z.2.1 ++ z.2.2)
def hit (z : St Y σ) (x : Q) : Prop := ∃ y ∈ D.point x z.2.1, D.Rare L z.1 y
def flag (z : St Y σ) : Prop := ∃ y ∈ z.2.2, D.Rare L z.1 y
variable {D o L} {w : ℕ} {ε : ℝ≥0∞} {t : ((x : X) → Y x) × ((x : X) → Y x)}

theorem host_pair (hD : D.Good ν o w ε) (hL : D.Sorted L) : Ahead.Pair o (D.host o L) (D.hit L) where
  keep b x z hx := by rw [host, if_pos hx]
  same x z h := by
    by_cases hx : o x
    · simp only [host, hx, if_true, Bool.false_eq_true, if_false]
      rw [hD.ask z.1.2 (D.mix L z.1) x z.2.1 hx (fun y hy => if_neg fun hr => hy (hL.call y hr.1))
        fun y hy => if_neg fun hr => h ⟨hx, y, hy, hr⟩]
    · rw [host, host, if_neg hx, if_neg hx]
theorem val_ask (h : (x : Q) → σ → R x × σ) (g : α → σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h g (.ask x k) s = val h g (k (h x s).1) (h x s).2 := mean_pure ..

theorem ends (hD : D.Good ν o w ε) (G : (x : X) → Y x) (p : Prog Q R α) (hp : p.Plain) : ∀ s l, ∃ r s' l',
    (∀ τ g, val (D.host o L false) g p ((τ, G), s, l) = g r ((τ, G), s', l')) ∧
    ∀ n, Law.Calls (fun c => !o c) p n → D.Ok (fun _ => True) s → l'.length ≤ n * w + l.length := by
  induction p with
  | ret a => exact fun s l => ⟨a, s, l, fun _ _ => rfl, fun _ _ _ => Nat.le_add_left ..⟩
  | draw => exact hp.elim
  | ask x k ih =>
    intro s l
    by_cases hx : o x
    · obtain ⟨r, s', l', h1, h2⟩ := ih (D.h G x s).1 (hp _) s l
      refine ⟨r, s', l', fun τ g => ?_, fun n hn ho => h2 n (by simpa [hx] using hn.2 _) ho⟩
      rw [val_ask, host, if_pos hx]
      exact h1 τ g
    · obtain ⟨r, s', l', h1, h2⟩ := ih (D.h G x s).1 (hp _) (D.h G x s).2 (D.reads G x s ++ l)
      refine ⟨r, s', l', fun τ g => ?_, fun n hn ho => ?_⟩
      · rw [val_ask, host, if_neg hx]
        exact h1 τ g
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; simp [hx] at this; omega⟩
        have h3 := h2 m (by simpa [hx] using hn.2 _) (hD.keep _ G x s hx ho fun _ _ => trivial)
        have h4 := hD.len _ G x s hx ho
        rw [List.length_append] at h3
        rw [Nat.succ_mul]
        omega
theorem flagged (b : Bool) (p : Prog Q R α) : ∀ z, D.flag L z →
    val (D.host o L b) (fun _ z => ind (D.flag L z)) p z = 1 := by
  induction p with
  | ret a => exact fun z h => if_pos h
  | draw q k ih => exact fun z h => (mean_congr _ fun c _ => ih c z h).trans (mean_const ..)
  | ask x k ih =>
    intro z h
    rw [val_ask]
    refine ih _ _ ?_
    unfold host
    split_ifs
    · exact h
    · exact h
    · exact h.imp fun y hy => ⟨List.mem_append_right _ hy.1, hy.2⟩
theorem reads_eq (hD : D.Good ν o w ε) {U τ τ' x s} (hx : ¬ o x) (hs : D.Ok U s) (ho : D.Off τ τ')
    (h : ∀ y ∈ D.reads τ x s, τ' y = τ y) : D.reads τ' x s = D.reads τ x s := by
  have := hD.ord U τ τ' x s w hx hs ho fun y hy => h y (List.mem_of_mem_take hy)
  rwa [List.take_of_length_le ((hD.len U _ x s hx hs).trans w.le_succ),
    List.take_of_length_le ((hD.len U _ x s hx hs).trans w.le_succ)] at this
theorem real_le (hD : D.Good ν o w ε) (hL : D.Sorted L) (ht : ∀ y, ¬ D.Rare L t y → t.1 y = t.2 y) (p : Prog Q R α) :
    ∀ s l, D.Along o L t.1 p s → D.Ok (· ∈ l) s → (∀ y ∈ l, y ∈ L ∧ ∀ z ∈ D.pre y, z ∈ l) →
    val (D.h t.1) (fun _ s => ind (D.E t.1 s)) p s ≤ val (D.host o L true) (fun _ z => ind (D.flag L z)) p (t, s, l) := by
  have off : D.Off t.2 t.1 := fun y hy => ht y fun hr => hy (hL.call y hr.1)
  induction p with
  | ret a =>
    refine fun s l _ hs hl => ind_mono fun he => by_contra fun hn => hD.last _ t.1 s hs (fun y hy hb => ?_) he
    rw [hD.badLoc t.2 t.1 y off fun z hz => ht z fun hr => hn ⟨z, (hl y hy).2 z hz, hr⟩] at hb
    exact hn ⟨y, hy, (hl y hy).1, hb⟩
  | draw q k ih => exact fun s l ha hs hl => mean_mono _ fun c hc => ih c s l (ha c hc) hs hl
  | ask x k ih =>
    intro s l ha hs hl
    rw [val_ask, val_ask, host]
    by_cases hx : o x
    · have e : D.mix L t = t.1 := funext fun y => by
        unfold mix
        split_ifs with h
        exacts [rfl, (ht y h).symm]
      have h2 := ha.2
      rw [hD.still _ x s hx] at h2 ⊢
      simp only [hx, if_true, e]
      exact ih _ s l h2 hs hl
    rw [if_neg hx]
    by_cases hf : D.flag L (t, (D.h t.2 x s).2, D.reads t.2 x s ++ l)
    · exact (Join.value_le_one (fun _ _ => ind_le_one _) _ _).trans (flagged true _ _ hf).ge
    have agree : ∀ y ∈ D.reads t.2 x s ++ l, t.1 y = t.2 y := fun y hy => ht y fun hr => hf ⟨y, hy, hr⟩
    have e1 := hD.loc _ t.2 t.1 x s hx hs off (fun y hy => agree y (List.mem_append_right _ hy))
      fun y hy => agree y (List.mem_append_left _ hy)
    have e2 := reads_eq hD hx hs off fun y hy => agree y (List.mem_append_left _ hy)
    have h2 := ha.2
    rw [e1] at h2 ⊢
    refine ih _ _ _ h2 (hD.keep _ t.2 x s hx (hD.mono _ _ s hs fun _ => List.mem_append_right _)
      fun _ => List.mem_append_left _) fun y hy => ?_
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
      exact ⟨ha.1 hx (e2 ▸ hy), fun z hz =>
        List.mem_append_left _ (List.mem_of_mem_take (hD.before _ t.2 x s j y hx hs hj z hz))⟩
    · exact ⟨(hl y hy).1, fun z hz => List.mem_append_right _ ((hl y hy).2 z hz)⟩
end Gyre.Async.Ahead.Scan
