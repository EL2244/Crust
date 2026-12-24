import Glaze.Lasting.Copies.Proof.Order

/-! # The claims on one chain and one order, over whole plays -/

namespace Glaze.Lasting.Copies

variable {Mem File Coins : Type}

/-- Where a move reads the result of a call, the plain game has shown it after the asks of this move. -/
theorem Sync.repeats {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {s : State Mem File} {g : Ghost Mem}
    {π : Plain Mem File} (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {i : ℕ} {p : Proc Mem} (hp : s.procs[i]? = some p)
    (u : Uses σ s.log p) :
    (((asks σ rules s.outside π.shown (.step i)).foldl (Plain.move σ κ coins) π).shown p.h.count).getD p.place default =
      ((κ.local coins).answer p).1 := by
  have hm := List.mem_of_getElem? hp
  rw [asks_step σ π.shown s hp]
  rcases or_assoc.2 u with e | ⟨e, he⟩
  · rw [if_neg, List.foldl_nil]
    · exact S.repeat G hm ((G.procs p hm).shows e).2.1 (S.delivered G hm e)
    · rcases e with e | ⟨b, e, -, k⟩
      · simp [e, Log.passes]
      · cases b <;> simp [e, k]
  · have D := Does.write (σ := σ) (κ := κ.local coins) (shown := π.shown) (g := g) i p hp e he
    have := (G.procs p hm).fits
    simp only [Fits, e] at this
    obtain ⟨hl, k, n, S', ht, hn, hd⟩ := this
    have lt := (S.pass G hp (by simp [e]) hl ((admits_pool ht).2 ⟨hn, hd⟩) (.inr k) (s' := { s.put i { p with phase := .cleared } with
      log := { s.log with marks := s.log.marks ∪ ((κ.local coins).answer p).1.failed, version := s.log.version + 1 } })
      (v := s.log.version + 1) (by simp [k]) rfl rfl).2
    rw [if_pos (by simp [e, Log.passes, he])]
    exact (S.step G D).repeat (G.step D) (p := { p with phase := .cleared })
      (List.mem_set (List.getElem?_eq_some_iff.1 hp).1 _) hl lt

theorem exists_seq {α : Type} {P : ℕ → α → Prop} {R : ℕ → α → α → Prop} (h0 : ∃ a, P 0 a)
    (hs : ∀ t a, P t a → ∃ b, P (t + 1) b ∧ R t a b) : ∃ f : ℕ → α, ∀ t, P t (f t) ∧ R t (f t) (f (t + 1)) := by
  choose! nx h1 h2 using hs
  obtain ⟨a, ha⟩ := h0
  let f : ℕ → α := fun t => Nat.rec a nx t
  have : ∀ t, P t (f t) := fun t => Nat.rec ha (fun t ih => h1 t _ ih) t
  exact ⟨f, fun t => ⟨this t, h2 t _ (this t)⟩⟩

variable (G : Setting Mem File Coins)

/-- Both games agree after `t` moves. -/
def Agree (t : ℕ) (g : Ghost Mem) : Prop :=
  Good G.σ G.κ G.coins (G.state rules t) g ∧ Sync G.σ G.κ G.coins (G.state rules t) g (G.reduced rules t).1.2 ∧
    (G.reduced rules t).1.1 = (G.state rules t).outside ∧ (G.logged rules t).2 = (G.reduced rules t).2

theorem first_outside (dealt : Option File) : (State.first dealt : State Mem File).outside = .first (dealt.map fun _ => ()) := by
  simp only [State.outside, State.first, List.map_nil, Option.map_map, State.mk.injEq, and_true]
  refine ⟨rfl, funext fun n => ?_⟩
  split_ifs <;> rfl

theorem ghosts : ∃ g : ℕ → Ghost Mem, ∀ t, Agree G t (g t) ∧
    Adds G.κ G.coins (G.state rules t) (g t) (G.state rules (t + 1)) (G.event rules t) (g (t + 1)) := by
  refine exists_seq (R := fun t g g' => Adds G.κ G.coins (G.state rules t) g (G.state rules (t + 1)) (G.event rules t) g')
    ⟨_, .first _, .first _, (first_outside _).symm, rfl⟩ fun t g ⟨go, sy, e1, e2⟩ => ?_
  obtain ⟨g', D⟩ := does G.σ (G.κ.local G.coins) (G.reduced rules t).1.2.shown (G.state rules t) g (G.A (G.logged rules t).2)
  have out := move_outside G.σ (G.κ.local G.coins) ((asks G.σ rules (G.state rules t).outside (G.reduced rules t).1.2.shown
    (G.A (G.logged rules t).2)).foldl (Plain.move G.σ G.κ G.coins) (G.reduced rules t).1.2).shown (G.state rules t)
    (G.A (G.logged rules t).2) fun i p hm hp u => by rw [hm]; exact sy.repeats go hp u
  have red : G.reduced rules (t + 1) = (((G.state rules (t + 1)).outside, (asks G.σ rules (G.state rules t).outside
      (G.reduced rules t).1.2.shown (G.A (G.logged rules t).2)).foldl (Plain.move G.σ G.κ G.coins) (G.reduced rules t).1.2),
      (G.logged rules (t + 1)).2) := by
    have : G.reduced rules (t + 1) = (let w := (G.reduced rules t).1; let m := G.A (G.reduced rules t).2
      let π := (asks G.σ rules w.1 w.2.shown m).foldl (Plain.move G.σ G.κ G.coins) w.2
      let y := move G.σ rules (repeats π.shown) w.1 m
      ((y.1, π), y :: (G.reduced rules t).2)) := rfl
    rw [this]
    simp only [e1, ← e2, out]
    rfl
  exact ⟨g', ⟨go.step D, by rw [red]; exact sy.step go D, by rw [red], by rw [red]⟩, go.adds D⟩

variable {G} {g : ℕ → Ghost Mem}
  (hg : ∀ t, Agree G t (g t) ∧ Adds G.κ G.coins (G.state rules t) (g t) (G.state rules (t + 1)) (G.event rules t) (g (t + 1)))

include hg in
theorem ghost_le {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : (g t₁).Le (g t₂) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (hg _).2.le

include hg in
theorem ghost_stood (t : ℕ) : ∀ c H m₀, g t c = some (H, m₀) → ∃ t₀ ≤ t, H ∈ (G.state rules t₀).log.entries := by
  induction t with
  | zero =>
    intro c H m₀ e
    have := (hg 0).1.1.bound c H m₀ e
    have z : (G.state rules 0).log.count = 0 := rfl
    omega
  | succ t ih =>
    intro c H m₀ e
    rcases (hg t).2.last c H m₀ e with h | h
    · exact ⟨_, le_rfl, h⟩
    · exact (ih c H m₀ h).imp fun _ h => ⟨h.1.trans (Nat.le_succ _), h.2⟩

theorem chainClaim : ChainClaim := by
  intro Mem File Coins G
  obtain ⟨g, hg⟩ := ghosts G
  have meet : ∀ {t₁ t₂ c H₁ H₂ m₁ m₂}, g t₁ c = some (H₁, m₁) → g t₂ c = some (H₂, m₂) →
      m₁ = m₂ ∧ ∃ H, H₁.Below H ∧ H₂.Below H := fun {t₁ t₂ _ _ _ _ _} e₁ e₂ => by
    obtain ⟨H, e, b⟩ := ghost_le hg (le_max_left t₁ t₂) _ _ _ e₁
    obtain ⟨H', e', b'⟩ := ghost_le hg (le_max_right t₁ t₂) _ _ _ e₂
    obtain ⟨rfl, rfl⟩ : H = H' ∧ _ = _ := by simpa [e] using e'
    exact ⟨rfl, H, b, b'⟩
  refine ⟨fun t₁ t₂ le h₁ m₁ h₂ m₂ hc => ⟨?_, ?_⟩, fun t => ?_, fun t₁ t₂ p₁ m₁ p₂ m₂ hc hp => ?_,
    fun t₁ t₂ h₁ h₂ i o₁ o₂ e₁ e₂ hc => ?_⟩
  · obtain ⟨a, ea⟩ := (hg t₁).1.1.entry h₁ m₁
    obtain ⟨b, eb⟩ := (hg t₂).1.1.entry h₂ m₂
    obtain ⟨H, e, bl⟩ := ghost_le hg le _ _ _ ea
    obtain ⟨rfl, -⟩ : H = h₂ ∧ a = b := by simpa [← hc, e] using eb
    exact bl
  · rintro rfl t l₁ l₂
    by_contra out
    obtain ⟨a, ea⟩ := (hg t₁).1.1.entry h₁ m₁
    have : ∀ u, t ≤ u → h₁ ∉ (G.state rules u).log.entries := fun u hu => by
      induction hu with
      | refl => exact out
      | @step u hu ih =>
        intro m
        obtain ⟨H, e, bl⟩ := ghost_le hg (l₁.trans hu) _ _ _ ea
        exact ((hg u).2.new h₁ m).elim ih fun h => h ⟨H, a, e, bl⟩
    exact this t₂ l₂ m₂
  · induction t with
    | zero => intro p m; exact absurd m List.not_mem_nil
    | succ t ih =>
      intro p m
      rcases (hg t).2.stood p m with h | ⟨q, hq, e⟩
      · exact ⟨_, le_rfl, h⟩
      · exact (ih q hq).imp fun _ h => ⟨h.1.trans (Nat.le_succ _), e ▸ h.2⟩
  · obtain ⟨H₁, a, e₁, b₁, l₁, q₁, -⟩ := (hg t₁).1.1.procs p₁ m₁
    obtain ⟨H₂, b, e₂, b₂, l₂, q₂, -⟩ := (hg t₂).1.1.procs p₂ m₂
    obtain ⟨rfl, H, c₁, c₂⟩ := meet e₁ (hc ▸ e₂)
    rw [q₁, q₂, ← (b₁.trans c₁).memAt a l₁, ← (b₂.trans c₂).memAt a l₂, hp]
  · obtain ⟨H₁, a, g₁, b₁, l₁, rfl⟩ := (hg t₁).2.showed _ _ _ e₁
    obtain ⟨H₂, b, g₂, b₂, l₂, rfl⟩ := (hg t₂).2.showed _ _ _ e₂
    obtain ⟨rfl, H, c₁, c₂⟩ := meet g₁ (hc ▸ g₂)
    exact ⟨by rw [← (b₁.trans c₁).get l₁, ← (b₂.trans c₂).get l₂], by rw [← (b₁.trans c₁).outAt a l₁, ← (b₂.trans c₂).outAt a l₂]⟩

theorem orderClaim : OrderClaim := by
  intro Mem File Coins G t
  obtain ⟨g, hg⟩ := ghosts G
  obtain ⟨go, sy, -, e⟩ := (hg t).1
  refine ⟨e, sy.store, sy.file, sy.marks, sy.setups, fun c ρ hr => ?_⟩
  obtain ⟨H, m₀, eg, P, -⟩ := sy.runs c ρ hr
  obtain ⟨t₀, le, m⟩ := ghost_stood hg t c H m₀ eg
  exact ⟨t₀, le, H, m, (go.bound c H m₀ eg).1, P.task.symm, P.parts ▸ (List.take_prefix _ _).map _⟩

end Glaze.Lasting.Copies
