import Common.Channels.Proof.BoardBase
/-! # How the parties' states, the simulator's records and the board fit together -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}

structure Shape (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (b : Board ρ) (shown : Γ.View → τ.Id → Option ρ.V)
    (opened : Γ.View → τ.Id → Option ρ.D) (w : Extra Γ) : Prop where
  offer : ∀ i e a, cur i = some e → e.releases = some a → (∃ σ, b.offer i = some (a, σ)) ∧ ((loc i).own a).isSome
  sent : ∀ j a, (loc j).sent a ↔ (b.sent a j).isSome
  used : ∀ j c, (loc j).used c ↔ b.used j c
  own : ∀ j a h c r, (loc j).own a = some (h, c, r) → ρ.Member j a ∧ (loc j).used (ρ.ctx a.1) ∧ (w.xD (a, h) j).isSome ∧
    ((loc j).got a = none → w.o (ρ.ctx a.1) j = some (c, none, none))
  uniq : ∀ j a a', ((loc j).own a).isSome → ((loc j).own a').isSome → ρ.ctx a.1 = ρ.ctx a'.1 → a = a'
  vowed : ∀ j a, (b.vowed a j).isSome → ((loc j).own a).isSome
  counted : ∀ j a, ((loc j).got a).isSome ↔ (b.counted a j).isSome
  got : ∀ j a, ((loc j).got a).isSome → ((loc j).own a).isSome
  xV : ∀ v j, (∀ x, w.xV v j = some x → b.sent v.1 j = some x) ∧ ((w.xV v j).isSome ↔ (shown v j).isSome)
  xD : ∀ v j δ, w.xD v j = some δ → b.vowed v.1 j = some δ ∧ ∃ c r, (loc j).own v.1 = some (v.2, c, r)
  opened : ∀ v j, (opened v j).isSome ↔ (w.xD v j).isSome ∧ (b.counted v.1 j).isSome
  free : ∀ j c, ¬ (loc j).used c → w.o c j = none
variable {loc : τ.Id → Γ.Local} {cur : τ.Id → Option Γ.Proof} {b : Board ρ} {shown : Γ.View → τ.Id → Option ρ.V}
  {opened : Γ.View → τ.Id → Option ρ.D} {w : Extra Γ} (h : Shape loc cur b shown opened w) {i : τ.Id}
theorem Shape.init : Shape (Γ := Γ) (fun _ => .init Γ) (fun _ => none) (.init ρ) (fun _ _ => none) (fun _ _ => none)
    ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩ := by
  constructor <;> simp [Local.init, Board.init]
include h
/-- Changes that touch histories, failed checks, heads, leaves, and the offer with the accepted reply of one party. -/
theorem Shape.same {l : Γ.Local} {b' : Board ρ} {cur' : τ.Id → Option Γ.Proof}
    (hl : l.sent = (loc i).sent ∧ l.used = (loc i).used ∧ l.own = (loc i).own ∧ l.got = (loc i).got)
    (hb : b'.sent = b.sent ∧ b'.vowed = b.vowed ∧ b'.counted = b.counted ∧ b'.used = b.used)
    (ho : ∀ j e a, cur' j = some e → e.releases = some a → (∃ σ, b'.offer j = some (a, σ)) ∧ ((loc j).own a).isSome) :
    Shape (update loc i l) cur' b' shown opened w := by
  have e (j) : (update loc i l j).sent = (loc j).sent ∧ (update loc i l j).used = (loc j).used ∧
      (update loc i l j).own = (loc j).own ∧ (update loc i l j).got = (loc j).got := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact hl
    · rw [update_of_ne c]; exact ⟨rfl, rfl, rfl, rfl⟩
  constructor <;> simp only [(e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  exacts [ho, h.sent, h.used, h.own, h.uniq, h.vowed, h.counted, h.got, h.xV, h.xD, h.opened, h.free]
theorem Shape.send {a : ρ.At} (hm : ρ.Member i a) (hs : ¬ (loc i).sent a) (x m : ρ.V) (hist : Γ.Hist) :
    Shape (update loc i { loc i with sent := fun c => (loc i).sent c ∨ c = a }) cur (b.act bad i (.send a x)).2
      (put shown (a, hist) i m) opened { w with xV := put w.xV (a, hist) i x } := by
  have n : b.sent a i = none := by simpa [h.sent] using hs
  have e (j) : let l := update loc i { loc i with sent := fun c => (loc i).sent c ∨ c = a } j
      l.used = (loc j).used ∧ l.own = (loc j).own ∧ l.got = (loc j).got := by
    by_cases c : j = i
    · subst c; simp
    · simp [c]
  constructor <;> simp only [(e _).1, (e _).2.1, (e _).2.2, Board.act, if_pos (And.intro hm n)]
  case sent =>
    intro j a'
    by_cases c : a' = a ∧ j = i
    · obtain ⟨rfl, rfl⟩ := c; simp [put_self]
    · rw [put_of_ne _ _ c, ← h.sent]
      by_cases c' : j = i
      · subst c'; simpa using fun e => absurd ⟨e, rfl⟩ c
      · rw [update_of_ne c']
  case xV =>
    intro v j
    by_cases c : v = (a, hist) ∧ j = i
    · obtain ⟨rfl, rfl⟩ := c; simp [put_self]
    · rw [put_of_ne _ _ c, put_of_ne _ _ c]
      refine ⟨fun y hy => ?_, (h.xV v j).2⟩
      have := (h.xV v j).1 y hy
      rwa [put_of_ne _ _ fun ⟨e, e'⟩ => by rw [e, e', n] at this; cases this]
  exacts [h.offer, h.used, h.own, h.uniq, h.vowed, h.counted, h.got, h.xD, h.opened, h.free]
theorem Shape.commit {a : ρ.At} (hm : ρ.Member i a) (hu : ¬ (loc i).used (ρ.ctx a.1)) (δ : ρ.D) (n : ℕ) (c : Γ.Com) :
    Shape (update loc i ((loc i).vow n a c default)) cur (b.act bad i (.commit a δ)).2 shown opened
      { w with xD := put w.xD (a, (loc i).hist n) i δ, o := put w.o (ρ.ctx a.1) i (c, none, none) } := by
  have ok : ρ.Member i a ∧ ¬ b.used i (ρ.ctx a.1) := ⟨hm, fun u => hu ((h.used ..).2 u)⟩
  have far {a' : ρ.At} (o : ((loc i).own a').isSome) : ρ.ctx a'.1 ≠ ρ.ctx a.1 := fun e => by
    obtain ⟨⟨h', c', r'⟩, o⟩ := Option.isSome_iff_exists.1 o
    exact hu (e ▸ (h.own _ _ _ _ _ o).2.1)
  have no : (loc i).own a = none := by_contra fun o => far (Option.isSome_iff_ne_none.2 o) rfl
  have e (j) : let l := update loc i ((loc i).vow n a c default) j
      l.sent = (loc j).sent ∧ l.got = (loc j).got ∧ (∀ x, l.used x ↔ (loc j).used x ∨ j = i ∧ x = ρ.ctx a.1) ∧
        ∀ a', l.own a' = if a' = a ∧ j = i then some ((loc i).hist n, c, default) else (loc j).own a' := by
    by_cases k : j = i
    · subst k; simp [Local.vow, update_apply]
    · simp [k]
  have keep {j a'} (o : ((loc j).own a').isSome) : ¬ (a' = a ∧ j = i) := fun ⟨e, e'⟩ => by simp [e, e', no] at o
  constructor <;> simp only [(e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2, Board.act, if_pos ok]
  · exact fun j e a' h1 h2 => ⟨(h.offer j e a' h1 h2).1, by rw [if_neg (keep (h.offer j e a' h1 h2).2)]; exact (h.offer j e a' h1 h2).2⟩
  · exact h.sent
  · simp [h.used, ok]
  · intro j a' h' c' r' o
    split_ifs at o with k
    · obtain ⟨rfl, rfl⟩ := k
      cases o
      simp [hm, put_self]
    · have := h.own _ _ _ _ _ o
      refine ⟨this.1, .inl this.2.1, put_some _ this.2.2.1, fun g => ?_⟩
      rw [put_of_ne _ _ fun ⟨e, e'⟩ => far (by rw [← e', o]; rfl) e]
      exact this.2.2.2 g
  · intro j a₁ a₂ o₁ o₂ e
    split_ifs at o₁ o₂ with k₁ k₂ k₂
    · rw [k₁.1, k₂.1]
    · exact absurd (k₁.1 ▸ e).symm (far (k₁.2 ▸ o₂))
    · exact absurd (k₂.1 ▸ e) (far (k₂.2 ▸ o₁))
    · exact h.uniq j _ _ o₁ o₂ e
  · intro j a' v
    split_ifs with k
    · rfl
    · exact h.vowed _ _ (by rwa [put_of_ne _ _ k] at v)
  · exact h.counted
  · exact fun j a' g => by rw [if_neg (keep (h.got j a' g))]; exact h.got j a' g
  · exact h.xV
  · intro v j δ' x
    by_cases k : v = (a, (loc i).hist n) ∧ j = i
    · obtain ⟨rfl, rfl⟩ := k
      rw [put_self] at x
      simp [put_self, ← x]
    · rw [put_of_ne _ _ k] at x
      obtain ⟨h1, c', r', h2⟩ := h.xD v j δ' x
      have := keep (j := j) (a' := v.1) (by rw [h2]; rfl)
      rw [put_of_ne _ _ this, if_neg this]
      exact ⟨h1, c', r', h2⟩
  · intro v j
    rw [h.opened]
    refine and_congr_left fun k => ?_
    rw [put_of_ne _ _ fun ⟨e, e'⟩ => keep (h.got _ _ ((h.counted ..).2 k)) ⟨by rw [e], e'⟩]
  · intro j x u
    rw [put_of_ne _ _ fun ⟨e, e'⟩ => u (.inr ⟨e', e⟩)]
    exact h.free j x fun k => u (.inl k)
theorem Shape.release {a : ρ.At} {hist c r₀ σ} (o : (loc i).own a = some (hist, c, r₀)) (g : (loc i).got a = none)
    (ho : b.offer i = some (a, σ)) {l : Γ.Local} {L r} (m : ρ.D)
    (hl : l.sent = (loc i).sent ∧ l.used = (loc i).used ∧ l.own = update (loc i).own a (some (hist, c, r)) ∧
      l.got = update (loc i).got a (some L)) :
    (b.act bad i (.release a)).2 = { b with counted := put b.counted a i σ, heads := b.heads ++ [.release a] } ∧
    Shape (update loc i l) cur (b.act bad i (.release a)).2 shown (put opened (a, hist) i m)
      { w with o := put w.o (ρ.ctx a.1) i (c, none, some r) } := by
  obtain ⟨δ, x⟩ := Option.isSome_iff_exists.1 (h.own _ _ _ _ _ o).2.2.1
  have eb : (b.act bad i (.release a)).2 = { b with counted := put b.counted a i σ, heads := b.heads ++ [.release a] } := by
    simp only [Board.act, ho]
    rw [if_pos ⟨trivial, by simp [(h.xD _ _ _ x).1], by simpa [g] using h.counted i a⟩]
  have e (j) : let l := update loc i l j
      l.sent = (loc j).sent ∧ l.used = (loc j).used ∧
        (∀ a', l.own a' = if a' = a ∧ j = i then some (hist, c, r) else (loc j).own a') ∧
        ∀ a', l.got a' = if a' = a ∧ j = i then some L else (loc j).got a' := by
    by_cases k : j = i
    · subst k; simp [hl, update_apply]
    · simp [k]
  have iso (j a') : (if a' = a ∧ j = i then some (hist, c, r) else (loc j).own a').isSome ↔ ((loc j).own a').isSome := by
    split_ifs with k
    · simp [k.1, k.2, o]
    · rfl
  refine ⟨eb, ?_⟩
  constructor <;> simp only [(e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2, eb, iso]
  case own =>
    intro j a' h' c' r' o'
    split_ifs at o' ⊢ with k
    · obtain ⟨rfl, rfl⟩ := k
      cases o'
      exact ⟨(h.own _ _ _ _ _ o).1, (h.own _ _ _ _ _ o).2.1, (h.own _ _ _ _ _ o).2.2.1, nofun⟩
    · have := h.own _ _ _ _ _ o'
      refine ⟨this.1, this.2.1, this.2.2.1, fun g' => ?_⟩
      rw [put_of_ne _ _ fun ⟨e, e'⟩ => k ⟨h.uniq i _ _ (by rw [← e', o']; rfl) (by rw [o]; rfl) e, e'⟩]
      exact this.2.2.2 g'
  case counted =>
    intro j a'
    split_ifs with k
    · simp [k.1, k.2, put_self]
    · rw [put_of_ne _ _ k, h.counted]
  case got =>
    intro j a' g'
    split_ifs at g' with k
    · simp [k.1, k.2, o]
    · exact h.got _ _ g'
  case xD =>
    intro v j δ' x'
    obtain ⟨h1, c', r', h2⟩ := h.xD v j δ' x'
    refine ⟨h1, ?_⟩
    split_ifs with k
    · rw [k.1, k.2, o] at h2; cases h2; exact ⟨_, _, rfl⟩
    · exact ⟨c', r', h2⟩
  case opened =>
    intro v j
    by_cases k : v = (a, hist) ∧ j = i
    · obtain ⟨rfl, rfl⟩ := k; simp [put_self, x]
    · rw [put_of_ne _ _ k, h.opened]
      refine and_congr_right fun y => ?_
      obtain ⟨δ', y⟩ := Option.isSome_iff_exists.1 y
      obtain ⟨-, c', r', h2⟩ := h.xD v j δ' y
      rw [put_of_ne _ _ fun ⟨e1, e2⟩ => k ⟨Prod.ext e1 (by rw [e1, e2, o] at h2; cases h2; rfl), e2⟩]
  case free =>
    intro j x u
    rw [put_of_ne _ _ fun ⟨e, e'⟩ => u (by rw [e, e']; exact (h.own _ _ _ _ _ o).2.1)]
    exact h.free j x u
  exacts [h.offer, h.sent, h.used, h.uniq, h.vowed, h.xV]
end Common.Channels
