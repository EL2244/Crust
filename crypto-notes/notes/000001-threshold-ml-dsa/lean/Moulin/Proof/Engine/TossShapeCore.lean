import Moulin.Proof.Engine.TossPlan
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {β : Type} {old : Prop} {n : ℕ} {left left' : Set Echo} {p : PartyProg G β}

def SameLeft (left left' : Set Echo) : Prop := ∀ e : Echo, (e = .two ∨ e = .three) → (e ∈ left ↔ e ∈ left')

theorem Shape.congr (h : Shape old n left p) (hl : SameLeft left left') : Shape old n left' p := by
  induction h generalizing left' with
  | ret a n left => exact .ret a n left'
  | coin _ ih => exact .coin fun i => ih i hl
  | draw _ ih => exact .draw fun z => ih z hl
  | calm hm hk he _ ih => exact .calm hm hk he fun got => ih got hl
  | @toss m k n left e ho he hc _ ih =>
    refine .toss ho he ?_ fun got => ih got ?_
    · rcases hc with hc | ⟨h23, hin, hn⟩
      · exact .inl hc
      · exact .inr ⟨h23, (hl _ h23).1 hin, hn⟩
    · intro e' he'
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      rw [hl e' he']

theorem Fours.mono {q : PartyProg G β} {a b : ℕ} (h : Fours q a) (hab : a ≤ b) : Fours q b := by
  induction h generalizing b with
  | ret x _ => exact .ret x b
  | coin _ ih => exact .coin fun i => ih i hab
  | draw _ ih => exact .draw fun z => ih z hab
  | fly he _ ih => exact .fly he fun got => ih got hab
  | @four m k a _ ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact .four fun got => ih got (by omega)

variable (G) in
def coinsEquiv : Fin (Fintype.card (Coins G) - 1 + 1) ≃ Coins G :=
  (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm
theorem unif_bind_eq (f : Coins G → PartyProg G β) : (Coin.unif (Coins G) >>= f : PartyProg G β) =
    .coin (Fintype.card (Coins G) - 1) fun i => f (coinsEquiv G i) := rfl
theorem Fours.pos_four {m : Sent G} {k : Got G → PartyProg G β} {a : ℕ} (h : Fours (.ask (.send m) k) a) (he : m.echo = some .four) :
    1 ≤ a := by
  cases h with
  | fly h' _ => exact absurd he h'
  | four _ => omega

theorem next_toss {m₀ : Sent G} {k₀ : Got G → PartyProg G β} {y : Halt G β}
    (h : Next (Coin.unif (Coins G) >>= fun v => .ask (.send { m₀ with coin := some v }) k₀) y) :
    ∃ v, y = .inr ({ m₀ with coin := some v }, k₀) := by
  rw [unif_bind_eq] at h
  cases h with | coin i h => cases h; exact ⟨_, rfl⟩
theorem next_toss_of (m₀ : Sent G) (k₀ : Got G → PartyProg G β) (v : Coins G) :
    Next (Coin.unif (Coins G) >>= fun v => .ask (.send { m₀ with coin := some v }) k₀) (.inr ({ m₀ with coin := some v }, k₀)) := by
  rw [unif_bind_eq]
  obtain ⟨i, rfl⟩ := (coinsEquiv G).surjective v
  exact .coin i (.fly _ _)
theorem fours_toss {m₀ : Sent G} {k₀ : Got G → PartyProg G β} {a : ℕ}
    (h : Fours (Coin.unif (Coins G) >>= fun v => .ask (.send { m₀ with coin := some v }) k₀) a) (v : Coins G) :
    Fours (.ask (.send { m₀ with coin := some v }) k₀) a := by
  rw [unif_bind_eq] at h
  cases h with | coin h =>
  obtain ⟨i, rfl⟩ := (coinsEquiv G).surjective v
  exact h i

theorem Fours.after {m : Sent G} {k : Got G → PartyProg G β} {a : ℕ} (h : Fours (.ask (.send m) k) a) (got : Got G) :
    (m.echo ≠ some .four → Fours (k got) a) ∧ (m.echo = some .four → ∃ b, a = b + 1 ∧ Fours (k got) b) := by
  cases h with
  | fly he hk => exact ⟨fun _ => hk got, fun h' => absurd h' he⟩
  | @four _ _ b hk => exact ⟨fun _ => (hk got).mono (Nat.le_succ b), fun _ => ⟨b, rfl, hk got⟩⟩

theorem tossed_ne_gate {e : Echo} (h : e.Tossed) : e ≠ .final := by rcases h with rfl | rfl | rfl <;> nofun
theorem not_tossed_four : ¬ Echo.Tossed .four := by rintro (h | h | h) <;> cases h
theorem sent_coin_none {m : Sent G} (h : m.coin = none) (v : Coins G) : { m with coin := m.coin.map fun _ => v } = m := by
  cases m; cases h; rfl

theorem Shaped.next {m : Sent G} {k : Got G → PartyProg G β} (h : Shaped old n left p) (hn : Next p (.inr (m, k))) :
    ∃ left' ⊆ left, Waits old n left' m.echo k ∧ (∀ e ∈ m.echo, e ≠ .one → e ∈ left ∧ e ∉ left') ∧
      (m.coin.isSome ↔ old ∧ ∃ e ∈ m.echo, e.Tossed) := by
  obtain ⟨hs, h4⟩ := h
  induction hs with
  | ret a n left => cases hn
  | coin _ ih => cases hn with | coin i hn => cases h4 with | coin h4 => exact ih i hn (h4 i)
  | draw _ ih => cases hn with | draw z hn => cases h4 with | draw h4 => exact ih z hn (h4 z)
  | @calm m₀ k₀ n left hm hk he hs _ =>
    cases hn
    by_cases h4e : m.echo = some .four
    · have hin : Echo.four ∈ left := by
        by_contra hin
        have := h4.pos_four h4e
        rw [if_neg hin] at this
        omega
      rw [if_pos hin] at h4
      refine ⟨left \ {.four}, Set.sdiff_subset, ⟨fun got => ⟨(hs got).congr fun e he => ?_, ?_⟩, ?_, ?_, fun _ => hk⟩,
        ?_, ?_⟩
      · rcases he with rfl | rfl <;> simp
      · obtain ⟨b, hb, h'⟩ := (h4.after got).2 h4e
        have : b = 0 := by omega
        subst this
        simpa using h'
      · rw [h4e]; constructor
        · intro h; cases h
        · intro h1; rcases he with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, h2⟩
          · rw [he] at h4e; cases h4e
          · rw [he] at h4e; cases h4e
          · omega
      · intro e' he'; rw [h4e] at he'; cases he'
        refine ⟨nofun, fun _ => ?_⟩
        rcases he with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, h2⟩
        · rw [he] at h4e; cases h4e
        · rw [he] at h4e; cases h4e
        · exact h2
      · intro e' he' _; rw [h4e] at he'; cases he'; simp [hin]
      · rw [hm, h4e]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro _; rintro ⟨e', he', ht⟩; cases he'; exact not_tossed_four ht
    · refine ⟨left, le_rfl, ⟨fun got => ⟨hs got, (h4.after got).1 h4e⟩, ?_, ?_, fun _ => hk⟩, ?_, ?_⟩
      · rcases he with ⟨he, h1⟩ | ⟨he, h1, -⟩ | ⟨he, -⟩
        · rw [he]; simp [h1]
        · rw [he]; simp [h1]
        · exact absurd he h4e
      · intro e' he'
        rcases he with ⟨he, -⟩ | ⟨he, -, -⟩ | ⟨he, -⟩
        · rw [he] at he'; cases he'
        · rw [he] at he'; cases he'; exact ⟨nofun, fun h => absurd rfl h⟩
        · exact absurd he h4e
      · intro e' he' hne
        rcases he with ⟨he, -⟩ | ⟨he, -, -⟩ | ⟨he, -⟩
        · rw [he] at he'; cases he'
        · rw [he] at he'; cases he'; exact absurd rfl hne
        · exact absurd he h4e
      · rw [hm]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro ho; rintro ⟨e', he', ht⟩
        rcases he with ⟨he, -⟩ | ⟨he, -, hno⟩ | ⟨he, -⟩
        · rw [he] at he'; cases he'
        · exact hno ho
        · exact absurd he h4e
  | @toss m₀ k₀ n left e ho he hc hs _ =>
    obtain ⟨v, hv⟩ := next_toss hn
    cases hv
    have h4' := fours_toss h4 v
    have hne4 : e ≠ .four := by rcases hc with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ <;> nofun
    have he' : ({ m₀ with coin := some v } : Sent G).echo = some e := he
    refine ⟨left \ {e}, Set.sdiff_subset, ⟨fun got => ⟨hs got, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have := (h4'.after got).1 (by rw [he']; simpa using hne4)
      have hsame : (Echo.four ∈ left \ {e}) ↔ Echo.four ∈ left := by simp [Ne.symm hne4]
      simpa only [hsame] using this
    · rw [he']; rcases hc with ⟨rfl, h1⟩ | ⟨h23, -, h2⟩
      · simp [h1]
      · constructor
        · intro h; cases h; rcases h23 with h | h <;> cases h
        · intro h1; omega
    · intro e' he''; rw [he'] at he''; cases he''
      refine ⟨?_, fun hne => ?_⟩
      · rcases hc with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ <;> nofun
      · rcases hc with ⟨rfl, -⟩ | ⟨-, -, h2⟩
        · exact absurd rfl hne
        · exact h2
    · intro hno; exfalso; apply hno
      refine ⟨ho, e, he', ?_⟩
      rcases hc with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro e' he'' hne; rw [he'] at he''; cases he''
      rcases hc with ⟨rfl, -⟩ | ⟨-, hin, -⟩
      · exact absurd rfl hne
      · exact ⟨hin, by simp⟩
    · simp only [Option.isSome_some, true_iff]
      refine ⟨ho, e, he', ?_⟩
      rcases hc with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

theorem Shape.next_recoin {y : Halt G β} (h : Shape old n left p) (hn : Next p y) (v : Coins G) : Next p (recoin v y) := by
  induction h with
  | ret a n left => cases hn; exact .ret a
  | coin _ ih => cases hn with | coin i hn => exact .coin i (ih i hn)
  | draw _ ih => cases hn with | draw z hn => exact .draw z (ih z hn)
  | @calm m₀ k₀ n left hm hk he hs _ =>
    cases hn
    show Next _ (.inr ({ m₀ with coin := m₀.coin.map fun _ => v }, k₀))
    rw [sent_coin_none hm]; exact .fly _ _
  | @toss m₀ k₀ n left e ho he hc hs _ =>
    obtain ⟨v', rfl⟩ := next_toss hn
    exact next_toss_of m₀ k₀ v

theorem Shape.mean_recoin (h : Shape old n left p) (H : Bytes → Out) (U : Upper F) (exact : Bool) (u : U.σ)
    (g : Halt G β × U.σ → ℝ≥0∞) : mean (lawU H U (advance exact p) u) g =
      mean (lawU H U (advance exact p) u) fun r => mean (Common.unif (Coins G)) fun v => g (recoin v r.1, r.2) := by
  induction h generalizing u with
  | ret a n left =>
    show mean (lawU H U (pure (Sum.inl a)) u) g = mean (lawU H U (pure (Sum.inl a)) u) _
    simp only [lawU_pure, mean_pure]
    exact (mean_const _ _).symm
  | coin _ ih =>
    show mean (lawU H U (.coin _ fun i => advance exact _) u) g = mean (lawU H U (.coin _ fun i => advance exact _) u) _
    simp only [lawU_coin, mean_bind]
    exact mean_congr _ fun i _ => ih i u
  | @draw l k n left _ ih =>
    show mean (lawU H U (Coin.call (Top.draw exact l) >>= fun z => advance exact (k z)) u) g =
      mean (lawU H U (Coin.call (Top.draw exact l) >>= fun z => advance exact (k z)) u) _
    simp only [lawU_bind, mean_bind]
    exact mean_congr _ fun r _ => ih r.1 r.2
  | @calm m₀ k₀ n left hm hk he hs _ =>
    show mean (lawU H U (pure (Sum.inr (m₀, k₀))) u) g = mean (lawU H U (pure (Sum.inr (m₀, k₀))) u) _
    simp only [lawU_pure, mean_pure]
    simp only [recoin, sent_coin_none hm]
    exact (mean_const _ _).symm
  | @toss m₀ k₀ n left e ho he hc hs _ =>
    let eq := coinsEquiv G
    have hadv : advance (F := F) exact (Coin.unif (Coins G) >>= fun v => .ask (.send { m₀ with coin := some v }) k₀) =
        .coin (Fintype.card (Coins G) - 1) fun i => pure (.inr ({ m₀ with coin := some (eq i) }, k₀)) := by
      rw [unif_bind_eq]; rfl
    rw [hadv]
    simp only [lawU_coin, lawU_pure, mean_bind, mean_pure]
    have hmap : ∀ φ : Coins G → ℝ≥0∞, mean (PMF.uniformOfFintype (Fin (Fintype.card (Coins G) - 1 + 1)))
        (fun i => φ (eq i)) = mean (Common.unif (Coins G)) φ := fun φ => by
      rw [← mean_map, Shared.Circuit.Base.uniform_map_equiv]
    rw [hmap (fun v => g (.inr ({ m₀ with coin := some v }, k₀), u)),
      hmap (fun v' => mean (Common.unif (Coins G)) fun v => g (recoin v (.inr ({ m₀ with coin := some v' }, k₀)), u))]
    exact (mean_const _ _).symm
end Moulin.Engine
