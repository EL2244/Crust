import MoulinMajority.Proof.Blame.Wp
import MoulinMajority.Proof.Invariants.All
import MoulinMajority.Proof.Invariants.Grow
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {m m' : CoordRuns G} {z z' : St U} {ρ : Task G → Plan} {w : World G}

theorem take_cases {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags : List (Tag G)} {apart : Party G → Prop}
    {r : Broadcast G} {p : Private G} {k s b} (hk : a.wait = some k) (hl : a.log.head? = some (s, b)) (bad : p.spoiled ⊆ G.corrupt)
    (own : (if s.spread then p.received false else r.list) a.party = b.entry a.party)
    (tagged : ∀ j ∈ s.echo.erase a.party, j ∉ G.corrupt → ¬ apart j ∧
      ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if s.spread then p.received false else r.list) j) :
    a.take tags apart r p = some (.inr (k r (if s.spread then p.received false else r.list))) ∨
      ∃ i ∈ s.echo.erase a.party ∩ G.corrupt, a.take tags apart r p = some (.inl (.complaint i)) := by
  simp only [Run.take, hk, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [if_neg fun h => h.2 own]
  rcases e : ((s.echo.erase a.party).filter fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧
    τ.2.2 a.party = (if s.spread then p.received false else r.list) j))).min with _ | i
  · exact .inl rfl
  · obtain ⟨hi, h⟩ := mem_filter.1 (mem_of_min e)
    refine .inr ⟨i, mem_inter.2 ⟨hi, ?_⟩, rfl⟩
    rcases h with h | ⟨hc, h⟩
    · exact bad h
    · obtain ⟨h1, τ, hτ, h2⟩ := tagged i hi hc
      exact absurd h (not_or.2 ⟨h1, fun h => h τ hτ h2⟩)

theorem drawn_spec (μ : Mode G Id) (d : Transcript G) : (w.drawn μ d : World G).runs = w.runs ∧ (w.drawn μ d : World G).tags = w.tags ∧
    (w.drawn μ d : World G).committed = w.committed ∧ TablesGrow w (w.drawn μ d) := by
  unfold World.drawn
  rcases d.sid with _ | I
  · exact ⟨rfl, rfl, rfl, .refl w⟩
  · dsimp only
    split_ifs with h
    · exact ⟨rfl, rfl, rfl, .refl w⟩
    · exact ⟨rfl, rfl, rfl, .inr ⟨I, μ.table w, Option.not_isSome_iff_eq_none.1 h, rfl⟩⟩
theorem reply_goes {c r p a q y} (h : Moves ρ w (.reply c r p) y) (ha : w.runs[c]? = some a) (hq : w.hears c r p = some (.inr q)) :
    ∃ (μ : Mode G Id) (w₁ : World G) (v : ℕ → Pair), w₁.runs = w.runs ∧ w₁.tags = w.tags ∧ w₁.committed = w.committed ∧ TablesGrow w w₁ ∧
      (¬ Draws a → v = a.own.2) ∧ y = w₁.settle μ c (heard a r p v) q := by
  obtain ⟨μ, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := drawn_spec (w := w) μ ⟨a.transcript.task, r :: a.transcript.past⟩
  exact ⟨μ, _, _, h1, h2, h3, h4, fun h => if_neg h, answer_reply ρ μ w ha hq⟩
theorem pass_runs (μ : Mode G Id) (a : PrepRun G) (κ : PrepResult G) : (w.commit μ a κ : Response G × World G).2.runs = w.runs := by
  rcases e : a.transcript.sid with _ | I
  · rw [pass_none μ w e]; rfl
  · rw [pass_eq μ w e, World.firstAt]; split_ifs <;> rfl
theorem settle_runs (μ : Mode G Id) (c : ℕ) (a : PrepRun G) (q : PreCommit G (PrepResult G)) :
    ∃ b, (w.settle μ c a q : Response G × World G).2.runs = w.runs.set c b := by
  cases q with
  | done κ => exact ⟨_, pass_runs ..⟩
  | fail => exact ⟨_, rfl⟩
  | send s k => exact ⟨_, rfl⟩
  | ask x k => exact x.elim
theorem start_cases {j t} {y : Response G × World G} (h : Moves ρ w (.start j t) y) :
    (w.Starts j t true ∧ y = (.sent {}, w.begun ρ j t)) ∨ y = (.quiet, w) := by
  obtain ⟨μ, rfl⟩ := h
  rw [answer_start]
  by_cases hs : w.Starts j t (μ.takes t j)
  · exact .inl ⟨⟨hs.1, hs.2.1, hs.2.2.1, rfl, hs.2.2.2.2⟩, if_pos hs⟩
  · exact .inr (if_neg hs)
theorem move_frame {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y) : w.runs.length ≤ y.2.runs.length ∧
    ∀ c < w.runs.length, (∀ r p, x ≠ .reply c r p) → x ≠ .abort c → y.2.runs[c]? = w.runs[c]? := by
  have set {c' : ℕ} {b} (e : y.2.runs = w.runs.set c' b) (hx : (∃ r p, x = .reply c' r p) ∨ x = .abort c') :
      w.runs.length ≤ y.2.runs.length ∧
        ∀ c < w.runs.length, (∀ r p, x ≠ .reply c r p) → x ≠ .abort c → y.2.runs[c]? = w.runs[c]? := by
    refine ⟨by rw [e, List.length_set], fun c _ h1 h2 => ?_⟩
    rw [e, List.getElem?_set_ne]
    rintro rfl
    rcases hx with ⟨r, p, hx⟩ | hx
    · exact h1 r p hx
    · exact h2 hx
  have same (e : y.2 = w) : w.runs.length ≤ y.2.runs.length ∧
      ∀ c < w.runs.length, (∀ r p, x ≠ .reply c r p) → x ≠ .abort c → y.2.runs[c]? = w.runs[c]? := by
    rw [e]; exact ⟨le_rfl, fun _ _ _ _ => rfl⟩
  cases x with
  | look => obtain ⟨μ, rfl⟩ := h; exact same rfl
  | online x => obtain ⟨μ, rfl⟩ := h; exact same rfl
  | start j t =>
    rcases start_cases h with ⟨-, rfl⟩ | rfl
    · exact ⟨by simp [World.begun], fun c hc _ _ => List.getElem?_append_left hc⟩
    · exact same rfl
  | abort c' =>
    obtain ⟨μ, rfl⟩ := h
    rw [answer_stop] at same set ⊢
    rcases e : w.runs[c']? with _ | a
    · rw [e] at same; exact same rfl
    · rw [e] at set; exact set rfl (.inr rfl)
  | reply c' r p =>
    rcases e : w.hears c' r p with _ | x | q
    · obtain ⟨μ, rfl⟩ := h; exact same (congrArg Prod.snd (answer_reply_none ρ μ w e))
    · obtain ⟨a, ha⟩ := hears_inl e
      obtain ⟨μ, rfl⟩ := h
      exact set (congrArg (·.2.runs) (answer_reply_word ρ μ w ha e)) (.inl ⟨_, _, rfl⟩)
    · obtain ⟨a, ha, -⟩ := hears_inr.1 e
      obtain ⟨μ, w₁, v, h1, -, -, -, -, rfl⟩ := reply_goes h ha e
      obtain ⟨b, hb⟩ := settle_runs (w := w₁) μ c' (heard a r p v) q
      exact set (hb.trans (by rw [h1])) (.inl ⟨_, _, rfl⟩)

variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem moves_of {x : Move G} {r} (h : r ∈ (step Task.plan μ x z).support) : Moves Task.plan z.1 x (r.1, r.2.1) :=
  (keeps G _ hG hρ).2.2 U μ x z r h
theorem sane_steady : Steady μ fun z => z.1.Sane Task.plan :=
  fun x z hz _ hr => (keeps G _ hG hρ).2.1 x z.1 _ hz (moves_of hG hρ hr)
theorem grows_step {x : Move G} {r} (hz : z.1.Sane Task.plan) (h : r ∈ (step Task.plan μ x z).support) : z.1.Grows r.2.1 :=
  grows_move hG hρ hz (moves_of hG hρ h)
theorem free_frame (h : Free μ m z z') {c : ℕ} {a} (hc : c ∈ m.prep) (ha : z.1.runs[c]? = some a) : z'.1.runs[c]? = some a := by
  induction h with
  | refl => exact ha
  | tail _ h ih =>
    obtain ⟨x, hx, y, hy⟩ := h
    rw [← ih]
    refine (move_frame (moves_of hG hρ hy)).2 c (List.getElem?_eq_some_iff.1 ih).1 ?_ ?_
    · rintro r p rfl; exact hx hc
    · rintro rfl; exact hx hc
theorem free_grows (h : Free μ m z z') (hz : z.1.Sane Task.plan) : z.1.Grows z'.1 := by
  induction h with
  | refl => exact .refl _
  | tail h₀ h ih => obtain ⟨x, -, y, hy⟩ := h; exact ih.trans (grows_step hG hρ ((sane_steady hG hρ).free h₀ hz) hy)
theorem Waits.free {t : Task G} {h : RoundLog G} {c j} (hw : Waits t h c j m z.1) (hf : Free μ m z z') (le : m.Le m') :
    Waits t h c j m' z'.1 := by
  obtain ⟨hc, a, ha, h⟩ := hw
  exact ⟨le.1 hc, a, free_frame hG hρ hf hc ha, h⟩
end MoulinMajority
