import SeedEngine.Proof.Game.MidPlainCalls
import Common.Tools.Given
/-! Steps in which both worlds draw alike and the links stay unread. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

theorem post_passes (hm : ∃ u, Matches X m Γ u) {u : G.Table} (hu : u ∈ (post X m Γ).support) : Matches X m Γ u := by
  obtain ⟨w, hw⟩ := hm
  unfold post given at hu
  rw [dif_pos ⟨w, hw, by simp⟩] at hu
  exact ((PMF.mem_support_filter_iff _).1 hu).1

theorem post_congr {m' : Mid G} {Γ' : Ghost G} (e : ∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) : post X m' Γ' = post X m Γ := by
  unfold post
  rw [show Matches X m' Γ' = Matches X m Γ from funext fun u => propext (e u)]

/-- Both worlds draw `b` from one distribution, and the logs that the links must match stay. -/
theorem alike (hm : ∃ u, Matches X m Γ u) {β γ : Type} (ν : PMF γ) (a : γ → β) (m' : γ → Mid G) (Γ' : γ → Ghost G)
    {left : G.Table → PMF (β × G.Real × Tape G)} {right : PMF (β × Mid G)}
    (hl : ∀ u, Matches X m Γ u → left u = ν.map fun b => (a b, realOf (m' b) (Γ' b) u))
    (hr : right = ν.map fun b => (a b, m' b))
    (hb : ∀ b ∈ ν.support, ¬ (m' b).2.2.bad → Inv X M (m' b) (Γ' b) none ∧ ∀ u, Matches X (m' b) (Γ' b) u ↔ Matches X m Γ u) :
    Linked X M m Γ left right 0 := fun φ ψ h1 h2 h3 => by
  rw [add_zero, hr, mean_map]
  have : mean (post X m Γ) (fun u => mean (left u) fun r => φ r.1 r.2) =
      mean ν fun b => mean (post X m Γ) fun u => φ (a b) (realOf (m' b) (Γ' b) u) := by
    rw [← mean_comm]
    exact mean_congr _ fun u hu => by rw [hl u (post_passes hm hu), mean_map]
  rw [this]
  refine mean_mono _ fun b hb' => ?_
  by_cases bad : (m' b).2.2.bad
  · exact (mean_le_one _ fun u => h1 _ _).trans (h2 _ _ (.inl bad))
  · obtain ⟨k, e⟩ := hb b hb' bad
    rw [← post_congr e]
    exact h3 _ _ _ ⟨k, hm.imp fun u hu => (e u).2 hu⟩

theorem same (hm : ∃ u, Matches X m Γ u) {β : Type} (a : β) (m' : Mid G) (Γ' : Ghost G)
    {left : G.Table → PMF (β × G.Real × Tape G)} {right : PMF (β × Mid G)}
    (hl : ∀ u, Matches X m Γ u → left u = .pure (a, realOf m' Γ' u)) (hr : right = .pure (a, m'))
    (hi : Inv X M m' Γ' none) (he : ∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) : Linked X M m Γ left right 0 :=
  alike hm (.pure ()) (fun _ => a) (fun _ => m') (fun _ => Γ') (fun u hu => by rw [hl u hu, PMF.pure_map])
    (by rw [hr, PMF.pure_map]) fun _ _ _ => ⟨hi, he⟩

theorem keeps_pure {β : Type} {a : β} {m' : Mid G} {Γ' : Ghost G} {right : PMF (β × Mid G)} (hr : right = .pure (a, m'))
    (hi : Inv X M m' Γ' none) : Keeps X M right := fun r h _ => by
  rw [hr, PMF.mem_support_pure_iff] at h
  subst h
  exact ⟨Γ', hi⟩

theorem realHost_pure {c : G.Call} {s s' : G.Real} {Tp : Tape G} {a : Call.Ans G c} (e : engine₀ X c s = pure (a, s')) :
    realHost X c (s, Tp) = .pure (a, s', Tp) := by
  unfold realHost under
  simp only [e]
  exact PMF.pure_map _ _

theorem realRun_over (hh : Γ.hist i n = some h) :
    realRun ({ m.1 with runs := put m.1.runs i n .over },
      { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2) Γ = put (realRun m Γ) i n .stopped := by
  funext i' n'
  by_cases e : i' = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e
    simp only [realRun, put_self, hh]
  · simp only [realRun, put_ne _ _ e]

theorem realRun_live (hh : Γ.hist i n = some h) {c : G.Copy} (hr : m.1.runs i n = .live c) : realRun m Γ i n = .live h.L := by
  simp only [realRun, hh, hr]

theorem realRun_joining (hh : Γ.hist i n = some h) {c : G.Copy} (hr : m.1.runs i n = .joining c) :
    realRun m Γ i n = .joining h.L := by
  simp only [realRun, hh, hr]

/-- A run that is live in the simulator has a history. -/
theorem hist_of (hs : Inv X M m Γ pend) (hr : m.1.runs i n ≠ .unused) : ∃ h, Γ.hist i n = some h := by
  cases e : Γ.hist i n with
  | none => exact absurd (hs.idle i n e).1 hr
  | some h => exact ⟨h, rfl⟩

theorem realRun_not_live (hr : ∀ c, m.1.runs i n ≠ .live c) (L : G.Live) : realRun m Γ i n ≠ .live L := by
  unfold realRun
  split
  · nofun
  · next e _ => exact absurd e (hr _)
  · split <;> nofun
  · nofun

theorem realRun_not_joining (hr : ∀ c, m.1.runs i n ≠ .joining c) (L : G.Live) : realRun m Γ i n ≠ .joining L := by
  unfold realRun
  split
  · next e _ => exact absurd e (hr _)
  · nofun
  · split <;> nofun
  · nofun

end Plain

end SeedEngine.Proof.Game
