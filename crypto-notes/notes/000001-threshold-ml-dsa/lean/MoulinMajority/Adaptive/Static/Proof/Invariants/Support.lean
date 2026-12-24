-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Support`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Take
open Common
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {α β : Type}

theorem laws_bind_mem {p : Laws U α} {f : α → Laws U β} {s : U.σ} {r : β × U.σ} (h : r ∈ ((p >>= f) s).support) :
    ∃ y ∈ (p s).support, r ∈ (f y.1 y.2).support := by
  have : (p >>= f) s = (p s).bind fun y => f y.1 y.2 := rfl
  rw [this] at h; exact (PMF.mem_support_bind_iff _ _ _).1 h
theorem laws_pure_mem {a : α} {s : U.σ} {r : α × U.σ} (h : r ∈ ((pure a : Laws U α) s).support) : r = (a, s) := by
  have : (pure a : Laws U α) s = PMF.pure (a, s) := rfl
  rw [this, PMF.support_pure] at h; exact h
theorem laws_map_mem {f : α → β} {p : Laws U α} {s : U.σ} {r : β × U.σ} (h : r ∈ ((f <$> p) s).support) :
    ∃ y ∈ (p s).support, r = (f y.1, y.2) := by
  have : (f <$> p) s = (p s).bind fun y => PMF.pure (f y.1, y.2) := rfl
  rw [this] at h
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  rw [PMF.support_pure] at h
  exact ⟨y, hy, h⟩

def frameMode (μ : Mode G (Laws U)) (s : U.σ) (T : Table G) (v : ℕ → Pair) (b : Bool) (f : Party G → OutputShares) (e : Response G) :
    Mode G Id where
  table _ := T
  dither _ _ := v
  takes _ _ := b
  firstCommit _ _ _ := f
  enter _ := e
  online x := ((μ.online x s).support_nonempty.some).1

theorem drawn_point {μ : Mode G (Laws U)} {w W1 : World G} {d : Transcript G} {s s1 : U.σ}
    (h : (W1, s1) ∈ (w.drawn μ d s).support) : ∃ T : Table G, ∀ μ' : Mode G Id, μ'.table w = T → w.drawn μ' d = W1 := by
  unfold World.drawn at h ⊢
  rcases e : d.sid with _ | I
  · rw [e] at h; obtain ⟨rfl, -⟩ := Prod.mk.inj (laws_pure_mem h); exact ⟨0, fun _ _ => rfl⟩
  · rw [e] at h; simp only at h ⊢
    by_cases hl : (w.tables.lookup I).isSome = true
    · rw [if_pos hl] at h; obtain ⟨rfl, -⟩ := Prod.mk.inj (laws_pure_mem h); exact ⟨0, fun _ _ => by rw [if_pos hl]; rfl⟩
    · rw [if_neg hl] at h
      obtain ⟨⟨T, s'⟩, -, h⟩ := laws_map_mem h
      obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact ⟨T, fun μ' hT => by rw [if_neg hl]; show _ <$> μ'.table w = _; rw [hT]; rfl⟩
theorem dith_point {μ : Mode G (Laws U)} {W1 : World G} {a b : PrepRun G} {v : ℕ → Pair} {s1 s2 : U.σ}
    (h : (v, s2) ∈ ((if Draws a then μ.dither W1 b else pure a.own.2) s1).support) :
    ∀ μ' : Mode G Id, μ'.dither W1 b = v → (if Draws a then μ'.dither W1 b else (pure a.own.2 : Id (ℕ → Pair))) = v := by
  intro μ' hv
  by_cases hd : Draws a
  · rw [if_pos hd]; exact hv
  · rw [if_neg hd] at h ⊢; obtain ⟨rfl, -⟩ := Prod.mk.inj (laws_pure_mem h); rfl
theorem settle_point {μ : Mode G (Laws U)} {W1 : World G} {c : ℕ} {b : PrepRun G} {q : PreCommit G (PrepResult G)} {s2 : U.σ}
    {r0 : (Response G × World G) × U.σ} (h : r0 ∈ ((W1.settle μ c b q) s2).support) :
    ∃ (f0 : Party G → OutputShares) (e0 : Response G), ∀ μ' : Mode G Id, (∀ w a κ, μ'.firstCommit w a κ = f0) → (∀ e, μ'.enter e = e0) →
      W1.settle μ' c b q = r0.1 := by
  cases q with
  | send s' k' => rw [settle_fly] at h; rw [laws_pure_mem h]; exact ⟨0, .quiet, fun μ' _ _ => by rw [settle_fly]; rfl⟩
  | fail => rw [settle_fail] at h; rw [laws_pure_mem h]; exact ⟨0, .quiet, fun μ' _ _ => by rw [settle_fail]; rfl⟩
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done] at h
    rcases hI : ({ b with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)] at h; rw [laws_pure_mem h]
      exact ⟨0, .quiet, fun μ' _ _ => by rw [settle_done, pass_none (h := hI)]; rfl⟩
    · rw [pass_eq (h := hI)] at h
      obtain ⟨⟨W2, s3⟩, h5, h6⟩ := laws_bind_mem h
      obtain ⟨⟨e0, s4⟩, -, h7⟩ := laws_map_mem h6
      rw [h7]
      unfold World.firstAt at h5
      by_cases hl : ((W1.committed).lookup I).isSome = true
      · rw [if_pos hl] at h5; obtain ⟨rfl, -⟩ := Prod.mk.inj (laws_pure_mem h5)
        refine ⟨0, e0, fun μ' _ he => ?_⟩
        rw [settle_done, pass_eq (h := hI)]; simp only [World.firstAt, if_pos hl]
        show (μ'.enter _, _) = _; rw [he]; rfl
      · rw [if_neg hl] at h5
        obtain ⟨⟨f0, s'⟩, -, h8⟩ := laws_map_mem h5
        obtain ⟨rfl, -⟩ := Prod.mk.inj h8
        refine ⟨f0, e0, fun μ' hf he => ?_⟩
        rw [settle_done, pass_eq (h := hI)]; simp only [World.firstAt, if_neg hl]
        show (μ'.enter _, _) = _; rw [he, hf]; rfl

theorem support_moves (μ : Mode G (Laws U)) (x : Move G) (z : World G × U.σ) :
    ∀ r ∈ (step ρ μ x z).support, Moves ρ z.1 x (r.1, r.2.1) := by
  intro r hr
  have : step ρ μ x z = ((answer ρ μ x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
  rw [this, PMF.support_map] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  obtain ⟨w, s⟩ := z
  suffices h : ∃ μ' : Mode G Id, answer ρ μ' x w = r0.1 by obtain ⟨μ', h⟩ := h; exact ⟨μ', by rw [h]⟩
  have hr0' : r0 ∈ (answer ρ μ x w s).support := hr0
  clear hr0
  cases x with
  | start j t =>
    rw [answer_start] at hr0'
    obtain ⟨⟨b, s1⟩, -, h⟩ := laws_bind_mem hr0'
    rw [laws_pure_mem h]
    exact ⟨frameMode μ s 0 0 b 0 .quiet, by rw [answer_start]; rfl⟩
  | abort c =>
    rw [answer_stop] at hr0'; rw [laws_pure_mem hr0']
    exact ⟨frameMode μ s 0 0 false 0 .quiet, by rw [answer_stop]; rfl⟩
  | look =>
    rw [answer_look] at hr0'; rw [laws_pure_mem hr0']; exact ⟨frameMode μ s 0 0 false 0 .quiet, rfl⟩
  | online x0 =>
    rw [answer_after] at hr0'
    obtain ⟨⟨v0, s1⟩, -, h⟩ := laws_map_mem hr0'
    rw [h]
    refine ⟨{ frameMode μ s 0 0 false 0 .quiet with
      online := fun x => if h : x = x0 then h ▸ v0 else ((μ.online x s).support_nonempty.some).1 }, ?_⟩
    rw [answer_after]; show ((if h : x0 = x0 then h ▸ v0 else _), w) = (v0, w); rw [dif_pos rfl]
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (x | q)
    · rw [answer_reply_none ρ μ w hh] at hr0'; rw [laws_pure_mem hr0']
      exact ⟨frameMode μ s 0 0 false 0 .quiet, by rw [answer_reply_none ρ _ w hh]; rfl⟩
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word ρ μ w ha hh] at hr0'; rw [laws_pure_mem hr0']
      exact ⟨frameMode μ s 0 0 false 0 .quiet, by rw [answer_reply_word ρ _ w ha hh]; rfl⟩
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply ρ μ w ha hh] at hr0'
      obtain ⟨⟨W1, s1⟩, h1, h2⟩ := laws_bind_mem hr0'
      obtain ⟨⟨v, s2⟩, h3, h4⟩ := laws_bind_mem h2
      obtain ⟨T, hT⟩ := drawn_point h1
      have hv := dith_point h3
      obtain ⟨f0, e0, hs⟩ := settle_point h4
      refine ⟨frameMode μ s T v false f0 e0, ?_⟩
      rw [answer_reply ρ _ w ha hh, hT _ rfl]
      show ((if Draws a then (frameMode μ s T v false f0 e0).dither W1 (took a r) else pure a.own.2 : Id (ℕ → Pair)) >>=
        fun v' => W1.settle (frameMode μ s T v false f0 e0) c (heard a r p v') q) = r0.1
      rw [hv (frameMode μ s T v false f0 e0) rfl]
      exact hs _ (fun _ _ _ => rfl) (fun _ => rfl)
end MoulinMajority.Adaptive
