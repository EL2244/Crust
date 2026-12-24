import SeedEngine.Proof.Game.MidRound
import SeedEngine.Proof.Game.MidRoundDraws
/-! A preparer sends a round: the distribution. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

variable {y : G.Entry} {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ} {Tp : Tape G}

namespace Pads

theorem listed_real (c : At X M m Γ i n h B T y) (u : G.Table) {x : G.Spot} (hx : h.P.when x ≠ 0) (ho : h.P.owner x = some i)
    (d : G.Replies) (z : ℕ → G.K.Λ) : h.P.listed (h.L.world (tbl m u h.P)) h.L.priv h.v.seen d z x =
      h.P.listed (m.2.1.world h.rid B) h.L.priv h.v.seen d z x := by
  have sp := (c.hs.spread_of c.ok c.hX c.hB c.hT u (fun _ => h.L.world (tbl m u h.P)) {i} fun l hl => by
    obtain rfl : l = i := hl
    exact .inl ⟨n, h, c.hh, rfl, rfl⟩).1
  rw [c.req] at sp
  exact listed_eq c.good.shape sp rfl hx ho _ _ _ _

/-- The message of the protocol on links that give the drawn terms. -/
theorem message_eq (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) {u : G.Table}
    (d : h.L.padded (tbl m u h.P) i y = drawn m i h B T y u' w) : h.L.message (tbl m u h.P) i y z = newMsg m i h B T y u' w pt := by
  funext x
  unfold Live.message
  by_cases a : h.L.req.prog.when x = h.L.view.len + 1 ∧ h.L.req.prog.owner x = some i
  · refine (if_pos a).trans ?_
    rw [newMsg_list c t a.1 a.2, ← listed_real c u (by rw [show h.P.when x = _ from a.1]; omega) a.2]
    congr 1
    funext p
    rw [d, termsAt]
    by_cases s : h.P.IsSum (.prog p)
    · have e : h.L.req.prog.atSums (drawn m i h B T y u' w) p = drawn m i h B T y u' w (.prog p) := by
        obtain ⟨p', _, _, _, _, _, e, r⟩ := s
        cases e
        simp only [Program.atSums, r]
      have wp : h.P.when (.prog p) = h.P.round p := by
        obtain ⟨p', _, _, _, _, _, e, r⟩ := s
        cases e
        simp only [Program.when, r]
      rw [e]
      by_cases v : Served i h (.prog p)
      · rw [if_pos ⟨s, wp ▸ v.1, v.2⟩, ← uncut_new (pt := pt) c v, uncut, if_pos s]
      · rw [if_neg fun k => v ⟨wp.trans k.2.1, k.2.2⟩, drawn, spreadOut, if_neg v]
    · rw [if_neg fun k => s k.1, Program.atSums]
      split
      · exact absurd ⟨p, _, _, _, _, _, rfl, ‹_›⟩ s
      · rfl
  · refine (if_neg a).trans ?_
    by_cases v : h.L.req.prog.when x = h.L.view.len + 1 ∧ i ∈ h.L.req.prog.senders x
    · refine (if_pos v).trans ?_
      rw [d]
      by_cases s : h.P.IsSum x
      · obtain ⟨p, _, _, _, _, _, rfl, -⟩ := id s
        have r : h.P.round p = h.v.len + 1 := (when_prog (by rw [show h.P.when _ = _ from v.1]; omega)).symm.trans v.1
        rw [(rEnter_terms c s r v.2).2, shown_eq c s v]
      · rw [plain_eq c s v]
        cases x with
        | prog p =>
          simp only [Program.cut]
          split
          · exact absurd ⟨p, _, _, _, _, _, rfl, ‹_›⟩ s
          · rfl
        | _ => rfl
    · refine (if_neg v).trans (newMsg_zero c fun k => ?_).symm
      rcases k.2 with k' | k'
      exacts [a ⟨k.1, k'⟩, v ⟨k.1, k'⟩]

theorem grow_congr {g : G.Dg} {f f' : ℕ → (ℕ → G.K.Λ) → Prog G.Hash (Hash.Ans G) (G.K.Λ × G.K.Λ)} {N : ℕ}
    (e : ∀ k < N, f k = f' k) : grow call g j f N = grow call g j f' N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [grow, ih fun k hk => e k (Nat.lt_succ_of_lt hk), e N (Nat.lt_succ_self N)]

/-- The protocol makes the calls of the same tree. -/
theorem send_eq (c : At X M m Γ i n h B T y) (u : G.Table) : h.L.send X (tbl m u h.P) i y =
    (fun g => (.round (h.L.message (tbl m u h.P) i y g.2.1), { h.L with sent := h.L.message (tbl m u h.P) i y g.2.1 })) <$>
      rTree m i h B := by
  unfold Live.send rTree rCount
  refine (if_pos c.lt).trans ?_
  by_cases a : rDeals i h
  · have a' : h.L.view.len + 1 = h.L.req.prog.tied + 4 ∧ i ∈ h.L.req.prog.dealers := a
    rw [if_pos a, if_pos a', grow_congr (f' := fun k z => pure (rPart m i h B k z)) fun k hk => funext fun z => ?_]
    · simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    · congr 1
      unfold rPart Msg.part
      split_ifs with b
      · have wh : h.P.when (.part i ⟨k, b⟩) = h.v.len + 1 := by
          simp only [Program.when]; rw [if_pos ⟨a.2, hk⟩, a.1]
        unfold Live.message
        refine (if_pos ⟨wh, rfl⟩).trans ?_
        exact (listed_real c u (by omega) rfl _ z).trans (listed_no_terms (fun _ _ _ e => by cases e) _ _ _ _ _)
      · rfl
  · have a' : ¬ (h.L.view.len + 1 = h.L.req.prog.tied + 4 ∧ i ∈ h.L.req.prog.dealers) := a
    rw [if_neg a, if_neg a']
    rfl

theorem real_new (u : G.Table) :
    realOf (newMid m i n h B T hit y u' w z pt Tp) (newGhost m Γ i n h B T y u' w pt) u =
      ({ (realOf m Γ u).1 with
        runs := put (realOf m Γ u).1.runs i n (.live { h.L with sent := newMsg m i h B T y u' w pt }) }, Tp) := by
  have g : glue (newMid m i n h B T hit y u' w z pt Tp).2.1 u = glue m.2.1 u := by
    simp only [glue, new_F, rFunc_hid, new_side]
  have r : realRun (newMid m i n h B T hit y u' w z pt Tp) (newGhost m Γ i n h B T y u' w pt) =
      put (realRun m Γ) i n (.live { h.L with sent := newMsg m i h B T y u' w pt }) := by
    funext j k
    unfold realRun
    rw [new_runs, new_hist, new_F, rFunc_stand]
    by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      simp only [put, update_self]
      rfl
    · rw [if_neg e, if_neg e, if_neg fun a => e ⟨a.1, a.2.1⟩]
      unfold put
      by_cases a : j = i
      · subst a; rw [update_self, update_of_ne fun b => e ⟨rfl, b⟩]
      · rw [update_of_ne a]
  simp only [realOf, g, r, new_F, rFunc_store, rFunc_stood, rFunc_count, rFunc_salt, rFunc_went, new_known, new_tape]
  rfl

end Pads
open Pads

theorem links_round (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last) (hp : i ∈ h.P.preparers) {y : G.Entry}
    (hy : h.entry (h.sent + 1) = some y) : Linked X M m Γ (sendLeft X m Γ i n h y) (sendRight X M m i n h T) 0 := by
  intro φ ψ h1 hb h3
  obtain ⟨B, T', hB, -, -⟩ := hs.1.run _ _ _ hh
  have c : At X M m Γ i n h B T y := ⟨ok, hX, hs.1, hh, hB, hT, lt, hp, hy⟩
  let Ψ (g : (G.Dg × (ℕ → G.K.Λ) × (ℕ → G.K.Λ × G.K.Λ)) × Tape G) (u : G.Table) : ℝ≥0∞ :=
    φ (.round (h.L.message (tbl m u h.P) i y g.1.2.1)) ({ (realOf m Γ u).1 with
      runs := put (realOf m Γ u).1.runs i n (.live { h.L with sent := h.L.message (tbl m u h.P) i y g.1.2.1 }) }, g.2)
  let Φ (g : (G.Dg × (ℕ → G.K.Λ) × (ℕ → G.K.Λ × G.K.Λ)) × Tape G) (d : G.Msg) : ℝ≥0∞ :=
    mean (given (unif G.Table) fun u => Matches X m Γ u ∧ h.L.padded (tbl m u h.P) i y = d) (Ψ g)
  have left : ∀ u, mean (sendLeft X m Γ i n h y u) (fun r => φ r.1 r.2) =
      mean (lawWith (tape X) (lift (rTree m i h B)) m.2.2) fun g => Ψ g u := fun u => by
    rw [sendLeft, send_eq c, Functor.map_map, onTape_map, mean_map]
  have draws : ∀ G' : G.Msg → ℝ≥0∞, mean (post X m Γ) (fun u => G' (h.L.padded (tbl m u h.P) i y)) =
      mean (unif G.Msg) fun u' => mean (unif G.Replies) fun w => G' (drawn m i h B T y u' w) := fun G' => by
    rw [law ok hX hs hh hp lt hB hT]
    exact (swap_law _ _ fun w => G' (spreadOut m i h (closing m i h B T y) w)).symm
  have split : ∀ g, mean (post X m Γ) (Ψ g) =
      mean (unif G.Msg) fun u' => mean (unif G.Replies) fun w => Φ g (drawn m i h B T y u' w) := fun g => by
    rw [← draws, ← mean_map (post X m Γ) (fun u => h.L.padded (tbl m u h.P) i y) (Φ g)]
    exact Pingo.Engine.Proof.mean_on_split hs.2 (fun u => h.L.padded (tbl m u h.P) i y) fun _ u => Ψ g u
  have some : ∀ u' w, ∃ u, Matches X m Γ u ∧ h.L.padded (tbl m u h.P) i y = drawn m i h B T y u' w := fun u' w => by
    by_contra k
    have z := draws fun d => ind (d = drawn m i h B T y u' w)
    rw [(mean_ind_eq_zero (post X m Γ) _).2 fun u hu e => k ⟨u, Pingo.Engine.Proof.on_passes hs.2 hu, e⟩,
      ← mean_unif_prod fun a : G.Msg × G.Replies => ind (drawn m i h B T y a.1 a.2 = drawn m i h B T y u' w)] at z
    exact (mean_ind_eq_zero _ _).1 z.symm (u', w) (PMF.mem_support_uniformOfFintype _) rfl
  simp only [left]
  rw [mean_comm, round_law ok hX hs.1 hh hB hT lt hp hy, add_zero]
  simp only [split, mean_bind, mean_map]
  rw [mean_comm]
  refine mean_mono _ fun u' _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun w _ => mean_mono _ fun g hg => ?_
  by_cases bad : g.2.bad
  · exact (mean_le_one _ fun _ => h1 _ _).trans (hb _ _ (.inl bad))
  · have k := mem_grow hg
    have c' : At X M (m.1, m.2.1, g.2) Γ i n h B T y := ⟨ok, hX, hs.1.hashes _ g hg bad, hh, hB, hT, lt, hp, hy⟩
    have t : Treed (m.1, m.2.1, g.2) i h B g.1.2.1 g.1.2.2 := ⟨⟨_, k.1⟩, fun a e => (k.2.1 a e).1, k.2.2⟩
    have k := fun u => matches_new (hit := rHit m i h B T) (u' := u') (w := w) (z := g.1.2.1) (pt := g.1.2.2) (Tp := g.2) c u
    refine le_trans (le_of_eq ?_) (h3 _ _ (newGhost m Γ i n h B T y u' w g.1.2.2)
      ⟨inv_newMid c' t, (some u' w).imp fun u => (k u).2⟩)
    rw [post, Pingo.Engine.Proof.on_congr k]
    refine mean_congr _ fun u hu => ?_
    have d := (Pingo.Engine.Proof.on_passes (some u' w) hu).2
    have e : h.L.message (tbl m u h.P) i y g.1.2.1 = newMsg m i h B T y u' w g.1.2.2 := message_eq (u := u) c' t d
    rw [real_new]
    simp only [Ψ, e]

end SeedEngine.Proof.Game
