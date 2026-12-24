import ExactSeeds.SlotSpecified.Proof.SeatRest
/-! # The layer moves above the parties, and runs read values in place of streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real hiddenKeys)
open SeedEngine.Specified (Lots Notes layer)
open Joined.Proof.Keys (truePoints single oneKey)
open Joined.Proof.Whole (Known Quiet kidOf hands)
open Joined.Proof.Whole.Single (Fine step_fine first won values hiddenRead ro_eager on_values single_mean calls_acts
  fixed_serve coupled_support)
open Joined.Proof.Whole.Store (diag_map all_map_sym)
open Joined.Proof.WholeCounts (isAct Brief brief_asking reads_asking)
open _root_.ExactSeeds.Joined.Specified.Proof.Seat
open scoped ENNReal

namespace Seat
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {rho : Rho} {s : Pair}
  {O : (l : Use G) → l.Ans} {ω : Lots (Z.Y (S.K.expandA rho))} {g g' : (Z.low (S.K.expandA rho)).long.Streams}

/-- The hidden labels of runs are those under hidden keys. -/
theorem hidden_iff {E z} (f : Z.Fits E C z) (A : Mat) (u : Use G) : Z.keyAt A u ∈ hiddenKeys {(S.J A).E.plus} ↔ Quiet C u := by
  have sets := (f.batches A).1.sets
  have corrupt (i : G.H) : (S.J A).holder i ∈ (S.J A).E.corrupt ↔ i ∈ C := by
    rw [sets.2.1]; exact mem_map' (S.J A).holder.toEmbedding
  simp only [Paging.keyAt, Quiet]
  split <;> rename_i e <;> rw [e] <;> simp only [hiddenKeys, mem_filter, mem_univ, true_and, mem_singleton]
  · rw [Subtype.ext_iff, Subtype.ext_iff, sets.2.2]
    exact map_inj
  · refine and_congr ?_ (not_congr (diag_map _ _))
    exact (all_map_sym _ _ _).trans (forall₂_congr fun j _ => not_congr (corrupt j))
  · refine and_congr (by rw [sets.2.1, disjoint_map]) ((f.covers A _).trans (.trans ?_ (f.family _).symm))
    rw [Finset.map_map]
    exact iff_of_eq (congrArg (fun e => Finset.map e _ ∈ S.E.family) (by ext j; simp))

/-- One call, with the layer below the parties and above them. -/
theorem near_step (hg : ∀ u, g (.inl u) = g' (.inl u)) (hO : ∀ u, O u = Z.read _ u (g (Z.spot _ u)))
    (hid : ∀ u, Z.keyAt (S.K.expandA rho) u ∈ hiddenKeys {(kidOf S rho s).J.E.plus} ↔ Quiet C u) (c : Handed Z (S.K.expandA rho))
    {w n e v} {u : Hub (kidOf S rho s)} (h : Near (kid := kidOf S rho s) w n e v u) (f : Fine u) :
    Coupled (After (kid := kidOf S rho s)) 1 0
      (under (under (real (kidOf S rho s).J.X).answer (settled (kidOf S rho s).J.X (filling (Z.fill _)) ω g)) (lodge C H s) c (w, n, e))
      (under (seatR H C (kidOf S rho s) s O) (Hand.host ω g') c (v, u)) := by
  obtain ⟨st, T, y₀⟩ := w
  obtain ⟨n', runs⟩ := v
  obtain ⟨st', w', kn, y'⟩ := u
  obtain rfl : st = st' := h.state.symm
  obtain rfl : (e, T) = w' := h.low.symm
  obtain rfl : y₀ = y' := h.points.symm
  obtain rfl : n = n' := h.notes.symm
  obtain ⟨told, y, x⟩ := c
  have run {y' x salt q} (c : Coupled After 1 0 (runL H C (kidOf S rho s) s ω g y' told salt x st (T, n, e)) q) (p : (Z.low _).Holder _)
      (hp : p = (fun r => (r.1.1, r.1.2, r.2, y')) <$> (asking H C (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y') (.inr x) st).serve
        (toActs (kidOf S rho s) told salt) T) : Coupled (After (kid := kidOf S rho s)) 1 0 ((lawWith (under (real (kidOf S rho s).J.X).answer
        (settled (kidOf S rho s).J.X (filling (Z.fill _)) ω g)) p (n, e)).map fun r => (r.1.1, r.1.2, r.2)) q := by
    rw [hp, lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp]
    exact c
  change Coupled _ 1 0 _ (runR H C (kidOf S rho s) s O y (handOn ω g' told y x (n, runs)) (st, (e, T), kn, y₀))
  cases x with
  | hash z =>
    obtain ⟨quiet, stays⟩ := layer_hash (X := (kidOf S rho s).J.X) (I := filling (Z.fill _)) (C := {(kidOf S rho s).J.E.plus})
      (F := Classical.arbitrary _) (d := ω.1) (g := g') n z
    simp only [under, lodge, lawWith_map, lawWith_call, handOn, runR, via_map, PMF.map_comp]
    refine Eq.mpr (congrArg (Coupled _ 1 0 _) (congrArg (PMF.map _) (relay_hash (kid := kidOf S rho s) quiet y _ 0 _ _))) ?_
    rw [PMF.map_comp]
    refine .map ((coupled_support (Coupled.refl _) (lawWith_leaves stays e)).mono ?_ le_rfl le_rfl)
    rintro r _ ⟨k, rfl⟩
    exact ⟨rfl, h.keep (Same.refl _) k _ _⟩
  | oracle z =>
    refine Eq.mpr (congrArg (Coupled _ 1 0 _) (runR_call (kid := kidOf S rho s) (.inl (.inr z)) _ _)) ?_
    rw [seatR_eq]
    simp only [under, lodge, lawWith_map, SeedEngine.Setup.Proof.lawWith_fetch, PMF.map_comp, asking, Setup.hostOn, Setup.host,
      Setup.oracle, via_map, via_call, lawWith_call, Prod.swap, lowR_oracle]
    exact couple_same _ fun r => ⟨rfl, h.keep (Same.refl _) ⟨rfl, rfl⟩ _ _⟩
  | clock i b l =>
    have e₁ : (runs i)[b]? = (st.party i).books[b]?.map (·.run) := by rw [show runs i = _ from h.runs i, List.getElem?_map]
    simp only [under, lodge, handOn, e₁, runR]
    cases (st.party i).books[b]? with
    | none =>
      simp only [Option.elim, Option.map, map_pure, via_pure, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, h⟩
    | some B =>
      obtain ⟨a, e₂⟩ := layer_clock (X := (kidOf S rho s).J.X) (I := filling (Z.fill _)) (C := {(kidOf S rho s).J.E.plus})
        (F := Classical.arbitrary _) (d := ω.1) (g := g') n ((kidOf S rho s).J.holder i) B.run l
      have e₃ : settled (kidOf S rho s).J.X (filling (Z.fill _)) ω g (.clock ((kidOf S rho s).J.holder i) B.run l) n = pure (a, n) :=
        (layer_congr n hg fun _ _ q => by cases q).trans e₂
      simp only [Option.elim, Option.map, lawWith_map, lawWith_call, under, e₂, e₃, serve_pure, map_pure, via_pure, lawWith_pure,
        PMF.pure_map]
      exact .pure ⟨rfl, h⟩
  | draw i z => exact run (near_draw h hg i z) _ rfl
  | ask x =>
    by_cases d : Drives x
    · cases x
      case fix t v w => exact run (near_fix h hg t v w) _ rfl
      case draw i => exact run (near_idle h i) _ rfl
      case start i x => exact run (near_start h hg i x) _ rfl
      case join i b v => exact run (near_join h hg i b v) _ rfl
      case round i b x => exact run (near_round h hg i b x) _ rfl
      case verdict i b v => exact run (near_verdict h hg i b v) _ rfl
      all_goals exact d.elim
    · exact run (near_other h hO hid (fun k => (f k).1) d) _ (by cases x <;> first | exact absurd trivial d | rfl)

variable (ω g') (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) {cap : ℕ} {strong : Bool}
/-- The program with the code that hands calls on. -/
abbrev behindSeat : Prog (Joined.Proof.Whole.Handed (S.J (S.K.expandA rho))) Joined.Proof.Whole.Handed.Ans (Bytes × Sig) :=
  Prod.fst <$> D.serve (Hand.host ω g') (notes₀ _ ω.2, fun _ => [])
variable (H C s) in
/-- The same with the parties in query form. -/
abbrev queried (e : (real (kidOf S rho s).J.X).σ) :=
  (behindSeat ω g' D).serve (Joined.Proof.Whole.Single.step H C (kidOf S rho s) s) (first (kidOf S rho s) e)

variable {ω g'} in
theorem moved (hg : ∀ u, g (.inl u) = g' (.inl u)) (hO : ∀ u, O u = Z.read _ u (g (Z.spot _ u)))
    (hid : ∀ u, Z.keyAt (S.K.expandA rho) u ∈ hiddenKeys {(kidOf S rho s).J.E.plus} ↔ Quiet C u) :
    settledWorld ω g (env C H cap strong s D) ≤ mean (real (kidOf S rho s).J.X).start fun e =>
      mean (fixed O (queried H C s ω g' D e)) fun r => won H C (kidOf S rho s) s cap strong r.1 (r.2.1, r.2.2.2.2) := by
  rw [settledWorld, ← mean_ind_true, Env.mean_law]
  refine mean_mono _ fun e he => ?_
  have f : Fine (first (kidOf S rho s) e) := fun _ => by
    obtain ⟨t, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
    obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩
  have c := couple_calm (o := fun _ => false) (P := fun _ => True) (Rel := fun (a : _ × _ × _) (b : _ × Hub (kidOf S rho s)) =>
      Near (kid := kidOf S rho s) a.1 a.2.1 a.2.2 b.1 b.2 ∧ Fine b.2)
    (h := under (under (real (kidOf S rho s).J.X).answer (settled (kidOf S rho s).J.X (filling (Z.fill _)) ω g)) (lodge C H s))
    (h' := under (seatR H C (kidOf S rho s) s O) (Hand.host ω g'))
    (fun c a b _ k => (couple_right (P := fun r => Fine r.2.2) (near_step hg hO hid c k.1 k.2) fun r hr => by
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact lawWith_inv (Inv := Fine) (fun x u i => step_fine rfl x u i) _ k.2 z hz).mono
        (fun _ _ k => ⟨k.1.1, k.1.2, k.2⟩) le_rfl le_rfl) (Prog.Calls.none D 0) (SeedEngine.Keyed.Proof.Ends.triv _)
    (s := ((.start _, fun _ => none, 0), notes₀ _ ω.2, e)) (t := ((notes₀ _ ω.2, fun _ => []), first (kidOf S rho s) e))
    ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun k => absurd rfl k, fun _ => rfl⟩, f⟩
  have := c (fun r => won H C (kidOf S rho s) s cap strong r.1 (r.2.1.1, r.2.1.2.2))
    (fun r => won H C (kidOf S rho s) s cap strong r.1 (r.2.2.1, r.2.2.2.2.2)) (fun _ => ind_le_one _)
    fun a b ⟨e₁, _, k, _⟩ => by rw [e₁, k.state, k.points]
  rw [one_mul, add_zero] at this
  rw [mean_lawWith_map, mean_lawWith_serve, env, mean_lawWith_map, mean_lawWith_serve, queried, fixed_serve]
  refine this.trans_eq (Eq.symm ?_)
  exact (mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)

theorem queried_calls {n c} (t : Tally D n c) (e) :
    (queried H C s ω g' D e).Calls (fun _ => true) (2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals)) := by
  refine (SeedEngine.Keyed.Proof.calls_serve_two (o₁ := fun _ => false) (o₂ := fun c => isAct c.2) (m₁ := 0)
    (k := 2 * (G.most + 4 * Γ.N ^ 3 + #G.family)) (I := fun u : Hub (kidOf S rho s) => Brief u.1) (fun c u b => ?_) (fun c u b => ?_)
    (Prog.Calls.none _ 0) (calls_acts (Hand.counted_host ω g' t _))
    (show Brief (Setup.State.start _) from fun _ _ _ => nofun)).mono (Nat.zero_add _).le
  · have m := reads_asking (H := H) (C := C) (kid := kidOf S rho s) (key := truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s
      (Joined.Proof.Whole.pointed (kidOf S rho s) u.1 u.2.2.2 c.1 c.2)) (o := hiddenRead C)
      (fun _ => rfl) {G.plus} (fun i x U h => mem_singleton.2 (show Quiet C (.seed x U) by simpa [hiddenRead] using h)) c.2 b
    refine ((m.serve (k := 1) (fun x w => ?_) _).mono (by simp)).map
    rcases x with (x | z) | ⟨i, l⟩
    · cases x <;> exact Prog.Calls.map fun _ => trivial
    · exact Prog.Calls.map fun _ => trivial
    · simp only [Joined.Proof.Whole.Single.lower, hiddenRead]
      split
      · exact ((Prog.Calls.call _).mono (by simp [*])).map
      · trivial
  · exact SeedEngine.Keyed.Proof.Ends.map' (Joined.Proof.Label.leaves_serve_result (brief_asking c.2 b) _ _) fun _ k => k

theorem alone_seated : alone (seated Z C rho H cap strong s ω g') D =
    mean (lawWith (hands (single S H C cap strong rho s)) (behindSeat ω g' D) none)
      fun z => ind ((single S H C cap strong rho s).wins z.2 z.1.1 z.1.2) := by
  refine Eq.symm ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  refine congrArg (mean · _) (congrArg (lawWith · D _) (funext fun ⟨told, y, x⟩ => funext fun ⟨v, u⟩ => congrArg (PMF.map _) ?_))
  let o : (S.J (S.K.expandA rho)).Calls → Bool := fun x => decide (∃ a b y', x = .inr (.fix a b y') ∧ y' ≠ y)
  have one (x) (hx : ∀ a b y', x = .inr (.fix a b y') → y' = y) : (call (R := (S.J (S.K.expandA rho)).Answers) x).Calls o 0 :=
    Prog.Calls.call_zero (show o x = false from decide_eq_false fun ⟨a, b, y', e, n⟩ => n (hx a b y' e)) _
  have via {α : Type} (p : Prog _ (Call.Ans (S.J (S.K.expandA rho)).E) α) (streams b a) : (p.serve (relay y streams b) a).Calls o 0 :=
    (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun c a => by
      cases c
      case store | aside | result | peek => trivial
      case fix => exact (one _ fun _ _ _ e => by cases e; rfl).map
      all_goals exact (one _ fun _ _ _ e => by cases e).map) (Prog.Calls.none p 0) a).mono le_rfl
  have q : (handOn ω g' told y x v).Calls o 0 := by
    cases x with
    | oracle z => exact (one _ fun _ _ _ e => by cases e).map
    | clock i b l => simp only [handOn]; cases (v.2 i)[b]?; exacts [trivial, (via ..).map]
    | ask x =>
      cases x
      case draw => trivial
      case fix | start | join | round | verdict => exact (via ..).map
      all_goals exact (one _ fun _ _ _ e => by cases e).map
    | _ => exact (via ..).map
  refine (lawWith_via _ _ _).trans (law_calm (fun x u k => (lawWith_call _ _ _).trans ?_) q u)
  have last (x) := lawWith_call (Joined.Proof.Keys.Ends.lazily (oneKey (J := S.J (S.K.expandA rho)) H C (rho, S.K.expandA rho) s)
    Setup.World.start) x u
  rcases x with _ | x
  · exact last _
  · cases x
    case fix a b y' =>
      obtain rfl : y' = y := by_contra fun n => by simp [o, n] at k
      exact last (.inr (.fix a b y'))
    all_goals exact last _
end Seat
open Seat

theorem toSeat : ToSeat := by
  intro Γ G S Z H C cap strong z rho s D n c fits tally A
  have δ₀ := fits.keys.2.1.1.pos
  have e : ((2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) : ℕ) * .ofReal z.δ : ℝ≥0∞) =
      .ofReal (2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) * z.δ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  obtain ⟨put, here, away, split⟩ := mean_patch (V := (Z.low A).long.Ans) (f := fun u : Use G => Z.spot A u)
    fun _ _ q => (Z.label A).injective (congrArg Prod.snd (Sum.inr.inj q))
  rw [← mean_add_const]
  refine (mean_unif_prod _).trans_le (le_trans (mean_mono _ fun ω _ => ?_) (mean_unif_prod _).ge)
  refine (split _).trans_le (mean_mono _ fun g _ => ?_)
  refine (mean_mono _ fun t _ => moved (O := fun u => Z.read A u (t u)) (g' := g) D (fun u => away g t _ nofun)
    (fun u => congrArg _ (here g t u).symm) (hidden_iff fits A)).trans ?_
  rw [mean_comm, alone_seated, single_mean, ← mean_add_const]
  refine mean_mono _ fun w hw => ?_
  refine le_trans ?_ (add_le_add (on_values (kid := kidOf S rho s) (behindSeat ω g D) rfl hw) e.le)
  have a := lazy_near (Z.read A) (fits.runs.2 A) (queried_calls (H := H) (C := C) (s := s) ω g D tally w)
    (φ := fun r => won H C (kidOf S rho s) s cap strong r.1 (r.2.1, r.2.2.2.2)) fun _ => ind_le_one _
  have b := ro_eager ((queried H C s ω g D w).via fun l => Z.read A l <$> call (R := fun u => (Z.low A).long.Out (Z.label A u)) l)
    (fun r => won H C (kidOf S rho s) s cap strong r.1 (r.2.1, r.2.2.2.2)) fun _ => none
  simp only [lawWith_via, lawWith_map, lawWith_call, Option.getD_none, fixed_read] at b
  refine (le_of_eq ?_).trans ((b.symm.le.trans a).trans (add_le_add (mean_lawWith_serve _ _ _ _ _ _).le le_rfl))
  exact congrArg (mean · _) (SeedEngine.Keyed.Proof.unif_irrel _ _ _ _)
end ExactSeeds.SlotBatch.Joined.Specified.Proof
