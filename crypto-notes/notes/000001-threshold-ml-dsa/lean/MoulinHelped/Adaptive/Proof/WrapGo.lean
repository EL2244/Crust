import MoulinHelped.Adaptive.Proof.WrapSet
/-! # A run that takes a reply and sends or fails -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {w w' w₁ w₁' : World G} {a a' : PrepRun G} {c : ℕ} {r : Broadcast G} {p : Private G} {q : PreCommit G (PrepResult G)} {m : Message G}
  {v : ℕ → Common.Pair} {slots : List ℕ}

def ran (a : PrepRun G) (q : PreCommit G (PrepResult G)) (m : Message G) : PrepRun G := match q with
  | .send s k => { a with wait := some k, log := (s, m) :: a.log } | _ => a
def tagged (a : PrepRun G) (q : PreCommit G (PrepResult G)) (m : Message G) : List (Tag G) := match q with
  | .send s _ => if a.party ∈ s.echo then [(a.party, a.transcript, m.entry)] else [] | _ => []
def said (q : PreCommit G (PrepResult G)) (m : Message G) : Response G := match q with | .send .. => .sent m | _ => .quiet
def word (o : PartyState G) (q : PreCommit G (PrepResult G)) : Message G := match q with | .send s _ => s.body o | _ => {}
/-- The state after run c, which is a, has gone on with q and has sent m. -/
def after (w : World G) (c : ℕ) (a : PrepRun G) (q : PreCommit G (PrepResult G)) (m : Message G) : World G :=
  { w with runs := w.runs.set c (ran a q m), tags := tagged a q m ++ w.tags }
theorem settle_after {U : Above G} (μ : Mode G (Laws U)) (s : U.σ) (hq : ∀ κ, q ≠ .done κ) :
    @World.settle (Bad.of F) G _ _ w μ c a q s = PMF.pure ((said q (word (ownAt F w a) q), after w c a q (word (ownAt F w a) q)), s) := by
  cases q with
  | done κ => exact (hq κ rfl).elim
  | ask x k => exact x.elim
  | fail => rfl
  | send u k =>
    rw [@settle_fly (Bad.of F)]
    show PMF.pure _ = PMF.pure _
    simp only [World.flown, said, word, after, ran, tagged]
    split_ifs <;> rfl
theorem body_said : body (said q m) = m ∨ ∀ m', (∀ a, ran a q m' = ran a q m ∧ tagged a q m' = tagged a q m) ∧ said q m' = said q m := by
  cases q with
  | send u k => exact .inl rfl
  | _ => exact .inr fun _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem after_body : after w c a q (body (said q m)) = after w c a q m ∧ said q (body (said q m)) = said q m := by
  rcases body_said (q := q) (m := m) with e | e
  · rw [e]; exact ⟨rfl, rfl⟩
  · exact ⟨by rw [after, after, ((e _).1 a).1, ((e _).1 a).2], (e _).2⟩
theorem ran_party : (ran a q m).party = a.party := by cases q <;> rfl
theorem ran_transcript : (ran a q m).transcript = a.transcript := by cases q <;> rfl
theorem ran_own : (ran a q m).own = a.own := by cases q <;> rfl
theorem ran_freeze : w.freeze F C (ran a q m) = ran (w.freeze F C a) q m := by cases q <;> rfl
theorem tagged_freeze : tagged (w.freeze F C a) q m = tagged a q m := by cases q <;> rfl
theorem tagged_party : ∀ y ∈ tagged a q m, y.1 = a.party := by
  cases q with
  | send u k => simp only [tagged]; split_ifs <;> simp
  | _ => simp [tagged]
theorem veil_after : veilW C (after w c a q m) = after (veilW C w) c (veilP C a) q m := by
  have e1 : veilP C (ran a q m) = ran (veilP C a) q m := by
    by_cases h : a.party ∈ C
    · rw [veilP_in h, veilP_in (by rwa [ran_party])]
    · rw [veilP_out h, veilP_out (by rwa [ran_party])]; cases q <;> rfl
  have e2 : tagged (veilP C a) q m = tagged a q m := by cases q <;> simp only [tagged, veilP_party, veilP_transcript]
  simp only [after, veilW, List.map_set, e1, e2]
theorem veil_heard (ha : a.party ∉ C) : veilP C (@heard (Bad.of F) G a r p v) = @heard (Bad.of F) G (veilP C a) r p 0 := by
  rw [veilP_out ha, veilP_out (a := @heard (Bad.of F) G a r p v) ha]; rfl

section
variable {σ : Type} {h : (x : Move G) → σ → PMF (x.Reply × σ)} {s : σ}
theorem law_draws_veil (d : Transcript G) : lawWith h (draws C (veilW C w) d) s = (drawP w d).map fun w₁ => (veilW C w₁, s) := by
  unfold draws drawP
  rcases d.sid with _ | I
  · simp only [Option.elim, PMF.pure_map]; rfl
  · simp only [Option.elim, lookup_veil, Option.isSome_map]
    split_ifs
    · simp only [PMF.pure_map]; rfl
    · rw [lawWith_map, PMF.map_comp]
      show ((unif (Table G)).map (·, s)).map _ = _
      rw [PMF.map_comp]; rfl
theorem law_dith (ha : a.party ∈ C) : lawWith h (if a.party ∈ C ∧ Draws a then nth <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow)
    else pure a.own.2 : Calls G _) s = (dithP a).map (·, s) := by
  unfold dithP
  by_cases e : Draws a
  · rw [if_pos ⟨ha, e⟩, if_pos e, lawWith_map, PMF.map_comp]
    exact PMF.map_comp ..
  · rw [if_neg fun u => e u.2, if_neg e]; exact (PMF.pure_map (·, s) _).symm
end
theorem drawP_support {d : Transcript G} (h : w₁ ∈ (drawP w d).support) : w₁.runs = w.runs ∧ w₁.tags = w.tags ∧ w₁.committed = w.committed ∧
    ∀ J, (w.tables.lookup J).isSome → w₁.tables.lookup J = w.tables.lookup J := by
  rcases hI : d.sid with _ | I
  · rw [drawP, hI] at h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  rcases e : w.tables.lookup I with _ | T
  · rw [drawP_new hI e] at h
    obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    refine ⟨rfl, rfl, rfl, fun J hJ => ?_⟩
    have : J ≠ I := fun u => by rw [u, e] at hJ; cases hJ
    simp only [List.lookup_cons, beq_eq_false_iff_ne.2 this]
  · rw [drawP_old hI (by rw [e]; rfl)] at h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
theorem sid_took (h : a.transcript.past ≠ []) : (took a r).transcript.sid = a.transcript.sid := @Transcript.rid_cons (Bad.of (G := G) ∅) G _ _ _ h
theorem freeze_heard (h : a.transcript.past ≠ []) (e : ∀ I ∈ a.transcript.sid, w₁.tables.lookup I = w.tables.lookup I) :
    (w₁.freeze F C (@heard (Bad.of F) G a r p v)).own.1.named = (w.freeze F C a).own.1.named := by
  have n : a.transcript.past.length ≠ 0 := fun u => h (List.length_eq_zero_iff.1 u)
  have u : (@heard (Bad.of F) G a r p v).own.1.named = a.own.1.named := if_neg n
  have s : (@heard (Bad.of F) G a r p v).transcript.sid = a.transcript.sid := sid_took h
  rw [← freeze_tables e]
  funext i
  have t : (ownAt F w₁ (@heard (Bad.of F) G a r p v)).streams i = (ownAt F w₁ a).streams i := by
    simp only [World.own, u, s]; rfl
  show (if _ ∧ (i ∈ C ∨ a.party ∈ C) then some ((ownAt F w₁ (@heard (Bad.of F) G a r p v)).streams i) else _) = if _ then _ else _
  rw [t, u]
  exact if_congr (and_congr_left' ⟨fun _ => h, fun _ => List.cons_ne_nil _ _⟩) rfl rfl
/-- The static run takes the reply as the frozen run does. -/
theorem heard_twin (s : F ⊆ C) (ha : a.party ∉ C) (tw : Twin (w.freeze F C a) a') (e : ∀ I ∈ a.transcript.sid, w₁.tables.lookup I = w.tables.lookup I) :
    @heard (Bad.of C) G a' r (told C (ownAt F (veilW C w₁) (@heard (Bad.of F) G (veilP C a) r p 0)) p) v =
      w₁.freeze F C (@heard (Bad.of F) G a r p v) := by
  have key : (@heard (Bad.of C) G a' r (told C (ownAt F (veilW C w₁) (@heard (Bad.of F) G (veilP C a) r p 0)) p) v).own.1.named =
      (w₁.freeze F C (@heard (Bad.of F) G a r p v)).own.1.named := by
    by_cases h : a.transcript.past = []
    · funext i
      have n : a.transcript.past.length = 0 := by rw [h]; rfl
      have t (hi : i ∈ C) : (ownAt F (veilW C w₁) (@heard (Bad.of F) G (veilP C a) r p 0)).streams i =
          (ownAt F w₁ (@heard (Bad.of F) G a r p v)).streams i := by
        rw [← veil_heard (v := v) ha]
        exact streams_veil hi veilP_party (by rw [veilP_transcript]) (by rw [veilP_own])
      rw [tw.same]
      by_cases hi : i ∈ C
      · refine Eq.trans ?_ (if_pos ⟨List.cons_ne_nil _ _, .inl hi⟩).symm
        refine Eq.trans ?_ (congrArg some (t hi))
        generalize ownAt F (veilW C w₁) _ = o
        simp only [heard, World.freeze, n, if_true, corrupt_of, hi, true_or, told]
      · rw [freeze_far (a := @heard (Bad.of F) G a r p v) ha hi]
        simp only [heard, World.freeze, n, if_true, corrupt_of, hi, false_or, told, if_false, show i ∉ F from fun u => hi (s u)]
    · rw [freeze_heard h e, ← tw.own]
      exact if_neg fun u => h (List.length_eq_zero_iff.1 (tw.transcript ▸ u))
  rw [tw.same] at key ⊢
  simp only [heard, World.freeze] at key ⊢
  congr 3
theorem own_frozen (s : F ⊆ C) (ha : a.party ∉ C) {I T T'} (hI : a.transcript.sid = some I) (hT : w.tables.lookup I = some T)
    (hT' : w'.tables.lookup I = some T') (e : T = merge C T T') : ownAt C w' (w.freeze F C a) = ownAt F w a := by
  have key (i : Party G) : (ownAt C w' (w.freeze F C a)).streams i = (ownAt F w a).streams i := by
    by_cases hi : i ∈ C
    · show ((w.freeze F C a).own.1.named i).getD _ = _
      rw [show (w.freeze F C a).own.1.named i = some ((ownAt F w a).streams i) from if_pos ⟨past_of_sid hI, .inl hi⟩]; rfl
    have e1 : (w.freeze F C a).party = a.party := rfl
    have e2 : (w.freeze F C a).transcript = a.transcript := rfl
    have u (x y : Party G) (hx : x ∉ C) (hy : y ∉ C) : T' x y = T x y := by
      rw [congrFun (congrFun e x) y, merge, if_neg (not_or.2 ⟨hx, hy⟩)]
    simp only [World.own, corrupt_of, e1, e2, freeze_far ha hi, if_neg hi, if_neg fun h => hi (s h), hI, Option.bind_some, hT, hT', Option.getD_some,
      u _ _ ha hi, u _ _ hi ha]
  have e1 := funext key
  show PartyState.mk _ _ _ = PartyState.mk _ _ _
  congr 1
end MoulinHelped.Adaptive.Wrap
