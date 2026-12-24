import ExactSeeds.SlotBatch.Proof.Joined.SignsPageLow
/-! # Single calls of the preparation over the ideal game -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Page.Data
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (User Hash user adversary put)
open Prep (preparing)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq)
open scoped ENNReal

variable {D : Data} {o : Batch.Opened} (w : D.Keeper)
  (ends : D.S.Table → ℕ → D.S.E.Dg → D.S.E.Str → D.S.Offer (D.h _) → Prop) (want : Option D.S.E.Dg)

theorem lasts_call {c : D.S.E.User ⊕ Prep.Ask D.S.E (D.S.ρ (D.h _))} (h : ∀ u : D.Low, D.Kept o u →
    ∀ y ∈ (lawWith D.below (base (w.back D.W) ends want c u.1) u.2).support, D.Φ o (y.1.2, y.2) ≤ D.Φ o u) :
    Lasts (low w ends want) (D.Φ o) (call c) fun _ => True :=
  .of_support fun u k r hr => by
    rw [lawWith_call] at hr
    obtain ⟨y, hy, rfl⟩ := mem_under hr
    exact ⟨trivial, h u (kept_of k) y hy⟩

theorem user_calm (c : D.S.E.User) (ok : ∀ i x p, c = .start i x p → ∃ rid, D.ν = some (x, rid)) (u : D.Low) (k : D.Kept o u) :
    ∀ y ∈ (lawWith D.below (base (w.back D.W) ends want (.inl c) u.1) u.2).support, D.Φ o (y.1.2, y.2) ≤ D.Φ o u := by
  obtain ⟨⟨⟨s, v⟩, T, offers, gone⟩, u⟩ := u
  have same {s' : D.S.E.Func} (e : s'.records = s.records) :
      Moves s s' (v · ≠ none) ∧ ∀ rid, (v rid).map (·.2) = (v rid).map (·.2) := ⟨.of_eq e, fun _ => rfl⟩
  cases c with
  | start i x priv =>
    obtain ⟨rid, e⟩ := ok i x priv rfl
    obtain ⟨z, hz, ez⟩ := D.parse _ e
    have tab : T (.name x) = some rid := k.table _ e
    have is : D.Is rid := ⟨_, e, rfl⟩
    simp only [base, user, hz]
    split_ifs with f
    · rw [map_bind, serve_seq, serve_call, answers]
      simp only [tab, pure_bind]
      refine run_calm w ends (u₀ := (⟨(s, v), T, offers, gone⟩, u)) (d := ⟨(s, v), T, offers, gone⟩) (leaves_pure ⟨?_, fun _ => rfl⟩)
        rfl (.refl _)
      dsimp only
      split_ifs
      swap
      · exact .of_eq rfl
      cases hB : s.records rid with
      | some B => exact .note hB rfl rfl id .inl
      | none => exact .add hB rfl ⟨is, ez, rfl⟩
    · exact run_calm w ends (u₀ := (⟨(s, v), T, offers, gone⟩, u)) (d := ⟨(s, v), T, offers, gone⟩) (leaves_pure (same rfl)) rfl (.refl _)
  | draw i =>
    refine run_calm w ends (u₀ := (⟨(s, v), T, offers, gone⟩, u)) (d := ⟨(s, v), T, offers, gone⟩) (leaves_map ?_) rfl (.refl _)
    simp only [user]
    split_ifs
    exacts [fun _ => ⟨.of_eq rfl, fun _ => trivial⟩, ⟨.of_eq rfl, fun _ => trivial⟩]
  | _ => exact run_calm w ends (u₀ := (⟨(s, v), T, offers, gone⟩, u)) (d := ⟨(s, v), T, offers, gone⟩) (leaves_pure (same rfl)) rfl (.refl _)

/-- The calls of the adversary that neither let a batch go on nor spoil it. -/
def Plain : Prep.Ask D.S.E (D.S.ρ (D.h _)) → Prop
  | .draw .. | .spoil _ => False
  | _ => True
theorem plain_lasts {c : Prep.Ask D.S.E (D.S.ρ (D.h _))} (p : Plain c) :
    Lasts (low w ends want) (D.Φ o) (call (.inr c)) fun _ => True := by
  refine lasts_call w ends want fun ⟨⟨⟨s, v⟩, T, offers, gone⟩, u⟩ _ => ?_
  have go (c) (l : Leaves (fun y => Moves s y.2.1 (v · ≠ none) ∧ y.2.2 = v)
      (preparing D.S.matching D.S.π.reading D.S.D.batch D.S.D.A (D.S.ρ (D.h _)) c (s, v))) :=
    run_calm (o := o) w ends (u₀ := (⟨(s, v), T, offers, gone⟩, u)) (d := ⟨(s, v), T, offers, gone⟩) (u := u)
      (leaves_mono l fun _ h => ⟨h.1, fun _ => by rw [h.2]⟩) rfl (.refl _)
  cases c with
  | draw | spoil => exact p.elim
  | hash z => exact go (.hash z) fun _ => ⟨.of_eq rfl, rfl⟩
  | fix k => exact go (.fix k) ⟨.of_eq rfl, rfl⟩
  | points => exact go .points ⟨.of_eq rfl, rfl⟩
  | look => exact go .look ⟨.of_eq rfl, rfl⟩
  | go i n =>
    refine go (.go i n) ⟨.of_eq ?_, rfl⟩
    dsimp only
    repeat' first | rfl | split
  | take i n =>
    refine go (.take i n) ⟨.of_eq ?_, rfl⟩
    dsimp only
    repeat' first | rfl | split
  | judge i n y =>
    refine go (.judge i n y) ⟨?_, rfl⟩
    dsimp only
    split
    · split
      · rename_i e e'
        split
        exacts [.note e rfl rfl id fun _ => .inr (by simp [e']), .of_eq rfl]
      · exact .of_eq rfl
    all_goals exact .of_eq rfl

theorem Φ_congr (d : D.S.Desk (D.h _)) {u u' : Under D.J D.h} (e : u.1.2 = u'.1.2) : D.Φ o (d, u) = D.Φ o (d, u') := by
  obtain ⟨⟨m, st⟩, T⟩ := u
  obtain ⟨⟨m', st'⟩, T'⟩ := u'
  obtain rfl : st = st' := e
  exact if_congr ⟨fun k => ⟨k.1, k.2, k.3, k.4, k.5⟩, fun k => ⟨k.1, k.2, k.3, k.4, k.5⟩⟩ rfl rfl
/-- A batch that goes on is the batch of the session, and its values are laid from empty ones. -/
theorem Fine.went {st : D.St} (f : D.Fine st) (n : ¬ Going st) {b T} (hT : st.batches[b]? = some T) :
    b = 0 ∧ T.req = batchOf D.x ∧ st.values = Held.empty _ ∧ ∀ z named,
      ∀ v ∈ (law ((scene D.J D.h D.H D.C D.cap D.a D.s).vals.go 0 (batchOf D.x) z named (Held.empty _))).support,
        D.Fine (went st b T v) := by
  obtain e | ⟨go, sp, p, e⟩ := f.1.batches
  · simp [e] at hT
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ T = ⟨batchOf D.x, go, sp, p⟩ := by
    rw [e] at hT
    cases b
    exacts [⟨rfl, (Option.some.inj hT).symm⟩, by simp at hT]
  refine ⟨rfl, rfl, f.2.1 n, fun z named v hv => ⟨⟨.inr ⟨true, sp, p, by simp [Page.went, e]⟩, fun _ _ _ => ⟨fun i hi => ?_, named,
    SlotRuns.Proof.mem_go hv⟩, f.1.rest⟩, fun c => (c ⟨_, by simp [Page.went, e]; rfl, rfl⟩).elim, fun z => by simp [f.2.2 z] at e⟩⟩
  have parts : Protocol.partsOf (batchOf D.x) .kept = (List.range D.k).map (0, ·) := by
    simp [Protocol.partsOf, batchOf, D.fits.attempts.1]
  have hi : i < D.k := by simpa [D.fits.attempts.1] using hi
  have : ((List.range D.k).map fun i => ((0, i) : Name)).idxOf (0, i) = i := by
    have := (ExactSeeds.Proof.Runs.nodup_names D.k).idxOf_getElem i (by simpa using hi)
    rwa [List.getElem_map, List.getElem_range] at this
  simp only [Page.went, parts, this]
  exact if_pos (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
theorem go_fine (g) {u : Under D.J D.h} (f : D.Fine u.1.2) (n : ¬ Going u.1.2) :
    ∀ r ∈ (lawWith D.below (ask D.J D.h D.W (.go g)) u).support, D.Fine r.2.1.2 := fun r hr => not_not.1 <| by
  refine (mean_ind_eq_zero _ fun r => ¬ D.Fine r.2.1.2).1 ?_ r hr
  obtain e | ⟨b, T, z, named, hT, -, -, e⟩ := ask_go g u fun st => ind (¬ D.Fine st)
  · exact e.trans (ind_neg (not_not.2 f))
  · obtain ⟨rfl, q, v, fine⟩ := f.went n hT
    rw [e, q, v]
    exact (mean_ind_eq_zero _ _).2 fun y hy => not_not.2 (fine z named y hy)
theorem digest_same (y) (c : Option D.S.E.Dg) (u : Under D.J D.h) :
    ∀ r ∈ (lawWith D.below (c.elim ((w.back D.W).offer y) pure) u).support, Same u.1.2 r.2.1.2 := by
  cases c with
  | none => exact offer_same w y u
  | some g => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl _
theorem Kept.unset {u : D.Low} (k : D.Kept o u) {rid B} (hB : u.1.state.1.records rid = some B) (n : u.1.state.2 rid = none) (r) :
    u.1.state.2 r = none := by
  cases e : u.1.state.2 r with
  | none => rfl
  | some y =>
    obtain ⟨B', hB', -⟩ := k.held _ _ e
    obtain rfl := (k.records _ _ hB').1.eq (k.records _ _ hB).1
    cases e.symm.trans n
/-- The facts last when the batch gets an entry for its values. -/
theorem Kept.draw {s : D.S.E.Func} {v T offers gone u} (k : D.Kept o (⟨(s, v), T, offers, gone⟩, u)) {rid B B' y offers' gone'}
    {u' : Under D.J D.h} (hB : s.records rid = some B) (n : v rid = none) (f : D.Fine u'.1.2) (req : B'.req = B.req)
    (sp : B'.spoiled ∨ y.2 = D.gives o) {s' : D.S.E.Func} (e : s'.records = update s.records rid (some B')) :
    D.Kept o (⟨(s', update v rid (some y)), T, offers', gone'⟩, u') := by
  have one (r B₀) (h : s'.records r = some B₀) : r = rid ∧ B₀ = B' := by
    by_cases c : r = rid
    · subst c; rw [e, update_self] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
    · rw [e, update_of_ne c] at h; exact absurd ((k.records _ _ h).1.eq (k.records _ _ hB).1) c
  refine ⟨k.table, fun r B₀ h => ?_, fun r y' h => ?_, f, fun c => by simpa using c rid⟩
  · obtain ⟨rfl, rfl⟩ := one r B₀ h
    exact ⟨(k.records _ _ hB).1, req ▸ (k.records _ _ hB).2.1, fun _ => by simp⟩
  · by_cases c : r = rid
    · subst c
      cases (update_self r (some y) v).symm.trans h
      exact ⟨B', by simp [e], sp⟩
    · cases (k.unset hB n r).symm.trans ((update_of_ne c (some y) v).symm.trans h)

/-- The batch goes on with the parts and attempts that the openings let give output. -/
theorem draw_lasts (rid z named) : Lasts (low w ends want) (D.Φ o) (call (.inr (.draw rid z named (D.gives o)))) fun _ => True := by
  rintro ⟨⟨⟨s, v⟩, T, offers, gone⟩, u⟩
  by_cases k : D.Kept o (⟨(s, v), T, offers, gone⟩, u)
  swap
  · exact le_top.trans (if_neg k).ge
  simp only [lawWith_call, under, mean_map, if_true, base]
  split
  swap
  · exact (mean_lawWith_pure ..).le
  rename_i B hB
  split_ifs with c
  swap
  · exact (mean_lawWith_pure ..).le
  have all := k.unset hB c.2.1
  rw [mean_lawWith_seq]
  refine mean_le _ fun g hg => ?_
  have same := digest_same w _ _ u g hg
  have f := k.fine.same same
  have n : ¬ Going g.2.1.2 := mt same.going.1 (k.idle all)
  let d' : D.S.Desk (D.h _) := ⟨(s, update v rid (some (Held.empty _, D.gives o))), T, update offers g.1 (some ⟨rid, z, named⟩),
    update gone rid (some g.1)⟩
  let F (st : D.St) := D.Φ o (d', (u.1.1, st), u.2)
  have kept {st} (f : D.Fine st) : D.Kept o (d', (u.1.1, st), u.2) :=
    k.draw hB c.2.1 f rfl (.inr rfl) (by rw [← hB, update_eq_self])
  have some : ¬ ∀ r, d'.state.2 r = none := fun c => by simpa [d'] using c rid
  refine le_trans (b := mean (lawWith D.below (ask D.J D.h D.W (.go (D.S.digest g.1))) g.2) fun r => F r.2.1.2) (le_of_eq ?_) ?_
  · rw [mean_lawWith_seq]
    refine (mean_lawWith_map ..).trans (mean_congr _ fun r _ => (mean_lawWith_pure ..).trans (Φ_congr _ rfl))
  rw [Φ, if_pos k, value, if_pos all]
  obtain e | ⟨b, T', z', named', hT, -, range, e⟩ := ask_go (D.S.digest g.1) g.2 F
  · rw [e]
    simp only [F, Φ, if_pos (kept f), value, if_neg some]
    rw [if_neg fun c => n c.2]
    exact zero_le
  obtain ⟨rfl, q, ev, fine⟩ := f.went n hT
  rw [e, q, ev]
  refine le_trans (mean_mono _ (g' := fun y => if ∀ i < D.na, D.gives o .low i then D.V y else D.V₀) fun y hy => ?_) ?_
  · simp only [F, Φ, if_pos (kept (fine z' named' y hy)), value, if_neg some]
    split
    exacts [le_rfl, zero_le]
  · split
    exacts [D.mean_go z' named' range, (mean_const ..).le]

/-- What a spoil does. -/
theorem spoil_moves (rid) (u : D.Low) : ∀ y ∈ (lawWith D.below (base (w.back D.W) ends want (.inr (.spoil rid)) u.1) u.2).support,
    (Moves u.1.state.1 y.1.2.state.1 (u.1.state.2 · ≠ none) ∧ (∀ r, (y.1.2.state.2 r).map (·.2) = (u.1.state.2 r).map (·.2)) ∧
      ∀ B, u.1.state.1.records rid = some B → u.1.state.2 rid ≠ none → B.first = none →
        ∃ B' ∈ y.1.2.state.1.records rid, B'.spoiled) ∧
    (∀ z a, u.1.table z = some a → y.1.2.table z = some a) ∧ Same u.2.1.2 y.2.1.2 := by
  obtain ⟨⟨⟨s, v⟩, T, offers, gone⟩, u⟩ := u
  intro y hy
  simp only [base, preparing] at hy
  split at hy
  · rename_i B held gives hB hv
    split_ifs at hy with c
    · obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy
      simp only [SeedEngine.Setting.Func.note, update_self, c.1, if_true, serve_pure, map_pure, update_idem] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      refine ⟨⟨.note hB rfl rfl (fun _ => trivial) fun f => (f rfl).elim, fun r => ?_, fun _ _ _ _ => ⟨_, update_self rid _ s.records, trivial⟩⟩,
        fun _ _ => id, spoil_same w _ _ _ u a ha⟩
      by_cases e : r = rid
      · subst e; simp [hv]
      · simp [update_of_ne e]
    all_goals
      simp only [hB, hv, serve_pure, map_pure] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      refine ⟨?_, fun _ _ => id, .refl _⟩
      dsimp only
      split_ifs with f
      · exact ⟨.note hB rfl rfl (fun _ => trivial) .inl, fun _ => rfl, fun _ _ _ _ => ⟨_, update_self rid _ s.records, trivial⟩⟩
      · exact ⟨.of_eq rfl, fun _ => rfl, fun B' h _ n => by cases hB.symm.trans h; exact absurd n f⟩
  · rename_i no
    split at hy
    · exact (no _ _ _ ‹_› ‹_›).elim
    · obtain rfl := mem_lawWith_pure.1 hy
      refine ⟨⟨.of_eq rfl, fun _ => rfl, fun B h n _ => ?_⟩, fun _ _ => id, .refl _⟩
      obtain ⟨⟨a, b⟩, e⟩ := Option.ne_none_iff_exists'.1 n
      exact (no _ _ _ h e).elim
end ExactSeeds.SlotBatch.Joined.Proof.Page.Data
