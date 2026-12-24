import ExactSeeds.SlotBatch.Proof.Joined.SignsRealRounds
import ExactSeeds.SlotBatch.Proof.Joined.SignsOnly
/-! # On the real engine all preparers of the honest batch pass -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
namespace OnEngine
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Plan Live Run Program real)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb)
open Prep.Design (program)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {k k' : ℕ} {A : Mat}

/-- The calls of a run. -/
def InRun : J.Calls → Prop
  | .inl (.inr _) | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) => True
  | _ => False
theorem only_challenges (pk r v) : Only InRun (Protocol.challenges Γ (fun z => (pure (H z) : J.Caller Out)) pk r v) := by
  unfold Protocol.challenges
  split
  · exact Only.bind trivial fun _ => .map _ (.each _ fun _ => trivial)
  · trivial
theorem only_steps (pk : Online.Key) : ∀ (n : ℕ) (u : G.Sight) y, Only InRun (steps (J := J) H pk n u y)
  | 0, _, _ => trivial
  | n + 1, u, y => by
    unfold steps
    split
    · trivial
    · trivial
    · exact (Only.toAll fun _ _ => trivial).bind fun _ => (only_challenges ..).bind fun _ => (Only.call trivial).bind fun _ =>
        only_steps pk n ..
theorem only_run (pk : Online.Key) (na ng g) : Only InRun (x.runPart H pk na ng g) :=
  (Only.toAll fun _ _ => trivial).bind fun _ => .ite (.pure _) ((Only.call trivial).bind fun _ => .ite
    ((Only.toAll fun _ _ => trivial).bind fun _ => only_steps ..) ((Only.pure _).bind fun _ => only_steps ..))
/-- The calls of a run leave all books as they are. -/
theorem books_stay (c : J.Calls) (hc : InRun c) (st : J.State) :
    Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books) (host H C a s streams c st) := by
  have act (i y) : Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books) (acts H C a s streams st i y) :=
    ExactSeeds.Proof.leaves_map (ExactSeeds.Proof.leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ j => by
      by_cases e : j = i
      · subst e; simp only [put_party]
      · simp only [State.put, update_of_ne e]
  rcases c with (z | z) | c
  · exact hc.elim
  · exact ExactSeeds.Proof.leaves_map (ExactSeeds.Proof.leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => rfl
  cases c <;> first | exact hc.elim | exact act _ _ | skip
  simp only [host]
  cases own _ _
  · exact fun _ => rfl
  simp only [Option.elim_some]
  split_ifs
  exacts [act _ _, fun _ => rfl]
theorem passed_stays {pk na ng g} {u : Top J} (h : Passed x g u.1) :
    ∀ r ∈ (lawWith (top H C a s streams) (x.runPart H pk na ng g) u).support, Passed x g r.2.1 :=
  (only_run pk na ng g).inv (Inv := fun u : Top J => Passed x g u.1) (fun c u hc h r hr j hj => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [lawWith_leaves (books_stay c hc u.1) _ w hw j]
    exact h j hj) h

/-- The batch, for any hidden streams. -/
theorem prepare_le (f : J.Fits A C k') (F : x.Lays C k) (hid : J.E.Table) (φ : J.E.Dg × Top J → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1)
    (h0 : ∀ r, Passed x r.1 r.2.1 → φ r = 0) :
    mean (lawWith (top H C a s streams) x.prepare (State.start J, fun _ => none, SeedEngine.Setting.Real.first hid, fun _ => none)) φ ≤
      (program x.y).nodeChance := by
  obtain ⟨ν₀, src₀, -, -, get, -, sh, sep, tp⟩ := parsed f F fun _ => Classical.arbitrary _
  have M : Met x A C k k' := ⟨f, F, sh, sep, tp⟩
  obtain ⟨lead, -⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) sh.preparers.2)
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r0 h0' => ?_)
  obtain ⟨z, hz, w, hw, rfl⟩ := put_engine (c := .fix fun _ => x.table)
    (K := fun _ => pure (.done, { State.start J with known := some (x.streams, x.key) })) rfl h0'
  obtain rfl := mem_lawWith_pure.1 hz
  obtain rfl := mem_lawWith_pure.1 hw
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r1 h1' => ?_)
  obtain ⟨g1, b1⟩ := toAll_inv _ _ (fun u : Top J => Glob (plan x ν₀ src₀ lead) hid (fun _ => none) u.2.2 ∧ ∀ j,
      (u.1.party j).books = [] ∧ (u.1.party j).salts = 0 ∧ (u.1.party j).mind.joined 0 = none ∧ u.2.2.1.count (J.holder j) = 0)
    (fun j _ u ⟨g, b⟩ r hr => by
      obtain ⟨q, e, e₁, e₂, e₃⟩ := host_approve (H := H) (C := C) (a := a) (s := s) (streams := streams) (st := u.1) (j := j) x.msg
      obtain rfl := put_pure e hr
      refine ⟨g, fun l => ?_⟩
      by_cases c : l = j
      · subst c; simpa only [put_party, e₁, e₂, e₃] using b l
      · simpa only [State.put, update_of_ne c] using b l) ⟨⟨rfl, rfl, funext fun _ => funext fun l => l.elim, .refl _⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ r1 h1'
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun d hd => ?_)
  obtain ⟨g2, b2⟩ := toAll_support (p := plan x ν₀ src₀ lead) (hid := hid) (T₀ := fun _ => none) _ _
    (fun j l => l.1.books = [] ∧ l.1.salts = 0 ∧ l.1.mind.joined 0 = none ∧ l.2.1 = 0)
    (fun j b l _ => ∃ g, b = .salt g ∧ l.1.books = [] ∧ l.1.salts = 1 ∧ l.1.mind.joined 0 = none ∧ l.2.1 = 1 ∧ l.2.2.1.1 = some g)
    (fun _ _ _ _ _ _ => id) (fun j hj u hs ⟨c₁, c₂, c₃, (c₄ : u.2.2.1.count _ = 0)⟩ r hr => by
      obtain ⟨K, e, hK⟩ := host_draw (H := H) (C := C) (a := a) (s := s) (streams := streams) (st := u.1) (j := j)
      obtain ⟨z, hz, w, hw, rfl⟩ := put_engine e hr
      simp only [SeedEngine.Setting.engine] at hz
      rw [if_pos ⟨M.honest hj, by rw [hs.known]; rfl⟩] at hz
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
      rw [hK] at hw
      obtain rfl := mem_lawWith_pure.1 hw
      refine ⟨⟨hs.hid, hs.known, hs.store, (mem_lawWith_sample.1 hy).2 ▸ .refl _⟩, ⟨y.1, rfl, ?_⟩,
        fun l ne => here_ne ne fun i ne => by simp only [loc, update_of_ne ne]⟩
      simp only [here] at c₁ c₂ c₃
      simp [here, put_party, loc, c₁, c₂, c₃, c₄]) g1 (fun j _ => b1 j) d hd
  generalize hν : (fun j => match d.1 (J.holder.symm j) with | .salt g => g | _ => Classical.arbitrary _) = ν₁
  obtain ⟨ν, src, parse, same, -, online, -⟩ := parsed f F ν₁
  have order : J.order (x.name ν₁) = some x.y := by rw [Setup.order, parse]; exact get
  refine (mean_lawWith_seq _ _ _ _ _).le.trans ?_
  rw [law_hash, mean_map]
  refine mean_le _ fun y hy => (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun b hb => ?_)
  obtain ⟨g3, b3⟩ := toAll_support (p := plan x ν src lead) (hid := hid) (T₀ := y.2) (u := (d.2.1, d.2.2.1, d.2.2.2.1, y.2)) _ _
    (fun j l => l.1.books = [] ∧ l.1.salts = 1 ∧ l.1.mind.joined 0 = none ∧ l.2.1 = 1 ∧ l.2.2.1.1 = some (ν (J.holder j)))
    (fun j b l _ => (b = .named y.1 fun w => if w ∈ (program x.y).targets ∧ w ≠ J.holder j then
        (hid.mix x.table).join y.1 (J.holder j) w else 0) ∧ Waits l.1 ∧
      l.2.2.2 1 = .joining ((plan x ν src lead).live ν (J.holder j) ⟨y.1, []⟩))
    (fun _ _ _ _ _ _ => id) (fun j hj u hs ⟨c₁, c₂, c₃, (c₄ : u.2.2.1.count _ = 1), (c₅ : u.2.2.1.salt _ = _)⟩ r hr => by
      obtain ⟨K, e, hK⟩ := host_start (H := H) (a := a) (s := s) (streams := streams) F hj (J.π.ok _ _ get).1 order online c₁ c₂ c₃
      obtain ⟨z, hz, w, hw, rfl⟩ := put_engine e hr
      simp only [SeedEngine.Setting.engine, parse] at hz
      rw [if_pos ⟨M.target.2 hj, c₅, trivial, fun _ l => l.elim, fun k c a e => by simp [no_reads F] at e,
        fun k c c' e => by simp [no_reads F] at e⟩, lawWith_call_seq,
        show orc J.E _ _ = _ from ro_some _ (hs.keeps.1 _ _ (orc_grows hy).2), PMF.pure_bind] at hz
      obtain rfl := mem_lawWith_pure.1 hz
      obtain ⟨q, e, wq⟩ := hK y.1 _
      rw [e] at hw
      obtain rfl := mem_lawWith_pure.1 hw
      refine ⟨⟨hs.hid, hs.known, hs.store, .refl _⟩, ⟨by rw [hs.table]; rfl, by simpa only [here, put_party] using wq, ?_⟩,
        fun l ne => here_ne ne fun i ne => Prod.ext rfl (Prod.ext (Prod.ext (update_of_ne ne ..) rfl) (put_ne _ ne _ _))⟩
      simp only [here, loc, c₄, put_self, no_reads F, hs.store, Plan.live, Option.bind_none, Option.map_none, Option.getD_none]
      rfl)
    ⟨g2.hid, g2.known, g2.store, .refl _⟩ (fun j hj => by
      obtain ⟨g, e, c₁, c₂, c₃, c₄, c₅⟩ := (b2 j).1 hj
      refine ⟨c₁, c₂, c₃, c₄, c₅.trans (congrArg some ?_)⟩
      rw [same _ (M.target.2 hj), ← hν]
      simp only [Equiv.symm_apply_apply, e]) b hb
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun o ho => ?_)
  obtain ⟨g4, _, rfl, rd⟩ := sends_all (e := 0) M _
    (fun j l => l.2.2 1 = .joining ((plan x ν src lead).live ν (J.holder j) ⟨y.1, []⟩)) (fun v _ => v = ⟨y.1, []⟩)
    (fun _ _ _ _ => id) (fun _ _ _ e e' => e.trans e'.symm)
    (fun j hj u hs w (hu : u.2.2.1.runs _ 1 = _) => by
      obtain ⟨K, e, hK⟩ := host_join (H := H) (C := C) (a := a) (s := s) (streams := streams) w
        (∑ i ∈ (J.preparers x.y).erase j, match b.1 i with | .named _ m => m (J.holder j) | _ => 0)
      refine ⟨_, K, e, fun z hz => ?_⟩
      simp only [SeedEngine.Setting.engine, hu] at hz
      rw [if_pos (by
        refine sum_equiv J.holder (fun i => ?_) fun i hi => ?_
        · simp only [mem_erase, ne_eq, EmbeddingLike.apply_eq_iff_eq]
          exact and_congr_right fun _ => M.target.symm
        · rw [((b3 i).1 (mem_of_mem_erase hi)).1, hs.table]
          exact if_pos ⟨M.target.2 hj, J.holder.injective.ne (ne_of_mem_erase hi).symm⟩)] at hz
      obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
      obtain rfl := mem_lawWith_pure.1 hz
      exact ⟨_, _, 0, _, .refl _, rfl, r, hr, hK _, rfl, rfl⟩) g3 (fun j hj => ((b3 j).1 hj).2) o ho
  refine (rounds_le (v := ⟨y.1, []⟩) M φ h1 h0 _ (zero_add _) (along_first (p := plan x ν src lead) sh _) g4.now rd
    fun r g e _ => ?_).trans (le_of_eq ?_)
  · rw [g4.keeps.2, (orc_keeps (fun _ _ _ c => by cases c) hy).2, g2.keeps.2]
  · simp only [SeedEngine.Proof.Honest.left, SeedEngine.Setting.View.len, List.length_nil, Nat.zero_sub, Nat.sub_zero,
      Program.nodeChance]
end OnEngine

open Common Setup OnEngine in
theorem realPasses : RealPasses := fun H Γ G J C a s x k na ng k' f _ F => by
  rw [play, Env.law_sample_seq, mean_bind]
  refine mean_le _ fun t _ => ?_
  rw [Env.mean_law]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
  refine (mean_lawWith_map _ _ _ _ _).le.trans ((mean_lawWith_serve _ _ _ _ _ _).le.trans ((mean_lawWith_serve _ _ _ _ _ _).le.trans ?_))
  refine (mean_lawWith_seq (OnEngine.top H C a s (reads C t)) _ _ _ _).le.trans (prepare_le f F hid _ (fun _ => mean_ind_le_one _ _) fun r h => ?_)
  refine (mean_ind_eq_zero _ _).2 fun y hy => not_not.2 ?_
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  exact passed_stays h w hw
end ExactSeeds.SlotBatch.Joined.Proof
