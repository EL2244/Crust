import ExactSeeds.SlotBatch.Proof.Joined.TransferKeyCode
import ExactSeeds.SlotBatch.Proof.Joined.TransferPlan
import ExactSeeds.SlotBatch.Proof.Joined.WholeSingle
import ExactSeeds.SlotBatch.Proof.Joined.WholeStore
import ExactSeeds.SlotBatch.Proof.Joined.WholeTablesHost
/-! # Under one key, the parties on fixed streams answer as the world on tables -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash real asks give)
open SeedEngine.Keyed.Proof (Inv IsFix dressed entries entries_table inv_asks known_asks)
open Keys.One (floor Floor Bare host_cold host_known)
open Whole (Tables)
open Whole.Single (named named_none floor_inl floor_inr gathers_via)
open Whole.Glass (Names names_fix asking_other hostOn_blank hostOn_other)
namespace Key

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {kid : S.Kid} (g : Raw₁ Y)
  (hid κ : kid.J.E.Table × G.Streams)
variable (kid) in
/-- The engine in query form, the oracles and the reads, on the streams `g`. -/
def low (c : Needs kid) (w : Tables kid) : PMF (c.Ans × Tables kid) := LowerBounds.Exact.law (supplies Y kid (fun _ l => pure (g ⟨kid, l⟩)) c w)
variable (kid) in
def answered : (c : Needs kid) → kid.J.Code c.Ans
  | .inl c => call c
  | .inr (_, l) => pure (runValues Y g kid l)
def known (b : Bool) : Option (kid.J.E.Program → kid.J.E.Table) := if b then some fun _ => κ.1 else none
def ground (b : Bool) (w : Tables kid) : Floor kid.J := (w.2.2, dressed w.1 hid.1 (known κ b), w.2.1)
def view (u : Store kid) : kid.J.World := ((named (κ.2, 0) u.1, ground hid κ u.2.1.known.isSome u.2), hid.2)
variable {g hid κ}
theorem low_engine (c : kid.J.E.Call) (w : Tables kid) : low kid g (.inl (.inl c)) w =
    (lawWith (ro (Hash.law _)) ((asks kid.J.X c w.1).via (give (batchValues Y g kid))) w.2.1).map
      fun y => (y.1.1, y.1.2, y.2, w.2.2) := by
  obtain ⟨s, T, T'⟩ := w
  refine (Env.law_map ..).trans (congrArg (PMF.map _) ((Guess.law_serve ..).trans ?_))
  rw [lawWith_via]
  refine congrArg (lawWith · _ T) (funext₂ fun z T => ?_)
  rcases z with z | ⟨j, p, u⟩
  · exact (Whole.Single.law_fetch ..).trans (lawWith_call ..).symm
  · exact Env.law_pure ..
theorem low_step (hX : kid.J.X.Shaped)
    (mix : ∀ x z, kid.J.X.parse x = some z → SeedEngine.Setting.Answers.table (batchValues Y g kid z.prog) = hid.1.mix κ.1)
    (b : Bool) (c : Needs kid) (w : Tables kid) (hc : Whole.ToReal.onNeeds Whole.ToReal.isFix c = false)
    (i : Inv kid.J.X w.1 ∧ w.1.known.isSome = b) :
    (low kid g c w).map (fun r => (r.1, ground hid κ b r.2)) = lawWith (floor kid.J) (answered kid g c) (ground hid κ b w) ∧
      ∀ r ∈ (low kid g c w).support, Inv kid.J.X r.2.1 ∧ r.2.1.known.isSome = b := by
  rcases c with (c | z) | ⟨j, l⟩
  · have hc' : ¬ IsFix c := fun ⟨_, e⟩ => by subst e; cases hc
    rw [low_engine]
    refine ⟨?_, fun r hr => ?_⟩
    · have := SeedEngine.Keyed.Proof.step hX i.1 hc' (batchValues Y g kid) hid.1 (known κ b) (by rw [i.2]; cases b <;> rfl)
        fun s P _ u ⟨x, z, hz, e⟩ _ _ => by
          rw [show b = true from i.2.symm.trans s, ← e]
          exact congrFun ((congrArg entries (mix x z hz).symm).trans (entries_table _)) u
      rw [answered, lawWith_call, floor_inl]
      refine Eq.trans ?_ (congrArg (fun q => PMF.map _ (PMF.map _ (lawWith _ q _))) this)
      rw [lawWith_map]
      erw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
      rfl
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨lawWith_leaves (Guess.leaves_via (inv_asks i.1 c) _) _ y hy,
        (lawWith_leaves (Guess.leaves_via (known_asks w.1 hc') _) _ y hy).trans i.2⟩
  · have e : low kid g (.inl (.inr z)) w = (ro G.uniform z w.2.2).map fun y => (y.1, w.1, w.2.1, y.2) :=
      (Env.law_map ..).trans (congrArg (PMF.map _) (Whole.Single.law_fetch ..))
    rw [e, answered, lawWith_call, floor_inr, PMF.map_comp]
    exact ⟨rfl, fun r hr => by obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact i⟩
  · have e : low kid g (.inr (j, l)) w = pure (runValues Y g kid l, w) := Env.law_pure ..
    rw [e]
    exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact i⟩
theorem stored_law (key x) (w : S.Stores) : LowerBounds.Exact.law (stored Y H g kid key x w) =
    (lawWith (low kid g) (asking H ∅ kid key x (w kid).1) (w kid).2).map fun y => (y.1.1, update w kid (y.1.2, y.2)) :=
  (Env.law_map ..).trans (congrArg (PMF.map _) (Guess.law_serve ..))
/-- The engine keeps its invariant, and nothing has begun before streams are named. -/
def Fine (u : Store kid) : Prop := Inv kid.J.X u.2.1 ∧ (u.1.known = none → Bare u.1 ∧ Keys.One.Shut u.2.1)
theorem shut_ground {b} {w : Tables kid} (e : w.1.known.isSome = b) : Keys.One.Shut (ground hid κ b w).2.1 ↔ Keys.One.Shut w.1 := by
  refine and_congr_left' ?_
  show known κ b = none ↔ _
  subst e
  cases w.1.known <;> simp [known]
theorem world_cold {J : Setup Γ G} {pk key hid} {x : J.Calls} {st : J.State} {t : Floor J} (k : st.known = none) (b : Bare st)
    (c : Keys.One.Shut t.2.1) : ∀ r ∈ (lawWith (floor J) (Setup.hostOn call H ∅ pk key (fun st i _ => pure (Setup.reads ∅ hid st i)) x st) t).support,
      r.1.2.known = none → Bare r.1.2 ∧ Keys.One.Shut r.2.2.1 := by
  by_cases n : Whole.Glass.Runs x
  · obtain ⟨o, st', e, -, keep⟩ := hostOn_blank (lift := call) (H := H) (C := ∅) (pk := pk) (key := key) (key' := key)
      (read := fun st i _ => pure (Setup.reads ∅ hid st i)) n (st := st) fun i _ => ⟨(b i).1, (b i).2.2, (b i).2.1⟩
    intro r hr _
    rw [e] at hr
    rw [mem_lawWith_pure.1 hr]
    exact ⟨fun j => let q := keep j ⟨(b j).1, (b j).2.2, (b j).2.1⟩; ⟨q.1, q.2.2, q.2.1⟩, c⟩
  · rw [hostOn_other n, via_self]
    exact host_cold x k b c
theorem other (hX : kid.J.X.Shaped)
    (mix : ∀ x z, kid.J.X.parse x = some z → SeedEngine.Setting.Answers.table (batchValues Y g kid z.prog) = hid.1.mix κ.1)
    (mix' : Use.table (runValues Y g kid) = hid.2.mix ∅ κ.2) (key) {x : kid.J.Calls} (n : ¬ Names x) {u : Store kid} (f : Fine u) :
    let p := lawWith (low kid g) (asking H ∅ kid key x u.1) u.2
    p.map (fun y => (y.1.1, view hid κ (y.1.2, y.2))) = Setup.World.answer H ∅ kid.pk key x (view hid κ u) ∧
      ∀ y ∈ p.support, Fine (y.1.2, y.2) := by
  intro p
  have n' (t v k) : x ≠ .inr (.fix t v k) := fun e => n (e ▸ trivial)
  have quiet := Whole.ToReal.asking_quiet (H := H) (C := ∅) n' key u.1
  have keep := Keys.inv_quiet (Inv := fun w : Tables kid => Inv kid.J.X w.1 ∧ w.1.known.isSome = u.2.1.known.isSome)
    (fun c w hc i => (low_step hX mix _ c w hc i).2) quiet ⟨f.1, rfl⟩
  have abs := Whole.Store.abs_quiet (ground hid κ u.2.1.known.isSome)
    (h' := fun c t => lawWith (floor kid.J) (answered kid g c) t) (fun c w hc i => (low_step hX mix _ c w hc i).1)
    (fun c w hc i => (low_step hX mix _ c w hc i).2) quiet ⟨f.1, rfl⟩
  have code := hostOn_same (H := H) (pk := kid.pk) (key := key) (k := (κ.2, 0)) (st := u.1) (g := answered kid g)
    (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (read := gathers kid) mix' (fun c _ => via_call ..)
    (fun i v => gathers_via (fun _ _ => rfl) u.1 i v) n' ((ne_or_eq _ _).imp_right fun e i => ⟨((f.2 e).1 i).1, ((f.2 e).1 i).2.2⟩)
  rw [← lawWith_via, asking_other n] at abs
  have eq : p.map (fun y => ((y.1.1, named (κ.2, 0) y.1.2), ground hid κ u.2.1.known.isSome y.2)) =
      lawWith (floor kid.J) (Setup.hostOn call H ∅ kid.pk key (fun st i _ => pure (Setup.reads ∅ hid.2 st i)) x (named (κ.2, 0) u.1))
        (ground hid κ u.2.1.known.isSome u.2) := by
    rw [code, lawWith_map, ← abs, PMF.map_comp, ← asking_other n]
    rfl
  refine ⟨?_, fun y hy => ⟨(keep y hy).1, fun k => ?_⟩⟩
  · simp only [Setup.World.answer, Common.under, view, ← eq, PMF.map_comp]
    exact ext_mean fun φ => by
      rw [mean_map, mean_map]
      exact mean_congr _ fun y hy => by simp only [comp, (keep y hy).2]
  · have k₀ : u.1.known = none := (lawWith_leaves (Whole.ToReal.asking_known n' key u.1) _ y hy).symm.trans k
    have := world_cold (named_none.2 k₀) (f.2 k₀).1 ((shut_ground rfl).2 (f.2 k₀).2) _
      (eq ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩) (named_none.2 k)
    exact ⟨this.1, (shut_ground (keep y hy).2).1 this.2⟩
theorem fixing (key t v k) {u : Store kid} (f : Fine u) : ∃ y : (kid.J.Answer × kid.J.State) × Tables kid,
    lawWith (low kid g) (asking H ∅ kid key (.inr (.fix t v k)) u.1) u.2 = pure y ∧
    Setup.World.answer H ∅ kid.pk key (.inr (.fix (fun _ => κ.1) κ.2 0)) (view hid κ u) = pure (y.1.1, view hid κ (y.1.2, y.2)) ∧
      Fine (y.1.2, y.2) := by
  obtain ⟨st, s, T, T'⟩ := u
  by_cases e : st.known = none
  · have shut : s.known = none := (f.2 e).2.1
    refine ⟨((.done, { st with known := some (Classical.arbitrary _, 0) }),
      { s with known := some fun _ => Classical.arbitrary _ }, T, T'), ?_, ?_, f.1.dressed s.hid fun _ => rfl, nofun⟩
    · simp only [asking, Setup.hostOn, Setup.host, if_pos e, Setup.engine, via_map, via_call, lawWith_map, lawWith_call, low_engine,
        asks, SeedEngine.Keyed.Proof.hashOnly_give, SeedEngine.Setting.engine, lawWith_pure, PMF.pure_map, shut, Option.getD_none]
      rfl
    · have one : floor kid.J (.inl (.fix fun _ => κ.1)) (ground hid κ false (s, T, T')) = pure ((), ground hid κ true (s, T, T')) :=
        (floor_inl ..).trans ((congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..))
      have two : lawWith (floor kid.J) (Setup.hostOn call H ∅ kid.pk key (fun st i _ => pure (Setup.reads ∅ hid.2 st i))
          (.inr (.fix (fun _ => κ.1) κ.2 0)) (named (κ.2, 0) st)) (ground hid κ false (s, T, T')) =
          pure ((.done, { st with known := some (κ.2, 0) }), ground hid κ true (s, T, T')) := by
        simp only [Setup.hostOn, Setup.host, named_none, if_pos e, Setup.engine, via_map, via_call, lawWith_map, lawWith_call]
        exact (congrArg (PMF.map _) one).trans (PMF.pure_map ..)
      have b : s.known.isSome = false := by rw [shut]; rfl
      show PMF.map _ (PMF.map _ (lawWith (floor kid.J) _ (ground hid κ s.known.isSome (s, T, T')))) = _
      rw [b]
      exact (congrArg (fun q => PMF.map _ (PMF.map _ q)) two).trans ((congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..))
  · refine ⟨((.refused, st), s, T, T'), ?_, ?_, f⟩
    · simp only [asking, Setup.hostOn, Setup.host, if_neg e, via_pure, lawWith_pure]; rfl
    · simp only [Setup.World.answer, Common.under, view, Setup.hostOn, Setup.host, named_none, if_neg e, via_pure, lawWith_pure, PMF.pure_map]
      rfl
theorem coupled_two {α β γ : Type} {p : PMF α} (f : α → β) (f' : α → γ) {Rel : β → γ → Prop} (h : ∀ a ∈ p.support, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (p.map f) (p.map f') := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map, mean_map]
  exact mean_mono _ fun a ha => hF _ _ (h a ha)
end Key
open Key

theorem oneKey : OneKey := by
  intro H Γ G S Y k given g kid hid κ mix mix'
  have hX : kid.J.X.Shaped := fun x y h => ((given.batches _).programs x y h).2.2.1
  refine ⟨fun u v => v = view hid κ u ∧ Fine u, ⟨rfl, .first _, fun _ => ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩⟩,
    fun u v r => by rw [r.1]; rfl, ?_⟩
  rintro key x w _ ⟨rfl, f⟩
  rw [stored_law]
  have rest (y : Store kid) : (view hid κ y = view hid κ (update w kid y kid) ∧ (Fine y → Fine (update w kid y kid))) ∧
      ∀ kid', kid' ≠ kid → update w kid y kid' = w kid' := by
    rw [update_self]; exact ⟨⟨rfl, id⟩, fun _ q => update_of_ne q ..⟩
  by_cases n : Names x
  · obtain ⟨t, v, k, rfl⟩ := names_fix n
    obtain ⟨y, a, b, c⟩ := fixing (H := H) (g := g) (hid := hid) (κ := κ) key t v k f
    rw [a]
    refine b ▸ (PMF.pure_map ..).symm ▸ Coupled.pure ⟨rfl, ⟨(rest _).1.1, (rest _).1.2 c⟩, (rest _).2⟩
  · obtain ⟨a, b⟩ := other (H := H) hX mix mix' key n f
    rcases x with x | x
    · exact a ▸ coupled_two _ _ fun y hy => ⟨rfl, ⟨(rest _).1.1, (rest _).1.2 (b y hy)⟩, (rest _).2⟩
    · cases x
      case fix => exact absurd trivial n
      all_goals exact a ▸ coupled_two _ _ fun y hy => ⟨rfl, ⟨(rest _).1.1, (rest _).1.2 (b y hy)⟩, (rest _).2⟩
end ExactSeeds.SlotBatch.Joined.Proof.Transfer
