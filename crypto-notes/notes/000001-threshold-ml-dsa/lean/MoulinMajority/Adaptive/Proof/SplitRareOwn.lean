import MoulinMajority.Adaptive.Proof.SplitRareDefs
/-! # What a party holds when the coin moves -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {F D D' S : Finset (Party G)} {I : SessionId G} {key : KeyInfo} {ρ : ℕ} {e : Coin}
  {z : Stand G} {w : World G} {s : State G} {l : Ledger G}
variable {a : PrepRun G}

theorem Setting.okD (H : Setting D I S key ρ) : @Setup.Ok (Bad.of D) G := H.fit.ok H.bears
theorem Setting.parties (H : Setting D I S key ρ) : I.1.parties = S := by rw [H.task]; rfl
theorem Setting.dealers (H : Setting D I S key ρ) {j : Party G} : j ∈ I.1.dealers ↔ j ∈ S := by
  rw [H.task]; exact mem_sort _
theorem Setting.core (H : Setting D I S key ρ) : core D I.1 ⊆ I.1.dealers.toFinset \ D ∧ #(core D I.1) = I.1.width := by
  letI := Bad.of D
  obtain ⟨K, hK, hw⟩ := exists_core H.okD H.ok
  rw [corrupt_of] at hK
  exact epsilon_spec (p := fun K => K ⊆ I.1.dealers.toFinset \ D ∧ #K = I.1.width) ⟨K, hK, hw⟩
theorem Setting.land (H : Setting D I S key ρ) : I.1.land false = I.1.committee := by rw [H.task]; rfl

theorem lift_zero (H : Setting D I S key ρ) {i j : Party G} (h : i ∉ S \ D ∨ j ∉ S \ D) : lift D e I.1 i j = 0 := by
  letI := Bad.of D
  by_cases hi : i ∈ core D I.1
  swap
  · exact shift_of_not _ hi j
  have hi' := mem_sdiff.1 (H.core.1 hi)
  have hid := List.mem_toFinset.1 hi'.1
  have hj := h.resolve_left (not_not.2 (mem_sdiff.2 ⟨H.dealers.1 hid, hi'.2⟩))
  by_cases hS : j ∈ S
  · refine shift_of_mv (mv_corrupt H.okD H.ok _ _ (H.dealers.2 hS) ?_ i)
    rw [corrupt_of]; exact not_not.1 fun x => hj (mem_sdiff.2 ⟨hS, x⟩)
  · have h1 : j ∉ I.1.seeded false i := fun x =>
      hS (H.dealers.1 (List.mem_toFinset.1 (seeded_subset H.okD H.ok false hid (List.mem_toFinset.2 x))))
    have h2 : ¬ I.1.Unseeded false i j := fun x => hS (H.dealers.1 x.2.1)
    funext u
    simp only [lift, shiftL_apply, shiftArc, if_neg h1, if_neg h2, ite_self, Pi.zero_apply]
theorem lump_zero (H : Setting D I S key ρ) {j : Party G} (h : j ∉ S \ D) : lump D I e j = 0 := by
  letI := Bad.of D
  unfold lump
  split_ifs with hj
  · have : zeroOn D I.1.committee j = 0 := Z_corrupt H.okD (mem_inter.2 ⟨old_subset H.ok hj, by
      rw [corrupt_of]; exact not_not.1 fun x => h (mem_sdiff.2 ⟨H.parties ▸ hj, x⟩)⟩)
    rw [this, zero_smul, Pi.single_zero]
  · rfl
theorem lookup_bump (J : SessionId G) : (bumpW D I e w).tables.lookup J =
    (w.tables.lookup J).map fun T => if J = I then T + lift D e I.1 else T := by
  show (w.tables.map _).lookup J = _
  induction w.tables with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    by_cases h : J = y.1
    · subst h; simp
    · rw [beq_eq_false_iff_ne.2 h]; exact ih
/-- The streams of the session of run a. -/
def tab (w : World G) (a : PrepRun G) : Table G := (a.transcript.sid.bind (w.tables.lookup ·)).getD 0
theorem tab_other (h : a.transcript.sid ≠ some I) : tab (bumpW D I e w) a = tab w a := by
  unfold tab
  rcases hs : a.transcript.sid with _ | J
  · rfl
  · have : J ≠ I := fun x => h (x ▸ hs)
    simp only [Option.bind_some, lookup_bump, if_neg this, Option.map_id']
theorem tab_same (hI : I ∈ w.tables.map (·.1)) (h : a.transcript.sid = some I) : tab (bumpW D I e w) a = tab w a + lift D e I.1 := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (show (w.tables.lookup I).isSome by
    simpa only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := I)] using hI)
  simp only [tab, h, Option.bind_some, lookup_bump, hT, Option.map_some, if_true, Option.getD_some]
theorem tab_cases : tab (bumpW D I e w) a = tab w a ∨ tab (bumpW D I e w) a = tab w a + lift D e I.1 := by
  by_cases h : a.transcript.sid = some I
  · rcases hT : w.tables.lookup I with _ | T
    · exact .inl (by simp only [tab, h, Option.bind_some, lookup_bump, hT, Option.map_none])
    · exact .inr (by simp only [tab, h, Option.bind_some, lookup_bump, hT, Option.map_some, if_true, Option.getD_some])
  · exact .inl (tab_other h)
theorem own_eq [Bad] (w : World G) (a : PrepRun G) : w.own a = ⟨fun j => (a.own.1.named j).getD
    (if j ∈ G.corrupt then 0 else (tab w a a.party j, tab w a j a.party)), a.own.1.received, a.own.2⟩ := rfl
theorem own_other [Bad] (h : a.transcript.sid ≠ some I) : (bumpW D I e w).own a = w.own a := by
  rw [own_eq, own_eq, tab_other h]
theorem own_streams [Bad] (H : Setting D I S key ρ) {i : Party G} (h : a.party ∉ S \ D ∨ i ∉ S \ D) :
    ((bumpW D I e w).own a).streams i = (w.own a).streams i := by
  rw [own_eq, own_eq]
  rcases tab_cases (D := D) (I := I) (e := e) (w := w) (a := a) with x | x <;> rw [x]
  simp only [Pi.add_apply, lift_zero H h, lift_zero H h.symm, add_zero]
theorem own_same [Bad] (H : Setting D I S key ρ) (h : a.party ∉ S \ D) : (bumpW D I e w).own a = w.own a :=
  congrArg (PartyState.mk · a.own.1.received a.own.2) (funext fun _ => own_streams H (.inl h))
theorem own_use [Bad] {u : Use} (h1 : u ≠ .point false) (h2 : u ≠ .deal false) (i : Party G) :
    (((bumpW D I e w).own a).streams i).1 u = ((w.own a).streams i).1 u ∧ (((bumpW D I e w).own a).streams i).2 u = ((w.own a).streams i).2 u := by
  rw [own_eq, own_eq]
  rcases tab_cases (D := D) (I := I) (e := e) (w := w) (a := a) with x | x <;> rw [x]
  · exact ⟨rfl, rfl⟩
  have z (i j) : lift D e I.1 i j u = 0 := @shift_other (Bad.of D) _ _ _ _ _ i j u h1 h2
  dsimp only
  rcases a.own.1.named i with _ | y
  · simp only [Option.getD_none]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · simp only [Pi.add_apply, z, add_zero, and_self]
  · exact ⟨rfl, rfl⟩
theorem own_curve [Bad] (t : Task G) (j : Party G) (x : ℕ) : ((bumpW D I e w).own a).curve t j true x = (w.own a).curve t j true x := by
  simp only [PartyState.curve, (own_use (u := .point true) nofun nofun _).1]
/-- The view in which the streams of the run with fallen parties and with D are named. -/
def view (F D : Finset (Party G)) (I : SessionId G) (w : World G) (a : PrepRun G) : SessionView G := ⟨I.1, I.1.plan, fun j => if j = a.party then
  (⟨fun i => if i ∈ D ∪ F then some ((@World.own (Bad.of F) G w a).streams i) else a.own.1.named i, a.own.1.received, ∅⟩, a.own.2)
  else (⟨fun _ => none, 0, ∅⟩, 0)⟩
theorem view_holds (T : Table G) (o : PartyState G) (h1 : ∀ i ∈ D ∪ F, o.streams i = (@World.own (Bad.of F) G w a).streams i)
    (h2 : ∀ i ∉ D ∪ F, o.streams i = (a.own.1.named i).getD (T a.party i, T i a.party)) (h3 : o.received = a.own.1.received)
    (h4 : o.dither = a.own.2) : @SessionView.holds (Bad.of D) G (view F D I w a) T a.party = o := by
  obtain ⟨st, rc, di⟩ := o
  simp only [SessionView.holds, view, if_true, corrupt_of, PartyState.mk.injEq]
  refine ⟨funext fun i => ?_, h3.symm, h4.symm⟩
  by_cases hi : i ∈ D ∪ F
  · rw [if_pos hi]; exact (h1 i hi).symm
  · rw [if_neg hi, if_neg fun x => hi (mem_union_left _ x)]; exact (h2 i hi).symm
section
variable (H : Setting D I S key ρ) (inside : F ∩ S ⊆ D) (hI : I ∈ w.tables.map (·.1)) (sid : a.transcript.sid = some I) (clean : Clean F a)
include H inside hI sid clean
omit H inside hI sid clean in
theorem view_old : @SessionView.holds (Bad.of D) G (view F D I w a) (tab w a) a.party = @World.own (Bad.of F) G w a :=
  view_holds _ _ (fun _ _ => rfl) (fun i hi => by
    rw [@own_eq G (Bad.of F), corrupt_of]; dsimp only; rw [if_neg fun x => hi (mem_union_right _ x)]) rfl rfl
omit clean in
theorem view_new : @SessionView.holds (Bad.of D) G (view F D I w a) (tab w a + lift D e I.1) a.party = @World.own (Bad.of F) G (bumpW D I e w) a :=
  view_holds _ _ (fun i hi => @own_streams _ _ _ _ _ _ _ _ _ (Bad.of F) H _ (.inr fun x => (mem_sdiff.1 x).2
      ((mem_union.1 hi).elim id fun y => inside (mem_inter.2 ⟨y, (mem_sdiff.1 x).1⟩))))
    (fun i hi => by rw [@own_eq G (Bad.of F), corrupt_of, tab_same hI sid]; dsimp only; rw [if_neg fun x => hi (mem_union_right _ x)]) rfl rfl
omit hI sid in
theorem view_keyed : @SessionView.Keyed (Bad.of D) G (view F D I w a) I.1.dealers.toFinset (I.1.holders false).toFinset := by
  have key (i j : Party G) (hi : i ∈ I.1.dealers.toFinset \ D) (hj : j ∈ I.1.dealers.toFinset \ D) : ((view F D I w a).own i).1.named j = none := by
    have out {k : Party G} (hk : k ∈ I.1.dealers.toFinset \ D) : k ∉ F := fun x => (mem_sdiff.1 hk).2
      (inside (mem_inter.2 ⟨x, H.dealers.1 (List.mem_toFinset.1 (mem_sdiff.1 hk).1)⟩))
    unfold view
    dsimp only
    split_ifs with h
    · subst h
      dsimp only
      rw [if_neg fun x => (mem_union.1 x).elim (mem_sdiff.1 hj).2 (out hj)]
      exact clean (out hi) j (out hj)
    · rfl
  intro i hi j hj _
  rw [corrupt_of] at hi hj
  exact ⟨key i j hi hj, key j i hj hi⟩
theorem own_entry (b : Bool) : I.1.plan.entry I.1 a.party (@World.own (Bad.of F) G (bumpW D I e w) a) b =
    I.1.plan.entry I.1 a.party (@World.own (Bad.of F) G w a) b := by
  by_cases h : a.party ∈ S \ D
  swap
  · rw [@own_same _ _ _ _ _ _ _ _ _ (Bad.of F) H h]
  cases b
  · rw [← view_new H inside hI sid, ← view_old (D := D) (I := I)]
    exact @entry_shift (Bad.of D) _ _ _ H.okD H.ok _ _ _ (view_keyed H inside clean) _ _ _ (by rw [corrupt_of]; exact (mem_sdiff.1 h).2)
  · letI := Bad.of F
    funext j
    simp only [Plan.entry, own_curve, (own_use (u := .deal true) nofun nofun _).1]
theorem own_points (h : a.party ∈ S \ D) : I.1.plan.points I.1 a.party (@World.own (Bad.of F) G (bumpW D I e w) a) false =
    I.1.plan.points I.1 a.party (@World.own (Bad.of F) G w a) false + zeroOn D I.1.committee a.party • ResharingField.narrow e := by
  rw [← view_new H inside hI sid, ← view_old (D := D) (I := I)]
  have := @points_shift (Bad.of D) _ _ false H.okD H.ok _ (by rw [corrupt_of]; exact H.core.1) H.core.2 _
    (H.fit.fitting _ H.ok (by rw [H.task]; rfl)) _ (view_keyed (w := w) H inside clean) (tab w a) (ResharingField.narrow e) a.party
    (by rw [corrupt_of]; exact (mem_sdiff.1 h).2) (H.dealers.2 (mem_sdiff.1 h).1)
  rw [H.land, show I.1.plan.count I.1 false = (32, 64) by rw [H.task]; rfl,
    @ResharingField.cut_narrow (Bad.of D) _ (by norm_num) (by norm_num)] at this
  exact this
theorem own_out : (I.1.plan.handKept I.1).out a.party (@World.own (Bad.of F) G (bumpW D I e w) a) =
    (I.1.plan.handKept I.1).out a.party (@World.own (Bad.of F) G w a) + lump D I e a.party := by
  by_cases h : a.party ∈ S \ D
  swap
  · rw [@own_same _ _ _ _ _ _ _ _ _ (Bad.of F) H h, lump_zero H h, add_zero]
  letI := Bad.of F
  have pts := own_points (e := e) H inside hI sid clean h
  have kept : I.1.plan.points I.1 a.party ((bumpW D I e w).own a) true = I.1.plan.points I.1 a.party (w.own a) true := by
    simp only [Plan.points, own_curve, (own_use (u := .deal true) nofun nofun _).2, (own_use (u := .point true) nofun nofun _).2]
    rfl
  have sk : skip (16, 32) (ResharingField.narrow e) = 0 := by
    funext i; simp only [skip, ResharingField.narrow, nth_eq]; ext <;> simp
  rw [lump, if_pos (H.parties ▸ (mem_sdiff.1 h).1)]
  funext x
  rw [Pi.add_apply]
  by_cases hx : x = .checkCoin
  · subst hx
    rw [Pi.single_eq_same]
    show cut (16, 32) _ = cut (16, 32) _ + _
    rw [pts, cut_add', cut_smul', ResharingField.cut_narrow le_rfl le_rfl]
  rw [Pi.single_eq_of_ne hx, add_zero]
  cases x with
  | checkCoin => exact absurd rfl hx
  | blind =>
    show skip (16, 32) _ = skip (16, 32) _
    rw [pts, ← skipL_apply, map_add, map_smul, skipL_apply, skipL_apply, sk, smul_zero, add_zero]
  | keyMask => exact kept
  | part => simp only [Plan.handKept, own_curve]
  | _ => rfl
omit H inside hI sid clean in
theorem own_pad' : padOver a.party I.1.parties (@World.own (Bad.of F) G (bumpW D I e w) a).streams .online =
    padOver a.party I.1.parties (@World.own (Bad.of F) G w a).streams .online := by
  letI := Bad.of F
  simp only [padOver, (own_use (u := .online) nofun nofun _).1, (own_use (u := .online) nofun nofun _).2]
set_option linter.unusedSectionVars false in
theorem own_pad : padOver a.party I.1.parties (@World.own (Bad.of F) G (bumpW D I e w) a).streams .online =
    padOver a.party I.1.parties (@World.own (Bad.of F) G w a).streams .online := own_pad'
end
/-- The runs of a resharing are clean. -/
theorem clean_of (hz : z.Tidy) (ha : a ∈ z.w.runs) (ht : a.transcript.task = .reshare S key ρ) : Clean z.fallen a := by
  letI := Bad.of z.fallen
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  intro h i hi
  by_contra n
  have := (hz.tidy.runs c a hc).early.2.2.2 i (by rwa [corrupt_of]) (by rwa [corrupt_of]) n
  simp [ht] at this
end MoulinMajority.Adaptive.Apart
