import MoulinCores.Witness.Engine.Signs.Plan

/-! # What the replies of honest code give, on frames with tags or with none -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest Wired Circuits
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Proof.Honest (paddedOf padded_eq world msgOf sums more entryAt Hits gotOf sums_owned msg_eq)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {write : ℕ → (F.setting ∅ C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {key : Key} {st : (F.setting ∅ C').Store}
  {k : Program} {g : F.Dg} {tb : (F.setting ∅ C').Table} {w : p.Party → F.Index → Vec 6 Fq} {a : F.Sources × F.Values} {M : (F.setting ∅ C').Matching}

variable (X c write lead back st k g tb w) in
/-- The batch on the store `st` and the table `tb`. -/
def planOn : (F.setting ∅ C').Plan := { plan X c k g 0 tb w write lead (back k) with lasting := st }
variable (C') in
/-- The streams under the name of the batch. -/
abbrev picked (a : F.Sources × F.Values) := pick (G := F.setting ∅ C') a fun _ => (default, 0)
theorem fits_on (most : 0 < F.most) (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g))
    (rd : ∀ P r y, X.read P r (write r y) = some y) (bk : ReadsBack X c write lead back) (sk : Stock key st) :
    (planOn X c write lead back st k g tb w).Fits X.profile := by
  refine ⟨fun ν _ => (if_pos most).trans (by rw [lay]; rfl), reads_none _ _, fun _ _ => trivial, fun k' l h => ?_, sk.2, fun r y _ _ _ => rd .., bk k g⟩
  cases k' with
  | short n =>
    obtain ⟨n, hn⟩ := n
    obtain rfl : n = 16 := h.2
    exact sk.1.1.1 l
  | low => exact (sk.1.2 h.1).1 l
  | high => exact (sk.1.2 h.1).2 l
  | _ => exact l.elim
theorem hand_on (sk : Stock key st) : (planOn X c write lead back st k g tb w).hand (picked C' a) = handOf key a :=
  congrArg (fun l => (⟨picked C' a, fun _ _ => none, 0, l⟩ : (F.setting ∅ C').Hand)) sk.1.1.2
theorem view_of {P : (F.setting ∅ C').Program} {x} (h : ¬ P.Loose x) (e) : P.inView e x = e x := if_pos (by
  unfold Program.target; split
  · next z => exact (h ⟨_, _, _, z⟩).elim
  · rfl)
theorem facts_on (sk : Stock key st) {e r} (h : (planOn X c write lead back st k g tb w).Follows (picked C' a) e r) (x) (hx : (prog X c k g).round x ≤ r) :
    let P := (planOn X c write lead back st k g tb w).prog
    (P.Checked x ∨ (∃ j v, P.role x = .input j v) → P.inView e x = P.truth (handOf key a) w (P.inView e) x) ∧
      (P.IsSum (.prog x) → ∃ m, P.inView e x = rule F C' x m) ∧ (P.Loose x → e x = P.truth (handOf key a) w (P.inView e) x) := by
  obtain ⟨d, -, h⟩ := h
  replace h := h x hx
  rw [hand_on sk] at h
  refine ⟨?_, fun ⟨_, _, _, _, _, _, e₁, e₂⟩ => ?_, fun ⟨_, _, _, z⟩ => by rw [z] at h; exact h⟩
  · rintro ((⟨_, _, z⟩ | ⟨_, _, _, z⟩) | ⟨_, _, z⟩) <;> rw [z] at h <;>
      exact (if_pos (by unfold Program.target; rw [z])).trans h
  · cases e₁; rw [e₂] at h; exact ⟨_, (if_pos (by unfold Program.target; rw [e₂])).trans h.2⟩
theorem true_on (ok : F.Ok) (sk : Stock key st) (gd : (prog X c k g).Good M X.profile) {e r} (le : (prog X c k g).depth ≤ r)
    (h : (planOn X c write lead back st k g tb w).Follows (picked C' a) e r) : (prog X c k g).TrueRun (handOf key a) w ((prog X c k g).inView e) :=
  true_of_facts ok gd (values_hand _ (reads_none _ _) a) fun x => ⟨fun z => (facts_on sk h x ((Depth.unloose gd.shape fun ⟨_, _, _, l⟩ => by
      rcases z with (⟨_, _, z⟩ | ⟨_, _, _, z⟩) | ⟨_, _, z⟩ <;> cases z.symm.trans l).trans le)).1 z,
    fun z => (facts_on sk h x ((Depth.unloose gd.shape fun ⟨_, _, _, l⟩ => by
      obtain ⟨_, _, _, _, _, _, ⟨⟩, z⟩ := z; cases z.symm.trans l).trans le)).2.1 z⟩
theorem unrefused (ok : F.Ok) (sk : Stock key st) (gd : (prog X c k g).Good M X.profile) (e) :
    ¬ (planOn X c write lead back st k g tb w).Refused (picked C' a) e := by
  have pubs (r) : (prog X c k g).pub ((prog X c k g).before r e) = (prog X c k g).pub ((prog X c k g).before r ((prog X c k g).inView e)) := funext fun x => by
    unfold Program.pub Program.before Program.inView Program.target
    split <;> simp_all
  rintro (⟨r, -, -, h, bad⟩ | ⟨h, l, bad⟩)
  · refine bad ?_
    change (prog X c k g).test r ((prog X c k g).pub ((prog X c k g).before (r + 1) e))
    rw [pubs]
    exact tests_hold (w := w) ok (values_hand (key := key) _ (reads_none _ _) a) r (fun x hx z => (facts_on sk h x hx).1 (.inl z)) fun x hx => (facts_on sk h x hx).2.1
  · rw [hand_on sk] at bad
    exact bad ((true_on ok sk gd le_rfl h).2.2.2.2.1 l)
theorem termed_on (sk : Stock key st) {a₀ : F.Index} (ha : a₀.val = 0) (gd : (prog X c .attempts g).Good M X.profile) {e r} (le : (prog X c .attempts g).depth ≤ r)
    (fo : (planOn X c write lead back st .attempts g tb w).Follows (picked C' a) e r) :
    Termed c (order c .attempts g fun _ => g) (prog X c .attempts g) (handOf key a) a₀ w ((prog X c .attempts g).inView e) := by
  have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
  obtain ⟨d, -, fo⟩ := fo
  have ro : (planOn X c write lead back st .attempts g tb w).prog.role (.terms a₀) = _ := role_terms has
  have n₁ : ¬ (prog X c .attempts g).Loose (.terms a₀) := fun ⟨_, _, _, l⟩ => nomatch ro.symm.trans l
  have t := fo (.terms a₀) ((Depth.unloose gd.shape n₁).trans le)
  rw [hand_on sk, ro] at t
  refine ⟨fun j => d j (.terms a₀), (view_of n₁ e).trans t.2, t.1.trans (congrArg₂ (· + ·) (sum_congr rfl fun j hj => privately_terms has ..) ?_), fun j hj => ?_⟩
  · exact (summed_terms _ _ has).trans (summed_terms _ _ has).symm
  · have rv : (planOn X c write lead back st .attempts g tb w).prog.role (.void a₀ j) = _ := role_void ⟨has, hj⟩
    have n₂ : ¬ (prog X c .attempts g).Loose (.void a₀ j) := fun ⟨_, _, _, l⟩ => nomatch rv.symm.trans l
    have v := fo (.void a₀ j) ((Depth.unloose gd.shape n₂).trans le)
    have rr : (planOn X c write lead back st .attempts g tb w).prog.round (.terms a₀) = (planOn X c write lead back st .attempts g tb w).prog.round (.void a₀ j) :=
      (round_uses (x := .terms a₀) has).trans (round_uses (x := .void a₀ j) ⟨has, hj⟩).symm
    rw [rv] at v
    rw [view_of n₂]
    simpa only [if_pos rr] using v

variable (X c write lead back st g tb) in
/-- The padded term of a signer with no noise. -/
def bareOn (rid : F.Dg) (a₀ : F.Index) (j : p.Party) : Vec 6 Fq :=
  paddedOf (planOn X c write lead back st .attempts g tb 0) tb (fun _ => g)
    ⟨rid, List.replicate (F.wait (order (F := F) c .attempts g fun _ => g).Fresh) (⟨0, 0, 0, 0⟩, rid)⟩ 0 j (.prog (.terms a₀))
theorem padded_on {a₀ : F.Index} (ha : a₀.val = 0) {j} (hj : j ∈ p.signers c) (ν e) (v : (F.setting ∅ C').View)
    (hv : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends) (now : v.now = v.rid) :
    paddedOf (planOn X c write lead back st .attempts g tb w) tb ν v e j (.prog (.terms a₀)) = bareOn X c write lead back st g tb v.rid a₀ j + w j a₀ := by
  let o := order (F := F) c .attempts g fun _ => g
  have has : o.Has .attempts a₀ := ⟨rfl, by simp [o, Honest.order, ha]⟩
  have ro := role_terms (L := X.layout o) has
  have one (w ν' a) (v' : (F.setting ∅ C').View) (hv' : v'.len + 1 = o.sends) (e : v'.rid = v.rid) (e' : v'.now = v.now) :
      paddedOf (planOn X c write lead back st .attempts g tb w) tb ν' v' a j (.prog (.terms a₀)) =
      (o.program' (X.layout o)).term (some j) (world (planOn X c write lead back st .attempts g tb 0) tb ν v j) [] (.prog (.terms a₀)) +
        padding (o.program' (X.layout o)) (tb.mix tb) v j (fun _ => True) (.prog (.terms a₀)) +
        o.ownTerm a₀ j ((o.program' (X.layout o)).own j (world (planOn X c write lead back st .attempts g tb 0) tb ν v j).toHand (w j)) := by
    have hw : world (planOn X c write lead back st .attempts g tb w) tb ν' v' j = world (planOn X c write lead back st .attempts g tb 0) tb ν v j := by
      simp only [world, Live.world, Plan.live, e]; rfl
    have wh : (o.program' (X.layout o)).when (.prog (.terms a₀)) = v'.len + 1 := by
      simp only [Program.when, ro, hv']; exact round_uses (x := .terms a₀) has
    have se : j ∈ (o.program' (X.layout o)).senders (.prog (.terms a₀)) := by simp only [Program.senders, ro]; exact hj
    rw [padded_eq]
    refine (if_pos ⟨wh, se⟩).trans ?_
    rw [hw]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (privately_terms has ..)
    · show (o.program' (X.layout o)).term _ _ _ _ = _
      simp only [Program.term, ro, Program.linear, List.map_map]
      refine congrArg _ (congrArg _ (List.map_congr_left fun i _ => ?_))
      have d : Deaf ((o.coreWire (C := ∅) (C' := C') a₀ i).map fun _ => Order.place i) := fun e => by
        simp only [Wire.map, (all_coreWire (o := o) deaf_closed (fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩) a₀ i
          (fun z => (z ⟨has, rfl⟩).elim)).1 e, implies_true, and_self]
      simp only [Function.comp, d.wire _ _ _ (Program.before _ _ _)]
    · have nb : ¬ Spot.IsBundle (G := F.setting ∅ C') (.prog (.terms a₀)) := by rintro ⟨_, ⟨⟩⟩
      rw [Post.tab_all rfl]
      unfold padding
      rw [if_neg nb, if_neg nb, e', hv', ← hv]
      rfl
  have nw : View.now (G := F.setting ∅ C') ⟨v.rid, List.replicate (F.wait o.Fresh) (⟨0, 0, 0, 0⟩, v.rid)⟩ = v.now := by
    rw [now, View.now, List.getLast?_replicate]; split_ifs <;> rfl
  rw [one w ν e v hv rfl rfl, bareOn, one 0 _ 0 ⟨v.rid, List.replicate _ _⟩ (congrArg (· + 1) List.length_replicate) rfl nw, ownTerm_own, ownTerm_own,
    Pi.zero_apply, Pi.zero_apply, zero_add]
  exact (add_left_comm ..).trans (add_comm ..)
/-- The note of a signer whose padded term is not void. -/
theorem void_on (sh : (prog X c .attempts g).Shape X.profile) {a₀ : F.Index} (ha : a₀.val = 0) {j} (hj : j ∈ p.signers c) (hp : j ∈ F.preparers c) {ν e o} {z : p.Party → ℕ → F.K.Λ}
    {v : (F.setting ∅ C').View} (hv : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends) (now : v.now = v.rid)
    (ho : ∀ j, (o j).msg = if j ∈ (planOn X c write lead back st .attempts g tb w).prog.targets then
      msgOf (planOn X c write lead back st .attempts g tb w) tb ν v e j (z j) else 0)
    (nv : ¬ Order.Void (bareOn X c write lead back st g tb v.rid a₀ j + w j a₀)) :
    sums (planOn X c write lead back st .attempts g tb w) v e o (.prog (.void a₀ j)) = (0 : Bit) := by
  have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
  have ro : (planOn X c write lead back st .attempts g tb w).prog.role (.terms a₀) = _ := role_terms has
  have rv : (planOn X c write lead back st .attempts g tb w).prog.role (.void a₀ j) = _ := role_void ⟨has, hj⟩
  have ow : (planOn X c write lead back st .attempts g tb w).prog.owner (.prog (.void a₀ j)) = some j := by simp only [Program.owner, rv]
  have wh : (planOn X c write lead back st .attempts g tb w).prog.when (.prog (.void a₀ j)) = v.len + 1 := by
    simp only [Program.when, rv, hv]; exact round_uses (x := .void a₀ j) ⟨has, hj⟩
  rw [sums_owned ho sh ow, ho, if_pos (by exact hp), msg_eq, if_pos ⟨wh, ow⟩]
  simp only [Program.listed, rv, Program.atSums, ro]
  exact if_neg (padded_on ha hj ν e v hv now ▸ nv)
theorem mask_zero (za : a.2 = 0) {κ : Sort'} (P : (F.setting ∅ C').Program) (s j) (m : F.Values → (F.kind κ).V) (hm : (F.kind κ).up (m 0) = 0) (h : (F.setting ∅ C').Hand)
    (ht : h.t = picked C' a) (e) : P.wire (Wire.mask (G := F.setting ∅ C') (k := F.kind κ) s none fun t => m t.2) (some j) h e = 0 := by
  have z (U) : (h.t U).2 = 0 := by rw [ht, picked, pick]; split_ifs; exacts [za, rfl]
  simp [Program.wire, Wire.mask, Wire.family, Wire.seeds, Points.at, Points.point, z, hm]

end MoulinCores.Run.Signs
