import OutsideTables.Witness.Engine.Honest.Plan
import OutsideTables.Proof.Honest.Wire.Top

/-! # On messages the steps after the batch serve both lists -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical Wire Wire.Calm
open MoulinCores (Valid)
open MoulinTables (Name committed)
open MoulinTables.Honest (calm)
open OutsideTables.Honest
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key} {v : Choices p}
  {ν : Named R} {msg msg' : Bytes} {i₀ : ℕ} {ε ε' : ℝ}

/-- With no corrupt helper the coordinator reads no named point. -/
theorem hands_named (T : Tally R) (h₁ : ν.token = T.ν.token) (h₂ : ν.seed = T.ν.seed) : Tally.hands ∅ Cs v { T with ν := ν } = T.hands ∅ Cs v := by
  have r : Tally.rows ∅ v { T with ν := ν } = T.rows ∅ v := by
    funext z a; simp only [Tally.rows, if_neg (notMem_empty a)]; rfl
  have t : Tally.total ∅ v { T with ν := ν } = T.total ∅ v := by funext l ms; simp only [Tally.total, r]
  unfold Tally.hands
  rw [t]; dsimp only; rw [h₁, h₂]
  rfl

theorem listsAt_zero {Q τ : Type} {A : Q → Type} (h : Hands p Q A τ) (k terms s) : listsAt 0 v h k terms s msg msg' = h.lists k v ∅ terms s msg msg' := by
  unfold listsAt Hands.lists
  refine congrArg₂ bind rfl (funext fun o => ?_)
  cases o.result <;> rfl

variable (key v) in
/-- The desk after the batch, with all items made. -/
def desk (R : Rings p) : Desk R := { book := { key := some key.pub, keyed := True, made := Set.univ, orders := update (fun _ => none) 0 (some v.order) } }

theorem guide_after {h : (x : Bytes ⊕ Move R) → State R → PMF (Two (fun _ => Out) Move.Reply x × State R)} {pt : Prop} {Z : ℕ → p.Helper → Pair}
    (G : Guide H g ∅ C' Cs cap key v (fun _ => {}) ν msg msg' i₀ h pt Z) (runs : Stands ∅ Cs cap v key) (f : Fine ∅ C' Cs R ε ε') (shut : Shut ∅ Cs v g ν)
    (tk : ν.token = 0) (sd : ν.seed = 0) (hZ : pt → ∀ n, ∑ a, Z n a = target ∅ v (nameOf 0 n)) {I : MoulinTables.Vault p.helpers}
    (hI : pt → (∀ n < v.stock, I.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n)) ∧ ∀ n < 2 * v.stock, Wanted H key i₀ v msg msg' n (I.kits (nameOf 0 n))) :
    All h (after 0 Cs v key.pub ν msg msg') ((desk key v R, { items := I }), 0) fun o t => BothServed H key t.1.2 (trueNoise ∅ v t.2) t.book v msg msg' o ∧
      (pt → Tame v H key msg msg' → i₀ + 1 < v.stock → BothMet H key t.1.2 (trueNoise ∅ v t.2) v i₀ o) := by
  obtain ⟨ok, -, -, fit, -, -, hc, test⟩ := id runs
  rw [after]
  refine (G.all (round_join (book := State.book) (G := fun _ _ t => Calm.Early key v (fun _ => {}) t ∧ t.book.made = Set.univ ∧ t.1.2 = { items := I })
    (fun d j rest out t sp k z => ?_) ⟨⟨rfl, by simp [State.book, desk], rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ fun j _ => rfl)).bind fun _ s₄ ⟨⟨e₄, m₄, q₄⟩, l₄⟩ => ?_
  · have hj := mem_sdiff.1 (split_list sp).1
    refine All.bind (M := fun _ w => w = t.put { t.book with salts := update t.book.salts j 1, newest := update t.book.newest j (some 1) } t.1.2)
      (all_call k.1.key (by trivial) fun y hy => ?_) ?_
    · rw [act_draw hj.2 z] at hy; rw [mem_lawWith_pure.1 hy]
    intro _ w e
    refine All.map (all_call (s := w) (x := .join j 0) (e ▸ k.1.key) trivial fun y hy => ?_)
    rw [act_join (x := v.order) (e ▸ k.1.order) fit hj.1 (by rw [e]; exact update_self ..)] at hy
    rw [mem_lawWith_pure.1 hy, e]
    exact ⟨⟨⟨k.1.key, k.1.order, k.1.points, k.1.handed, k.1.named, k.1.tries, k.1.note, k.1.shifts⟩, k.2⟩, rfl⟩
  refine (G.hands f fit hc ⟨e₄.key, e₄.order, e₄.points, ⟨fun i _ => m₄ ▸ Set.mem_univ _, fun i _ => m₄ ▸ Set.mem_univ _⟩, fun a x => by simp [e₄.handed] at x,
    .inl ⟨e₄.named, e₄.tries, nofun⟩⟩).bind fun handed s₅ ⟨u, hu, ⟨b₅, v₅, l₅⟩, sum⟩ => ?_
  refine (G.all (All.each (Inv := (· = s₅)) (out := fun a x => a ∉ (∅ : Finset p.Helper) → x = enrolAt g Cs (pointsOf g C' key (fun _ => {}) ν s₅.1.2.items a) a v.signers)
    (fun a t e => by subst e; exact ((all_enrol fit b₅ a).mono fun r w k => ⟨k.1, fun c => by rw [k.2 c]; rfl⟩).map) rfl)).bind fun enrolled s₆ ⟨e, en⟩ => ?_
  subst e
  dsimp only
  generalize hs : ((fun i t => (handed (p.keeper (.attempt (nameOf 0 i)) t)).sealed.1 i t, fun i t => (handed (p.keeper (.coin (nameOf 0 i)) t)).sealed.2 i t) : Sealed p) = sl
  let T : Tally R := ⟨fun _ => {}, ν, handed, enrolled, sl⟩
  have faith : Faithful g ∅ C' Cs key s₆.1.2.items v T u :=
    ⟨fun a c => v₅ ▸ (hu a).1 c, en, fun i lt t => (congrFun (congrFun (congrArg Prod.fst hs.symm) i) t).trans (if_neg (notMem_empty _)).symm,
      fun i lt t => (congrFun (congrFun (congrArg Prod.snd hs.symm) i) t).trans (if_neg (notMem_empty _)).symm, fun a i => (hu a).2.1 i⟩
  rw [show Tally.hands ∅ Cs v ⟨fun _ => {}, {}, handed, enrolled, sl⟩ = T.hands ∅ Cs v from hands_named (ν := {}) T tk.symm sd.symm]
  rw [listsAt_zero]
  refine (G.all (round_take (s₀ := T.sealed) (c := fun i => committed v.digits key.1.2 0 ((p.narrow (nameOf 0 i)).toList.map fun a =>
      (T.gift (nameOf 0 i) a).2.1)) (book := State.book)
      (G := fun _ _ t => t.1.2 = s₆.1.2 ∧ t.2 = s₆.2 ∧ t.book.orders 0 = some v.order)
    (fun d j rest out t sp k hk li => ?_) ⟨rfl, rfl, b₅.order⟩ b₅.key b₅.order fun j hj => by rw [l₅]; exact l₄ j hj)).bind fun _ s₇ ⟨k₇, st⟩ => ?_
  · refine (all_take hk k.2.2 ?_ fun _ c => act_take li c).mono fun _ _ e => e ▸ ⟨k, rfl⟩
    refine sum_congr rfl fun a _ => ?_
    rw [if_neg (notMem_empty a), faith.own fit (notMem_empty a)]; exact faith.mac (notMem_empty a) (split_list sp).1
  replace sum (n) : s₆.2 (nameOf 0 n) = ∑ a, beyond (u a) n := by rw [sum, e₄.note]; exact zero_add _
  have sh : s₇.1.2.shifts = fun _ => none := by rw [k₇.1, v₅, e₄.shifts]
  refine (listsRun p _ _ _ _ _ _ H key _ _ ∅ Cs cap v _ _ (trueNoise ∅ v s₆.2) msg msg' s₇ (G.meets (Calm.meets (y₀ := s₆.2) faith fit f shut fun n _ => sum n)) runs
    (fun i hi => ⟨?_, ?_, ?_⟩) ⟨⟨by rw [k₇.1], k₇.2.1, fun j hj => (st.held j hj).2.2⟩, fun _ z y hy => by simp [sh] at hy⟩ sh st).mono fun o t k => ?_
  · rw [List.length_map, length_toList]; exact (ok.base.panels _).2 0
  · have := faith.terms fit ok hi
    simp only [if_neg (notMem_empty _)] at this
    exact this.trans (by rw [← sum]; rfl)
  · exact modq_add _ _
  obtain ⟨⟨iv, still⟩, -, k⟩ := k
  obtain ⟨a, b⟩ := k t.1.2 iv.1 rfl
  rw [iv.2.1]
  refine ⟨a, fun q tame hi => b i₀ tame hi (quiet_of hi (still q) (fun n hn => ?_) (fun n hn => ?_) fun n hn => ?_)⟩
  · have : s₆.2 (nameOf 0 n) = target ∅ v (nameOf 0 n) := by
      rw [sum, ← hZ q n]
      exact sum_congr rfl fun a _ => (hu a).2.2 q (notMem_empty a) n hn
    rw [trueNoise, this]; exact Prod.ext (target_add _).1 (target_add _).2
  · rw [iv.1, v₅, q₄]; exact (hI q).1 n hn
  · rw [iv.1, v₅, q₄]; exact (hI q).2 n hn

variable (H g C' Cs cap key) in
/-- The game on messages under fixed oracles, as a host. -/
def wire : (x : Bytes ⊕ Move R) → Desk R × Vault p → PMF (Two (fun _ => Out) Move.Reply x × Desk R × Vault p)
  | .inl z, s => .pure (H z, s)
  | .inr x, s => fixed (oracles H g) (move ∅ C' Cs cap key x s)
variable (H g C' Cs cap key v ν msg msg') in
/-- The ends of these steps in the copy of the game that notes the noise, on the nonces and kits `I`. -/
def notedAfter (I : MoulinTables.Vault p.helpers) : PMF (Outcome p × State R) :=
  lawWith (Calm.host H g ∅ C' Cs cap key) (after 0 Cs v key.pub ν msg msg') ((desk key v R, { items := I }), 0)
variable (H key v msg msg') in
/-- Both lists are served on the true values. -/
def ServedAt (r : Outcome p × State R) : Prop := BothServed H key r.2.1.2 (trueNoise ∅ v r.2.2) r.2.1.1.book v msg msg' r.1
variable (H key v) in
/-- All tests pass on both lists, and the first one ends at the position `i`. -/
def MetAt (i : ℕ) (r : Outcome p × State R) : Prop := BothMet H key r.2.1.2 (trueNoise ∅ v r.2.2) v i r.1
theorem notedAfter_map (I) : (notedAfter H g C' Cs cap key v ν msg msg' I).map (fun r => (r.1, r.2.1)) =
    lawWith (wire H g C' Cs cap key) (after 0 Cs v key.pub ν msg msg') (desk key v R, { items := I }) := by
  refine lawWith_abs (fun s : State R => s.1) (fun x s => ?_) _ _
  cases x with
  | inl z => exact PMF.pure_map _ _
  | inr x => exact noting_move H g ∅ C' Cs cap key x s
theorem after_served (runs : Stands ∅ Cs cap v key) (f : Fine ∅ C' Cs R ε ε') (shut : Shut ∅ Cs v g ν) (tk : ν.token = 0) (sd : ν.seed = 0) (I) :
    ∀ r ∈ (notedAfter H g C' Cs cap key v ν msg msg' I).support, ServedAt H key v msg msg' r := fun r hr =>
  (guide_after (guide_real (i₀ := 0)) runs f shut tk sd nofun nofun r hr).1
/-- On wanted items all tests pass at some end. -/
theorem after_met (runs : Stands ∅ Cs cap v key) (f : Fine ∅ C' Cs R ε ε') (tame : Tame v H key msg msg') (hi : i₀ + 1 < v.stock) (shut : Shut ∅ Cs v g ν)
    (tk : ν.token = 0) (sd : ν.seed = 0) {I : MoulinTables.Vault p.helpers}
    (hI : (∀ n < v.stock, I.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n)) ∧ ∀ n < 2 * v.stock, Wanted H key i₀ v msg msg' n (I.kits (nameOf 0 n))) :
    ∃ r ∈ (notedAfter H g C' Cs cap key v ν msg msg' I).support, MetAt H key v i₀ r := by
  choose Z hZ wZ using fun n => exists_within runs.1 runs.2.1 (nameOf 0 n) (target ∅ v (nameOf 0 n))
  have G := guide_point (g := g) (named := fun _ => {}) (ν := ν) (i₀ := i₀) runs f tame wZ
  obtain ⟨r, hr⟩ := (lawWith (prefer (Calm.host H g ∅ C' Cs cap key) (want H key v msg msg' i₀ Z)) (after 0 Cs v key.pub ν msg msg')
    ((desk key v R, { items := I }), 0)).support_nonempty
  exact ⟨r, mem_of_sub G.sub hr, (guide_after G runs f shut tk sd (fun _ => hZ) (fun _ => hI) r hr).2 trivial tame hi⟩

end OutsideTables.Run.Honest
