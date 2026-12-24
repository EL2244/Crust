import RobustTables.Proof.Sworn.Plan

/-! # Statements on values that were sent are zero on the true points -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinTables.Wire.Ends (Names)
namespace Bridge
variable {C' : Finset p.Party} {key : Key} {a : All X} {t : PairKeys X} {s : X.State} {j : p.Party}

theorem pure_true {P : Prop} (h : PMF.pure P = PMF.pure True) : P := by
  have : P ∈ (PMF.pure True).support := h ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  exact of_eq_true ((PMF.mem_support_pure_iff _ _).1 this)
/-- A statement with no input reads the points of the wires alone. -/
theorem sound_of {S : Y.Statement} (hS : ∀ r, (S r).inner = []) {u : (c : Ring) → X.WireOf c → Y.carrier c} {h : (Y.accounting C).Hand} {e}
    (hh : ∀ r, (h r).1 = u r) (z : Checks.Sound (G := (Y.accounting C).toChecks) S (fun c => (u c, 0)) 0) :
    Checks.Sound (G := (Y.accounting C).toChecks) S h e := fun c => by
  have := z c
  simp only [RobustTools.Claim.wires, hS, List.length_nil, Nat.not_lt_zero, if_false] at this ⊢
  rw [hh c]; exact this
theorem inner_nil (F : X.Front) (c : X.Fore ⊕ X.Aft) (r : Ring) : (statementOf Y a F j c r).inner = [] := by
  rcases c with (_ | _) | _ | _ <;> cases r <;> rfl

/-! ## Names -/
theorem at_eq (k : Kept C C' key a s) {y} (h : s.2.1.desk.named y ≠ none) : s.1.names y ≠ none ∧ s.2.1.desk.at' y = s.1.at' y := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
  have := k.desk y m e
  exact ⟨by simp [this], by simp only [Desk.at', Front.at', e, this]⟩
theorem marked (k : Kept C C' key a s) {y} (h : s.2.1.desk.book.mark j y ≠ none) :
    (s.1.names (some y) ≠ none ∧ s.2.1.desk.at' (some y) = s.1.at' (some y)) ∧ s.1.names none ≠ none ∧ s.2.1.desk.at' none = s.1.at' none :=
  let ⟨_, _, x, z, _⟩ := k.whole.1.marks j y h; ⟨at_eq k x, at_eq k z⟩
theorem residues_empty : Residues ({} : Wire.Named X.R) := ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, fun _ => zero_mem _⟩
section World
variable (F : X.Front) (V : Vault p) (src : X.Sources) (side : X.Side)
theorem named_none : (worldOf key a t F V src side).named none = F.at' none := by
  simp [worldOf, Ledger.named]
variable {src}
theorem named_some {y} (h : y ∈ src.items) : (worldOf key a t F V src side).named (some y) = F.at' (some y) :=
  if_pos fun z e => by cases e; exact h
end World
theorem residues (k : Kept C C' key a s) (src side y) : Residues ((worldOf key a t s.1 s.2.2 src side).named y) := by
  show Residues (if _ then s.1.at' y else {})
  split_ifs
  · rw [Front.at']
    cases e : s.1.names y with
    | none => exact residues_empty
    | some m => exact k.trim y m e
  · exact residues_empty

/-! ## The row of a dispute -/
/-- The row reads the slots of the kits at released positions alone. -/
theorem onRow_slot {slot slot' : Name → X.R.Slot} {d : X.Dispute} (h : ∀ i : Fin 16, i.val < done d.view → slot (position d.view i).kit = slot' (position d.view i).kit)
    (ω mine ψ) : onRow (Y := Y) slot j d ω mine ψ = onRow slot' j d ω mine ψ := by
  funext c
  cases c with
  | key =>
    have m {β : Type} (f : Fin 16 → X.R.Slot → β) : ((((List.finRange 16).filter fun i => decide (i.val < done d.view)).filter
        fun i => decide (i.val < d.height)).map fun i => f i (slot (position d.view i).kit)) =
        (((List.finRange 16).filter fun i => decide (i.val < done d.view)).filter fun i => decide (i.val < d.height)).map
          fun i => f i (slot' (position d.view i).kit) :=
      List.map_congr_left fun i hi => by rw [h i (by simpa using (List.mem_filter.1 (List.mem_filter.1 hi).1).2)]
    simp only [onRow]
    rw [m fun i z => ((fun u => X.R.ptsK.weight (X.R.slotK z) d.view.list.signers j * ∑ g ∈ d.view.list.signers, ω.2.2.2.2 i g * u (.seed (position d.view i).kit g true),
      fun u => u (.bit (position d.view i).kit (cellOf p (reported d.view i)))) : Y.Form .key × Y.Form .key)]
    congr 3
    funext u
    rw [m fun i z => X.R.ptsK.weight (X.R.slotK z) d.view.list.signers j * ∑ g ∈ d.view.list.signers, ω.2.2.2.2 i g * u (.seed (position d.view i).kit g false)]
  | _ => rfl
/-- A later request reads the coin, and the kits, masked points, bits and keys of the positions that its view has masked. -/
theorem gather_step {σ σ' : Setting X.R} {o o' : Values X.R} {k k' : Secrets X.R} {v : View p} (short : v.total ≤ 16) (coin : σ'.coin v = σ.coin v)
    (toss : o'.toss v.list.coin = o.toss v.list.coin) (first : k'.1 = k.1) (kit : ∀ i < v.total, σ'.kit v i = σ.kit v i)
    (msk : ∀ i < v.total, σ'.masked C' v o' i j = σ.masked C' v o i j) (bit : ∀ i < v.total, o'.bit (position v i).kit = o.bit (position v i).kit)
    (sec : ∀ i : Fin 16, i.val < v.total → k'.2 i = k.2 i) :
    Label.gather j (.step v) (term C' σ' o' 0 k' j (.step v)) = Label.gather j (.step v) (term C' σ o 0 k j (.step v)) := by
  have d : done v ≤ v.total := Ends.done_le v
  simp only [Label.gather]
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun i l => ?_))) <;>
    dsimp only <;> split <;> try rfl
  all_goals rename_i hh; simp only [term]
  · rw [coin, toss, first]
  · rw [msk _ hh.2]
  · have := hh.1
    rw [kit _ (by omega), sec _ (show sent v % 16 < v.total by omega), sum_congr rfl fun i hi => ?_]
    have := (mem_filter.1 hi).2.2
    rw [kit _ (by omega), msk _ (by omega), sec _ (by omega)]
  · have := hh.1.2
    rw [kit _ (by omega), bit _ (by omega), sec _ (by omega)]
theorem mem_sources {d : X.Dispute} {mine ψ y} : y ∈ (sourcesOf (X := X) (.inr (.row d mine ψ))).items ↔ Names d.view.list y := List.mem_cons
/-- The terms of a party, read from the record or from the wires of the sources. -/
theorem terms_eq (k : Kept C C' key a s) {d : X.Dispute} (h : After.Stands s.2.1.desk j d.view) (mine ψ side) :
    termsIn C' (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side) (s.2.1.desk.setting d.chals).A d j =
      terms C' s.2.1.desk (values key s.2.2) (After.secs (wiresOf a) d.view) d.view d.chals j := by
  have item {y} (e : Names d.view.list y) : y ∈ (sourcesOf (X := X) (.inr (.row d mine ψ))).items := mem_sources.2 e
  have named {y} (e : Names d.view.list y) : (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).named (some y) = s.2.1.desk.at' (some y) :=
    (named_some _ _ _ (item e)).trans (marked k (h.marked y e)).1.2.symm
  have first : (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).named none = s.2.1.desk.at' none :=
    (named_none ..).trans (marked k (h.marked _ (.inl rfl))).2.2.symm
  have c₀ : Names d.view.list (.coin d.view.list.coin) := .inl rfl
  refine After.gathered_congr j d.view fun l hl => ?_
  rcases After.mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
  · simp only [Label.gather, term, named c₀, Desk.setting]
    rw [show (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).values.toss d.view.list.coin = _ from if_pos (item c₀)]
  · have le := After.upTo_total d.view n
    have at_ {i} (hi : i < (upTo d.view n).total) := Ends.Real.names_at (v := d.view) (i := i) (hi.trans_le (le.trans h.total))
    refine gather_step (le.trans (h.total.trans h.short)) (named c₀) (if_pos (item c₀)) (if_pos (item c₀)) (fun i hi => named (at_ hi).2)
      (fun i hi => ?_) (fun i hi => if_pos (item (at_ hi).2)) fun i hi => if_pos (item (at_ hi).2)
    have pos : position (upTo d.view n) i = position d.view i := rfl
    simp only [Setting.masked, Setting.attempt, Setting.kit, Desk.setting, pos, first, named (at_ hi).1, named (at_ hi).2]
    congr 1
    · exact if_pos (item (at_ hi).1)
    · exact if_pos (item (at_ hi).2)
end Bridge
open Bridge

theorem truth_of (rows : RowsExact) : Truth := fun p X Y C C' ε key a t s j fine ok k => by
  refine ⟨fun c told => ?_, fun d mine ψ l told ⟨y, e, hl⟩ => ?_⟩
  swap
  · have e' := (k.rows j d mine ψ told).2
    obtain rfl : y = (d, ψ) := Option.some.inj ((Option.mem_def.1 e).symm.trans e')
    exact k.whole.1.answered j _ d ψ e' l hl
  suffices Named s.1 (sourcesOf c) ∧ ∀ side, Checks.Sound (G := (Y.accounting C).toChecks) (statementOf Y a s.1 j c)
      (fun r => (handOf Y C' (worldOf key a t s.1 s.2.2 (sourcesOf c) side) j r, 0)) 0 from
    ⟨this.1, fun side h e hh => sound_of (inner_nil _ c) hh (this.2 side)⟩
  have row (side) := rows p X Y C C' ε (worldOf key a t s.1 s.2.2 (sourcesOf c) side) j fine ok
  rcases c with (⟨n, K, z, y⟩ | ⟨n, y⟩) | ⟨v, i, c, z, y⟩ | ⟨d, mine, ψ⟩
  · obtain ⟨b, e⟩ := k.whole.2.told j _ told
    have m : Item.attempt n ∈ (sourcesOf (X := X) (.inl (.sums n K z y))).items := List.mem_singleton_self _
    refine ⟨⟨k.fore j _ told, fun x hx => List.mem_singleton.1 hx ▸ b⟩, fun side => ((row side).1 n _ y).2 ?_⟩
    refine (pure_true e).trans ?_
    dsimp only
    rw [named_some _ _ _ m]
    simp only [worldOf, Ledger.named, if_pos m]; rfl
  · obtain ⟨b, e⟩ := k.whole.2.told j _ told
    have m : Item.attempt n ∈ (sourcesOf (X := X) (.inl (.keys n y))).items := List.mem_singleton_self _
    refine ⟨⟨k.fore j _ told, fun x hx => List.mem_singleton.1 hx ▸ b⟩, fun side => ((row side).2.1 n y).2 ?_⟩
    refine (pure_true e).trans ?_
    simp only [worldOf, Ledger.named, if_pos m]
  · obtain ⟨b, e⟩ := k.whole.1.told j _ told
    obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := marked k b
    have m : Item.attempt (position v i).attempt ∈ (sourcesOf (X := X) (.inr (.lanes v i c z y))).items := List.mem_singleton_self _
    refine ⟨⟨b₃, fun x hx => List.mem_singleton.1 hx ▸ b₁⟩, fun side => ((row side).2.2.1 _ c _ y).2 ?_⟩
    refine Eq.trans e ?_
    dsimp only
    rw [named_some _ _ _ m, named_none, placesAt, b₂, b₄]
    simp only [worldOf, if_pos m]; rfl
  · obtain ⟨b, e⟩ := k.whole.1.told j _ told
    refine ⟨⟨(marked k (b.marked _ (.inl rfl))).2.1, fun x hx => (marked k (b.marked x (mem_sources.1 hx))).1.1⟩, fun side => ?_⟩
    have z := ((row side).2.2.2 d (latesOf a (.inl (.weights d))) mine ψ (s.2.1.desk.setting d.chals).A (residues k _ side) (k.rows j d mine ψ told).1).2 (by
      refine Eq.trans ?_ e
      congr 1
      · exact terms_eq k b mine ψ side
      · exact if_pos (List.mem_singleton_self _))
    rw [statementOf, onRow_slot (slot' := fun κ => ((worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).named (some (.kit κ))).slot) fun i hi => ?_]
    · exact z
    · rw [named_some _ _ _ (mem_sources.2 (Ends.Real.names_at (hi.trans_le ((Ends.done_le _).trans b.total))).2)]

end RobustTables.Sworn
