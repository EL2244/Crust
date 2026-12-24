import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreWire
import Refine.MoulinMajorityFull.Proof.JoinOnlineWire
import Moulin.Proof.Chain.GateInst
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Opening
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Cored
open Refine.MoulinMajorityFull (WaitsClean OpenNew VClean vault_open BareP BareQ)
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

variable (k X ch) in
def Kn (x : W G α) : Prop := ∀ w b f, (runW k X ch x w b f).1.1.isSome
theorem kn_pure {a : α} : Kn k X ch (pure a) := fun _ _ _ => rfl
theorem kn_bind {x : W G α} {g : α → W G β} (hx : Kn k X ch x) (hg : ∀ a, Kn k X ch (g a)) : Kn k X ch (x >>= g) := by
  intro w b f
  have := hx w b f
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  · cases this
  · exact hg a w' b' f'
theorem kn_map {x : W G α} (g : α → β) (hx : Kn k X ch x) : Kn k X ch (g <$> x) := by
  rw [map_eq_pure_bind]; exact kn_bind hx fun _ => kn_pure
theorem kn_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Kn k X ch (g x)) : Kn k X ch (l.mapM g) := by
  induction l with
  | nil => exact kn_pure
  | cons a l ih => rw [List.mapM_cons]; exact kn_bind (hg a) fun _ => kn_bind ih fun _ => kn_pure
theorem kn_down (v : Vault G) : Kn k X ch (MoulinMajority.down v) := fun _ _ _ => rfl
theorem kn_modify {g : Wires G → Wires G} : Kn k X ch (modify g : W G PUnit) := fun _ _ _ => rfl
theorem kn_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Kn k X ch (l.entry b f) := by
  cases f <;> try exact kn_pure
  simp only [Link.entry]
  split
  exacts [kn_map _ (kn_mapM fun _ => kn_down _), kn_map _ (kn_mapM fun _ => kn_down _), kn_down _]
theorem kn_message (l : Link G) (b : Message G) : Kn k X ch (l.message b) := by
  refine kn_map _ (kn_mapM fun f => kn_bind (kn_entry l b f) fun x => ?_)
  split
  exacts [kn_map _ (kn_mapM fun _ => kn_down _), kn_map _ (kn_mapM fun _ => kn_down _), kn_pure]
theorem kn_put_sent (l : Link G) (c : ℕ) (b : Message G) : Kn k X ch (l.put c (.sent b)) :=
  kn_bind kn_modify fun _ => kn_message _ _

def OnlineAt (w : Wires G) (s : State G) (c : ℕ) (data : Bytes) (dd : Transcript G) (m : Bytes) (seat : Option (Party G)) : Prop :=
  ∃ l e rid tsb, w.links[c]? = some l ∧ l.runBelow = .inr e ∧ decodeParts data = some [rid, tsb, m] ∧
    tsb.tail.map (·.val) ≠ [] ∧
    ∃ a ∈ s.runs[e]?, dd = ⟨a.transcript.task, { request := (tsb.tail.map (·.val), m) } :: a.transcript.past⟩ ∧ ∀ j ∈ seat, j = a.party

def KeyAt (w : Wires G) (s : State G) (c : ℕ) (y : ℕ × Transcript G × Bytes × Bytes) : Prop :=
  ∃ l e a pool, w.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.runs[e]? = some a ∧ a.result = some (some pool) ∧ y.1 = pool.key.keyNo

theorem online_act_open (c : ℕ) (data : Bytes) (w : Wires G) (b : Cored.Under G) (f : Feed) (hc : WaitsClean b.1.2) :
    WaitsClean (runW k X ch (act k (.sign c data)) w b f).2.1.1.2 ∧
      OpenNew b.1.2 (runW k X ch (act k (.sign c data)) w b f).2.1.1.2
        (fun τ => (runW k X ch (act k (.sign c data)) w b f).1.1.isSome ∧ OnlineAt w b.1.2 c data τ.2.1 (decodeParts data |>.getD [] |>.getD 2 []) (some τ.1))
        (fun y => OnlineAt w b.1.2 c data y.2.1 y.2.2.1 none ∧ KeyAt w b.1.2 c y) := by
  have keep : ∀ {P : Tag G → Prop} {Q : ℕ × Transcript G × Bytes × Bytes → Prop}, WaitsClean b.1.2 ∧ OpenNew b.1.2 b.1.2 P Q :=
    fun {_ _} => ⟨hc, OpenNew.refl _ _ _⟩
  unfold act
  rw [runW_bind, online_runW_get]
  dsimp only
  cases hl : w.links[c]? with
  | none => exact keep
  | some l =>
    dsimp only
    split
    next rid ts msg e heq =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hdec, hat⟩ := heq
      rw [runW_bind, runW_need]
      split_ifs with hr
      swap
      · exact keep
      try dsimp only
      rw [runW_bind, runW_down, vaultAt_look]
      try dsimp only
      rw [runW_bind, runW_down]
      have hv := vault_online k X ch e (ts.tail.map (·.val)) msg b f hc
      generalize hy : vaultAt k X ch (.sign e (ts.tail.map (·.val)) msg) b f = y at hv ⊢
      obtain ⟨reply, b1, f1⟩ := y
      dsimp only at hv ⊢
      have hm : (decodeParts data |>.getD [] |>.getD 2 []) = msg := by rw [hdec]; rfl
      have toP : ∀ τ, BareP b.1 (.move (.online (.sign e (ts.tail.map (·.val)) msg))) reply τ →
          OnlineAt w b.1.2 c data τ.2.1 (decodeParts data |>.getD [] |>.getD 2 []) (some τ.1) := by
        rintro τ ⟨hts, a, ha, e1, e2, -⟩
        rw [hm]
        exact ⟨l, e, rid, ts, hl, hat, hdec, hts, a, ha, e2, fun j hj => by cases hj; exact e1⟩
      have toQ : ∀ y, BareQ b.1 (.move (.online (.sign e (ts.tail.map (·.val)) msg))) y →
          OnlineAt w b.1.2 c data y.2.1 y.2.2.1 none ∧ KeyAt w b.1.2 c y := by
        rintro y ⟨hts, a, ha, e1, e2, pool, hk, hy⟩
        rw [e2]
        exact ⟨⟨l, e, rid, ts, hl, hat, hdec, hts, a, ha, e1, nofun⟩, l, e, a, pool, hl, hat, ha, hk, hy⟩
      rcases reply with _ | bd | j | ⟨keys, d⟩
      case sent =>
        rw [runW_bind, runW_hash]
        try dsimp only
        rw [runW_bind, runW_set]
        try dsimp only
        have hk := fun (l' : Link G) (w' : Wires G) => kw_put (k := k) (X := X) (ch := ch) l' w.links.length (.sent bd) w' b1 f1 hv.1
        have hn := fun (l' : Link G) (w' : Wires G) => kn_put_sent (k := k) (X := X) (ch := ch) l' w.links.length bd w' b1 f1
        exact ⟨(hk _ _).1, (hv.2.mono (fun τ h => ⟨hn _ _, toP τ h⟩) toQ).trans ((hk _ _).2.mono (fun _ h => h.elim) fun _ h => h.elim)⟩
      case quiet =>
        show WaitsClean (runW k X ch failure w b1 f1).2.1.1.2 ∧ _
        exact ⟨hv.1, hv.2.mono (fun τ h => by obtain ⟨_, _, _, _, _, _, hb⟩ := h; cases hb) toQ⟩
      case complaint =>
        show WaitsClean (runW k X ch failure w b1 f1).2.1.1.2 ∧ _
        exact ⟨hv.1, hv.2.mono (fun τ h => by obtain ⟨_, _, _, _, _, _, hb⟩ := h; cases hb) toQ⟩
      case disclosed =>
        show WaitsClean (runW k X ch failure w b1 f1).2.1.1.2 ∧ _
        exact ⟨hv.1, hv.2.mono (fun τ h => by obtain ⟨_, _, _, _, _, _, hb⟩ := h; cases hb) toQ⟩
    next => exact keep

def WireP (w : Wires G) (s : State G) : (x : ByteMove G) → x.Reply → Tag G → Prop
  | .sign c data, y, τ => y.isSome ∧ OnlineAt w s c data τ.2.1 (decodeParts data |>.getD [] |>.getD 2 []) (some τ.1)
  | _, _, _ => False
def WireQ (w : Wires G) (s : State G) : ByteMove G → ℕ × Transcript G × Bytes × Bytes → Prop
  | .sign c data, y => OnlineAt w s c data y.2.1 y.2.2.1 none ∧ KeyAt w s c y
  | _, _ => False

theorem wire_open (x : ByteMove G) (w : Wires G) (b : Cored.Under G) (f : Feed) (hc : WaitsClean b.1.2) :
    WaitsClean (wireAt k X ch x w b f).2.1.2.1.2 ∧
      OpenNew b.1.2 (wireAt k X ch x w b f).2.1.2.1.2 (WireP w b.1.2 x (wireAt k X ch x w b f).1) (WireQ w b.1.2 x) := by
  have no {P Q} (h : WaitsClean (wireAt k X ch x w b f).2.1.2.1.2 ∧
      OpenNew b.1.2 (wireAt k X ch x w b f).2.1.2.1.2 (fun _ => False) (fun _ => False)) :
      WaitsClean (wireAt k X ch x w b f).2.1.2.1.2 ∧ OpenNew b.1.2 (wireAt k X ch x w b f).2.1.2.1.2 P Q :=
    ⟨h.1, h.2.mono (fun _ h => h.elim) fun _ h => h.elim⟩
  cases x
  case ora z => exact no (vault_open k X ch (.ora z) trivial b f hc)
  case fn g =>
    refine no ?_
    simp only [wireAt, Wires.answer]
    rw [map_eq_pure_bind, runC_bind]
    show WaitsClean (runC ch (vaultAt k X ch) (callFun g) b f).2.1.1.2 ∧
      OpenNew b.1.2 (runC ch (vaultAt k X ch) (callFun g) b f).2.1.1.2 (fun _ => False) (fun _ => False)
    cases g with
    | g s y =>
      simp only [callFun, runC]
      split
      · have u := vault_open k X ch (.sec (.ask (.g s y))) trivial b f hc
        have u' := fun (z : Box.Ora) (f' : Feed) =>
          vault_open k X ch (.ora z) trivial (vaultAt k X ch (.sec (.ask (.g s y))) b f).2.1 f' u.1
        exact ⟨(u' _ _).1, u.2.trans (u' _ _).2⟩
      · exact vault_open k X ch (.sec (.ask (.g s y))) trivial b f hc
    | hash y => exact vault_open k X ch (.sec (.ask (.hash y))) trivial b f hc
    | prf key lb y => exact vault_open k X ch (.sec (.ask (.prf key lb y))) trivial b f hc
  case sign c data =>
    rw [wireAt_online]
    exact online_act_open c data w b f hc
  all_goals exact no (kw_act _ (by nofun) w b f hc)
end Refine.MoulinMajorityFull.Opening
