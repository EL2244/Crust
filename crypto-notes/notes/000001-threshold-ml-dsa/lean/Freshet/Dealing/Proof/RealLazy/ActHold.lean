import Freshet.Dealing.Proof.RealLazy.ActKeeps
/-! # A step on states that differ in honest holdings

If the parts of a party's holdings that a request reads are the same in two states that differ only in honest holdings,
the step makes the same calls and gives the same reply in both, and the next states differ in the same way. -/
noncomputable section
namespace Freshet.Dealing.RealLazy.ByCode
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- A party's share of the opening of lot `b` of dealer `i`, and of the dealer's master, as it took them. -/
def opOf (p : Process G) (i : Party G) (b : Lot G) : Op := ((p.got i).map fun t => t.2.2.1.op b).getD 0
def masterOf (p : Process G) (i : Party G) : Op := ((p.got i).map fun t => t.2.2.1.master).getD 0
/-- The parts of the holdings that request `x` to party `l` reads are the same in `p` and `p'`. -/
def Agrees (s : State G) (κ : Fin G.U) (l : Party G) (p p' : Process G) : Ask G → Prop
  | .openKeys => ∀ π, s.HoldsPlan κ l π → ∀ k i,
      opOf p' (π.place (.inl k) i).1 (π.place (.inl k) i).2 = opOf p (π.place (.inl k) i).1 (π.place (.inl k) i).2
  | .openMasters => ∀ π, s.HoldsPlan κ l π → ∀ i ∈ π.deal.counted, masterOf p' i = masterOf p i
  | .columns _ | .decode .. | .notarize .. => ∀ d, s.HoldsDeal κ l d → p'.column d = p.column d
  | .finalize v .. => (∀ d, s.HoldsDeal κ l d → p'.column d = p.column d) ∧
      ∀ tab entries π n w, p.table = some (tab, entries) → p.plan = some π → entries v = some (n, w) → ∀ i,
        p'.packed (π.place (.inr n) i).1 (π.place (.inr n) i).2 = p.packed (π.place (.inr n) i).1 (π.place (.inr n) i).2 ∧
        p'.packed (π.place (.inl (keyOf v)) i).1 (π.place (.inl (keyOf v)) i).2 =
          p.packed (π.place (.inl (keyOf v)) i).1 (π.place (.inl (keyOf v)) i).2
  | _ => True

section Projections
variable (p : Process G) (h : Party G → Holding G)
theorem reHold_deal : (p.reHold h).deal = p.deal := rfl
theorem reHold_plan : (p.reHold h).plan = p.plan := rfl
theorem reHold_keys : (p.reHold h).keys = p.keys := rfl
theorem reHold_table : (p.reHold h).table = p.table := rfl
theorem reHold_inbox : (p.reHold h).inbox = p.inbox := rfl
theorem reHold_rows : (p.reHold h).rows = p.rows := rfl
theorem reHold_v1 : (p.reHold h).v1 = p.v1 := rfl
theorem reHold_v3 : (p.reHold h).v3 = p.v3 := rfl
theorem reHold_got_corrupt {i : Party G} (hi : i ∈ G.C) : (p.reHold h).got i = p.got i := if_neg (not_not.2 hi)
theorem reHold_got_honest {i : Party G} (hi : i ∉ G.C) :
    (p.reHold h).got i = (p.got i).map fun t => (t.1, t.2.1, h i, t.2.2.2) := if_pos hi
theorem reHold_took (i : Party G) (x : Dig × Scores G) (y : Lot G → Dig) (b : Bool) :
    (∃ z, (p.reHold h).got i = some (x, y, z, b)) ↔ ∃ z, p.got i = some (x, y, z, b) := by
  by_cases hi : i ∈ G.C
  · rw [reHold_got_corrupt p h hi]
  · rw [reHold_got_honest p h hi]
    rcases p.got i with _ | ⟨x', y', z', b'⟩
    · simp
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨_, e1, e2, _, e4⟩ => ⟨_, e1, e2, rfl, e4⟩, fun ⟨_, e1, e2, _, e4⟩ => ⟨_, e1, e2, rfl, e4⟩⟩
theorem reHold_update {i : Party G} (hi : i ∈ G.C) (x) :
    update (p.reHold h).got i x = (Process.reHold { p with got := update p.got i x } h).got := by
  funext j
  by_cases e : j = i
  · subst e; rw [update_self, reHold_got_corrupt _ _ hi]; simp
  · rw [update_of_ne e]
    show (if j ∉ G.C then _ else _) = if j ∉ G.C then _ else _
    simp only [update_of_ne e]
end Projections

variable (s : State G) (H : Fin G.U → Party G → Party G → Holding G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat)
theorem put_reHold (p : Process G) : (s.reHold H).put κ l (p.reHold (H κ l)) = (s.put κ l p).reHold H := by
  have : ((s.reHold H).put κ l (p.reHold (H κ l))).proc = ((s.put κ l p).reHold H).proc := by
    funext κ' l'
    rw [reHold_proc, put_proc, put_proc]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; rfl
    · rfl
  show State.mk _ _ _ _ = State.mk _ _ _ _
  congr 1
theorem ownRow_reHold (d : Deal G) (v k) : ownRow (s.reHold H) κ l d v k = ownRow s κ l d v k := rfl
theorem map_ite' {α β : Type} (f : α → β) (c : Prop) [Decidable c] (p p' : O G α) :
    f <$> (if c then p else p') = if c then f <$> p else f <$> p' := by split <;> rfl
/-- Both branches of a test, with the test in hand. -/
theorem ite_congr' {α : Sort _} {c c' : Prop} [Decidable c] [Decidable c'] {x y x' y' : α} (e : c ↔ c') (h : c' → x = x')
    (h' : y = y') : (if c then x else y) = if c' then x' else y' := by
  by_cases hc : c'
  · rw [if_pos hc, if_pos (e.2 hc), h hc]
  · rw [if_neg hc, if_neg (fun k => hc (e.1 k)), h']

/-- **A step on a state with other honest holdings**, which agree where the step reads them. -/
theorem act_reHold (x : Ask G) (hx : ByAct x) (ha : Agrees s κ l (s.proc κ l) ((s.proc κ l).reHold (H κ l)) x) :
    act (s.reHold H) κ l a x = (fun r => (r.1, r.2.reHold H)) <$> act s κ l a x := by
  cases x with
  | deal => exact hx.elim
  | spares => exact hx.elim
  | take i =>
    have hi : i ∈ G.C := hx
    simp only [act, hi, not_true, false_and, if_false]; rfl
  | give i =>
    simp only [act, reHold_sub, reHold_proc]
    cases s.sub κ i with
    | none => rfl
    | some sub =>
      simp only [map_ite', _root_.map_bind, map_pure]
      refine ite_congr' (and_congr_right fun hi => ?_) (fun hc => ?_) rfl
      · rw [reHold_got_corrupt _ _ hi]
      refine bind_congr fun hd => bind_congr fun w => bind_congr fun rt => ?_
      rw [reHold_update _ _ hc.1, ← put_reHold]; rfl
  | echoDeal d =>
    simp only [act, reHold_proc, reHold_deal, reHold_took, map_pure]
    congr 1
    split
    · rw [← put_reHold]; rfl
    · rfl
  | echoPlan π =>
    simp only [act, reHold_proc, reHold_plan, reHold_holdsDeal, map_pure]
    congr 1
    split
    · rw [← put_reHold]; rfl
    · rfl
  | openKeys =>
    simp only [act, reHold_proc, reHold_plan]
    cases (s.proc κ l).plan with
    | none => rfl
    | some π =>
      simp only [map_ite', map_pure]
      refine ite_congr' Iff.rfl (fun hc => ?_) rfl
      congr 3; funext k i
      have := ha π hc k i
      unfold opOf at this
      rw [this]
  | key k ops =>
    simp only [act, reHold_proc, reHold_plan, reHold_keys]
    cases (s.proc κ l).plan with
    | none => rfl
    | some π =>
      simp only [map_ite', _root_.map_bind, map_pure]
      refine ite_congr' Iff.rfl (fun hc => bind_congr fun o => ite_congr' Iff.rfl (fun _ => ?_) rfl) rfl
      rw [← put_reHold]; rfl
  | openMasters =>
    simp only [act, reHold_proc, reHold_plan]
    cases (s.proc κ l).plan with
    | none => rfl
    | some π =>
      simp only [map_ite', map_pure]
      refine ite_congr' Iff.rfl (fun hc => ?_) rfl
      congr 3; funext i
      refine ite_congr' Iff.rfl (fun hi => ?_) rfl
      exact ha π hc i hi.1
  | table entries =>
    simp only [act, reHold_proc, reHold_plan, reHold_keys, reHold_table]
    cases (s.proc κ l).plan with
    | none => rfl
    | some π =>
      simp only [map_ite', _root_.map_bind, map_pure]
      refine ite_congr' Iff.rfl (fun hc => bind_congr fun _ => bind_congr fun _ => ?_) rfl
      rw [← put_reHold]; rfl
  | vouch k =>
    simp only [act, reHold_proc, reHold_keys, reHold_table]
    rcases (s.proc κ l).keys k with _ | t
    · rfl
    · rcases (s.proc κ l).table with _ | ⟨tab, ent⟩ <;> rfl
  | columns j =>
    simp only [act, reHold_proc, reHold_deal]
    cases (s.proc κ l).deal with
    | none => rfl
    | some d =>
      simp only [map_ite', map_pure]
      refine ite_congr' Iff.rfl (fun hc => ?_) rfl
      rw [ha d hc.1]
      refine ite_congr' Iff.rfl (fun _ => rfl) ?_
      rw [← put_reHold]; rfl
  | decode senders vals =>
    simp only [act, reHold_proc, reHold_deal, reHold_inbox, reHold_rows]
    cases (s.proc κ l).deal with
    | none => rfl
    | some d =>
      simp only [map_ite', map_pure]
      refine ite_congr' (and_congr_right fun hd => ?_) (fun hc => ?_) rfl
      · rw [ha d hd]
      · rw [ha d hc.1, ← put_reHold]; rfl
  | notarize v M =>
    simp only [act, reHold_proc, reHold_deal, reHold_table, reHold_v1, ownRow_reHold]
    rcases (s.proc κ l).deal with _ | d
    · rfl
    rcases (s.proc κ l).table with _ | ⟨tab, ent⟩
    · rfl
    simp only [map_ite', _root_.map_bind, map_pure]
    refine ite_congr' Iff.rfl (fun hc => ?_) rfl
    rw [ha d hc.1]
    refine bind_congr fun rows => ?_
    cases (each 4 fun k => rows k : Option (Fin 4 → Row G)) with
    | none => rfl
    | some r =>
      simp only [_root_.map_bind, map_pure]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      rw [← put_reHold]; rfl
  | finalize v M φ listed chks =>
    obtain ⟨ha, hp⟩ := ha
    simp only [act, reHold_proc, reHold_deal, reHold_table, reHold_plan, reHold_keys, reHold_v1, reHold_v3, ownRow_reHold]
    generalize (s.proc κ l).table = tb at hp ⊢
    generalize (s.proc κ l).plan = pl at hp ⊢
    rcases (s.proc κ l).deal with _ | d
    · rfl
    rcases tb with _ | ⟨tab, ent⟩
    · rfl
    rcases pl with _ | π
    · rfl
    rcases (s.proc κ l).keys (keyOf v) with _ | t
    · rfl
    have hp' := fun n w => hp tab ent π n w rfl rfl
    simp only
    rcases he : ent v with _ | ⟨n, w⟩
    · rfl
    simp only [map_ite', _root_.map_bind, map_pure]
    refine ite_congr' Iff.rfl (fun hc => ?_) rfl
    rw [ha d hc.1]
    simp only [fun i => (hp' n w he i).1, fun i => (hp' n w he i).2]
    refine bind_congr fun _ => bind_congr fun _ => ite_congr' Iff.rfl (fun _ => bind_congr fun row => ?_) rfl
    cases row with
    | none => rfl
    | some r =>
      simp only [_root_.map_bind, map_pure]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        bind_congr fun _ => ?_
      rw [← put_reHold]; rfl
end Freshet.Dealing.RealLazy.ByCode
