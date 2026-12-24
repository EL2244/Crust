import Coordinator.LLedger
import Coordinator.LLedgerW
import Coordinator.JTop
import Model.PH.LoadR
/-! From the programs to the statement on the coordinator's record. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog E2E.RO Fields Spec Lang Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {J : BatchCoord} {RepB : Ops → Option (Lot × Ledger) → Bytes → Prop} {Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop} {α δ : Type}
  {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {u : Lim} {w : World Store} {s : Shadow} {t : RWorld K} {b : BK}
  {gs : List (Option SP)} {fs : List (Id × File)}

/-- The reduction for batches: no command after the play, and the test on the entries of round 19. -/
noncomputable def reduceB (α : Type) := reduceT (α := α) (fun _ _ _ => .ret ()) fun U _ s => ¬ RLoad U s
attribute [local irreducible] rplay in
theorem batch_bound (hR : Refines code room Rep) {lost : (Num → Com) → α → World Store → Player Unit → Orc Bool}
    {core : (Num → Com) → α → World Store → Player Unit → Orc δ} {bad : (Num → Com) → α → World Store → δ → Bool}
    {ghost : (Num → Com) → α → World Store → δ → PP Unit} (eq : ∀ W a w B, lost W a w B = (core W a w B).map (bad W a w))
    (cost : ∀ W a w B q, (∀ d, (W d).Fit) → B.Budget Move.isXof q → (core W a w B).Budget (fun _ => 1) (q + 2 ^ 40))
    (few : ∀ W a w x, (ghost W a w x : PP Unit).Budget (fun _ => 1) (2 ^ 30))
    (claim : ∀ W hW E pad Ω, envLaw.Supp E → Orc.goodPads.Supp pad → ∀ a w s t b gs fs u,
      Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → ∀ B, Always (oracleOf Ω E pad) (fun x => bad W a w x = true →
        Clash Ω (asks Ω (ghost W a w x)) ∨ ¬ w.NoGood W ∧ ¬ RLoad (setup W hW) t) (core W a w B)) : Bounded code (reduceB α code room) lost :=
  bounded_of hR ⟨eq, fun W a w B q _ h k _ => (cost W a w B q h k).mono (by omega), fun W a w x _ => few W a w x, fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩,
    fun _ U cap np nk cm sm _ => by
      rw [show finT (fun U (_ : Unit) s => ¬ RLoad U s) U = runload U from funext fun _ => funext fun _ => funext fun _ => congrArg Prog.ret (decide_eq_decide.2 .rfl)]
      exact load_ref codec U cap np nk cm sm _, fun W hW E pad Ω _ hE hp a w s t b gs fs u r =>
      ⟨(), t, b, rfl, ⟨List.prefix_refl _, fun _ _ => id, fun _ _ => id⟩, id, fun B => (claim W hW E pad Ω hE hp a w s t b gs fs u r B).mono fun _ k z => (k z).imp_right .inr⟩⟩
/-- A process of the game whose store is in use. -/
theorem proc_of (hB : LaidB Rep) (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) {Q : Proc Store} (m : Q ∈ w.procs) {n : Nat}
    (z : Q.store.1.head? = some (n + 1)) : ∃ P x, Linked (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s.keys t b Q P x := by
  obtain ⟨i, e⟩ := List.getElem?_of_mem m
  have k := (h.procs i Q e).2
  split at k
  · have := hB.blank _ _ _ _ k.2.1
    rw [List.headD_eq_head?_getD, z] at this; cases this
  · exact let ⟨x, _, l⟩ := k; ⟨_, x, l⟩
theorem sheet_head {c : Lot} {B : Ledger} {task file req : Bytes} (h : c.Reads task file) (n : sheet c B req ≠ []) : cut (sheet c B req) 1952 12 = cut file 6624 12 := by
  obtain ⟨v, e⟩ := h.2.2.1
  have l : (head c.W c.d).length = 12 := by simp [head]
  unfold sheet at n ⊢
  split
  · next z => exact absurd (if_pos z) n
  simp only [cut, e, List.append_assoc]
  rw [List.drop_left' (Orc.pk_facts _).1, List.take_left' l, ← List.append_assoc, ← List.append_assoc,
    List.drop_left' (by simp [length_bytesOf, (Orc.pk_facts _).1, length_encQ, h.1]), List.take_left' l]
theorem agreed_of {c : Docket} {r : Record} (hd : cut c.seen.nat 1952 12 = head W c.d) (took : ∀ h ∈ c.hs, ∀ P, w.procs[h]? = some P → Up P.store → r.Took W P)
    (won : ¬ ∃ P ∈ w.procs, let s := P.store; r.Took W P ∧ Up s ∧ c.seen.nat ≠ cut s.1 1 1952 ++ head W P.who.1 ++ cut s.1 7040 128 ++
      (nonces c.I).flatMap (fun a => cut s.1 (127264 + 6144 * a) 6144) ++ cut s.1 6576 (s.1.getD 6567 0)) : c.Agreed W w := by
  refine ⟨hd, fun k z e up => ?_⟩
  obtain ⟨P, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e', q⟩ := Option.filter_eq_some_iff.1 e'
  obtain ⟨i, e1, e2⟩ := Option.bind_eq_some_iff.1 e'
  rw [← show P.who.1 = c.d from congrArg Prod.fst (of_decide_eq_true q : P.who = c.who k)]
  exact not_not.1 fun n => won ⟨P, List.mem_of_getElem? e2, took i (List.mem_of_getElem? e1) P e2 up, up, n⟩
theorem agrees_of (hR : Refines code room Rep) (hL : Laid code Rep) (hB : LaidB Rep) (hC : BatchCoords J RepB Run) : Agrees code J (reduceB _ code room) := by
  refine batch_bound hR (core := fun _ c _ _ => (c.1.record.ledger J).bind fun s => s.look J.sheet c.2.req.nat []) (ghost := fun _ _ _ _ => .ret ())
    (fun W c w B => (bind_assoc' ..).symm) (fun W c w B q _ _ => ((ledger_budget hC _).bind fun _ => look_budget (hC.cost _ (by simp)) ..).mono (by omega))
    (fun _ _ _ _ => trivial) fun W hW E pad Ω hE hp c w s t b gs fs u h B => ?_
  have T := tied Ω hE hp
  obtain ⟨z, g, f, -, -, r1, r2⟩ := ledger_gives hC T c.1.record (bytes_nat _) (bytes_nat _) fun x m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact bytes_nat _
  have sh := fun x k => look_gives (s := z) (hC.sheet _ _ T x z.phaseCoord c.2.req.nat k (bytes_nat _))
  have ex : ∃ x, RepB (opsOf Ω E) x z.phaseCoord.1 ∧ ∀ y, x = some y → y.1.Reads c.1.record.task c.1.record.file := by
    by_cases e : ∃ l : Lot, l.Reads c.1.record.task c.1.record.file
    · exact ⟨_, r1 _ e.choose_spec, fun y q => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 q; exact e.choose_spec⟩
    · exact ⟨_, r2 e, nofun⟩
  obtain ⟨x, k, rd⟩ := ex
  refine .of_gives (g.bind (sh x k)) fun bad => False.elim ?_
  rcases of_decide_eq_true bad with a | a | ⟨l, a⟩
  · rw [h.flag] at a; cases a
  · rw [f] at a; cases a
  refine (fun k : ¬ _ => a.elim k fun ⟨a1, a2, a3, a4, a5⟩ => a5 (agreed_of ?_ a4 (a2 ▸ k))) fun ⟨Q, m, a1, a2, a3⟩ => ?_
  · cases x with
    | none => exact absurd rfl a1
    | some y => exact a2 ▸ (sheet_head (rd y rfl) a1).trans a3
  obtain ⟨P, _, lk⟩ := proc_of hB h m a2.1
  obtain ⟨_, e, d⟩ := hL.dead _ _ _ _ _ lk.rep a2.1 a2.2
  cases e
  obtain ⟨rid, cs, key, ly⟩ := hL.lay _ _ _ _ _ lk.rep a2.1 d
  obtain ⟨⟨y, hd, rd'⟩, tr⟩ := start_lot (o := opsOf Ω E) lk.started a1 fun k e =>
    hB.key _ _ _ _ _ lk.rep (.inr a2.1) k ((st_after_keeps _ _ lk.started.inv).2.1 ▸ e)
  have k9 := ly.up.2.2.1
  rw [(Hon.kind_bt lk.inv.ok ly.up.1).2.1] at k9
  obtain ⟨D, b1, fo, b2, -⟩ := (tr y hd rd').past d ly.up.2.1 (.inr k9)
  rw [k9] at b1 b2
  replace b2 : D.round = 21 := b2
  have q := r1 _ rd'
  rw [b1] at q
  refine a3 ((congrArg (·.1) (Gives.one (sh x k) (sh _ q))).trans ?_)
  obtain ⟨i1, i2, -⟩ := fo.ids (by omega)
  cases ly.up.2.2.2.1.symm.trans i1
  cases ly.up.2.2.2.2.1.symm.trans (fo.task.1 ▸ fo.task.2.2.2.1 :)
  have eR := fo.facts.1
  show sheet ⟨W, hW, Q.who.1, y, hd⟩ D c.2.req.nat = _
  rw [cut_is, sheet, if_neg (not_not.2 ⟨((fo.w 0 0 (by decide) (by decide)).2 b2).1, (List.length_map ..).symm ▸ l⟩), ly.pub.1, ly.pub.2.1, ly.pub.2.2.1, ← b2, ← i2, ← eR]
  refine congrArg (_ ++ · ++ _) (Basics.flatMap_congr fun a ma => ?_)
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ma
  rw [ly.pub.2.2.2 _ (Nat.mod_lt _ (by decide))]
  refine congrArg List.flatten (List.map_congr_left fun n mn => ?_)
  rw [((fo.w _ n (Nat.mod_lt _ (by decide)) (List.mem_range.1 mn)).2 b2).2, ← eR]
  dsimp only [Lot.U]
  rw [ly.up.2.1]; rfl
end Threshold.Moulin.Out.L
