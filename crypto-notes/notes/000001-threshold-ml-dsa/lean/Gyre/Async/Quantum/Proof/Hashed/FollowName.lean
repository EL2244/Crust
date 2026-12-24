import Gyre.Async.Proof.Keys.MapInjBase
import Gyre.Async.Quantum.Proof.Hashed.FollowMine
import Gyre.Async.Quantum.Proof.Hashed.Keep
open Gyre.Async.Coupling Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I}

theorem mapIdx_self {α : Type} (l : List α) : l.mapIdx (fun _ h => h) = l :=
  List.ext_getElem (by simp) fun _ _ _ => by simp
section Unveil
variable {p : Base.Setup L} {σ : State ℕ (V L)} {s : Sd L} {st : Step} {run j : ℕ} {a b : Proof ℕ (V L)}
theorem unveil_cases : (∃ a, σ.Had (.proved s st run j a) ∧ p.veil s j a = p.veil s j b ∧ p.unveil σ s st run j b = a) ∨
    (∀ a, σ.Had (.proved s st run j a) → p.veil s j a ≠ p.veil s j b) ∧ p.unveil σ s st run j b = p.veil s j b := by
  unfold Setup.unveil
  cases e : σ.procs.findSome? _ with
  | some a =>
    obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some e
    split at e
    · obtain ⟨⟨h1, h2⟩, h3⟩ := Option.ite_none_right_eq_some.1 e
      cases h1
      cases h3
      exact .inl ⟨_, ⟨x, hx, hy⟩, h2, rfl⟩
    · cases e
  | none =>
    refine .inr ⟨fun a ⟨x, hx, hy⟩ h => ?_, rfl⟩
    simpa [h] using List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 e x hx) _ hy
theorem unveil_same (h : ∀ a, p.veil s j a = p.veil s j b → a = p.veil s j b) : p.unveil σ s st run j b = p.veil s j b :=
  unveil_cases.elim (fun ⟨a, _, e, e'⟩ => e'.trans (h a e)) And.right
theorem veil_off (h : ¬ p.pair s j j) (a : Proof ℕ (V L)) : p.veil s j a = a := by
  have this (k) : ¬ p.pair s j k := fun e => h fun z hz => e z (by simp at hz; simp [hz])
  obtain ⟨dg, hs, ts, ms⟩ := a
  simp [Setup.veil, Setup.veiled, this, mapIdx_self]
theorem veil_veil (a : Proof ℕ (V L)) : p.veil s j (p.veil s j a) = p.veil s j a := by
  simp only [Setup.veil, Setup.veiled, List.mapIdx_mapIdx, Function.comp_def]
  congr 2
  funext k h
  split <;> rfl
end Unveil
theorem sel_open {O : Opn ℕ (V L)} [Keep.Inj O] (x : Proc ℕ (V L)) (s l n) : (O.proc x).mem.findSome? (sel s l n) =
    (x.mem.findSome? (sel s l n)).map (O.pay s (Mv.position x.party s)) := by
  refine findSome_comp _ _ _ _ fun a => ?_
  cases a <;> try rfl
  simp only [Opn.fact, sel, Keep.pay_name]
  split_ifs with c
  · obtain ⟨rfl, rfl, -⟩ := c; rfl
  · rfl
theorem proof_off {s : Sd L} {j} (h : ¬ Z.S.p.pair s j j) (st a) : Z.sh.μ.proof s st j a = a := by
  have this (k e) : Z.sh.μ.entry s st j k e = e := entry_off _ (hon_off Z fun e => h fun z hz => e z (by simp at hz; simp [hz])) ..
  obtain ⟨dg, hs, ts, ms⟩ := a
  simp [Both.Move₂.proof, Both.Move₂.hashes, this, mapIdx_self]
theorem pf_off {s : Sd L} {j} (h : ¬ Z.S.p.pair s j j) (st run a) :
    Z.O.pf s st run j a = onProof Z.sh.m.leaf (Z.S.O.pf s st run j a) := by
  have e := pf_eq (T := Z.sh) (O := Z.S.O) s st run j a
  rwa [Sh.pf, proof_off h, proof_off h, ite_self] at e
variable (B : Z.Base) {k : ℕ} (hk : k ≤ Z.n)
include B hk
theorem had_N {s st run j a} (h : (Z.σ k).Had (.proved s st run j a)) :
    (Z.S.N (Z.σ k)).Had (.proved s st run j (onProof Z.sh.m.leaf (Z.S.O.pf s st run j a))) :=
  let ⟨_, hx, h⟩ := h
  ⟨_, mem_N B hk hx, List.mem_map_of_mem (f := Z.sh.m.fact _) (List.mem_map_of_mem (f := Z.S.O.fact _) h)⟩
theorem pf_proved {s st run j a} (h : (Z.σ k).Had (.proved s st run j a)) : Z.sh.pf s st run j a = a := by
  unfold Sh.pf
  split_ifs with e
  · subst e
    have on := B.on k hk
    have hN := noHashes on.fit on.now on.noLuck s st j _ (.inl (had_N B hk h))
    have : a.hashes = [] := hN
    obtain ⟨_, _, _, _⟩ := a
    cases this
    rfl
  · rfl
theorem shaped_eq (s) : shaped Z.S.p (Z.σ' k) s = shaped Z.S.p (Z.σ k) s := by
  have e {st run j a} : (Z.σ' k).Had (.proved s st run j a) ↔ (Z.σ k).Had (.proved s st run j a) :=
    (Mir.had_proved ..).trans ⟨fun ⟨y, h, e⟩ => by rw [e, pf_proved B hk h]; exact h, fun h => ⟨a, h, (pf_proved B hk h).symm⟩⟩
  funext y
  cases y <;> simp only [shaped, e]
theorem echo_eq (s st run j a) : let b := if Z.S.p.pair s j j then
      (if (Z.σ k).Had (.proved s st run j a) then a else ⟨none, [], [], []⟩) else { a with hashes := a.hashes.map fun e => ([], e.2) }
    Z.S.q.unveil (Z.O.state (Z.σ' k)) s st run j (Z.S.p.veil s j (onProof Z.sh.m.leaf (Z.S.O.pf s st run j b))) =
      Z.O.pf s st run j b := by
  intro b
  by_cases hp : Z.S.p.pair s j j
  swap
  · rw [unveil_same fun a e => by rwa [veil_off (p := Z.S.q.toSetup) hp a] at e, veil_off (p := Z.S.q.toSetup) hp, veil_off hp,
      pf_off hp]
  by_cases hh : (Z.σ k).Had (.proved s st run j a)
  · have on := B.on k hk
    have hI := (Rows.premises (Ag.good on) (reach_from on.now.reach) on.noLuck).inv
    have hP := Top.oneProcess _ (Ag.good on) _ on.now.reach
    have e := pf_eq (T := Z.sh) (O := Z.S.O) s st run j a
    have hN := had_N B hk hh
    simp only [b, if_pos hp, if_pos hh]
    rw [pf_proved B hk hh] at e
    rw [e, opened B hk]
    generalize onProof Z.sh.m.leaf (Z.S.O.pf s st run j a) = P at hN ⊢
    rcases unveil_cases (p := Z.S.q.toSetup) (σ := Z.sh.μ.state (Z.S.N (Z.σ k))) (s := s) (st := st) (run := run) (j := j)
      (b := Z.S.p.veil s j P) with ⟨a', ⟨x', hx', h1⟩, -, h2⟩ | ⟨h1, -⟩
    · rw [h2]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      obtain ⟨z, hz, ez⟩ := List.mem_map.1 h1
      cases z <;> cases ez
      rw [Opening.proved_unique hI hP ⟨x, hx, hz⟩ hN]
    · obtain ⟨x, hx, h⟩ := hN
      refine (h1 _ ⟨_, List.mem_map_of_mem hx, List.mem_map_of_mem (f := Z.sh.μ.fact x) h⟩ ?_).elim
      refine .trans ?_ (veil_veil (p := Z.S.q.toSetup) P).symm
      exact congrArg (fun h => { P with hashes := h }) (veiled_hashes (Ag.move_names (E := Z.E)) s st j P.hashes)
  · simp only [b, if_pos hp, if_neg hh]
    have e (O : Opn ℕ (V L)) : O.pf s st run j ⟨none, [], [], []⟩ = ⟨none, [], [], []⟩ := by simp [Opn.pf, Opn.hashes]
    rw [e, e]
    refine unveil_same (b := ⟨none, [], [], []⟩) fun ⟨_, hs, _, _⟩ h => ?_
    obtain ⟨rfl, h, rfl, rfl⟩ := Proof.mk.inj h
    obtain rfl : hs = [] := by simpa [Setup.veiled] using h
    rfl
theorem name_step (a : Act ℕ (V L)) (ς) (st : Act ℕ (V L) → Option (State ℕ (V L)))
    (h1 : ∀ pid b, (Z.O.state (Z.σ' k)).running pid = none → st (.loc pid b) = none)
    (h2 : ∀ pid q s i n l n' y y', Z.S.p.pair s i i →
      st (.inject pid q (.frame ⟨s, i, n, l, n', y⟩)) = st (.inject pid q (.frame ⟨s, i, n, l, n', y'⟩))) :
    ((Z.S.lift (Z.σ k) a).bind (Z.S.q.resolve Z.τt ς (Z.O.state (Z.σ' k)))).bind st =
      (named Z.S.p Z.τ ς (Z.σ' k) a).bind fun a => st (Z.O.act (Z.σ' k) a) := by
  have := inj B
  have run (pid) : (Z.O.state (Z.σ' k)).running pid = ((Z.σ' k).running pid).map Z.O.proc := Keep.running_state ..
  have ks : keys Z.τt = keys Z.τ := by
    funext s b i
    simp only [keys, B.ok.keys, show ∀ l, Z.τt (.key s b i l) = Z.ω'.τ (.key s b i l) from fun _ => if_neg id]
  have same {pid b} (h : ∀ q, Z.O.local q b = b) : Z.O.act (Z.σ' k) (.loc pid b) = .loc pid b := by
    simp only [Opn.act, h]
    cases (Z.σ' k).running pid <;> rfl
  have posn (x s) : positionOf (Z.O.proc x) s = positionOf x s := by simp only [positionOf, Keep.joinedAt_proc]
  cases a with
  | approve pid y =>
    cases y with
    | committee r =>
      show (Option.bind (if _ then _ else _) st) = Option.bind (if _ then _ else _) _
      rw [show Z.S.q.eps = Z.S.p.eps from rfl]
      split_ifs <;> rfl
    | _ => rfl
  | read pid w e => exact congrArg st (congrArg (Act.read pid w) (entry_eq (T := Z.sh) (O := Z.S.O) e).symm)
  | inject pid q m =>
    cases m with
    | obj q' b => exact congrArg st (congrArg (fun b => Act.inject pid q (.obj q' b)) (signed_eq (T := Z.sh) (O := Z.S.O) b).symm)
    | give => rfl
    | frame fr =>
      obtain ⟨s, i, n, l, n', y⟩ := fr
      simp only [Scene.lift, named, shaped_eq B hk, Option.map_some, Option.bind_some, Opn.act, Mv.act, Opn.msg, onMsg]
      cases y
      case proofEcho st' r j a => exact congrArg (fun y => st (.inject pid q (.frame ⟨s, i, n, l, n', .proofEcho st' r j y⟩))) (echo_eq B hk s st' r j a)
      case proof st' a =>
        by_cases hp : Z.S.p.pair s i i
        · exact h2 _ _ _ _ _ _ _ _ _ hp
        · exact congrArg (fun y => st (.inject pid q (.frame ⟨s, i, n, l, n', .proof st' y⟩)))
            ((veil_off hp _).trans (pf_off hp ..).symm)
      all_goals (simp only [shaped, Opn.pay, onPay, Setup.veilPay, if_false, hd_eq, stmt_eq, sts_eq, entry_eq, dg_eq,
        check_eq]; try rfl)
  | loc pid b =>
    cases b with
    | send s l y =>
      have e : Digests.held Z.S.q Z.S.t (Z.S.O.state (Z.σ k)) = (Z.S.q.hide (Z.O.state (Z.σ' k))).procs := by
        rw [opened B hk]
        exact congrArg State.procs (hide_state (B.on k hk)).symm
      simp only [Scene.lift, named, e, send_resolve, run]
      rw [named_send]
      cases hx : (Z.σ' k).procs[pid]? with
      | none => simp [State.running, hx]
      | some x =>
        cases hr : (Z.σ' k).running pid with
        | none =>
          simp only [Option.map_none, Option.bind_none, Option.bind_some]
          cases x.mem.findSome? (sel s l y.name) with
          | none => rfl
          | some z => exact (h1 _ _ (by rw [run, hr]; rfl)).symm
        | some x' =>
          obtain rfl : x = x' := Option.some.inj (hx.symm.trans (Basic.running_some.1 hr).1)
          simp only [Option.map_some, Option.bind_some, sel_open]
          cases x.mem.findSome? (sel s l y.name) with
          | none => rfl
          | some z => simp only [Option.map_some, Option.bind_some, Opn.act, hr, Option.elim_some, Opn.local]
    | deal d =>
      cases d with
      | deal s b ks' N =>
        show (((Z.O.state (Z.σ' k)).running pid).map _).bind st = (((Z.σ' k).running pid).map _).bind _
        rw [run]
        cases (Z.σ' k).running pid with
        | none => rfl
        | some x => simp only [Option.map_some, Option.bind_some, posn, ks, same (b := .deal (.deal ..)) fun _ => rfl]
      | good s i H =>
        simp only [Scene.lift, show named Z.S.p Z.S.τ Z.S.ς (Z.σ k) (.loc pid (.deal (.good s i H))) = some _ from rfl,
          show named Z.S.p Z.τ ς (Z.σ' k) (.loc pid (.deal (.good s i H))) = some _ from rfl, Option.map_some,
          Option.bind_some, Opn.act, Mv.act, Keep.running_state, Mir.running_state] at h1 ⊢
        cases hr : (Z.σ k).running pid with
        | none => exact (h1 _ _ (by rw [hr]; rfl)).trans (h1 _ _ (by rw [hr]; rfl)).symm
        | some x => exact congrArg (fun H => st (.loc pid (.deal (.good s i H)))) (hd_eq (T := Z.sh) (O := Z.S.O) H).symm
      | _ => exact congrArg st (same fun _ => rfl).symm
    | arith d =>
      cases d with
      | mulSend s st' v =>
        show (((Z.O.state (Z.σ' k)).running pid).map _).bind st = (((Z.σ' k).running pid).map _).bind _
        rw [run]
        cases (Z.σ' k).running pid with
        | none => rfl
        | some x => simp only [Option.map_some, Option.bind_some, posn, same (b := .arith (.mulSend ..)) fun _ => rfl]
      | _ => exact congrArg st (same fun _ => rfl).symm
    | _ => exact congrArg st (same fun _ => rfl).symm
  | _ => rfl
end Gyre.Async.Hashed.Follow
