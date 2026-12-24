import MoulinMajority.Witness.Bytes.CtlGateBatchRun
import MoulinMajority.Witness.Bytes.CtlGateBytes
import MoulinMajority.Witness.Bytes.CtlWalkBatch
open Common.Hop MoulinMajority.ByteBlame

noncomputable section
namespace MoulinMajority.ByteBlame
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
def cwGTail (l : Link G) (v : View G) (opens : Bool) (y : Party G → Option Bytes × ℕ) (a : CorruptReply G) :
    Coordinator G ((Party G → Option Bytes) × (Party G → ℕ)) := do
  modify fun s => (s.1, s.2 ∪ a.mute ∪ {j ∈ l.task.parties | opens ∧ (y j).1 = none})
  pure (fun j => if j ∈ a.mute then none else if j ∈ G.corrupt then a.said j else (y j).1, fun j => (y j).2)
theorem cw_gather (l : Link G) (v : View G) (opens : Bool) (x : Party G → ByteMove G) :
    gather l v opens x = (each G.n fun j => if j ∈ l.task.parties \ G.corrupt then do
      let c ← count
      let w : Option Bytes ← match x j with
        | .start i d => move (.start i d) | .reply e a b => move (.reply e a b) | .abort e => move (.abort e)
        | .sign e d => move (.sign e d) | _ => pure none
      let c' ← count
      modify fun s => (s.1 ++ List.Ico c c', s.2)
      pure (w, c)
    else pure (none, 0)) >>= fun y => askCorrupt { v with said := fun j => (y j).1 } >>= cwGTail l v opens y := rfl
def cwRest (key : KeyInfo) (task : Bytes) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) (h : RoundLog G)
    (v : View G) (r : Broadcast G) (c : Party G → ℕ) :
    (Party G → Option Bytes) × (Party G → ℕ) → Coordinator G (Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ))
  | (w, at') => do
    let t := l.task; let n := l.n
    let y := sortMessages l w fun j d => (parts l j d).isSome; let c := if n = 0 then at' else c
    if y.Nonempty then return .inl y
    let m (j : Party G) := ((w j).bind (parts l j)).getD []
    let typed (h : RoundLog G) : MoulinMajority.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
    let b (j : Party G) := (m j).body t j
    let word ← if n = 1 ∨ n = 2 then drawn 64 else if n = (if t.slots = 0 then 3 else 6) then
        (fun A => pack [(true, 1536 * t.attempts)] (if t.slots ≠ 0 then (typed h).word t A else ofQ fun k =>
          nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed h).roundingSum t))) (k % 1536))) <$> oracles (call (Ora.a key.rho))
      else pure (pack [(false, t.slots * Packed.openedIn t 11)] ((typed h).clear t b))
    let v' := formReply l m word ((typed h).gives t (n + 1) b); let (l', r', _) ← taking l v'; let h' : RoundLog G := h ++ [(l, m, v', r')]
    if n = 2 ∧ ¬ (typed h).SquaresOk t b then return .inl (← h'.discloseAndReplay l c)
    if n = 3 then
      let seeds (i : Party G) := (l.audited.sort (· ≤ ·)).zip (m i).octets; let R := t.rounders.sort (· ≤ ·)
      let names ← R.filterM fun i => h.fails l i (seeds i)
      if names ≠ [] then return .inl { blamed := names }
      let d ← R.mapM fun i => (i, ·) <$> (seeds i).mapM fun (c, x) => (c, ·) <$> dithers l i c x
      if ¬ ((typed h).audit t r fun i => { toCoordinator := (m i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
        return .inl (← h'.discloseAndReplay l c)
    coordBeforeCommit key task (k r' r'.list) l' h' v' r' c
theorem cw_early (key : KeyInfo) (task : Bytes) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G)
    (h : RoundLog G) (v : View G) (r : Broadcast G) (c : Party G → ℕ) :
    coordBeforeCommit key task (.send s k) l h v r c =
      gather l v (decide (l.n = 0)) (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>=
        cwRest key task k l h v r c := by
  rw [coordBeforeCommit]
  rfl
end MoulinMajority.ByteBlame
end
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteMove.Run (kit)

open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
abbrev cwL0 (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Dig) : Link KG :=
  { party := caS0, task := Task.batch [caS0, caS1, caS2].toFinset S.key 4, parts := cwParts h pk S (List.ofFn X), runBelow := .inl 0,
    first := 0, keys := 0 }
open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
theorem cw_pre {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt Lv g tab h pk S Lo ct d w m) {γ : Type} {Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop}
    {F : Bool → CoordinatorProg KG (Account KG × List ℕ) → Log KG → Prog (Call KG) Reply γ}
    {K0 : Broadcast KG → (Party KG → Vals) → PreCommit KG (PrepResult KG)}
    {K' : (Finding KG ⊕ PrepResult KG × Link KG × ByteBlame.RoundLog KG × (Party KG → ℕ)) × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (ByteBlame.CoordRuns KG × ByteBlame.View KG)) (Two ByteMove.Reply (Asks KG)) ((KeyInfo × Selector KG × List (List (Party KG) × Finding KG) × List Bytes) × ByteBlame.CoordRuns KG)}
    (X : Dig) (hXk : List.ofFn X = Approvals.keyOf S.g h S.key.rho S.key.t)
    {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l)
    (H : ∀ (l₆ : Seen (flagOr kit Lv).V) (d₆ : Hosts KG) (z₆ : (game kit Lv).σ) (y₀ y₁ y₂ : Bytes), Tabled g l₀ l₆ →
      (∀ c, 3 ≤ c ∧ c < 6 → ∃ τ, (ggRestarted kit caS2 (ggRestarted kit caS1 (ggRestarted kit caS0 d₆))).traces[c]? = some τ ∧ τ.live = false) →
      (∀ j, (caTrip y₀ y₁ y₂ j).length = (caFirst j).length) → CwSt tab h pk S Lo d w m d₆ z₆ →
      CwGoes Lv g l₀ ((d₆, z₆), l₆) (fun rule => upToC kit rule (F rule)
        (Prog.ask (.inr (some ((List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6, ∅), { said := fun j => caTrip (some y₀) (some y₁) (some y₂) j })))
          fun a => caHubMap <$> ((cwGTail (cwL0 h pk S X) {} (decide True) (caTrip (some y₀, 3) (some y₁, 4) (some y₂, 5)) a
            (List.Ico 3 4 ++ List.Ico 4 5 ++ List.Ico 5 6, ∅)).bind fun r =>
              (cwRest S.key (encode (cwParts h pk S (List.ofFn X))) K0 (cwL0 h pk S X) [] {} {} 0 r.1 r.2).bind K'))
        { parties := [caS0, caS1, caS2, caS0, caS1, caS2] }) Q) :
    CwGoes Lv g l₀ ((d, ((w, m.1), m.2)), l) (fun rule => upToC kit rule (F rule)
      (caHubMap <$> (ByteBlame.coordBeforeCommit S.key (encode (cwParts h pk S (List.ofFn X))) (.send {} K0) (cwL0 h pk S X) [] {} {} 0 ([], ∅)).bind K')
      { parties := [caS0, caS1, caS2] }) Q := by
  have htab : (fun v => (g (.inr v) : (game kit Lv).V v)) = tab := funext A.table
  obtain ⟨L₀, L₁, L₂, y₀, y₁, y₂, m₁, m₂, m₃, ans0, ans1, ans2, -, -, -, -, hcore, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨-, b0, b0'⟩, ⟨-, b1, b1'⟩, ⟨-, b2, b2'⟩⟩ := ByteMove.Run.OnBytes.gb_three A.sd A.ky A.home A.round
  have st0 := ans0
  have st1 := ans1
  have st2 := ans2
  rw [← htab] at ans0 ans1 ans2
  obtain ⟨r₀, -, W0⟩ := cww_start A caS0 _ hXk (gb_of_answers kit (L := Lv) (g := g) ans0)
  obtain ⟨r₁, -, W1⟩ := cww_start A caS1 _ hXk (gb_of_answers kit (L := Lv) (g := g) ans1)
  obtain ⟨r₂, -, W2⟩ := cww_start A caS2 _ hXk (gb_of_answers kit (L := Lv) (g := g) ans2)
  have hW : ∀ j, (caTrip y₀ y₁ y₂ j).length = (caFirst j).length := by
    intro j
    rcases j with ⟨_ | _ | _ | n, hj⟩
    · exact cw_len_first S caS0 y₀ L₀.seeds b0 b0'
    · exact cw_len_first S caS1 y₁ L₁.seeds b1 b1'
    · exact cw_len_first S caS2 y₂ L₂.seeds b2 b2'
    · exact absurd hj (by simp only [ByteMove.Run.Tri, Witness.trio]; omega)
  clear ans0 ans1 ans2 htab b0 b0' b1 b1' b2 b2'
  rw [cw_early, cw_gather]
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst, ca_each]
  apply cw_stepG t (W0 _ rfl)
  intro l₄ y₄ d₄ z₄ hy₄ hd₄ hz₄ t₄
  subst y₄ z₄
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  refine cw_stepG t₄ (W1 d₄ (by rw [hd₄]; rfl)) ?_
  intro l₅ y₅ d₅ z₅ hy₅ hd₅ hz₅ t₅
  subst y₅ z₅
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  refine cw_stepG t₅ (W2 d₅ (by rw [hd₅, hd₄]; rfl)) ?_
  intro l₆ y₆ d₆ z₆ hy₆ hd₆ hz₆ t₆
  subst y₆
  simp only [ca_sbind, ca_smap, ca_smove, ca_scount, ca_spure, ca_smodify, ca_shear, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, ca_up_count, hashAt, ByteBlame.oracles, call, Prog.via, if_true, ite_true, ca_in, ca_in3, ca_in0, LawfulMonad.bind_assoc, pure_bind, ca_upd_hash, ca_upd_ora_a, ca_upd_start, List.nil_append, List.length_append, List.length_nil, List.length_cons, ca_pbind_assoc, ca_act_mute, ca_C, Finset.empty_union, Finset.union_empty, ca_trip_fst]
  have hdead : ∀ c, 3 ≤ c ∧ c < 6 → ∃ τ, (ggRestarted kit caS2 (ggRestarted kit caS1 (ggRestarted kit caS0 d₆))).traces[c]? = some τ ∧ τ.live = false := by
    intro c hc; rw [hd₆, hd₅, hd₄]; exact cw_dead d A.tl _ _ _ _ _ _ _ _ _ _ _ _ _ c hc
  have hst : CwSt tab h pk S Lo d w m d₆ z₆ := by
    refine ⟨by rw [hd₆, hd₅, hd₄]; rfl, by rw [hd₆, hd₅, hd₄]; rfl, by rw [hd₆, hd₅, hd₄]; rfl, _, _, _, _, _, _, y₀, y₁, y₂, hz₆,
      st0, st1, st2, hcore, rfl⟩
  exact H l₆ d₆ z₆ y₀ y₁ y₂ t₆ hdead hW hst
end MoulinMajority.OnBytes.Witness
