import Refine.GyreHelpedBatch.Statement.Honest
import Refine.GyreHelpedBatch.Proof.HonestShape
import Refine.GyreHelpedBatch.Proof.RelayDelivers
import Refine.GyreHelpedBatch.Proof.SoundJoin
import Refine.GyreHelpedBatch.Proof.Table
/-! # All helpers and the coordinator, round by round -/
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 8000
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open gyre_helped.wire (Abort)
open List (ofFn)

variable {O : Oracles} {g : Geometry} {α β : Type} {w : Fin g.M → Part g α} {K : Fin g.M → Fin g.M → Bytes} {rid : Bytes}
/-- The coin that some helper draws is a node. -/
def Hit (O : Oracles) (w : Fin g.M → Part g α) (y : Fin g.M → Helper g) : Prop := ∃ a t k, (y a).node O (w a) = .coin t k ∧ ¬ Off ((y a).coin O t)
def Goal (O : Oracles) (w : Fin g.M → Part g α) (y : Fin g.M → Helper g) : Prop := Hit O w y ∨
  ∃ r y', (∀ a, ((y a).toss O (w a)).speak O (w a) = .ok (r a, y' a)) ∧ Passing O w (y', relayed r)
theorem Passing.back {s : Meeting g} (h : Passing O w (together O w s)) : Passing O w s := let ⟨n, h⟩ := h; ⟨n + 1, h⟩
theorem passing_of {y y₁ : Fin g.M → Helper g} {b} (hs : ∀ a, (y a).stage = .running) (h : ∀ a, (y a).hear O (w a) (b a) = .ok (y₁ a))
    (hg : Goal O w y₁) : Passing O w (y, b) := by
  rcases hg with ⟨a, t, k, h1, h2⟩ | ⟨r, y', h1, h2⟩
  · exact ⟨0, .inr ⟨a, _, t, k, h a, h1, by simpa [Off] using h2⟩⟩
  · refine Passing.back ?_
    have e (a) : (y a).round O (w a) (b a) = (.ok (r a), y' a) := by simp only [Helper.round, hs, h, Except.bind, h1]
    simpa only [together, e, Except.toOption, Option.getD_some] using h2
theorem toss_id {w : Part g α} {y : Helper g} (h : ∀ t k, y.node O w ≠ .coin t k) : y.toss O w = y :=
  (toss_cases y).elim (fun ⟨t, k, e, _⟩ => absurd e (h t k)) (·.2)
/-- What the coordinator gives on. -/
theorem gets (hg : Valid g) (r : Fin g.M → Bytes) (j : Fin g.M) :
    (∀ x : Fin g.M → Bytes, (∀ a, (x a).length = 64 ∧ r a = 1 :: x a) →
      (relayed r j).length = 64 * g.M ∧ ∀ a : Fin g.M, cut (relayed r j) (64 * a) 64 = x a) ∧
    (∀ (v : Fin g.M → Fin g.M → List Fq) (t : Fin g.M → Fin g.M → Bytes),
      (∀ a, (∀ b, (v a b).length ≤ 2 ^ 26 ∧ (t a b).length = 32) ∧ r a = 2 :: le 4 g.M ++ routed (v a) (t a)) →
      readDelivery (fun i => (v i j).length) (relayed r j) = some (fun i => v i j, fun i => t i j)) ∧
    ∀ n (v : Fin g.M → List Fq), (∀ a, (v a).length = n) →
      (n ≤ 2 ^ 26 → (∀ a, r a = 3 :: wire (v a)) →
        readLanes g.κ n (relayed r j) = some ((List.range n).map fun t => throughLanes g.κ univ fun a => (v a).getD t 0)) ∧
      (n ≤ 2 ^ 20 → (∀ a, r a = 4 :: wire (v a)) → readLists g.M n (relayed r j) = some v) := by
  obtain ⟨d1, d2, d3⟩ := delivers_hold g hg (fun i => if h : i < g.M then r ⟨i, h⟩ else []) j
  simp only [Fin.is_lt, dif_pos, Fin.eta] at d1 d2 d3
  unfold relayed
  refine ⟨fun x h => ?_, fun v t h => ?_, fun n v hv => ⟨fun hn h => ?_, fun hn h => ?_⟩⟩
  · obtain ⟨l, e, -, p⟩ := d1 x h; rwa [e]
  · obtain ⟨l, e, -, p⟩ := d2 v t h; rwa [e]
  · obtain ⟨l, e, -, p⟩ := (d3 n v hv).1 hn h; rwa [e]
  · obtain ⟨l, e, -, p⟩ := (d3 n v hv).2 hn h; rwa [e]
theorem same_message {r : Fin g.M → Bytes} {k : Fin 256} {x : Fin g.M → Bytes} (h : ∀ a, r a = k :: x a) (hk : k.val ≠ 2) (a b : Fin g.M) :
    relayed r a = relayed r b := by
  have rep (z : Bytes) : (List.replicate g.M z).getD a [] = (List.replicate g.M z).getD b [] := by simp [List.getD_eq_getElem?_getD]
  have one {γ : Type} (o : Option γ) (f : γ → Bytes) : ((o.map fun x => List.replicate g.M (f x)).getD []).getD a [] =
      ((o.map fun x => List.replicate g.M (f x)).getD []).getD b [] := by cases o; exacts [by simp, rep _]
  unfold relayed
  generalize hB : (fun i => if h : i < g.M then r ⟨i, h⟩ else []) = B
  have h0 : B 0 = k :: x ⟨0, a.pos⟩ := by rw [← hB]; simp only [dif_pos a.pos, h]
  unfold relayBatch
  dsimp only
  split
  · simp
  split
  · split; exacts [rep _, by simp]
  · rename_i e
    rw [h0] at e
    exact absurd (Option.some.inj e) hk
  · exact one _ _
  · exact one _ _
  · simp

variable (O K rid)
/-- What reached helper `a` at its first `t` takes. -/
def gotOf (cs : List Deal.Count) (t : ℕ) (a : Fin g.M) : List (Fin g.M → List Fq) :=
  (List.range t).map fun k i => Deal.sent g (cs.getD k ⟨0, 0⟩) (table O K rid (k + 1)) i a
/-- The helpers on one view, after `t` true takes. -/
def seat (dg : Bytes) (V : List (Input g.κ)) (cs : List Deal.Count) (t n : ℕ) (a : Fin g.M) : Helper g := ⟨.running, rid, dg, V, cs, gotOf O K rid cs t a, n⟩
def ag (a : Fin g.M) (τ : ℕ → ℕ → Fq) (k m : ℕ) : Prop := ∀ u < m, (evalAt (helperPt a) ∘ tapePoly g (table O K rid (k + 1))) u = τ k u
variable {O K rid} (hg : Valid g) (hK : ∀ i j, K i j = K j i) (hw : ∀ a, (w a).me = a ∧ (w a).key = K a)
include hK hw in
theorem held_seat {dg V cs t n a k} (hV : takesIn V = t) (hk : k < t) : (seat O K rid dg V cs t n a).held O (w a) k =
    (Deal.tape g (table O K rid (k + 1)) (fun i => Deal.sent g (cs.getD k ⟨0, 0⟩) (table O K rid (k + 1)) i a) a,
      Deal.covers g (cs.getD k ⟨0, 0⟩) (table O K rid (k + 1)) (fun i => Deal.sent g (cs.getD k ⟨0, 0⟩) (table O K rid (k + 1)) i a) a) := by
  have e : (gotOf O K rid cs t a).getD k (fun _ => []) = fun i => Deal.sent g (cs.getD k ⟨0, 0⟩) (table O K rid (k + 1)) i a := by
    simp [gotOf, List.getD_eq_getElem?_getD, hk]
  obtain ⟨-, h2, h3⟩ := oneTable_holds.1 O g K rid (k + 1) hK (cs.getD k ⟨0, 0⟩) a fun i => Deal.sent g (cs.getD k ⟨0, 0⟩) (table O K rid (k + 1)) i a
  unfold Helper.held Helper.streams
  rw [if_pos (show k < takesIn (seat O K rid dg V cs t n a).view from hV ▸ hk), (hw a).1, (hw a).2]
  exact Prod.ext ((congrArg (Deal.tape g _ · a) e).trans h2) ((congrArg (Deal.covers g _ _ · a) e).trans h3)
/-- Each helper's plan stands where the plan `c` on polynomials stands. -/
def Tw (O : Oracles) (K : Fin g.M → Fin g.M → Bytes) (rid : Bytes) (w : Fin g.M → Part g α) (ga : Fin g.M → β → α) (c : Plan g.κ Fq[X] β) (V : List (Input g.κ)) (cs : List Deal.Count) (t : ℕ)
    (pend : Option Deal.Count) (m : ℕ) : Prop := ∀ a τ, (∀ k < t, ag O K rid a τ k (cs.getD k ⟨0, 0⟩).random) →
  Twin (ag O K rid a τ) 0 (c.map (evalAt (helperPt a)) (ga a)) (((w a).plan (τ 0) (τ 1)).run V) t pend m
variable {ga : Fin g.M → β → α}
include hg hK hw in
theorem Tw.node {c V cs t pend m} (h : Tw O K rid w ga c V cs t pend m) (hV : takesIn V = t) (dg n a) : ∃ A,
    Twin A 0 (c.map (evalAt (helperPt a)) (ga a)) ((seat O K rid dg V cs t n a).node O (w a)) t pend m :=
  ⟨_, h a (fun k => ((seat O K rid dg V cs t n a).held O (w a) k).1) fun k hk u hu => by
    beta_reduce
    rw [held_seat hK hw hV hk]; exact (tape_sent hg.1 _ _ a hu).symm⟩
theorem Tw.step {c c' V cs t pend m pend' m'} (h : Tw O K rid w ga c V cs t pend m) (e : Input g.κ)
    (hs : ∀ a A d, Twin A 0 (c.map (evalAt (helperPt a)) (ga a)) d t pend m →
      Twin A 0 (c'.map (evalAt (helperPt a)) (ga a)) (d.after e) t pend' m') : Tw O K rid w ga c' (V ++ [e]) cs t pend' m' :=
  fun a τ hτ => by rw [Plan.run_append]; exact hs a _ _ (h a τ hτ)
/-- The stage of an echo, by the node after it. -/
def stageOf {S γ : Type} (V : List (Input g.κ)) : Plan g.κ S γ → ℕ
  | .take _ => 0
  | .pass _ => 2 ^ 32 - 1
  | .coin .. => 2 ^ 32 - 2
  | _ => let e := V.countP (· matches .echoed); if e = 1 then 2 ^ 32 - 3 else e - 1
theorem stage_twin {A t pend m} {f : Fq[X] → Fq} {u : β → α} {k : Plan g.κ Fq[X] β} {k'} (h : Twin A 0 (k.map f u) k' t pend m) (y : Helper g) :
    y.echoStage (.echo k') = stageOf y.view k ∧ ((∀ x, k ≠ .take x) → ∀ x, k' ≠ .take x) ∧ ((∀ s x, k ≠ .coin s x) → ∀ s x, k' ≠ .coin s x) := by
  cases k <;> simp only [Plan.map, Twin] at h
  case deal => obtain ⟨-, _, rfl, -⟩ := h; exact ⟨rfl, by simp, by simp⟩
  case take => obtain ⟨_, _, rfl, -⟩ := h; exact ⟨rfl, fun h => absurd rfl (h _), by simp⟩
  case coin => obtain ⟨_, rfl, -⟩ := h; exact ⟨rfl, by simp, fun h => absurd rfl (h _ _)⟩
  case pass => subst h; exact ⟨rfl, by simp, by simp⟩
  case stop => subst h; exact ⟨rfl, by simp, by simp⟩
  all_goals obtain ⟨_, rfl, -⟩ := h; exact ⟨rfl, by simp, by simp⟩
/-- The tags of a routed reply. -/
def tagsOf (O : Oracles) (K : Fin g.M → Fin g.M → Bytes) (rid : Bytes) (dg : Bytes) (s : Option ℕ) (i j : Fin g.M) : Bytes := match s with
  | some s => if j = i then List.replicate 32 0 else ofFn (O.short (label "echo") [K i j, rid, le 4 i, le 4 j, le 4 s, dg])
  | none => List.replicate 32 0
theorem tags_length (dg s i j) : (tagsOf (g := g) O K rid dg s i j).length = 32 := by
  cases s <;> simp only [tagsOf] <;> [skip; split] <;> simp
include hw in
theorem route_seat (dg V cs t n a v s) : (seat O K rid dg V cs t n a).route O (w a) v s = 2 :: le 4 g.M ++ routed v (tagsOf O K rid dg s a) := by
  unfold Helper.route Helper.mac
  simp only [(hw a).1, (hw a).2, if_true]
  cases s <;> rfl
include hK hw in
theorem tags_hold (dg V cs t n s) (a i : Fin g.M) (h : i ≠ (w a).me) :
    tagsOf O K rid dg (some s) i a = (seat O K rid dg V cs t n a).mac O (w a) i (w a).me s := by
  rw [(hw a).1] at h
  simp only [tagsOf, Helper.mac, (hw a).1, (hw a).2, if_neg h, if_neg h.symm, hK i a]
  rfl
theorem sent_length (c st) (i j : Fin g.M) : (Deal.sent g c st i j).length = sentCount c i j := by
  unfold sentCount Deal.sent; split_ifs <;> simp
theorem got_snoc (cs : List Deal.Count) (c a) : gotOf O K rid (cs ++ [c]) (cs.length + 1) a =
    gotOf O K rid cs cs.length a ++ [fun i => Deal.sent g c (table O K rid (cs.length + 1)) i a] := by
  rw [gotOf, List.range_succ, List.map_append]
  refine congrArg₂ _ (List.map_congr_left fun k hk => ?_) (by simp)
  rw [List.getD_append _ _ _ _ (List.mem_range.1 hk)]
theorem got_keep (cs : List Deal.Count) (c a) : gotOf O K rid (cs ++ [c]) cs.length a = gotOf (g := g) O K rid cs cs.length a :=
  List.map_congr_left fun k hk => by rw [List.getD_append _ _ _ _ (List.mem_range.1 hk)]
/-- The books at a node where the helpers speak: all dealings are taken, and `m` covers are left. -/
structure Books (V : List (Input g.κ)) (cs : List Deal.Count) (m : ℕ) : Prop where
  takes : takesIn V = cs.length
  left : 0 < m → 0 < cs.length ∧ coversUsed V + m ≤ (cs.getD (cs.length - 1) ⟨0, 0⟩).cover
  small : m ≤ 2 ^ 24
theorem Books.next {V cs m} (h : Books (g := g) V cs m) {e} (he : e ≠ .taken) (hs : ∀ o, e ≠ .shown o) : Books (V ++ [e]) cs m :=
  ⟨by simpa [Witness.takesIn_snoc, he] using h.takes, fun hm => by simpa [Hide.coversUsed_append_other _ _ hs he] using h.left hm, h.small⟩
include hg hK hw
/-- A dealing, its delivery (with an echo if `echo` holds) and its take. -/
theorem dealing {V cs m dg n r c} {k k₀ : Plan g.κ Fq[X] β} (echo : Bool) (e : k₀ = if echo then .echo (.take k) else .take k)
    (hb : Books V cs m) (ht : Tw O K rid w ga (.deal r c k₀) V cs cs.length none m) (hn : n ≤ 2 ^ 28) (hc : r + c ≤ 2 ^ 24)
    (ih : ∀ V', Books V' (cs ++ [⟨r, c⟩]) c → Tw O K rid w ga k V' (cs ++ [⟨r, c⟩]) (cs ++ [(⟨r, c⟩ : Deal.Count)]).length none c →
      Goal O w (seat O K rid dg V' (cs ++ [⟨r, c⟩]) (cs ++ [(⟨r, c⟩ : Deal.Count)]).length n)) : Goal O w (seat O K rid dg V cs cs.length n) := by
  rw [show (cs ++ [(⟨r, c⟩ : Deal.Count)]).length = cs.length + 1 by simp] at ih
  have t1 : Tw O K rid w ga k₀ (V ++ [.dealt]) (cs ++ [⟨r, c⟩]) cs.length (some ⟨r, c⟩) m := fun a τ hτ => by
    obtain ⟨-, k', hk, h⟩ := ht a τ fun j hj => by rw [← List.getD_append _ [⟨r, c⟩] _ _ hj]; exact hτ j hj
    rw [Plan.run_append, hk]; exact h
  have take {U} (h : Tw O K rid w ga (.take k) U (cs ++ [⟨r, c⟩]) cs.length (some ⟨r, c⟩) m) (hU : takesIn U = cs.length) :
      Goal O w (seat O K rid dg (U ++ [.taken]) (cs ++ [⟨r, c⟩]) (cs.length + 1) n) := by
    refine ih _ ⟨by simp [Witness.takesIn_snoc, hU], fun _ => ⟨by simp, by simp [coversUsed]⟩, by omega⟩ fun a τ hτ => ?_
    obtain ⟨k', cnt, hk, e, h⟩ := h a τ fun j hj => hτ j (by omega)
    obtain rfl := Option.some.inj e
    rw [Plan.run_append, hk]
    exact h (by simpa using hτ cs.length (by omega))
  have tk : takesIn (V ++ [.dealt]) = cs.length := by simp [Witness.takesIn_snoc, hb.takes]
  let v (i j : Fin g.M) := Deal.sent g ⟨r, c⟩ (table O K rid (cs.length + 1)) i j
  let s : Option ℕ := if echo then some 0 else none
  refine .inr ⟨fun a => 2 :: le 4 g.M ++ routed (v a) (tagsOf O K rid dg s a), seat O K rid dg (V ++ [.dealt]) (cs ++ [⟨r, c⟩]) cs.length n,
    fun a => ?_, passing_of (fun _ => rfl) (y₁ := seat O K rid dg (V ++ [.dealt] ++ if echo then [.echoed, .taken] else [.taken]) (cs ++ [⟨r, c⟩])
      (cs.length + 1) n) (fun a => ?_) ?_⟩
  · obtain ⟨_, -, k', hk, h⟩ := ht.node hg hK hw hb.takes dg n a
    rw [toss_id (by simp [hk]), Helper.speak, hk]
    dsimp only
    rw [if_neg (show ¬ 2 ^ 28 < (seat O K rid dg V cs cs.length n a).pairs from not_lt.2 hn), route_seat hw]
    have e1 : Deal.sent g ⟨r, c⟩ ((seat O K rid dg V cs cs.length n a).streams O (w a) cs.length) (w a).me = v a := by
      unfold Helper.streams; rw [(hw a).1, (hw a).2]
      exact (oneTable_holds.1 O g K rid _ hK _ a fun _ => []).1
    refine congrArg Except.ok (Prod.ext ?_ ?_)
    · refine congrArg₂ (fun x y => 2 :: le 4 g.M ++ routed x (tagsOf O K rid dg y a)) e1 ?_
      subst e
      cases echo <;> simp only [Plan.map, Twin, if_true, Bool.false_eq_true, if_false] at h
      · obtain ⟨_, _, rfl, -⟩ := h; rfl
      · obtain ⟨_, rfl, -⟩ := h; rfl
    · simp only [seat, Helper.after, got_keep]
  · have d := (gets hg _ a).2.1 v (tagsOf O K rid dg s) fun i => ⟨fun j => ⟨by
      have := dealings_le hg r
      have := dealings_le hg c
      rw [sent_length, sentCount_eq]
      dsimp only
      split_ifs <;> omega, tags_length ..⟩, rfl⟩
    rw [show (fun i => (v i a).length) = fun i => sentCount ⟨r, c⟩ i a from funext fun i => sent_length ..] at d
    obtain ⟨_, h⟩ := t1.node hg hK hw tk dg n a
    have cnt : (seat O K rid dg (V ++ [.dealt]) (cs ++ [⟨r, c⟩]) cs.length n a).counts.getLastD ⟨0, 0⟩ = ⟨r, c⟩ := by simp [seat]
    subst e
    cases echo <;> simp only [Plan.map, Twin, if_true, Bool.false_eq_true, if_false] at h ⊢
    · obtain ⟨_, _, hk, -⟩ := h
      simp only [Helper.hear, hk, cnt, (hw a).1, d]
      simp only [seat, Helper.after, got_snoc, got_keep, v]
    · obtain ⟨_, hk, _, _, rfl, -⟩ := h
      simp only [Helper.hear, hk, cnt]
      rw [show (fun i => sentCount (⟨r, c⟩ : Deal.Count) i (w a).me) = fun i => sentCount ⟨r, c⟩ i a by rw [(hw a).1], d]
      dsimp only
      rw [if_pos]
      · simp only [seat, Helper.after, got_snoc, got_keep, v]
      · exact fun i hi => tags_hold hK hw _ _ _ _ _ _ a i hi
  · subst e
    cases echo
    · exact take t1 tk
    · have := take (U := V ++ [.dealt] ++ [.echoed]) (t1.step _ fun a A d ⟨k', e, h⟩ => by rw [e]; exact h) (by rw [Witness.takesIn_snoc, tk]; simp)
      simpa using this
theorem drive : ∀ (c : Plan g.κ Fq[X] β) (s n : ℕ) V cs m dg, s ≤ 1 → Flow g.M (fun _ => True) c → Fine s n c → Books V cs m →
    Tw O K rid w ga c V cs cs.length none m → Goal O w (seat O K rid dg V cs cs.length n)
  | .stop, _, _, _, _, _, _, _, h, _, _, _ => h.elim
  | .sealed .., _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | .take _, _, _, _, _, _, _, hs, _, h, _, _ => absurd h.1 (by omega)
  | .pass b, _, n, V, cs, _, dg, _, _, _, hb, ht => by
    refine .inr ⟨fun _ => [], fun a => { seat O K rid dg V cs cs.length n a with stage := .passed }, fun a => ?_, 0, .inl fun _ => rfl⟩
    obtain ⟨_, hk⟩ := ht.node hg hK hw hb.takes dg n a
    simp only [Plan.map, Twin] at hk
    rw [toss_id (by rw [hk]; nofun), Helper.speak, hk]
  | .deal r c (.take k), _, n, V, cs, m, dg, _, hf, h, hb, ht => dealing hg hK hw false rfl hb ht h.2.1 h.2.2.1 fun V' =>
    drive k 0 n V' _ c dg (by omega) hf h.2.2.2.2
  | .deal r c (.echo (.take k)), _, n, V, cs, m, dg, _, hf, h, hb, ht => dealing hg hK hw true rfl hb ht h.2.1 h.2.2.1 fun V' =>
    drive k 0 n V' _ c dg (by omega) hf (h.2.2.2.elim (·.2.2) fun h => absurd h.1 (by omega))
  | .deal _ _ (.deal ..), _, _, _, _, _, _, _, _, h, _, _ | .deal _ _ (.show ..), _, _, _, _, _, _, _, _, h, _, _
  | .deal _ _ (.list ..), _, _, _, _, _, _, _, _, h, _, _ | .deal _ _ (.coin ..), _, _, _, _, _, _, _, _, h, _, _ =>
    absurd h.2.2.2.1 (by omega)
  | .deal _ _ (.pass _), _, _, _, _, _, _, _, _, h, _, _ | .deal _ _ .stop, _, _, _, _, _, _, _, _, h, _, _ =>
    absurd h.2.2.2 (show ¬ 2 ≤ 1 by omega)
  | .deal _ _ (.sealed ..), _, _, _, _, _, _, _, _, h, _, _ => h.2.2.2.elim
  | .deal _ _ (.echo (.deal ..)), _, _, _, _, _, _, _, _, h, _, _ | .deal _ _ (.echo (.show ..)), _, _, _, _, _, _, _, _, h, _, _
  | .deal _ _ (.echo (.list ..)), _, _, _, _, _, _, _, _, h, _, _ | .deal _ _ (.echo (.coin ..)), _, _, _, _, _, _, _, _, h, _, _ =>
    h.2.2.2.elim (fun h => absurd h.2.1 (by omega)) fun h => absurd h.1 (by omega)
  | .deal _ _ (.echo (.pass _)), _, _, _, _, _, _, _, _, h, _, _ | .deal _ _ (.echo .stop), _, _, _, _, _, _, _, _, h, _, _ =>
    h.2.2.2.elim (fun h => absurd h.2 (show ¬ 3 ≤ 1 by omega)) fun h => absurd h.1 (by omega)
  | .deal _ _ (.echo (.sealed ..)), _, _, _, _, _, _, _, _, h, _, _ => h.2.2.2.elim (·.2.elim) fun h => absurd h.1 (by omega)
  | .deal _ _ (.echo (.echo _)), _, _, _, _, _, _, _, _, h, _, _ =>
    h.2.2.2.elim (fun h => h.2.elim (fun h => absurd h.1 (by omega)) fun h => absurd h.1 (by omega)) fun h => absurd h.1 (by omega)
  | .coin t k, _, n, V, cs, m, dg, _, hf, h, hb, ht => by
    let r := coinAt O dg V t
    have node (a) : ∃ k', (seat O K rid dg V cs cs.length n a).node O (w a) = .coin t k' :=
      let ⟨_, k', hk, _⟩ := ht.node hg hK hw hb.takes dg n a; ⟨k', hk⟩
    by_cases off : Off r
    swap
    · obtain ⟨k', hk⟩ := node ⟨0, by have := hg.bounds; omega⟩
      exact .inl ⟨_, t, k', hk, by rwa [coin_eq]⟩
    have b' := hb.next (e := .coin r) (by simp) (by simp)
    have t' : Tw O K rid w ga (k r) (V ++ [.coin r]) cs cs.length none m := ht.step _ fun a A d ⟨k', e, h⟩ => by rw [e]; exact h r
    have none (a) : ∀ s x, (seat O K rid dg (V ++ [.coin r]) cs cs.length n a).node O (w a) ≠ .coin s x := by
      obtain ⟨_, u⟩ := t'.node hg hK hw b'.takes dg n a
      refine (stage_twin u (.new g)).2.2 fun s x e => ?_
      have := h.2 r
      rw [e] at this
      exact absurd this.1 (by omega)
    rcases drive (k r) 1 n _ cs m dg le_rfl (hf r off) (h.2 r) b' t' with ⟨a, s, x, e, -⟩ | ⟨q, y', h1, h2⟩
    · exact absurd e (none a s x)
    refine .inr ⟨q, y', fun a => ?_, h2⟩
    obtain ⟨k', hk⟩ := node a
    rw [← h1, toss_id (none a), Helper.toss, hk]
    dsimp only
    rw [coin_eq]; rfl
  | .echo k, s, n, V, cs, m, dg, hs, hf, h, hb, ht => by
    have h : Fine 0 n k := h.elim (fun h => absurd h.1 (by omega)) (·.2)
    have node (a) : ∃ k', (seat O K rid dg V cs cs.length n a).node O (w a) = .echo k' ∧
        (seat O K rid dg V cs cs.length n a).echoStage (.echo k') = stageOf V k ∧ ∀ x, k' ≠ .take x := by
      obtain ⟨_, k', hk, u⟩ := ht.node hg hK hw hb.takes dg n a
      exact ⟨k', hk, (stage_twin u _).1, (stage_twin u (.new g)).2.1 fun x e => by rw [e] at h; exact absurd h.1 (by omega)⟩
    refine .inr ⟨fun a => 2 :: le 4 g.M ++ routed (fun _ => []) (tagsOf O K rid dg (some (stageOf V k)) a), seat O K rid dg V cs cs.length n,
      fun a => ?_, passing_of (fun _ => rfl) (fun a => ?_) (drive k 0 n (V ++ [.echoed]) cs m dg (by omega) hf h (hb.next (by simp) (by simp))
        (ht.step _ fun a A d ⟨k', e, h⟩ => by rw [e]; exact h))⟩
    · obtain ⟨k', hk, st, -⟩ := node a
      rw [toss_id (by simp [hk]), Helper.speak, hk]
      dsimp only
      rw [st, route_seat hw]
    · obtain ⟨k', hk, st, nt⟩ := node a
      have d : readDelivery 0 _ = _ := (gets hg _ a).2.1 (fun _ _ => []) (tagsOf O K rid dg (some (stageOf V k)))
        fun i => ⟨fun j => ⟨by simp, tags_length ..⟩, rfl⟩
      unfold Helper.hear
      dsimp only
      rw [hk, st]
      cases k' <;> first | exact absurd rfl (nt _) | (dsimp only; rw [d]; exact if_pos fun i hi => tags_hold hK hw _ _ _ _ _ _ a i hi)
  | .list v k, s, n, V, cs, m, dg, hs, hf, h, hb, ht => by
    have hp := setupOf_ok (Ch := ∅) hg (by simp) 0
    let L := ptsOf (p := setupOf g ∅ 0) v
    let r (a : Fin g.M) : Bytes := 4 :: wire (L a)
    let a₀ : Fin g.M := ⟨0, by have := hg.bounds; omega⟩
    have node (a) : ∃ k', (seat O K rid dg V cs cs.length n a).node O (w a) = .list (v.map (Prod.map (evalAt (helperPt a)) id)) k' :=
      let ⟨_, k', hk, _⟩ := ht.node hg hK hw hb.takes dg n a; ⟨k', hk⟩
    refine .inr ⟨r, seat O K rid dg V cs cs.length n, fun a => ?_, passing_of (fun _ => rfl) (fun a => ?_)
      (drive (k (v.map (·.1))) 0 n (V ++ [.listed (v.map (·.1))]) cs m (nextDg O dg (relayed r a₀)) (by omega) hf.2 (h.2.2 _)
        (hb.next (by simp) (by simp)) (ht.step _ fun a A d ⟨k', e, h⟩ => by rw [e]; simpa [Plan.after] using h _))⟩
    · obtain ⟨k', hk⟩ := node a
      rw [toss_id (by simp [hk]), Helper.speak, hk]
      dsimp only
      rw [List.map_map]; rfl
    · obtain ⟨k', hk⟩ := node a
      obtain ⟨o1, o2, o3⟩ := opens_ptsOf (p := setupOf g ∅ 0) hf.1 a
      have d := ((gets hg r a).2.2 v.length L fun a => by simp [L, ptsOf]).2 (h.2.1.trans (by norm_num)) fun _ => rfl
      simp only [Helper.hear, hk, List.length_map, d]
      rw [if_neg (not_not.2 (by rw [(hw a).1]; exact o2)), if_pos (by simpa only [List.length_map] using o3),
        same_message (k := 4) (fun _ => rfl) (by decide) a a₀]
      exact congrArg (fun ps => Except.ok (((seat O K rid dg V cs cs.length n a).absorb O _).after [.listed ps])) (polysOf_ptsOf hp hf.1)
  | .show v k, s, n, V, cs, m, dg, hs, hf, h, hb, ht => by
    have hp := setupOf_ok (Ch := ∅) hg (by simp) 0
    let cv (a : Fin g.M) (i : ℕ) := ((seat O K rid dg V cs cs.length n a).held O (w a) (takesIn V - 1)).2 (coversUsed V + i)
    let L (a : Fin g.M) := (v.map (Show.map (evalAt (helperPt a)))).mapIdx fun i y => y.value - cv a i
    let r (a : Fin g.M) : Bytes := 3 :: wire (L a)
    let a₀ : Fin g.M := ⟨0, by have := hg.bounds; omega⟩
    let o := v.map fun y => toLanes g.κ y.value
    have node (a) : ∃ k', (seat O K rid dg V cs cs.length n a).node O (w a) = .show (v.map (Show.map (evalAt (helperPt a)))) k' ∧ v.length ≤ m :=
      let ⟨_, k', hk, l, _⟩ := ht.node hg hK hw hb.takes dg n a; ⟨k', hk, by simpa using l⟩
    obtain ⟨-, -, hm⟩ := node a₀
    have lanes := lanesFrom_eq hp hf.1 (cv := cv) fun i hi => by
      obtain ⟨c1, c2⟩ := hb.left (by omega)
      simp only [cv, hb.takes, held_seat hK hw hb.takes (show cs.length - 1 < cs.length by omega)]
      exact (Deal.tapesFit g _ _ hg.1).2 _ (lt_of_lt_of_le (by omega) (Witness.dealings_le hg.1 _).2)
    refine .inr ⟨r, seat O K rid dg V cs cs.length n, fun a => ?_, passing_of (fun _ => rfl) (fun a => ?_)
      (drive (k o) 0 (n + (v.map (·.pairs.length)).sum) (V ++ [.shown o]) cs (m - v.length) (nextDg O dg (relayed r a₀)) (by omega) hf.2
        (h.2 o (by simp [o])) ⟨by simpa [Witness.takesIn_snoc] using hb.takes, fun hm' => ?_, by have := hb.small; omega⟩
        (ht.step _ fun a A d ⟨k', e, _, h⟩ => by rw [e]; simpa [Plan.after, o] using h o (by simp [o])))⟩
    · obtain ⟨k', hk, -⟩ := node a
      rw [toss_id (by simp [hk]), Helper.speak, hk]; rfl
    · obtain ⟨k', hk, -⟩ := node a
      have d := ((gets hg r a).2.2 v.length L fun a => by simp [L]).1 (hm.trans (hb.small.trans (by norm_num))) fun _ => rfl
      replace d := d.trans (congrArg some lanes)
      simp only [Helper.hear, hk, List.length_map, d]
      rw [same_message (k := 3) (fun _ => rfl) (by decide) a a₀, List.map_map]
      simp only [Function.comp_def, Show.map, List.length_map]
      rfl
    · obtain ⟨c1, c2⟩ := hb.left (by omega)
      refine ⟨c1, ?_⟩
      rw [Hide.coversUsed_append_shown, show o.length = v.length by simp [o]]; omega
omit hg hK hw
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
theorem honest_passes : HonestPasses := by
  intro O g hg K kid task seed z B A hK z1 z2 cap few
  set w : Fin g.M → Part g _ := fun a => ⟨a, K a, kid, task, seed a, z, Circuit.groups (At g.κ (helperPt a)) B A⟩ with hw
  let r (a : Fin g.M) : Bytes := 1 :: (w a).nonce O
  let a₀ : Fin g.M := ⟨0, by have := hg.bounds; omega⟩
  let rid := ofFn (O.digest (label "batch") [kid, task, relayed r a₀])
  let τP (k : ℕ) := tapePoly g (table O K rid (k + 1))
  have start := drive (O := O) (w := w) (rid := rid) (ga := fun a o b => (o b).map (evalAt (helperPt a))) hg hK (fun _ => ⟨rfl, rfl⟩) _ 1 0 [] [] 0 rid
    le_rfl (flow_groups hg.1 B A (τP 0) (τP 1) (tapePoly_natDegree hg.1 _) (tapePoly_natDegree hg.1 _) (z1 ▸ z2 ▸ cap) (z2 ▸ few))
    (fine_batch hg.bounds.1 _ _ _ _ _ (Circuit.counts _ _ _ _ _) (m := 23 * g.κ + 23)
      (by unfold Circuit.groups; exact Few.all fun _ => prepareBy_few _ _ _ A) (z2 ▸ few)) ⟨rfl, by simp, by simp⟩ fun a τ _ => by
      have := twin_start (p := setupOf g ∅ B) ⟨B, Nat.lt_succ_self B⟩ A τP a τ
      unfold Part.plan
      rw [show (w a).z.randoms = _ from z1, show (w a).z.covers = _ from z2]
      exact this
  have node (a) : ∀ t k, (seat O K rid rid [] [] 0 0 a).node O (w a) ≠ .coin t k := fun t k e => by
    unfold Helper.node batch at e
    split_ifs at e <;> cases e
  rcases start with ⟨a, t, k, e, -⟩ | ⟨q, y', h1, h2⟩
  · exact absurd e (node a t k)
  refine Passing.back (Passing.back ?_)
  have e1 (a) : (Helper.new g).round O (w a) task = (.ok (r a), { Helper.new g with stage := .nonces }) := by
    simp [Helper.round, Helper.new, hw, r]
  have e2 (a) : ({ Helper.new g with stage := .nonces } : Helper g).round O (w a) (relayed r a) = (.ok (q a), y' a) := by
    obtain ⟨d1, d2⟩ := (gets hg r a).1 (fun a => (w a).nonce O) fun a => ⟨by simp [Part.nonce], rfl⟩
    have := h1 a
    rw [List.length_nil, toss_id (node a)] at this
    unfold Helper.round
    dsimp only
    rw [if_neg (not_not.2 d1), if_neg (show ¬ ((relayed r a).drop (64 * (w a).me)).take 64 ≠ _ from not_not.2 (d2 a)),
      same_message (k := 1) (fun _ => rfl) (by decide) a a₀]
    exact congrArg (fun x : Except Abort (Bytes × Helper g) => match x with
      | .ok x => (Except.ok x.1, x.2) | .error e => (.error e, ({ Helper.new g with stage := .failed } : Helper g))) this
  simpa only [together, e1, e2, Except.toOption, Option.getD_some] using h2
end Refine.GyreHelpedBatch.Relay
