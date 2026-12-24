import Refine.GyreHelpedBatch.Witness.Pair
/-! # The premises of `Sound` can be met with a pass

Two helpers pass a batch of no groups on twelve messages, with true echoes, no clash and coins outside any given bad sets. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open Rust
namespace Witness.Pair

/-! ## Messages and oracles -/

def delivery : Bytes := routed (M := 2) (fun _ => []) fun _ => List.replicate 32 0
def opened (n : ℕ) : Bytes := le 4 2 ++ (ofFn fun _ : Fin 2 => wire (List.replicate n 0)).flatten
def lanes : Bytes := wire (List.replicate 32 0)
def zero32 : Bytes := List.replicate 32 0
def msgs : List Bytes := [zero32, List.replicate 128 0, delivery, delivery, delivery, opened 16, lanes, delivery, opened 16, delivery,
  opened 64, delivery]
theorem read_val {γ : Type} (P : γ → Prop) (enc : γ → Bytes) (x : γ) (hx : P x) (h : ∀ y, P y → enc y = enc x → y = x) :
    (read (fun y : {y // P y} => enc y.1) (enc x)).map (·.1) = some x := by
  rw [read_enc (enc := fun y : {y // P y} => enc y.1) (x := ⟨x, hx⟩) fun y e => Subtype.ext (h y.1 y.2 e)]; rfl
theorem read_delivery : readDelivery (M := 2) 0 delivery = some (fun _ => [], fun _ => List.replicate 32 0) := by
  refine read_val (fun x : (Fin 2 → List Fq) × (Fin 2 → Bytes) => ∀ a, (x.1 a).length = 0 ∧ (x.2 a).length = 32)
    (fun x => routed x.1 x.2) (fun _ => [], fun _ => List.replicate 32 0) (fun _ => ⟨rfl, rfl⟩) ?_
  rintro ⟨v, t⟩ h e
  obtain rfl : v = fun _ => [] := _root_.funext fun a => List.eq_nil_of_length_eq_zero (h a).1
  simp only [routed, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
    List.append_cancel_left_eq] at e
  obtain ⟨e0, e1⟩ := List.append_inj e (h 0).2
  exact Prod.ext rfl (_root_.funext (Fin.forall_fin_two.2 ⟨e0, List.append_cancel_left e1⟩))
theorem read_opened {n : ℕ} (hn : n < 2 ^ 32) : readLists 2 n (opened n) = some fun _ => List.replicate n 0 := by
  refine read_val (fun x : Fin 2 → List Fq => ∀ a, (x a).length = n) (fun x => le 4 2 ++ (ofFn fun a => wire (x a)).flatten)
    (fun _ => List.replicate n 0) (fun _ => List.length_replicate) fun v h e => ?_
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_cancel_left_eq] at e
  have s (a) : GyreHelped.Small (v a) := (h a).trans_lt hn
  have z : GyreHelped.Small (List.replicate n (0 : Fq)) := List.length_replicate.trans_lt hn
  obtain ⟨e0, e1⟩ := wire_append_inj (s _) z e
  exact _root_.funext (Fin.forall_fin_two.2 ⟨e0, (wire_append_inj (s _) z e1).1⟩)
theorem read_lanes : readLanes 1 32 lanes = some (List.replicate 32 0) := by
  refine read_val (fun x : List (Fin 1 → Fq) => x.length = 32) (fun x => wire (x.flatMap ofFn)) (List.replicate 32 0) rfl fun o h e => ?_
  have hl : (o.flatMap ofFn).length = 32 := by simp [List.length_flatMap, h]
  have e' : o.flatMap ofFn = List.replicate 32 0 := (wire_append_inj (a := []) (b := []) (hl.trans_lt (by decide))
    (List.length_replicate.trans_lt (by decide))
    (by rw [List.append_nil, List.append_nil]; exact e)).1
  refine List.eq_replicate_iff.2 ⟨h, fun f hf => _root_.funext fun s => ?_⟩
  exact List.eq_of_mem_replicate (e' ▸ List.mem_flatMap.2 ⟨f, hf, List.mem_ofFn.2 ⟨s, rfl⟩⟩)

/-- A digest names its label and message and keeps the digest before it. -/
def code (l : Bytes) (p : List Bytes) : Bytes := (if l = label "batch" then 1 else 2) ::
  .ofNat 256 (msgs.idxOf (p.getLastD [])) :: if l = label "batch" then [] else p.headD []
variable (γ ρ δ : Ext Fq) (A : Mat × Bytes)
def oracles : Oracles := ⟨fun l p i => if l = label "nonce" then 0 else (code l p).getD i 0, 0, fun l p n =>
  (if l = label "coin" then if p.getD 1 [] = le 4 0 then γ else ρ else if l = label "degree" then δ else 0) (.ofNat 16 n)⟩
/-- A helper's part under a matrix and a name of the key. -/
def part (a : Fin 2) : Part pair Res := ⟨a, fun _ => zero32, A.2, zero32, zero32, ⟨0, 0, 0⟩, Circuit.groups (At 1 (helperPt a)) 0 A.1⟩
/-- The plan of both helpers. -/
def both : Plan 1 Fq Res := batch pair (At 1 0) 0 0 0 0 (.ret Fin.elim0)
variable {γ ρ δ A} {a : Fin 2} {y y₁ : Helper pair} {b : Bytes}
theorem held_zero (y : Helper pair) (k : ℕ) : (y.held (oracles γ ρ δ) (part A a) k).1 = 0 := by
  have : y.streams (oracles γ ρ δ) (part A a) k = 0 := _root_.funext fun i => _root_.funext fun j => _root_.funext fun x => by
    have h1 : label "deal" ≠ label "coin" := by decide
    have h2 : label "deal" ≠ label "degree" := by decide
    simp only [Helper.streams, streams, oracles, if_neg h1, if_neg h2]; rfl
  unfold Helper.held
  split_ifs
  · rw [this]; exact tape_zero _ _
  · rfl
theorem node_both (y : Helper pair) : y.node (oracles γ ρ δ) (part A a) = both.run y.view := by
  have h : At 1 (helperPt a) = At 1 0 := LinearMap.ext fun v => by
    simp [GyreHelped.Engine.At, lanePoly, laneBasis, GyreHelped.Engine.evalAt]
  rw [node_plan, Helper.plan, held_zero, held_zero]
  show (batch pair (At 1 (helperPt a)) 0 0 0 0 (.ret Fin.elim0)).run _ = _
  rw [h]; rfl
theorem mac_zero (i j s) : y.mac (oracles γ ρ δ) (part A a) i j s = List.replicate 32 0 := List.ofFn_const 32 0

/-! ## The rounds -/

theorem hear_take {k} (h : both.run y.view = .take k) :
    y.hear (oracles γ ρ δ) (part A a) delivery = .ok { y.after [.taken] with got := y.got ++ [fun _ => []] } := by
  simp only [Helper.hear, node_both, h, due_zero, read_delivery]
theorem hear_both {k} (h : both.run y.view = .echo (.take k)) :
    y.hear (oracles γ ρ δ) (part A a) delivery = .ok { y.after [.echoed, .taken] with got := y.got ++ [fun _ => []] } := by
  simp only [Helper.hear, node_both, h, due_zero, read_delivery, mac_zero, implies_true, if_true]
theorem hear_echo {k} (h : both.run y.view = .echo k) (hk : ∀ k', k ≠ .take k') :
    y.hear (oracles γ ρ δ) (part A a) delivery = .ok (y.after [.echoed]) := by
  cases k <;> first | exact absurd rfl (hk _) | simp only [Helper.hear, node_both, h, read_delivery, mac_zero, implies_true, if_true]
theorem hear_show {v k} (h : both.run y.view = .show v k) (hv : v.length = 32) : ∃ n, y.hear (oracles γ ρ δ) (part A a) lanes =
    .ok { (y.absorb (oracles γ ρ δ) lanes).after [.shown (List.replicate 32 0)] with pairs := n } :=
  ⟨_, by simp only [Helper.hear, node_both, h, hv, read_lanes]; rfl⟩
theorem hear_list {n k} (hn : n < 2 ^ 32) (h : both.run y.view = .list (zs n) k) :
    y.hear (oracles γ ρ δ) (part A a) (opened n) = .ok ((y.absorb (oracles γ ρ δ) (opened n)).after [.listed (ps n)]) := by
  have l : (zs n).length = n := List.length_replicate
  simp only [Helper.hear, node_both, h, l, read_opened hn]
  rw [if_neg (by simp [zs]), if_pos fun i _ => ⟨0, by simp, fun _ _ => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp⟩]
  rfl
theorem toss_coin {t k} (h : both.run y.view = .coin t k) :
    y.toss (oracles γ ρ δ) (part A a) = y.after [.coin (y.coin (oracles γ ρ δ) t)] := by
  simp only [Helper.toss, node_both, h]
theorem coin_first : y.coin (oracles γ ρ δ) (.coin 0) = γ := _root_.funext fun c => by
  simp only [Helper.coin, oracles, if_true, List.getD_cons_succ, List.getD_cons_zero, Fin.ofNat_val_eq_self]
theorem coin_second : y.coin (oracles γ ρ δ) (.coin 1) = ρ := _root_.funext fun c => by
  have : le 4 1 ≠ le 4 0 := by decide
  simp only [Helper.coin, oracles, if_true, List.getD_cons_succ, List.getD_cons_zero, Fin.ofNat_val_eq_self, if_neg this]
theorem coin_degree : y.coin (oracles γ ρ δ) .degree = δ := _root_.funext fun c => by
  have : label "degree" ≠ label "coin" := by decide
  simp only [Helper.coin, oracles, if_true, Fin.ofNat_val_eq_self, if_neg this]
/-- A round of a running helper, from its three parts. -/
theorem round_of {r y'} (hs : y.stage = .running) (h : y.hear (oracles γ ρ δ) (part A a) b = .ok y₁)
    (h' : (y₁.toss (oracles γ ρ δ) (part A a)).speak (oracles γ ρ δ) (part A a) = .ok (r, y')) :
    (y.round (oracles γ ρ δ) (part A a) b).2 = y' := by
  simp only [Helper.round, hs, h, Except.bind, h']
theorem round_plain {r y'} (hs : y.stage = .running) (h : y.hear (oracles γ ρ δ) (part A a) b = .ok y₁)
    (h' : y₁.speak (oracles γ ρ δ) (part A a) = .ok (r, y')) : (y.round (oracles γ ρ δ) (part A a) b).2 = y' := by
  rcases toss_cases (O := oracles γ ρ δ) (w := part A a) y₁ with ⟨t, k, e, -⟩ | ⟨-, e⟩
  · simp only [Helper.speak, e, reduceCtorEq] at h'
  · exact round_of hs h (e.symm ▸ h')
theorem speak_show {v k} (h : both.run y.view = .show v k) : ∃ r, y.speak (oracles γ ρ δ) (part A a) = .ok (r, y) :=
  ⟨_, by simp only [Helper.speak, node_both, h]; rfl⟩
theorem speak_echo {k} (h : both.run y.view = .echo k) : ∃ r, y.speak (oracles γ ρ δ) (part A a) = .ok (r, y) :=
  ⟨_, by simp only [Helper.speak, node_both, h]; rfl⟩
theorem speak_list {v k} (h : both.run y.view = .list v k) : ∃ r, y.speak (oracles γ ρ δ) (part A a) = .ok (r, y) :=
  ⟨_, by simp only [Helper.speak, node_both, h]; rfl⟩
theorem speak_deal {c c' k} (h : both.run y.view = .deal c c' k) (hp : y.pairs = 0) : ∃ r, y.speak (oracles γ ρ δ) (part A a) =
    .ok (r, { y.after [.dealt] with counts := y.counts ++ [⟨c, c'⟩] }) :=
  ⟨_, by simp only [Helper.speak, node_both, h, hp, Nat.not_lt_zero, if_false]; rfl⟩

variable (γ ρ δ)
def batchName : Bytes := ofFn ((oracles γ ρ δ).digest (label "batch") [[], [], List.replicate 128 0])
/-- The inputs of the whole run, and the broadcasts among the first `i` messages. -/
def inputs : List (Input 1) := [.dealt, .taken, .dealt, .echoed, .taken, .echoed, .listed (ps 16), .coin γ, .shown (List.replicate 32 0),
  .echoed, .listed (ps 16), .coin ρ, .echoed, .coin δ, .listed (ps 64), .echoed]
def broadcasts (i : ℕ) : List Bytes := [opened 16, lanes, opened 16, opened 64].take ([0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 3, 4, 4].getD i 0)
/-- Where both helpers stand after `i ≥ 2` messages. -/
def Placed (i : ℕ) (y : Helper pair) : Prop := y.stage = (if i = 12 then .passed else .running) ∧
  y.view = (inputs γ ρ δ).take ([0, 0, 1, 3, 5, 6, 8, 9, 10, 12, 14, 15, 16].getD i 0) ∧ y.rid = batchName γ ρ δ ∧
  y.dg = (broadcasts i).foldl (nextDg (oracles γ ρ δ)) (batchName γ ρ δ) ∧ (i ≤ 2 → y.pairs = 0)
variable {γ ρ δ}
theorem placed (hρ : ¬ IsNode 0 3 ρ) (i : ℕ) (h2 : 2 ≤ i) (h12 : i ≤ 12) :
    Placed γ ρ δ i ((part A a).after (oracles γ ρ δ) (msgs.take i)) := by
  obtain ⟨c, c', v, T, hP, hv, hT⟩ := plan_zero (At 1 0) Fin.elim0
  have l (n) : (ps n).length = (zs n).length := by simp [ps, zs, polysOf]
  have al (n) (k : List Fq[X] → Plan 1 Fq Res) : (Plan.list (zs n) k).after (.listed (ps n)) = k (ps n) := if_pos (l n)
  have n8 : both.run ((inputs γ ρ δ).take 8) = .show (v γ) fun o => .echo (.list (zs 16) fun _ => .coin (.coin 1) (T γ o)) := by
    simp only [both, hP, inputs, List.take, Plan.run, List.foldl, Plan.after, l, if_true]
  have n9 : both.run ((inputs γ ρ δ).take 9) = .echo (.list (zs 16) fun _ => .coin (.coin 1) (T γ (List.replicate 32 0))) :=
    (Shape.run_append _ ((inputs γ ρ δ).take 8) [_]).trans (by rw [n8]; exact if_pos (List.length_replicate.trans (hv γ).symm))
  have n10 : both.run ((inputs γ ρ δ).take 10) = .list (zs 16) fun _ => .coin (.coin 1) (T γ (List.replicate 32 0)) :=
    (Shape.run_append _ ((inputs γ ρ δ).take 9) [_]).trans (by rw [n9]; rfl)
  have n11 : both.run ((inputs γ ρ δ).take 11) = .coin (.coin 1) (T γ (List.replicate 32 0)) :=
    (Shape.run_append _ ((inputs γ ρ δ).take 9) [_, _]).trans (by rw [n9]; exact al 16 fun _ => _)
  have n12 : both.run ((inputs γ ρ δ).take 12) = tail Fin.elim0 :=
    (Shape.run_append _ ((inputs γ ρ δ).take 11) [_]).trans (by rw [n11]; exact hT γ ρ hρ)
  have n15 : both.run ((inputs γ ρ δ).take 15) = .echo (.pass Fin.elim0) :=
    (Shape.run_append _ ((inputs γ ρ δ).take 12) [_, _, _]).trans (by
      rw [n12]
      simp only [tail, Plan.run, List.foldl, Plan.after, l, if_true]
      refine if_pos fun s => ?_
      have e (o) : laneExt (ps 64) o s = 0 := _root_.funext fun c => by simp only [laneExt, ps_get, eval_zero]; rfl
      rw [e, e, e]
      exact _root_.funext fun k => by simp [Ext.mul, Ext.act])
  have step {i b} (h : Placed γ ρ δ i ((part A a).after (oracles γ ρ δ) (msgs.take i))) (e : msgs.take (i + 1) = msgs.take i ++ [b])
      (go : ∀ y, Placed γ ρ δ i y → Placed γ ρ δ (i + 1) (y.round (oracles γ ρ δ) (part A a) b).2) :
      Placed γ ρ δ (i + 1) ((part A a).after (oracles γ ρ δ) (msgs.take (i + 1))) := by rw [e, after_snoc]; exact go _ h
  have p2 : Placed γ ρ δ 2 ((part A a).after (oracles γ ρ δ) (msgs.take 2)) := by
    have e : (part A a).nonce (oracles γ ρ δ) = List.replicate 64 0 := by
      simp only [Part.nonce, oracles, if_true]; exact List.ofFn_const 64 0
    obtain ⟨r, hr⟩ := speak_deal (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a)
      (y := namedAs (oracles γ ρ δ) (part A a) { Helper.new pair with stage := .nonces } (List.replicate 128 0)) (by rw [both, hP]; rfl) rfl
    have : (part A a).after (oracles γ ρ δ) (msgs.take 2) = (Helper.round (oracles γ ρ δ) (part A a) { Helper.new pair with stage := .nonces }
      (List.replicate 128 0)).2 := rfl
    rw [this]
    unfold namedAs at hr
    simp only [Helper.round]
    rw [if_neg (by simp), if_neg (by rw [e]; show ¬ (List.take 64 (List.drop (64 * a.val) _) ≠ _); clear * -; revert a; decide), hr]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have p3 := step p2 rfl fun y ⟨s, V, r, d, pr⟩ => by
    obtain ⟨_, h⟩ := speak_deal (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := { y.after [.taken] with got := y.got ++ [fun _ => []] })
      (by simp only [Helper.after, V, both, hP]; rfl) (pr le_rfl)
    rw [round_plain s (hear_take (by rw [V, both, hP]; rfl)) h]
    exact ⟨s, by simp only [Helper.after, V]; rfl, r, d, by omega⟩
  have p4 := step p3 rfl fun y ⟨s, V, r, d, _⟩ => by
    obtain ⟨_, h⟩ := speak_echo (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := { y.after [.echoed, .taken] with got := y.got ++ [fun _ => []] })
      (by simp only [Helper.after, V, both, hP]; rfl)
    rw [round_plain s (hear_both (by rw [V, both, hP]; rfl)) h]
    exact ⟨s, by simp only [Helper.after, V]; rfl, r, d, by omega⟩
  have p5 := step p4 rfl fun y ⟨s, V, r, d, _⟩ => by
    obtain ⟨_, h⟩ := speak_list (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := y.after [.echoed]) (by simp only [Helper.after, V, both, hP]; rfl)
    rw [round_plain s (hear_echo (by rw [V, both, hP]; rfl) (by simp)) h]
    exact ⟨s, by simp only [Helper.after, V]; rfl, r, d, by omega⟩
  have p6 := step p5 rfl fun y ⟨s, V, r, d, _⟩ => by
    obtain ⟨_, h⟩ := speak_show (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a)
      (y := ((y.absorb (oracles γ ρ δ) (opened 16)).after [.listed (ps 16)]).after [.coin γ]) (by simp only [Helper.after, Helper.absorb, V]; exact n8)
    rw [round_of s (hear_list (by decide) (by rw [V, both, hP]; rfl)) (by
      rw [toss_coin (by simp only [Helper.after, Helper.absorb, V, both, hP]; exact al 16 fun _ => _), coin_first]; exact h)]
    exact ⟨s, by simp only [Helper.after, Helper.absorb, V]; rfl, r, congrArg (nextDg _ · _) d, by omega⟩
  have p7 := step p6 rfl fun y ⟨s, V, r, d, _⟩ => by
    obtain ⟨n, h0⟩ := hear_show (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := y) ((congrArg both.run V).trans n8) (hv γ)
    have e := (congrArg (fun W => both.run (W ++ [.shown (List.replicate 32 0)])) V).trans n9
    obtain ⟨_, h⟩ := speak_echo (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a)
      (y := { (y.absorb (oracles γ ρ δ) lanes).after [.shown (List.replicate 32 0)] with pairs := n }) e
    rw [round_plain s h0 h]
    exact ⟨s, by simp only [Helper.after, Helper.absorb, V]; rfl, r, congrArg (nextDg _ · _) d, by omega⟩
  have p8 := step p7 rfl fun y ⟨s, V, r, d, _⟩ => by
    have e := (congrArg (fun W => both.run (W ++ [.echoed])) V).trans n10
    obtain ⟨_, h⟩ := speak_list (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := y.after [.echoed]) e
    rw [round_plain s (hear_echo ((congrArg both.run V).trans n9) (by simp)) h]
    exact ⟨s, by simp only [Helper.after, V]; rfl, r, d, by omega⟩
  have p9 := step p8 rfl fun y ⟨s, V, r, d, _⟩ => by
    obtain ⟨_, h⟩ := speak_echo (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a)
      (y := ((y.absorb (oracles γ ρ δ) (opened 16)).after [.listed (ps 16)]).after [.coin ρ]) (by simp only [Helper.after, Helper.absorb, V]; exact n12)
    rw [round_of s (hear_list (by decide) ((congrArg both.run V).trans n10)) (by
      rw [toss_coin (by simp only [Helper.after, Helper.absorb, V]; exact n11), coin_second]; exact h)]
    exact ⟨s, by simp only [Helper.after, Helper.absorb, V]; rfl, r, congrArg (nextDg _ · _) d, by omega⟩
  have n14 := (Shape.run_append both ((inputs γ ρ δ).take 12) [.echoed, .coin δ]).trans (congrArg (·.run [.echoed, .coin δ]) n12)
  have n13 := (Shape.run_append both ((inputs γ ρ δ).take 12) [.echoed]).trans (congrArg (·.run [.echoed]) n12)
  have p10 := step p9 rfl fun y ⟨s, V, r, d, _⟩ => by
    obtain ⟨_, h⟩ := speak_list (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := (y.after [.echoed]).after [.coin δ])
      (by simp only [Helper.after, V]; exact n14)
    rw [round_of s (hear_echo ((congrArg both.run V).trans n12) (by simp)) (by
      rw [toss_coin (by simp only [Helper.after, V]; exact n13), coin_degree]; exact h)]
    exact ⟨s, by simp only [Helper.after, V]; rfl, r, d, by omega⟩
  have p11 := step p10 rfl fun y ⟨s, V, r, d, _⟩ => by
    have e := (congrArg (fun W => both.run (W ++ [.listed (ps 64)])) V).trans n15
    obtain ⟨_, h⟩ := speak_echo (γ := γ) (ρ := ρ) (δ := δ) (A := A) (a := a) (y := (y.absorb (oracles γ ρ δ) (opened 64)).after [.listed (ps 64)]) e
    rw [round_plain s (hear_list (by decide) ((congrArg both.run V).trans n14)) h]
    exact ⟨s, by simp only [Helper.after, Helper.absorb, V]; rfl, r, congrArg (nextDg _ · _) d, by omega⟩
  have p12 := step p11 rfl fun y ⟨s, V, r, d, _⟩ => by
    have e : both.run (y.after [.echoed]).view = .pass Fin.elim0 := by
      simp only [Helper.after, V, Plan.run_concat]; exact congrArg (Plan.after · .echoed) n15
    rw [round_plain (y' := { y.after [.echoed] with stage := .passed }) s (hear_echo ((congrArg both.run V).trans n15) (by simp))
      (by simp only [Helper.speak, node_both, e]; rfl)]
    exact ⟨rfl, by simp only [Helper.after, V]; rfl, r, d, by omega⟩
  interval_cases i
  exacts [p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]

/-! ## The premises -/

/-- A digest whose first byte is not zero and whose bytes from place `k` on are zero. -/
def Short (k : ℕ) (d : Bytes) : Prop := d.length = 64 ∧ d.getD 0 0 ≠ 0 ∧ ∀ i, k ≤ i → d.getD i 0 = 0
theorem digest_get {l : Bytes} (hl : l ≠ label "nonce") (p : List Bytes) (i : ℕ) :
    (ofFn ((oracles γ ρ δ).digest l p)).getD i 0 = if i < 64 then (code l p).getD i 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp only [oracles, if_neg hl, Option.getD_some, Option.getD_none]
theorem short_name : Short 2 (batchName γ ρ δ) := by
  refine ⟨List.length_ofFn, ?_, fun i hi => ?_⟩ <;> rw [batchName, digest_get (by decide)]
  · simp [code]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp [code]
theorem short_next {k d} (h : Short k d) (b : Bytes) : Short (k + 2) (nextDg (oracles γ ρ δ) d b) := by
  have ne : label "common" ≠ label "batch" := by decide
  refine ⟨List.length_ofFn, ?_, fun i hi => ?_⟩ <;> rw [nextDg, digest_get (by decide)]
  · simp only [code, if_neg ne, List.getD_cons_zero]; decide
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp only [code, if_neg ne, List.getD_cons_succ, List.headD_cons, h.2.2 j (by omega), ite_self]
theorem short_fold (l : List Bytes) {k d} (h : Short k d) : Short (k + 2 * l.length) (l.foldl (nextDg (oracles γ ρ δ)) d) := by
  induction l generalizing k d with
  | nil => exact h
  | cons b l ih => exact (by simp; omega : k + 2 + 2 * l.length = k + 2 * (b :: l).length) ▸ ih (short_next h b)
theorem early (i : ℕ) (h : i < 2) : ((part A a).after (oracles γ ρ δ) (msgs.take i)).dg = [] ∧
    ((part A a).after (oracles γ ρ δ) (msgs.take i)).stage ≠ .running := by
  interval_cases i <;> exact ⟨rfl, fun h => by cases h⟩
theorem no_clash (hρ : ¬ IsNode 0 3 ρ) : ¬ Clash (g := pair) (oracles γ ρ δ) ∅ (part A) fun _ => msgs := by
  have ne : label "common" ≠ label "batch" := by decide
  have form {x} (h : Hashed (g := pair) (oracles γ ρ δ) ∅ (part A) (fun _ => msgs) x) : ∃ b ∈ msgs,
      x = (label "batch", [A.2, zero32, b]) ∨ ∃ d, x = (label "common", [d, b]) ∧ (d = [] ∨ Short 62 d) := by
    obtain ⟨a, -, l, b, hl, hx⟩ := h
    refine ⟨b, hl.subset (by simp), hx.imp id fun e => ⟨_, e, ?_⟩⟩
    have h12 : l.length ≤ 12 := ((List.prefix_append _ _).trans hl).length_le
    rw [List.prefix_iff_eq_take.1 ((List.prefix_append _ _).trans hl)]
    rcases lt_or_ge l.length 2 with h | h
    · exact .inl (early _ h).1
    · have s := short_fold (γ := γ) (ρ := ρ) (δ := δ) (broadcasts l.length) (short_name (γ := γ) (ρ := ρ) (δ := δ))
      have : (broadcasts l.length).length ≤ 4 := List.length_take_le' _ _
      rw [(placed hρ _ h h12).2.2.2.1]
      exact .inr ⟨s.1, s.2.1, fun i hi => s.2.2 i (by omega)⟩
  rintro ⟨x, x', hx, hx', hne, e⟩
  obtain ⟨b, hb, h⟩ := form hx
  obtain ⟨b', hb', h'⟩ := form hx'
  have ln (z : Bytes × List Bytes) (c) (h : z = (label "batch", [A.2, zero32, c]) ∨ ∃ d, z = (label "common", [d, c]) ∧ (d = [] ∨ Short 62 d)) :
      z.1 ≠ label "nonce" ∧ z.2.getLastD [] = c := by
    rcases h with rfl | ⟨d, rfl, -⟩
    exacts [⟨(by decide : label "batch" ≠ label "nonce"), rfl⟩, ⟨(by decide : label "common" ≠ label "nonce"), rfl⟩]
  have at' (i) (hi : i < 64) : (code x.1 x.2).getD i 0 = (code x'.1 x'.2).getD i 0 := by
    simpa only [oracles, if_neg (ln x b h).1, if_neg (ln x' b' h').1] using congrFun e ⟨i, hi⟩
  obtain rfl : b = b' := by
    have := congrArg Fin.val (at' 1 (by omega))
    have l : msgs.idxOf b < 12 := List.idxOf_lt_length_iff.2 hb
    have l' : msgs.idxOf b' < 12 := List.idxOf_lt_length_iff.2 hb'
    simp only [code, List.getD_cons_succ, List.getD_cons_zero, (ln x b h).2, (ln x' b' h').2, Fin.val_ofNat] at this
    exact (List.idxOf_inj hb).1 (by omega)
  have tag := at' 0 (by omega)
  rcases h with rfl | ⟨d, rfl, hd⟩ <;> rcases h' with rfl | ⟨d', rfl, hd'⟩
  · exact hne rfl
  · simp [code, ne] at tag
  · simp [code, ne] at tag
  · have same (i) (hi : i < 62) : d.getD i 0 = d'.getD i 0 := by
      simpa only [code, if_neg ne, List.getD_cons_succ, List.headD_cons] using at' (i + 2) (by omega)
    refine hne (congrArg (fun d => (label "common", [d, b])) ?_)
    rcases hd with rfl | hd <;> rcases hd' with rfl | hd'
    · rfl
    · exact absurd (same 0 (by omega)).symm hd'.2.1
    · exact absurd (same 0 (by omega)) hd.2.1
    · refine List.ext_getElem (hd.1.trans hd'.1.symm) fun i h1 h2 => ?_
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
      rcases lt_or_ge i 62 with h | h
      exacts [same i h, (hd.2.2 i h).trans (hd'.2.2 i h).symm]
theorem authentic (hρ : ¬ IsNode 0 3 ρ) : Authentic (g := pair) (oracles γ ρ δ) ∅ (part A) fun _ => msgs := by
  intro a _ l b s hl ⟨hs, k, hn, e⟩ _ c _
  have hl' := (List.prefix_append _ _).trans hl
  have h12 : l.length ≤ 12 := hl'.length_le
  refine ⟨l, hl', ?_⟩
  rw [List.prefix_iff_eq_take.1 hl'] at hs hn e ⊢
  have h2 : 2 ≤ l.length := not_lt.1 fun h => (early _ h).2 hs
  obtain ⟨s1, v1, r1, d1, -⟩ := placed (γ := γ) (δ := δ) (A := A) (a := a) hρ _ h2 h12
  obtain ⟨s2, v2, r2, d2, -⟩ := placed (γ := γ) (δ := δ) (A := A) (a := c) hρ _ h2 h12
  refine ⟨⟨s2.trans (s1.symm.trans hs), k, by rw [node_both, v2, ← v1, ← node_both, hn], ?_⟩, r2.trans r1.symm, d2.trans d1.symm⟩
  rw [← e, stg_map _ id id, stg_map _ id id, v2, v1]
theorem fresh_of {β : Type} [Finite β] (s : Finset β) (h : #s < Nat.card β) : ∃ x, x ∉ s := by
  have := Fintype.ofFinite β
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (h.trans_eq Nat.card_eq_fintype_card)
  exact ⟨x, hx⟩
theorem fresh (s : Finset (Ext Fq)) (h : #s ≤ 2 ^ 26) : ∃ x, x ∉ s :=
  fresh_of s (h.trans_lt (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; unfold q; norm_num))

theorem coins_met (A : Mat × Bytes) (bad : List (Input 1) → Finset (Ext Fq)) (hb : ∀ V, #(bad V) ≤ 2 ^ 25) : ∃ γ ρ δ, ¬ IsNode 0 3 ρ ∧
    ∀ j, ((part A j).after (oracles γ ρ δ) msgs).stage = .passed ∧
      ∀ V r, V ++ [.coin r] <+: ((part A j).after (oracles γ ρ δ) msgs).view → r ∉ bad V := by
  obtain ⟨γ, hγ⟩ := fresh (bad ((inputs 0 0 0).take 7)) ((hb _).trans (by decide))
  obtain ⟨ρ, hρ⟩ := fresh (bad ((inputs γ 0 0).take 11) ∪ (range 3).image fun j : ℕ => Ext.of (j : Fq))
    ((card_union_le _ _).trans ((Nat.add_le_add (hb _) (card_image_le.trans (card_range 3).le)).trans (by decide)))
  obtain ⟨δ, hδ⟩ := fresh (bad ((inputs γ ρ 0).take 13)) ((hb _).trans (by decide))
  have node : ¬ IsNode 0 3 ρ := fun ⟨j, hj, e⟩ => hρ (mem_union_right _ (mem_image.2 ⟨j, by simpa using hj, e.symm⟩))
  refine ⟨γ, ρ, δ, node, fun j => ?_⟩
  obtain ⟨s, v, -⟩ := placed (γ := γ) (δ := δ) (A := A) (a := j) node 12 (by omega) le_rfl
  refine ⟨s, fun V r hV => ?_⟩
  have hV : V ++ [.coin r] <+: inputs γ ρ δ := hV.trans ⟨[], (List.append_nil _).trans v⟩
  have e := List.prefix_iff_eq_take.1 ((List.prefix_append _ _).trans hV)
  have e' : (inputs γ ρ δ)[V.length]? = some (.coin r) := by
    obtain ⟨Z, hZ⟩ := hV
    rw [← hZ]; simp
  have hl : V.length < 16 := by have : (V ++ [Input.coin r]).length ≤ 16 := hV.length_le; simpa using this
  generalize V.length = n at e e' hl
  subst e
  interval_cases n <;> cases e'
  exacts [hγ, fun h => hρ (mem_union_left _ h), hδ]

/-- **The premises of `Sound` can be met with a pass**, for two helpers, no group and any small bad sets. -/
theorem sound_met (A : Mat) (bad : List (Input 1) → Finset (Ext Fq)) (hb : ∀ V, #(bad V) ≤ 2 ^ 25) :
    Valid pair ∧ ∃ (O : Oracles) (w : Fin 2 → Part pair Res) (l : Fin 2 → List Bytes),
      (∀ a, (w a).me = a ∧ (w a).z.randoms = 0 * Circuit.size 1 ∧ (w a).z.covers = 0 * Circuit.shows 1 ∧
        (w a).c = Circuit.groups (At 1 (helperPt a)) 0 A ∧
        (((w a).after O (l a)).held O (w a) 0).1 = 0 ∧ (((w a).after O (l a)).held O (w a) 1).1 = 0) ∧
      Authentic (g := pair) O ∅ w l ∧ ¬ Clash (g := pair) O ∅ w l ∧ ∀ j, ((w j).after O (l j)).stage = .passed ∧
        ∀ V r, V ++ [.coin r] <+: ((w j).after O (l j)).view → r ∉ bad V := by
  obtain ⟨γ, ρ, δ, node, h⟩ := coins_met (A, []) bad hb
  exact ⟨pair_valid, oracles γ ρ δ, part (A, []), fun _ => msgs, fun a => ⟨rfl, (Nat.zero_mul _).symm, (Nat.zero_mul _).symm, rfl,
    held_zero _ _, held_zero _ _⟩, authentic node, no_clash node, h⟩
end Witness.Pair
end Refine.GyreHelpedBatch
