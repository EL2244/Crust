import ExactSeeds.Shares.Witness.ControlsBase
import Common.Tools.Prog
/-! # The game on shares can be played

Three holders share a key, and holder 0 is corrupt. A short program makes one batch and starts one run at both honest holders. Both
send Top, the three messages sum to the high bits of the attempt, and the message is then marked as signed. Nothing is released. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open Protocol (State Local MayJoin MayStart Started partsOf newOf)

/-- Three holders, one of them corrupt, all online, and two approvers. -/
@[reducible] def three (σ : Slots) : Profile where
  N := 3; f := 1; M := 3; T := 3; approvers := 2; σ := σ
  fixed := false; carry := false; fast := false; approval := false; late := false
  Opens O _ P := O ⊆ P
theorem three_valid (σ : Slots) : (three σ).Valid where
  online := by simp
  approvers := by simp
  meet := by simp
  fast := by simp
  approval := by simp
  late := by simp
  opens O _ := ⟨subset_rfl, fun _ _ _ _ h p p' => lt_of_lt_of_le (by rw [h]; simp) (card_le_card (subset_inter p p'))⟩
  small := by simp

section Tools
variable {Q Q' Q'' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Leaves P p)
    (h' : ∀ a, P a → Leaves P' (k a)) : Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact h' a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw _ _ ih => exact fun b => ih b (l b) s
  | ask _ _ ih => exact leaves_bind (leaves_all (fun _ => trivial) _) fun r _ => ih r.1 (l r.1) r.2
variable (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → τ → Prog Q'' R'' (R' x × τ))
/-- Each run of the program under the host `h`, whose calls `g` answers, ends in `P`. -/
def Goes (P : (α × σ) × τ → Prop) (p : Prog Q R α) (s : σ) (t : τ) : Prop := Leaves P ((p.serve h s).serve g t)
variable {h g} {P : (α × σ) × τ → Prop} {x : Q} {k : R x → Prog Q R α} {s : σ} {t : τ}
theorem Goes.step {P' : (R x × σ) × τ → Prop} (a : Leaves P' ((h x s).serve g t)) (b : ∀ r, P' r → Goes h g P (k r.1.1) r.1.2 r.2) :
    Goes h g P (call x >>= k) s t := by
  have e : ((call x >>= k).serve h s).serve g t = (h x s).serve g t >>= fun r => ((k r.1.1).serve h r.1.2).serve g r.2 :=
    serve_seq ..
  rw [Goes, e]; exact leaves_bind a b
theorem Goes.plain {y s'} (a : h x s = pure (y, s')) (b : Goes h g P (k y) s' t) : Goes h g P (call x >>= k) s t :=
  Goes.step (P' := (· = ((y, s'), t))) (by rw [a]; rfl) fun _ e => e ▸ b
end Tools

variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule}
variable (G ρ) in
/-- What the program names: the known streams, the points of the corrupt holder on the key and on the batch, the message, and the
values, masks and blinds of its offer. -/
structure Choices where
  (known : G.Streams) (key points : G.H → G.Wires) (msg : Bytes) (z : ρ.Z) (mask : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → G.One)
  (blind : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → Fin 3 → G.H → G.Blinds)
/-- One attempt on new parts, and one gate. -/
def oneBatch : BatchReq 3 := ⟨univ, none, 1, 1, 1, [((0, 0), (0, 0))]⟩
namespace Choices
variable (x : Choices G ρ)
def offer : G.Offer ρ := ⟨0, x.z, 0, x.mask, x.blind⟩
/-- A run on the attempt and the gate, with the approvers 0 and 1. -/
def request : RunReq 3 := ⟨x.msg, univ, {0, 1}, [(0, 0)], [(0, 0)], false⟩
/-- The public memory after the start, the name, a join, the offer, its acceptance, and the pass. -/
def fixed : G.Mem ρ := { (Mem.start G ρ).name none x.key with known := some x.known }
def named : G.Mem ρ := { x.fixed with reqs := x.fixed.reqs ++ [oneBatch] }
def joined (m : G.Mem ρ) : G.Mem ρ := { m with offers := fun g => (m.offers g).filter (·.b ≠ 0) }
def offered (g : G.Dg) : G.Mem ρ := (joined (joined x.named)).offer g x.offer
def going (g : G.Dg) : G.Mem ρ := { x.offered g with digest := update (x.offered g).digest 0 (some g) }
def passed (g : G.Dg) : G.Mem ρ := { (x.going g).name (some 0) x.points with passed := update (x.going g).passed 0 True }
/-- The place of bit `i` of coefficient `k` of the high bits. -/
abbrev top (k : Fin (6 * 256)) (i : Fin 4) : G.Spot := .plain .two (.top k i)
/-- The sum of two answers and of the message that the honest code gives holder 0, at the places of Top. -/
def adds (pk : Online.Key) (a : Fin G.most) (g g₀ : G.Dg) : G.Answer ρ → G.Answer ρ → Option (Fin (6 * 256) → Fin 4 → ZMod 2)
  | .sent y, .sent y' => some fun k i => y.1 a (top k i) + y'.1 a (top k i) +
      (message pk.1.2 pk.2 ((x.passed g).named 0) (x.passed g).streams ((x.passed g).first x.request g₀) 0).1 a (top k i)
  | _, _ => none

variable (W : World)
def ask (y : G.Ask ρ) : G.Caller ρ W (G.Answer ρ) := call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (Sum.inr y)
/-- The program. It gives the sum of the messages of Top if both honest holders have sent one. -/
def play (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  ask W (.fix x.known x.key) >>= fun _ => ask W (.plain (.approve 1 x.msg)) >>= fun _ => ask W (.plain (.name oneBatch)) >>= fun _ =>
  ask W (.plain (.join 1 0)) >>= fun _ => ask W (.plain (.join 2 0)) >>= fun _ => ask W (.offer x.offer) >>= fun o =>
  let g : G.Dg := match o with | .digest g => g | _ => Classical.arbitrary _
  ask W (.go g) >>= fun _ => ask W (.verdict 1 0 true x.points) >>= fun _ => ask W (.verdict 2 0 true x.points) >>= fun _ =>
  ask W (.start 1 x.request) >>= fun o₁ => ask W (.start 2 x.request) >>= fun o₂ =>
  call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (.inl (.inr (.name ((x.passed g).naming x.request)))) >>= fun g₀ =>
  pure (x.adds pk a g g₀ o₁ o₂)
/-- The program calls `H'` once, starts two runs and makes one offer. -/
theorem play_counts (a pk) : Counts.Bound (G := G) ⟨1, 2, 1, 0, 0⟩ (x.play W a pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [play, ask, call, bind, Prog.bind, pure, Prog.Calls]
end Choices

/-! ## The run -/

section Run
variable {Γ : Profile} {G : Engine Γ} (ρ : Rule) (W : World) (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The order of acts over the parties, with the hidden streams `hid`. -/
def acts :=
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let hash (x : Bytes) := (W.hash x).via up
  front up (fun z => call (R := Two W.R Hash.Ans) (Sum.inr z)) hash (a, image a.2 s) (parties ρ C cap hash a s hid)
/-- A program against the parties, with the last memory and the last state of the rules and values. -/
def ends {α : Type} (B : G.Caller ρ W α) : W.Prog (α × G.Mem ρ × State Γ.N (Held ρ)) :=
  aside G.uniform (B.serve (acts ρ W C cap a s hid) (Mem.start G ρ, State.start (Held.empty ρ)))
/-- The game shows a part of this. -/
theorem onShares_eq {α : Type} (B : G.Caller ρ W α) : G.onShares ρ W C cap a s B =
    sample (unif G.Streams) >>= fun hid => (fun y => (y.1, y.2.2.signed, y.2.2.given)) <$> ends ρ W C cap a s hid B := by
  simp only [onShares, ends, aside, serve_map, Functor.map_map]; rfl
end Run

namespace Choices
variable (x : Choices G ρ)
abbrev St (ρ : Rule) := State 3 (Held ρ)
def put (st : St ρ) (i : Fin 3) (p : Local 3) : St ρ := { st with party := update st.party i p }
/-- The states of the rules after the approval and the name, a join, the acceptance of the offer, a pass and a start. -/
def first : St ρ :=
  let st : St ρ := State.start (Held.empty ρ)
  { put st 1 { st.party 1 with approves := [x.msg] } with batches := [⟨oneBatch, false, false, false⟩] }
def join (st : St ρ) (i : Fin 3) : St ρ := put st i { st.party i with
  joined := update (st.party i).joined 0 (some true)
  hold := fun k y => if y ∈ partsOf oneBatch k ∧ y.1 ≠ 0 then .locked 0 else (st.party i).hold k y }
def go (st : St ρ) (h : Held ρ) : St ρ := { st with
  batches := [⟨oneBatch, true, false, false⟩], count := 1, values := h
  owner := fun y => if y ∈ partsOf oneBatch .kept then some (0, (partsOf oneBatch .kept).idxOf y) else st.owner y }
def pass (st : St ρ) (i : Fin 3) : St ρ :=
  { put st i ((st.party i).verdict 0 oneBatch true) with batches := [⟨oneBatch, true, false, true⟩] }
def start (st : St ρ) (i : Fin 3) : St ρ := put st i { st.party i with
  ready := fun a => if a ∈ x.request.attempts then false else (st.party i).ready a
  hold := fun k y => if k = .gate ∧ y ∈ x.request.gates then .locked (st.party i).runs.length else (st.party i).hold k y
  runs := (st.party i).runs ++ [⟨x.request, true, [], true⟩] }
def ready (h : Held ρ) : St ρ := pass (pass (go (join (join x.first 1) 2) h) 1) 2

theorem mayJoin {st : St ρ} {i : Fin 3} (h : (st.party i).joined 0 = none) : MayJoin (three σ) st i 0 oneBatch :=
  ⟨mem_univ _, by simp [oneBatch], h, by simp [oneBatch], fun k => by cases k <;> simp [partsOf, newOf, oneBatch]⟩
theorem mayStart {st : St ρ} {i : Fin 3} (r : (st.party i).ready (0, 0) = true) (g : (st.party i).hold .gate (0, 0) = .free)
    (b : st.batches = [⟨oneBatch, true, false, true⟩]) (m : i = 1 → x.msg ∈ (st.party i).approves) (n : i ≠ 0) :
    MayStart (three σ) st i x.request := by
  refine ⟨mem_univ _, by simp [request], subset_univ _, by simp [request], by simp [request], by simp [request], by simp [request],
    by simp [request], by simpa [request], by simpa [request], ⟨univ, subset_rfl, ?_⟩, fun h => m ?_, by simp [request]⟩
  · simp [request, State.From, b, oneBatch]
  · simpa [request, n] using h

variable (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The acts with holder 0 corrupt. -/
abbrev host := acts ρ W ({0} : Finset G.H) cap a s hid
theorem host_fix : host W cap a s hid (.inr (.fix x.known x.key)) (Mem.start G ρ, State.start (Held.empty ρ)) =
    pure (.plain .done, x.fixed, State.start (Held.empty ρ)) := by
  simp only [host, acts, front]; exact if_pos rfl
theorem host_join (m : G.Mem ρ) {st : St ρ} {i : Fin 3} (n : i ≠ 0) (b : st.batches = [⟨oneBatch, false, false, false⟩])
    (h : (st.party i).joined 0 = none) :
    host W cap a s hid (.inr (.plain (.join i 0))) (m, st) = pure (.plain .done, joined m, join st i) := by
  simp only [host, acts, front, parties, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa, mayJoin h⟩]; simp only [join, put, b]; rfl
theorem host_pass (m : G.Mem ρ) {st : St ρ} {i : Fin 3} {p} (n : i ≠ 0) (b : st.batches = [⟨oneBatch, true, false, p⟩])
    (h : (st.party i).joined 0 = some true) :
    host W cap a s hid (.inr (.verdict i 0 true x.points)) (m, st) = pure (.plain .done,
      (if ¬ m.passed 0 then { m.name (some 0) x.points with passed := update m.passed 0 True } else m), pass st i) := by
  simp only [host, acts, front, parties, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa, h, by simp⟩]; simp [pass, put]
theorem host_go (cp : 1 ≤ cap) (g : G.Dg) : Leaves (fun r => ∃ h, r = (.plain .done, x.going g, go (join (join x.first 1) 2) h))
    (host W cap a s hid (.inr (.go g)) (x.offered g, join (join x.first 1) 2)) := by
  have o : (x.offered g).offers g = some x.offer := by simp only [offered, Mem.offer, update_self]
  have b : (join (join x.first 1) 2).batches[x.offer.b]? = some ⟨oneBatch, false, false, false⟩ := rfl
  simp only [host, acts, front, parties, memory, Protocol.host, o, b]
  rw [if_pos ⟨trivial, by simp [oneBatch], fun j _ n => by fin_cases j <;> simp_all [join, put, offer], cp, fun _ _ => by simp [offer]⟩,
    bind_assoc]
  exact leaves_bind (leaves_all (fun _ => trivial) _) fun h _ => ⟨h, rfl⟩
theorem host_offer (st : St ρ) : Leaves (fun r => ∃ g, r = (.digest g, x.offered g, st))
    (host W cap a s hid (.inr (.offer x.offer)) (joined (joined x.named), st)) := by
  simp only [host, acts, front]
  rw [if_neg (by simp [joined, named, fixed])]
  exact fun g => ⟨g, rfl⟩
/-- A start that the rules take calls `H'` on the name of the run, and sends the message of the first view. -/
theorem host_start (l : 1 ≤ G.most) (m : G.Mem ρ) {st st' : St ρ} {i : Fin 3} (T)
    (h : ∀ hash, memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ {0} cap hash a s (.start i x.request) st = pure (Protocol.Answer.done, st')) :
    Leaves (fun r => ∃ g runs, r.2 (.name (m.naming x.request)) = some g ∧ (∀ v, T (.name (m.naming x.request)) = some v → g = v) ∧
      r.1 = (.sent (speech a.2 (image a.2 s) ⟨Wire.value a.2 s st'.values, m.named⟩ (hid.mix {0} m.streams) (m.first x.request g) i),
        { m with runs := runs }, st'))
    ((host W cap a s hid (.inr (.start i x.request)) (m, st)).serve (keeps G.uniform) T) := by
  simp only [host, acts, front, parties, h]
  rw [if_pos ⟨l, l, by simp [request]⟩]
  simp only [pure_bind, Bool.false_eq_true, false_and, if_false, serve_seq, serve_call, keeps]
  split
  · rename_i v e
    exact ⟨v, _, e, fun _ e' => Option.some.inj (e.symm.trans e'), rfl⟩
  · rename_i e
    exact fun v => ⟨v, _, (update_self (Hash.name (m.naming x.request)) (some v) T :), fun _ e' => by simp [e] at e', rfl⟩
theorem rules_one (h : Held ρ) (hash) : memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ {0} cap hash a s
    (.start 1 x.request) (x.ready h) = pure (.done, x.start (x.ready h) 1) := by
  simp only [memory]
  rw [if_pos ⟨by simp, x.mayStart (by simp [ready, pass, put, Local.verdict, oneBatch])
    (by simp [ready, pass, put, Local.verdict, oneBatch, partsOf, newOf]) rfl
    (fun _ => by simp [ready, pass, go, join, first, put, Local.verdict]) (by simp)⟩]
  refine if_neg fun e => ?_
  simpa [ready, pass, go, join, first, put, Local.verdict, State.start] using e 2 (mem_univ _) (by simp)
/-- The last state: both have started, and the attempt has settled on the message. -/
def last (h : Held ρ) : St ρ :=
  { x.start (x.start (x.ready h) 1) 2 with settled := update (fun _ => none) (0, 0) (some x.msg), signed := [x.msg] }
theorem rules_two (h : Held ρ) (hash) : memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ {0} cap hash a s
    (.start 2 x.request) (x.start (x.ready h) 1) = pure (.done, x.last h) := by
  simp only [memory]
  rw [if_pos ⟨by simp, x.mayStart (by simp [start, ready, pass, put, Local.verdict, oneBatch])
    (by simp [start, ready, pass, put, Local.verdict, oneBatch, partsOf, newOf]) rfl (by simp) (by simp)⟩]
  refine (if_pos fun j _ n => ?_).trans ?_
  · fin_cases j <;> simp_all [start, put]
  · simp only [Protocol.settle, request, List.foldlM_cons, List.foldlM_nil]
    rw [if_pos (show (x.start (x.ready h) 1).settled (0, 0) = none from rfl)]; rfl
end Choices

/-! ## What the run shows -/

section Top
variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {a : Fin G.most} {k : Fin (6 * 256)} {i : Fin 4}
/-- At Top the honest code of the corrupt holder reads only its named points and known pads. -/
theorem speech_corrupt (V : G.Valid) (c : ({0} : Finset G.H) ⊆ G.plus.1) (hid : G.Streams) :
    (speech A t₀ d (hid.mix {0} t) u 0).1 a (Choices.top k i) = (message A t₀ (d.named 0) t u 0).1 a (Choices.top k i) := by
  have e : d.at (some 0) = d.named 0 := funext fun _ => funext fun _ =>
    SeedEngine.Points.fill_mem (V.zero _) _ _ (c (mem_singleton_self _))
  simp only [speech, e, message, padding, Streams.mix]
  rw [sum_congr rfl fun l _ => by rw [if_neg fun h => h 0 (Sym2.mem_mk_left ..) (mem_singleton_self _)]]; rfl
/-- If all three send Top on one view, the messages sum to the value of the wire. -/
theorem sum_top (V : G.Valid) (all : u.senders t₀ a (Choices.top k i) = univ) :
    ∑ j, (speech A t₀ d t u j).1 a (Choices.top k i) = d.val .two (.top (u.seen a).name k i) := by
  have l : Lies (Choices.top (G := G) k i).pts 1 (termAt A d t u a (Choices.top k i)) := by
    simp only [Lies, termAt, Seen.term, Seen.cross, Seen.line, Hand.masked, zero_add, sub_zero]
    exact lies_wire V d t _ .two _
  have h := heard_eq (t₀ := t₀) l (by rw [all]; simp)
  rw [heard, all] at h
  rw [h]; simp only [termAt, Seen.term, Seen.cross, Seen.line, Hand.masked, zero_add, sub_zero]
  exact V.bits _
end Top

namespace Choices
variable (x : Choices G ρ) (W : World) {cap : ℕ} (a : Rho × Mat) (s : Pair)
theorem all_send (V : G.Valid) (t₀ : Vec 6 Fq) (m : G.Mem ρ) (g : G.Dg) (k i) :
    (m.first x.request g).senders t₀ 0 (top k i) = univ := by
  rw [Sight.senders, if_pos ⟨rfl, Nat.one_pos, fun _ h => by simp [Mem.first] at h⟩]
  exact univ_subset_iff.1 ((V.tops univ {0, 1} k (subset_univ _) (by simp) (by simp)).2 rfl)
/-- **The run reaches Top.** Whatever the streams, the draws and the oracle give, both honest holders send Top. Their messages and
that of the corrupt holder sum to the bits of the high part `w₁` of the attempt, and the message is marked as signed. -/
theorem play_top (V : G.Valid) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) (hid : G.Streams) :
    Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        y.2.2.signed = [x.msg] ∧ y.2.2.given = [])
      (ends ρ W {0} cap a s hid (x.play W ⟨0, l⟩ (a, image a.2 s))) := by
  refine leaves_bind (k := fun r => pure r.1) (?_ : Goes _ _ _ _ _ _) fun _ h => h
  refine .plain (x.host_fix ..) (.plain rfl (.plain (s' := (x.named, x.first)) rfl (.plain (host_join W cap a s hid _ (by simp) rfl rfl)
    (.plain (host_join W cap a s hid _ (by simp) rfl (by simp [join, put]; rfl)) ?_))))
  refine .step (leaves_served (x.host_offer W cap a s hid _) _ _) ?_
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine .step (leaves_served (x.host_go W cap a s hid cp g) _ _) ?_
  rintro ⟨_, T⟩ ⟨h, rfl⟩
  refine .plain (x.host_pass W cap a s hid _ (by simp) rfl (by simp [go, join, put])) ?_
  rw [if_pos (show ¬ (x.going g).passed 0 from id)]
  refine .plain (x.host_pass W cap a s hid _ (by simp) rfl (by simp [pass, go, join, put])) ?_
  rw [if_neg (not_not.2 (by simp))]
  refine .step (x.host_start W cap a s hid l (x.passed g) T (x.rules_one W cap a s h)) ?_
  rintro ⟨_, T⟩ ⟨g₀, runs, e, -, rfl⟩
  refine .step (x.host_start W cap a s hid l _ T (x.rules_two W cap a s h)) ?_
  rintro ⟨_, T'⟩ ⟨_, runs', e', same, rfl⟩
  obtain rfl := (same _ e).symm
  refine .step (P' := fun r => r.1 = (g₀, { x.passed g with runs := runs' }, x.last h)) ?_ ?_
  · simp only [acts, front, serve_map, serve_call, keeps]
    rw [show T' (.name ((x.passed g).naming x.request)) = some g₀ from e']; rfl
  rintro ⟨_, _⟩ rfl
  refine ⟨congrArg some (funext fun k => funext fun i => ?_), rfl, rfl⟩
  have := sum_top (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := hid.mix {0} (x.passed g).streams)
    (a := ⟨0, l⟩) V (x.all_send V (image a.2 s) (x.passed g) g₀ k i)
  rw [Fin.sum_univ_three, speech_corrupt V c, add_assoc, add_comm] at this
  exact this
/-- The same in the game: with chance one the program gives a sum, its message is marked as signed, and no pair is released. -/
theorem play_signs (V : G.Valid) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) :
    Leaves (fun y => y.1 ≠ none ∧ y.2 = ([x.msg], [])) (G.onShares ρ W {0} cap a s (x.play W ⟨0, l⟩ (a, image a.2 s))) := by
  rw [onShares_eq]
  exact fun hid => leaves_bind (k := fun y => pure _) (x.play_top W a s V c l cp hid) fun y h =>
    ⟨by simp [h.1], Prod.ext h.2.1 h.2.2⟩
end Choices
end ExactSeeds.Shares.Witness
