import Refine.GyreHelped.Witness.Paths
import Refine.GyreHelped.Witness.Sums
/-! # An honest coordinator in the game on the code

It asks for one hand-off, sends the requests of the three rounds to each signer, takes the steps of `Session` on the replies, and
calls `G` at the sum of each lock. The steps below follow the signers and the tables through these asks. -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
attribute [-simp] List.ofFn_succ

/-- The programs of a forger. -/
abbrev Pc (N : ℕ) := Prog (W.Q ⊕ Ask N) (Two W.R Ask.Reply)
def ask {N : ℕ} (x : Ask N) : Pc N x.Reply := call (R := Two W.R Ask.Reply) (Sum.inr x)
variable {P : Setting}
/-- A step of the session on all replies, and then `k` on its request and its new state. -/
def onReplies (l : List (Except Abort Bytes)) (step : List Bytes → Except Abort Bytes × Session P)
    (k : Bytes → Session P → Pc P.N (Except Abort Bytes)) : Pc P.N (Except Abort Bytes) :=
  match l.mapM id with
  | .error e => pure (.error e)
  | .ok r => match step r with
    | (.ok b, x) => k b x
    | (.error e, _) => pure (.error e)
/-- The oracles `O` with the values `G` that the calls at the locks `g` gave, under the digest `d`. -/
def unlocked (O : Oracles) (d : Bytes) (g : Fin P.N → F11) (G : List (Fin P.N × (Fin 640 → Fq))) : Oracles :=
  { O with values := fun l p c =>
      match G.find? fun x => l = label "lock" ∧ p = [d, le 4 x.1, three (ofFn (coords (g x.1)))] with
      | some x => (ofFn x.2).getD c 0
      | none => O.values l p c }
/-- The three rounds and the signature, from a session after its hand-off, the first of the game. -/
def rounds (O : Oracles) (x : Session P) (msg : Bytes) : Pc P.N (Except Abort Bytes) := do
  let one ← x.a.S.mapM fun j => ask (.round1 j msg (request1 (x.a.id, msg)))
  onReplies one (x.roundTwo O) fun b x => do
  let two ← x.a.S.mapM fun j => ask (.round2 j b)
  onReplies two (x.roundThree O) fun b x => do
  let three ← x.a.S.mapM fun j => ask (.round3 j b)
  match three.mapM id >>= fun l => (l, ·) <$> x.locks l with
  | .error e => pure (.error e)
  | .ok (l, y) => do
    let G ← x.a.S.mapM fun i => ask (.oracle (0, msg, x.e.getD 0, x.psi.getD 0) i (y.2 i))
    pure (x.finish (unlocked O x.chain y.2 (x.a.S.zip G)) l)
/-- The coordinator: a hand-off to `S` after the opened value `D`, with its own share `own`, and then the rounds on `msg`. -/
def lead (O : Oracles) (P : Setting) (id : Name) (S : List (Fin P.N)) (D : Vec 6 Fq) (own : Share P.N) (msg : Bytes) :
    Pc P.N (Except Abort Bytes) := do
  let _ ← ask (.handoff id D S 0 own)
  rounds O ⟨⟨id, S, fun k => ((D k).val % 1024 : ℕ), own⟩, P.mu msg, firstLink O id msg, none, none⟩ msg

theorem serve_ask {σ : Type} (host : (x : W.Q ⊕ Ask P.N) → σ → Pg (Two W.R Ask.Reply x × σ)) (x : Ask P.N) (st : σ) :
    (ask x).serve host st = host (.inr x) st := serve_call host (.inr x) st

/-! ## Tables only grow -/
def Extends {K Γ : Type} (t t' : K → Option Γ) : Prop := ∀ k v, t k = some v → t' k = some v
structure Grows (st st' : State P.N) : Prop where
  one : Extends st.pairs1 st'.pairs1
  two : Extends st.pairs2 st'.pairs2
  three : Extends st.pairs3 st'.pairs3
  table : Extends st.table st'.table
theorem Extends.refl {K Γ : Type} (t : K → Option Γ) : Extends t t := fun _ _ h => h
theorem Grows.refl (st : State P.N) : Grows st st := ⟨.refl _, .refl _, .refl _, .refl _⟩
theorem Grows.trans {a b c : State P.N} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨fun k v e => h'.one k v (h.one k v e), fun k v e => h'.two k v (h.two k v e), fun k v e => h'.three k v (h.three k v e),
    fun k v e => h'.table k v (h.table k v e)⟩
theorem draw_all {K Γ : Type} [Fintype Γ] [Nonempty Γ] (tab : K → Option Γ) (k : K) :
    All (fun r => r.2 k = some r.1 ∧ Extends tab r.2) (drawAt tab k) := by
  unfold drawAt
  split
  · exact .pure ⟨‹_›, .refl _⟩
  · rename_i e
    refine All.then fun v => .pure ⟨by simp only [update_self], fun k' w h => ?_⟩
    have : k' ≠ k := fun t => by rw [t, e] at h; cases h
    simpa only [update_of_ne this] using h

/-- One ask at each holder of a list. -/
theorem All.each {α : Type} (host : (x : W.Q ⊕ Ask P.N) → State P.N → Pg (Two W.R Ask.Reply x × State P.N)) (f : Fin P.N → Pc P.N α)
    {I : List (Fin P.N) → State P.N → Prop} {Good : Fin P.N → α → State P.N → Prop}
    (mono : ∀ j a st st', Good j a st → Grows st st' → Good j a st')
    (step : ∀ j T st, I (j :: T) st → All (fun r => I T r.2 ∧ Good j r.1 r.2 ∧ Grows st r.2) ((f j).serve host st)) :
    ∀ T st, I T st → All (fun r => I [] r.2 ∧ List.Forall₂ (Good · · r.2) T r.1 ∧ Grows st r.2) ((T.mapM f).serve host st)
  | [], st, h => .pure ⟨h, .nil, .refl _⟩
  | j :: T, st, h => by
    rw [List.mapM_cons, serve_seq]
    refine (step j T st h).bind fun r ⟨h1, h2, h3⟩ => ?_
    rw [serve_seq]
    exact (All.each host f mono step T r.2 h1).bind fun r' ⟨k1, k2, k3⟩ => .pure ⟨k1, .cons (mono _ _ _ _ h2 k3) k2, h3.trans k3⟩
theorem replies_ok {N : ℕ} {S : List (Fin N)} {l : List (Except Abort Bytes)} {w : Fin N → Bytes}
    (h : List.Forall₂ (fun j a => a = .ok (w j)) S l) : l.mapM id = .ok (S.map w) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons, ih, h]; rfl

variable {O : Oracles} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes} {p : gyre_helped.key.Public}

theorem turn_reply {τ : Type} {st : State P.N} {j} {f} {known : Option τ} {prepare : τ → Pg (Oracles × State P.N)} {k}
    {step : Oracles → Except Abort Bytes × Signer P} {Q : Oracles → State P.N → Prop} (hf : Runs O f step)
    (hk : known = some k) (hs : ∃ w, (step O).1 = .ok w) (hp : All (fun r => r.1.digest = O.digest ∧ Q r.1 r.2) (prepare k)) :
    All (fun r => ∃ O' st' x, O'.digest = O.digest ∧ Q O' st' ∧ r.1 = (step O').1 ∧
      r.2 = { st' with signer := update st'.signer j x } ∧ IsSigner O x (step O').2) (turn O P ∅ st j f known prepare) := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf O rfl
  obtain ⟨w, he⟩ := hs
  subst hk
  simp only [turn, if_neg (notMem_empty j), h1, Option.map_some, h2, he]
  refine hp.bind ?_
  rintro ⟨O', st'⟩ ⟨e1, e2⟩
  obtain ⟨r, x, h1, h2, h3⟩ := hf O' e1
  simp only [h1, Option.bind_some, h2]
  exact .pure ⟨O', st', x, e1, e2, rfl, rfl, h3⟩

variable (O) (y : Fin P.N → HolderKey P) (id : Name) (S : List (Fin P.N)) (d : Vec 6 Fq) (sh : Fin P.N → Share P.N)
/-- No call has failed, each signer of `S` has answered up to the stage `t`, and those in `live` hold the attempt at that stage. -/
def Stand (t : Fin P.N → Stage) (live : Fin P.N → Prop) (st : State P.N) : Prop :=
  st.failed = false ∧ ∃ r, st.logs = [r] ∧ r.id = id ∧ r.S = S ∧ ∀ j ∈ S, r.msg j = (t j).msg ∧ r.e j = (t j).reply ∧
    (live j → IsSigner O (st.signer j) ⟨y j, [], [(⟨id, S, d, sh j⟩, t j)], 0⟩)
variable {O y id S d sh}
theorem Stand.congr {t t' live live' st} (h : Stand O y id S d sh t live st) (e : ∀ j ∈ S, t' j = t j) (l : ∀ j ∈ S, live' j → live j) :
    Stand O y id S d sh t' live' st := by
  obtain ⟨h0, r, h1, h2, h3, h4⟩ := h
  exact ⟨h0, r, h1, h2, h3, fun j hj => by rw [e j hj]; exact ⟨(h4 j hj).1, (h4 j hj).2.1, fun c => (h4 j hj).2.2 (l j hj c)⟩⟩
theorem pad_none (z : HolderKey P) (b : Bytes) : z.pad O (S.filter (· ∈ (∅ : Finset (Fin P.N)))) b = 0 := by
  funext c; simp [HolderKey.pad]
theorem links_of {O' : Oracles} (e : O'.digest = O.digest) : firstLink O' = firstLink O ∧ nextLink O' = nextLink O :=
  ⟨by funext n m; simp only [firstLink, e], by funext n m; simp only [nextLink, e]⟩

variable [Wide] (hp : IsPublic p P) (hy : ∀ j, (y j).me = j ∧ (y j).holder = key j) {j : Fin P.N} (hj : j ∈ S) {t live} {st : State P.N}
  (h : Stand O y id S d sh t live st) (hl : live j)
include hp hy hj h hl

theorem first_step {msg} (hm : Small (request1 (id, msg))) (ht : t j = .held) :
    All (fun r => Stand O y id S d sh (update t j (.first msg)) live r.2 ∧ (∃ u, r.2.pairs1 (0, msg) = some u ∧
        r.1 = .ok (wire (ofFn (send1 (sh j) (padsOf S.toFinset u j))))) ∧ Grows st r.2)
      ((ask (.round1 j msg (request1 (id, msg)))).serve (Host O P p ∅ K key) st) := by
  obtain ⟨h0, r, hr, rfl, rfl, h4⟩ := h
  have hx := (h4 j hj).2.2 hl
  rw [ht] at hx
  obtain ⟨me, hk⟩ := hy j
  have e1 : read request1 (request1 (r.id, msg)) = some (r.id, msg) := read_enc fun _ e => request1_inj e
  have hm' : Small msg := by simp only [Small, request1, List.length_append] at hm ⊢; omega
  have at0 : (⟨y j, [], [(⟨r.id, r.S, d, sh j⟩, .held)], 0⟩ : Signer P).place r.id = 0 := place0 (a := ⟨r.id, r.S, d, sh j⟩)
  have ok := fun O' => round1_ok (s := ⟨y j, [], [(⟨r.id, r.S, d, sh j⟩, .held)], 0⟩) (a := ⟨r.id, r.S, d, sh j⟩) e1 (by rw [at0]; rfl) O'
  rw [serve_ask]
  simp only [Host, holders]
  refine (turn_reply (k := (r.id, r)) (Q := fun O' s => ∃ u tab, tab (0, msg) = some u ∧ Extends st.pairs1 tab ∧
      O' = during O ∅ j (key j) (firstLink O r.id msg) (fun a b => ofFn (u a b)) 0 0 ∧
      s = { st with logs := [{ r with msg := update r.msg j (some msg) }], pairs1 := tab }) (runs_one hp hx hm hm')
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hr, placeOf0]; rfl) ⟨_, by rw [ok]⟩ ?_).mono ?_
  · simp only [hr, placeOf0]
    exact (draw_all _ _).bind fun ⟨u, tab⟩ ⟨a, b⟩ => .pure ⟨rfl, u, tab, a, b, rfl, rfl⟩
  · rintro ⟨v, s⟩ ⟨O', st', x, e, ⟨u, tab, a, b, eO, es⟩, ev, es', hx'⟩
    dsimp only at ev es' ⊢
    subst es es'
    rw [ev]
    rw [ok, at0] at hx'
    refine ⟨⟨h0, _, rfl, rfl, rfl, fun i hi => ?_⟩, ⟨u, a, ?_⟩, b, .refl _, .refl _, .refl _⟩
    · by_cases c : i = j
      · subst c; simp only [update_self]; exact ⟨rfl, (h4 i hi).2.1.trans (by rw [ht]; rfl), fun _ => hx'⟩
      · simp only [update_of_ne c]; exact h4 i hi
    · have := pad_one (O := O) (C := ∅) (y := y j) (d := firstLink O r.id msg) (g := 0) (G := 0) (S := r.S) (me.symm ▸ hj) (notMem_empty _) u
      rw [pad_none, me, hk, sdiff_empty] at this
      simp only [ok, (links_of e).1]
      simp only [eO, this]
      exact congrArg (fun z => Except.ok (wire (ofFn (send1 _ z)))) (add_zero _)

theorem second_step {msg} (e : Fin 308 → Fq) (ht : t j = .first msg) :
    All (fun r => Stand O y id S d sh (update t j (.second msg e)) live r.2 ∧ (∃ u, r.2.pairs2 (0, msg, e) = some u ∧
        let o := send2 S.toFinset j (sh j) (y j).share P.a.2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d e))
          (padsOf S.toFinset u j)
        r.1 = .ok (wire (ofFn o.1 ++ ofFn o.2))) ∧ Grows st r.2)
      ((ask (.round2 j (request2 (id, e)))).serve (Host O P p ∅ K key) st) := by
  obtain ⟨h0, r, hr, rfl, rfl, h4⟩ := h
  have hx := (h4 j hj).2.2 hl
  have m1 := (h4 j hj).1
  rw [ht] at hx m1
  obtain ⟨me, hk⟩ := hy j
  have e1 : read request2 (request2 (r.id, e)) = some (r.id, e) := read_enc fun _ e => request2_inj e
  have sm : Small (request2 (r.id, e)) := by simp [Small, request2, Name.bytes_length, wire_length]
  have at0 : (⟨y j, [], [(⟨r.id, r.S, d, sh j⟩, .first msg)], 0⟩ : Signer P).place r.id = 0 := place0 (a := ⟨r.id, r.S, d, sh j⟩)
  have ok := fun O' => round2_ok (s := ⟨y j, [], [(⟨r.id, r.S, d, sh j⟩, .first msg)], 0⟩) (a := ⟨r.id, r.S, d, sh j⟩) e1
    (by rw [at0]; rfl) O'
  rw [serve_ask]
  simp only [Host, holders]
  refine (turn_reply (k := (r.id, e, r, msg)) (Q := fun O' s => ∃ u tab, tab (0, msg, e) = some u ∧ Extends st.pairs2 tab ∧
      O' = during O ∅ j (key j) (nextLink O (firstLink O r.id msg) (ofFn e)) (fun a b => ofFn (u a b).1 ++ ofFn (u a b).2) 0 0 ∧
      s = { st with logs := [{ r with e := update r.e j (some e) }], pairs2 := tab }) (runs_two hp hx sm)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hr, placeOf0, List.getElem?_cons_zero, m1]; rfl) ⟨_, by rw [ok]⟩ ?_).mono ?_
  · simp only [hr, placeOf0]
    exact (draw_all _ _).bind fun ⟨u, tab⟩ ⟨a, b⟩ => .pure ⟨rfl, u, tab, a, b, rfl, rfl⟩
  · rintro ⟨v, s⟩ ⟨O', st', x, e', ⟨u, tab, a, b, eO, es⟩, ev, es', hx'⟩
    dsimp only at ev es' ⊢
    subst es es'
    rw [ev]
    rw [ok, at0] at hx'
    refine ⟨⟨h0, _, rfl, rfl, rfl, fun i hi => ?_⟩, ⟨u, a, ?_⟩, .refl _, b, .refl _, .refl _⟩
    · by_cases c : i = j
      · subst c; simp only [update_self]; exact ⟨m1, rfl, fun _ => hx'⟩
      · simp only [update_of_ne c]; exact h4 i hi
    · have := pad_two (O := O) (C := ∅) (y := y j) (d := nextLink O (firstLink O r.id msg) (ofFn e)) (g := 0) (G := 0) (S := r.S)
        (me.symm ▸ hj) (notMem_empty _) u
      simp only [pad_none, me, hk, sdiff_empty] at this
      simp only [ok, (links_of e').1, (links_of e').2]
      simp only [eO, this, me]
      exact congrArg (fun z => let o := send2 _ _ _ _ _ _ z; Except.ok (wire (ofFn o.1 ++ ofFn o.2))) (add_zero _)

theorem third_step {msg e} (v : Vec 5 Fq × Vec 6 Fq) (ht : t j = .second msg e)
    (pass : Passes d P.t (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d e)) (Layer.highOfPacked d e, v)) :
    All (fun r => Stand O y id S d sh t (fun i => live i ∧ i ≠ j) r.2 ∧ (∃ u g G, r.2.pairs3 (0, msg, e, v) = some u ∧
        r.2.table ((0, msg, e, v), j, g) = some G ∧ r.1 = .ok (wire (Third.flat S (send3 S.toFinset j (sh j) (y j).share (y j).K g G
          (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d e)) P.t (pack (e, v)) (padsOf S.toFinset u j))))) ∧ Grows st r.2)
      ((ask (.round3 j (request3 (id, v)))).serve (Host O P p ∅ K key) st) := by
  obtain ⟨psi, psi'⟩ := v
  obtain ⟨h0, r, hr, rfl, rfl, h4⟩ := h
  have hx := (h4 j hj).2.2 hl
  have m1 := (h4 j hj).1
  have m2 := (h4 j hj).2.1
  rw [ht] at hx m1 m2
  obtain ⟨me, hk⟩ := hy j
  have e1 : read request3 (request3 (r.id, psi, psi')) = some (r.id, psi, psi') := read_enc fun _ e => request3_inj e
  have sm : Small (request3 (r.id, psi, psi')) := by simp [Small, request3, Name.bytes_length, wire_length]
  have at0 : (⟨y j, [], [(⟨r.id, r.S, d, sh j⟩, .second msg e)], 0⟩ : Signer P).place r.id = 0 := place0 (a := ⟨r.id, r.S, d, sh j⟩)
  have ok := fun O' => round3_ok (s := ⟨y j, [], [(⟨r.id, r.S, d, sh j⟩, .second msg e)], 0⟩) (a := ⟨r.id, r.S, d, sh j⟩) e1
    (by rw [at0]; rfl) O'
  simp only [if_pos pass] at ok
  rw [serve_ask]
  simp only [Host, holders]
  refine (turn_reply (k := (r.id, (psi, psi'), r, msg, e)) (Q := fun O' s => ∃ u g G tab table, tab (0, msg, e, psi, psi') = some u ∧
      Extends st.pairs3 tab ∧ table ((0, msg, e, psi, psi'), j, g) = some G ∧ Extends st.table table ∧
      O' = during O ∅ j (key j) (nextLink O (nextLink O (firstLink O r.id msg) (ofFn e)) (ofFn psi ++ ofFn psi'))
        (fun a b => Third.flat r.S (u a b)) g G ∧ s = { st with pairs3 := tab, table := table }) (runs_three hp hx sm)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hr, placeOf0, List.getElem?_cons_zero, m1, m2]; rfl) ⟨_, by rw [ok]⟩ ?_).mono ?_
  · simp only [hr, placeOf0]
    exact All.then fun g => (draw_all _ _).bind fun ⟨G, table⟩ ⟨a', b'⟩ => (draw_all _ _).bind fun ⟨u, tab⟩ ⟨a, b⟩ =>
      .pure ⟨rfl, u, g, G, tab, table, a, b, a', b', rfl, by simp only [hr]⟩
  · rintro ⟨v, s⟩ ⟨O', st', x, e', ⟨u, g, G, tab, table, a, b, a', b', eO, es⟩, ev, es', -⟩
    dsimp only at ev es' ⊢
    subst es es'
    rw [ev]
    refine ⟨⟨h0, r, hr, rfl, rfl, fun i hi => ⟨(h4 i hi).1, (h4 i hi).2.1, fun c => ?_⟩⟩, ⟨u, g, G, a, a', ?_⟩, .refl _, .refl _, b, b'⟩
    · simp only [update_of_ne c.2]; exact (h4 i hi).2.2 c.1
    · have eO' := eO.trans (show _ = during O ∅ (y j).me (y j).holder _ _ g G by rw [me, hk])
      simp only [ok, (links_of e').1, (links_of e').2]
      simp only [eO', during_seed, during_lock, send3]
      rw [pad_three (me.symm ▸ hj) (notMem_empty _), pad_none, sdiff_empty, me]
      exact congrArg (fun z => Except.ok (wire (Third.flat _ z))) (by rw [show Third.of r.S 0 = 0 from third_of_zero, add_zero])
end Refine.GyreHelped.Witness
