import Refine.GyreHelpedBatch.Statement.Play.Oracle
import Refine.GyreHelpedBatch.Proof.Play.Draws
/-! # What the reduction asks for each request -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Lazy (Cost)
variable {c : Scene} {α β : Type} {w : Move c.p lock → ℕ} {ρ A C G : ℕ}

/-- Weights on moves, and one weight for each read. -/
abbrev weigh (w : Move c.p lock → ℕ) (ρ : ℕ) : Call c → ℕ := Sum.elim w fun _ => ρ
theorem cost_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (h : Cost (fun x => (o x).toNat) p m) : p.Calls o m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => obtain ⟨b, hb, -, h⟩ := h; exact fun x => (ih x (h x)).mono (Nat.sub_le ..)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem cost_quiet {p : Moves c α} {m : ℕ} (h0 : Cost Z0 p 0) (hq : p.Calls loud 0) (hm : p.Calls (fun _ => true) m)
    (hA : ∀ mv, loud mv = false → w mv ≤ A) : Cost w p (m * A) := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => obtain ⟨b, hb, hs, h⟩ := h0; obtain rfl : b = 0 := by omega
                   exact ⟨0, Nat.zero_le _, hs, fun x => ih x (h x) (hq x) (hm x)⟩
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have : 1 ≤ m := hm.1; omega⟩
    have e : loud x = false := by have := hq.1; cases h : loud x <;> simp_all
    have := hA x e
    exact ⟨by nlinarith, fun r => (ih r (m := m) (h0.2 r) (by simpa [e] using hq.2 r) (hm.2 r)).mono (by rw [Nat.add_mul]; omega)⟩
theorem cost_moves {p : Moves c α} {m : ℕ} (h : Cost w p m) : Cost (weigh w ρ) (moves p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x)⟩
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem cost_play (mv : Move c.p lock) {m : ℕ} (h : w mv ≤ m) : Cost (weigh w ρ) (play mv) m := .call _ h
theorem cost_look (z) : Cost (weigh w ρ) (look (c := c) z) ρ := .call _ le_rfl
theorem cost_keep (r z) : Cost (weigh w ρ) (keep (c := c) r z) ρ := .call _ le_rfl
theorem cost_fetch (r : Run c.p) (l) {m : ℕ} (h : l.length ≤ m) : Cost (weigh w ρ) (fetch r l) (m * ρ) := by
  refine Cost.mono (n := l.length * ρ) ?_ (Nat.mul_le_mul_right _ h)
  clear h
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine Cost.mono (n := ρ + l.length * ρ) (Cost.bind ?_ fun _ => ih.map _) (by rw [List.length_cons]; nlinarith)
    split
    · exact cost_keep ..
    · exact cost_look _
theorem cost_hashed (k : Notes c) (z) : Cost (weigh w ρ) (hashed k z) ρ := (cost_look _).bind (m := 0) fun _ => trivial
theorem cost_then {p : Steps c α} {f : α → Steps c β} {a b m : ℕ} (h : Cost (weigh w ρ) p a) (hf : ∀ x, Cost (weigh w ρ) (f x) b)
    (e : a + b ≤ m) : Cost (weigh w ρ) (p >>= f) m := (h.bind hf).mono e
theorem flat_le {γ δ : Type} {l : List γ} {f : γ → List δ} {a b : ℕ} (hl : l.length ≤ a) (hf : ∀ x, (f x).length ≤ b) :
    (l.flatMap f).length ≤ a * b := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ hl)
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := hf x; have := ih (by simp at hl; omega); nlinarith
theorem peers_le (P : Fin c.M → Bool) : ((List.finRange c.M).filter P).length ≤ 128 :=
  (List.length_filter_le _ _).trans (by simpa using c.valid.2.2.1.2)
variable (key : Keys c) (n : ℕ) (e : Entry c) (k : Notes c) (b : Bytes) (hA : ∀ mv, loud mv = false → w mv ≤ A)
theorem bought_le : (bought key e).length ≤ 2 * (3 * (128 * 2)) :=
  flat_le (by simp) fun _ => flat_le (by simp) fun _ => flat_le (peers_le _) fun _ => by simp
include hA
theorem cost_hear : Cost (weigh w ρ) (hear key n e k b) (2 * A + 2000 * ρ) := by
  have rest (x : Dig × Notes c) (l : List (Point × Bool)) (hl : l.length ≤ 128) (f : ((z : Point) → z.V) → Oracles) :
      Cost (weigh w ρ) (fetch e.r (bought key e ++ l) >>= fun T => (·, x.2) <$> moves (Play.hear (f T) key n e k.toBook b)) (1999 * ρ + 2 * A) :=
    (cost_fetch _ _ (by have := bought_le key e; rw [List.length_append]; omega)).bind fun _ =>
      (cost_moves (cost_quiet (hear0 ..) (hear_quiet ..) (hear_all ..) hA)).map _
  unfold hear
  dsimp only
  split_ifs <;> first
    | exact cost_then (cost_hashed ..) (fun x => rest x _ (by first | simpa using peers_le _ | simp) _) (by omega)
    | exact cost_then (a := 0) trivial (fun x => rest x _ (by first | simpa using peers_le _ | simp) _) (by omega)
theorem cost_speak : Cost (weigh w ρ) (speak key n e) (2 * A + 2000 * ρ) := by
  unfold speak
  refine cost_then (cost_fetch (m := 2000) _ _ ?_) (fun _ => cost_moves (cost_quiet (speak0 ..) (speak_quiet ..) (speak_all ..) hA)) (by omega)
  have := bought_le key e
  have := peers_le (c := c) fun a => decide (a ≠ e.j)
  rw [List.length_append]
  split <;> (try split) <;> simp only [List.length_map, List.length_nil] <;> omega
theorem cost_round (hC : ∀ x, w (.coin x) ≤ C) (ν) : Cost (weigh w ρ) (round key n e k ν b) (5 * A + C + 4000 * ρ) := by
  have send (e' : Entry c) {f : _ → Steps c (Except Abort Bytes × Notes c)} (hf : ∀ r, Cost (weigh w ρ) (f r) 0) :
      Cost (weigh w ρ) (speak key n e' >>= f) (2 * A + 2000 * ρ) := (cost_speak key n e' hA).bind hf
  have toss (e' : Entry c) : Cost w (Play.toss blank key n e') (A + C) := by
    unfold Play.toss
    split
    · exact (Cost.call _ (hA _ rfl)).bind fun _ => (Cost.call _ (hC _)).bind (m := 0) fun _ => trivial
    · trivial
  unfold round
  dsimp only
  split
  · trivial
  · split
    · trivial
    split
    · trivial
    exact cost_then (cost_hashed ..) (fun _ => (cost_play _ (hA _ rfl)).bind fun _ => send _ fun r => by split <;> trivial) (by omega)
  · refine cost_then (b := A + C + (2 * A + 2000 * ρ)) (cost_hear key n e k b hA) (fun r => ?_) (by omega)
    split
    · exact (cost_moves (toss _)).bind fun _ => send _ fun r => by split <;> trivial
    · trivial
  · trivial
  · trivial
omit hA in
theorem wide_le {γ δ : Type} {l : List γ} {S : List δ} (P : δ → Bool) (f : γ → δ → Point × Bool) (g : δ → Point × Bool) (hl : l.length ≤ 1024)
    (hS : S.length ≤ 1024) : ((l.flatMap fun x => (S.filter P).map (f x)) ++ S.map g).length ≤ 2 ^ 21 - 1 := by
  have : (l.flatMap fun x => (S.filter P).map (f x)).length ≤ 1024 * 1024 :=
    flat_le hl fun _ => by rw [List.length_map]; exact (List.length_filter_le _ _).trans hS
  rw [List.length_append, List.length_map]; omega
theorem cost_handOff : Cost (weigh w ρ) (handOff key n e k b) (A + 2 ^ 21 * ρ) := by
  unfold handOff
  dsimp only
  split
  · trivial
  · rename_i q _ _ hq
    have fits : q.Fits := by
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact x.2
    split
    · trivial
    exact cost_then (cost_hashed ..) (fun _ => (cost_fetch _ _ (wide_le _ _ _ fits.1 ((List.length_filterMap_le _ _).trans fits.2.1))).bind
      fun _ => (cost_play _ (hA _ rfl)).bind (m := 0) fun _ => trivial) (by omega)
  · trivial
variable (i : Fin c.N) (r : Run c.p) (z : Holder c)
theorem cost_take : Cost (weigh w ρ) (take key i r z k b) (A + 2 ^ 21 * ρ) := by
  have one {mv : Move c.p lock} (h : loud mv = false) {y : mv.Reply → Except Abort Bytes × Notes c} :
      Cost (weigh w ρ) (play mv >>= fun v => pure (y v)) A := (cost_play _ (hA _ h)).bind (m := 0) fun _ => trivial
  unfold take
  dsimp only
  split
  · trivial
  rename_i q _ _ _ fits _
  split
  · trivial
  split
  · trivial
  split
  · trivial
  refine cost_then (b := (2 ^ 21 - 1) * ρ + A) (cost_hashed ..) (fun _ => ?_) (by omega)
  split
  · exact (one rfl).mono (by omega)
  · refine (cost_fetch _ _ (wide_le _ _ _ fits.1.1 ((List.length_filterMap_le _ _).trans fits.1.2.2.1))).bind fun _ => ?_
    split <;> exact one rfl
omit hA in
theorem cost_linked (n msg) (l : List (List Fq)) : Cost (weigh w ρ) (linked k n msg l) ((l.length + 1) * ρ) := by
  induction l with
  | nil => exact cost_then (b := 0) (cost_hashed ..) (fun _ => trivial) (by simp)
  | cons x l ih =>
    exact cost_then ih (fun _ => (cost_hashed ..).bind (m := 0) fun _ => trivial) (by rw [List.length_cons]; nlinarith)
omit hA in
theorem cost_forward {n S msg replies mv held out goes} (h : w mv ≤ A) (hl : replies.length ≤ 2) (hS : S.length ≤ 2 ^ 20) :
    Cost (weigh w ρ) (forward key i r z k n S msg replies mv held out goes) (A + 2 ^ 21 * ρ) := by
  unfold forward
  refine (cost_play _ h).bind fun v => ?_
  split
  · refine cost_then (b := 2 ^ 20 * ρ) (cost_linked ..) (fun _ => cost_then (b := 0) (cost_fetch (m := 2 ^ 20) _ _ ?_) (fun _ => trivial) le_rfl) (by nlinarith)
    rw [List.length_map]; exact (List.length_filter_le _ _).trans hS
  · trivial
omit hA in
theorem cost_query (hC : ∀ x, w (.coin x) ≤ C) (hG : ∀ x, w (.oracle x) ≤ G) (x : Point) : Cost (weigh w ρ) (query k x) (2 * C + G + ρ) := by
  have coin (k : Notes c) (x) : Cost (weigh w ρ) (coinAt k x) (2 * C) := by
    have ite {α : Type} {P : Prop} [Decidable P] {p p' : Steps c α} {m} (h : Cost (weigh w ρ) p m) (h' : Cost (weigh w ρ) p' m) :
        Cost (weigh w ρ) (if P then p else p') m := by split <;> assumption
    unfold coinAt
    extract_lets d
    split
    swap
    · exact .pure _ _
    split
    swap
    · exact .pure _ _
    refine ite (.pure _ _) ?_
    extract_lets k' rid K coin
    split
    swap
    · exact .pure _ _
    refine ite (((cost_play _ (hC _)).map _).mono (by omega)) ?_
    split
    swap
    · exact .pure _ _
    exact ite (.pure _ _) (cost_then (b := C) (cost_play _ (hC _)) (fun _ => ite ((cost_play _ (hC _)).map _) (.pure _ _)) (by omega))
  rcases x with x | x | x
  · exact (cost_hashed ..).mono (by omega)
  · exact ((cost_look _).map _).mono (by omega)
  · simp only [query]
    split
    · exact cost_then (cost_play _ (hG _)) (fun _ => (cost_look _).map _) (by omega)
    · exact cost_then (coin ..) (fun _ => (cost_look _).map _) (by omega)
omit hA in
theorem cost_party {γ : Type} {x : Option γ} {fits room} {f : γ → Steps c _} {m} (h : ∀ y ∈ x, Cost (weigh w ρ) (f y) m) :
    Cost (weigh w ρ) (toParty k x fits room f) m := by
  unfold toParty
  split
  · split
    · trivial
    split
    exacts [h _ rfl, trivial]
  · trivial
/-- The attempts in the notes name at most 1,024 signers. -/
def Short (k : Notes c) : Prop := ∀ i r, ∀ z ∈ k.signers i r, ∀ h ∈ z.held, h.2.1.length ≤ 1024
/-- The weight of the moves and reads of one request. -/
def price (w : Move c.p lock → ℕ) (ρ A C G S : ℕ) : Query c → ℕ
  | .inr _ => 2 * C + G + ρ
  | .inl ⟨.model mv, _⟩ => w mv.1
  | .inl ⟨.start j r t, _⟩ => w (.start j r (c.size t)) + ρ
  | .inl ⟨.enrol .., _⟩ => S
  | .inl ⟨.round .., _⟩ => 5 * A + C + 2 ^ 21 * ρ
  | _ => A + 2 ^ 21 * ρ
theorem cost_shim {S : ℕ} (hC : ∀ x, w (.coin x) ≤ C) (hG : ∀ x, w (.oracle x) ≤ G) (hS : ∀ j r t, w (.start j r t) ≤ S)
    (h3 : ∀ a j u v, w (.round3 a j u v) ≤ A) (short : ρ = 0 ∨ Short k) (q : Query c) :
    Cost (weigh w ρ) (shim key q k) (price w ρ A C G S q) := by
  have fwd {i r z n S' msg replies mv held out goes} (hz : k.signers i r = some z) {p : ℕ} {y st} (hp : z.held[p]? = some (y, S', st))
      (h : w mv ≤ A) (hl : List.length replies ≤ 2) :
      Cost (weigh w ρ) (forward key i r z k n S' msg replies mv held out goes) (A + 2 ^ 21 * ρ) := by
    rcases short with rfl | short
    · unfold forward
      refine (cost_play _ h).bind fun v => ?_
      split
      · exact cost_then (b := 0) (cost_linked ..) (fun _ => cost_then (b := 0) (cost_fetch _ _ le_rfl) (fun _ => trivial) (by simp)) (by simp)
      · trivial
    · exact cost_forward key k i r z h hl ((short i r z hz _ (List.mem_of_getElem? hp)).trans (by norm_num))
  rcases q with ⟨a, ha⟩ | x
  swap
  · exact cost_query k hC hG x
  cases a with
  | model mv =>
    refine Cost.map (cost_moves ?_) _
    obtain ⟨mv, free⟩ := mv
    cases mv <;> first | exact free.elim | exact (Cost.call _ le_rfl).bind (m := 0) fun _ => trivial
  | start j r t =>
    simp only [shim, price]
    split
    · trivial
    refine (cost_play _ le_rfl).bind fun v => ?_
    split
    · exact (cost_keep ..).bind (m := 0) fun _ => trivial
    · trivial
  | enrol i r =>
    simp only [shim, price]
    split
    · trivial
    refine Cost.map (cost_moves ?_) _
    simp only [Play.shim]
    split
    · trivial
    split
    · split
      · exact ((Cost.call _ (hS ..)).map _).bind (m := 0) fun _ => trivial
      · trivial
    · trivial
  | round n b => exact cost_party k fun e _ => (cost_round key n e k b hA hC _).mono (by simp only [price]; omega)
  | handOff n b => exact cost_party k fun e _ => cost_handOff key n e k b hA
  | nonce i r =>
    refine cost_party k fun z _ => cost_then (b := ρ) (cost_play _ (hA _ rfl)) (fun _ => (cost_keep ..).bind (m := 0) fun _ => trivial) ?_
    simp only [price]; omega
  | take i r b => exact cost_party k fun z _ => cost_take key k b hA i r z
  | round1 i r msg b =>
    refine cost_party k fun z hz => ?_
    unfold round1
    split <;> (try split) <;> (try split) <;> first | exact Cost.pure _ _ | exact fwd hz ‹_› (hA _ rfl) (Nat.zero_le _)
  | round2 i r b =>
    refine cost_party k fun z hz => ?_
    unfold round2
    split <;> (try split) <;> first | exact Cost.pure _ _ | exact fwd hz ‹_› (hA _ rfl) (Nat.le_succ 1)
  | round3 i r b =>
    refine cost_party k fun z hz => ?_
    unfold round3
    split <;> (try split) <;> first | exact Cost.pure _ _ | exact fwd hz ‹_› (h3 ..) le_rfl
end Refine.GyreHelpedBatch.Play.Hashed
