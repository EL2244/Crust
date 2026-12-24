import Refine.GyreHelpedBatch.Witness.CrewBatch
import Refine.GyreHelpedBatch.Proof.Rounds
/-! # Oracles for two helpers

MACs and nonces are zero. The streams of a first dealing give one tape `τ` and all others zero. A digest names its batch and counts the
broadcasts, and a coin is read from a list for that batch. -/
set_option maxRecDepth 100000
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open Relay (Fine)
open Pair (pair delivery)

def enc (n : ℕ) : Dig := fix 64 (le 64 n)
theorem number_enc {n : ℕ} (h : n < 2 ^ 32) : number (ofFn (enc n)) = n := by
  rw [enc, ofFn_fix 64 _ (le_length _ _), number_le, Nat.mod_eq_of_lt (h.trans (by norm_num))]
/-- What dealer `i` deals, so that the two extractions are the places `2u` and `2u + 1` of `τ`. -/
def dealt (τ : ℕ → Fq) (i u : ℕ) : Fq := if i = 0 then 2 * τ (2 * u) - τ (2 * u + 1) else τ (2 * u + 1) - τ (2 * u)
variable (τ : ℕ → Fq) (γ : ℕ → ℕ → Ext Fq) (ms : ℕ → List Bytes)
def oracles : Oracles where
  digest l p := if l = label "batch" then enc (number (p.getD 1 []) % 256 + 768 * (ms (number (p.getD 1 []) % 256)).idxOf (p.getD 2 []))
    else if l = label "common" then enc (number (p.getD 0 []) % 256 + 256 * (3 * (cnt (p.getD 0 []) + 1) + if Quiet (p.getD 0 []) (p.getD 1 []) then 1 else 2))
    else if l = label "keygen-common" then enc (number (p.getD 0 []) % 256 + 1) else 0
  short l p := if l = label "keygen-batch" then fun _ => .ofNat 256 (p.getD 1 []).length else 0
  values l p c := if l = label "deal" then (if p.getD 2 [] = [1, 0] then dealt τ (number (p.getD 3 [])) c else 0)
    else if l = label "coin" then γ (number (p.getD 0 []) % 256) (number (p.getD 1 [])) (.ofNat 16 c)
    else if l = label "degree" then γ (number (p.getD 0 []) % 256) 100 (.ofNat 16 c)
    else if l = label "form-coin" then γ 0 0 (.ofNat 16 c) else 0
theorem at_down (t : Fq) : At 1 t = down := LinearMap.ext (at_one t)
theorem tape_eq (st : Deal.Streams 2) (h : ∀ i j u, st i j (Deal.place .random u) = dealt τ i u) (got j) : Deal.tape pair st got j = τ := by
  have one (i : Fin 2) (u) : Deal.takenRandom pair st i j (got i) u = dealt τ i u := by
    unfold Deal.takenRandom
    split_ifs with c c'
    · have s : ∃ a, Deal.seeded pair i = {a} := card_eq_one.1 (Deal.card_within (by decide))
      obtain ⟨a, e⟩ := s
      rw [Deal.randomPoly, e, Lagrange.interpolate_singleton, eval_C, h]
    · exact h ..
    · exact absurd (Pair.pair_seeded i j c).1 c'
  funext x
  unfold Deal.tape Deal.extract
  simp only [one]
  rw [Fin.sum_univ_two]
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' x
  · simp [dealt, helperPt]; ring
  · rw [show (2 * u + 1) / (pair.M - pair.h) = u by show _ / 2 = _; omega, show (2 * u + 1) % (pair.M - pair.h) = 1 by show _ % 2 = _; omega]
    simp [dealt, helperPt]; ring
variable {τ γ ms} {α : Type} {w : Fin 2 → Part pair α} {T kid : Bytes} {z : Sizes} {c : (ℕ → Fq) → Circ 1 Fq α}
  (hw : ∀ a, (w a).me = a ∧ (w a).kid = kid ∧ (w a).task = T ∧ (w a).z = z ∧ (w a).c = c)
theorem held_eq (p : Part pair α) (y : Helper pair) : (y.held (oracles τ γ ms) p 0).1 = (if 1 ≤ takesIn y.view then τ else 0) ∧
    (y.held (oracles τ γ ms) p 1).1 = 0 := by
  unfold Helper.held
  refine ⟨?_, ?_⟩
  · by_cases h : 1 ≤ takesIn y.view
    · rw [if_pos h, if_pos (show 0 < _ from h)]
      refine tape_eq τ _ (fun i j u => ?_) _ _
      simp only [Helper.streams, streams, oracles, if_true, Deal.place, Nat.unpair_pair]
      rw [if_pos (by rfl)]
      show dealt τ (number (le 4 i)) u = _
      rw [number_le, Nat.mod_eq_of_lt (by have : i.val < 2 := i.2; omega)]
    · rw [if_neg h, if_neg (show ¬ 0 < _ from h)]
  · split_ifs
    · rw [show y.streams (oracles τ γ ms) p 1 = 0 from _root_.funext fun i => _root_.funext fun j => _root_.funext fun x => by
        simp only [Helper.streams, streams, oracles, if_true]
        exact if_neg fun e => absurd (List.cons.inj e).1 (by decide)]
      exact Pair.tape_zero ..
    · rfl
include hw in
theorem node_eq' (a) (y : Helper pair) : y.node (oracles τ γ ms) (w a) = let t := if 1 ≤ takesIn y.view then τ else 0
    (batch pair down z.randoms z.covers t 0 (c t)).run y.view := by
  rw [Helper.node, (held_eq (w a) y).1, (held_eq (w a) y).2, at_down, (hw a).2.2.2.1, (hw a).2.2.2.2]
theorem count_enc {m k j : ℕ} (hm : m < 256) (hk : k < 2 ^ 10) (hj : j < 3) :
    Marked m (ofFn (enc (m + 256 * (3 * k + j)))) ∧ cnt (ofFn (enc (m + 256 * (3 * k + j)))) = k := by
  unfold Marked cnt
  rw [number_enc (by omega), List.length_ofFn]
  omega
theorem next_eq (d b : Bytes) : nextDg (oracles τ γ ms) d b = ofFn (enc (number d % 256 + 256 * (3 * (cnt d + 1) + if Quiet d b then 1 else 2))) := by
  simp only [nextDg, oracles, if_neg (show label "common" ≠ label "batch" by decide), if_true]
  rfl
include hw in
theorem alike (mk) : Alike (oracles τ γ ms) w (batch pair down z.randoms z.covers τ 0 (c τ)) (γ mk) mk where
  node a y h := by rw [node_eq' hw, if_pos h]
  me a := (hw a).1
  mac a y i j s := by
    simp only [Helper.mac, oracles, if_neg (show label "echo" ≠ label "keygen-batch" by decide)]
    exact List.ofFn_const 32 0
  coin y t m ht := by
    unfold Marked at m
    funext k
    cases t <;> simp only [Helper.coin, oracles, if_neg (show label "coin" ≠ label "deal" by decide), if_neg (show label "degree" ≠ label "deal" by decide),
      if_neg (show label "degree" ≠ label "coin" by decide), if_true, List.getD_cons_zero, List.getD_cons_succ, m.2, spot, Fin.ofNat_val_eq_self]
    rw [number_le, Nat.mod_eq_of_lt ((ht _ rfl).trans (by norm_num))]
  next d b m h := by
    unfold Marked at m
    rw [next_eq, m.2]
    exact count_enc (m.2 ▸ Nat.mod_lt _ (by norm_num)) (by omega) (by split_ifs <;> omega)

def nonces : Bytes := List.replicate 128 0
/-- The plan after the first take, and the messages of the batch. -/
def inner (τ : ℕ → Fq) (z : Sizes) (c : (ℕ → Fq) → Circ 1 Fq α) : Plan 1 Fq α := (c τ).plan (fun a log => check pair down z.randoms τ 0 log (.pass a)) []
def msgs (γ : ℕ → Ext Fq) (T : Bytes) (K : Plan 1 Fq α) : List Bytes := T :: nonces :: delivery :: say γ false K
/-- The circuit is short, and true answers take its batch to a pass with `Φ`. -/
structure Runs (τ : ℕ → Fq) (z : Sizes) (c : (ℕ → Fq) → Circ 1 Fq α) (Φ : α → Prop) : Prop where
  cap : z.randoms + z.covers ≤ 2 ^ 24
  fine : Fine 1 0 (batch pair down z.randoms z.covers τ 0 (c τ))
  goes : Goes Φ (batch pair down z.randoms z.covers τ 0 (c τ))
  rounds : Rounds 2 (c τ)
theorem Runs.tidy {Φ} (h : Runs τ z c Φ) : Tidy 0 50 (inner τ z c) := tidy_circ (fun a _ _ => tidy_check a) _ 2 _ _ h.rounds (by omega)
include hw in
/-- **One batch of two helpers.** -/
theorem batch_run {Φ bad} (h : Runs τ z c Φ) (hT : T.length = 32) (hm : ms (number T % 256) = msgs (γ (number T % 256)) T (inner τ z c))
    (hg : Good (γ (number T % 256)) bad [.dealt, .taken] (inner τ z c)) : let O := oracles τ γ ms; let l := ms (number T % 256)
    ∃ y, Trail O w T (.new pair) l y ∧ y.stage = .passed ∧ (∃ x, Φ x ∧ ∀ a, y.node O (w a) = .pass x) ∧
      ((∀ a, (y.held O (w a) 0).1 = τ ∧ (y.held O (w a) 1).1 = 0) ∧ Authentic (g := pair) O ∅ w (fun _ => l) ∧ ¬ Clash (g := pair) O ∅ w (fun _ => l)) ∧
      ∀ V r, V ++ [.coin r] <+: y.view → r ∉ bad V := by
  intro O l
  have mk : number T % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have P (t) : batch pair down z.randoms z.covers t 0 (c t) = .deal z.randoms z.covers (.take (inner t z c)) := by
    rw [batch, if_neg (not_lt.2 h.cap)]; rfl
  have short : l.length ≤ 53 := by have := say_le (γ (number T % 256)) _ _ _ false h.tidy; simp only [l, hm, msgs, List.length_cons]; omega
  have named (b : Bytes) : O.digest (label "batch") [kid, T, b] = enc (number T % 256 + 256 * (3 * l.idxOf b + 0)) := by
    simp only [O, oracles, if_true, List.getD_cons_zero, List.getD_cons_succ, l]; congr 1; omega
  have i1 : l.idxOf nonces = 1 := by
    rw [show l = _ from hm, msgs, List.idxOf_cons_ne _ fun e => by simp [e, nonces] at hT, List.idxOf_cons_self]
  obtain ⟨m1, m2⟩ := count_enc (k := 1) (j := 0) mk (by omega) (by omega)
  generalize hr : ofFn (enc (number T % 256 + 256 * (3 * 1 + 0))) = rid at m1 m2
  have fi := h.fine
  have go := h.goes
  rw [P] at fi go
  let y₂ : Helper pair := ⟨.running, rid, rid, [.dealt], [⟨z.randoms, z.covers⟩], [], 0⟩
  obtain ⟨y, t, p, v, x, e, hx⟩ := heard (O := O) (w := w) (T := T) (b := delivery) (e := [.taken]) (y := y₂)
    (y₁ := { y₂.after [.taken] with got := y₂.got ++ [fun _ => []] }) rfl m1 (fun a => by
      have n : y₂.node O (w a) = .take (inner 0 z c) := by rw [node_eq' hw]; simp only [y₂, takesIn, P]; rfl
      simp only [Helper.hear, n, Pair.due_zero, Pair.read_delivery]) (.inl ⟨rfl, rfl⟩) rfl
    ((drive (alike hw (number T % 256)) (bad := bad) (inner τ z c)).1 0 0 50 _ (by omega) fi.2.2.2.2 h.tidy go hg
      ⟨rfl, show 1 ≤ takesIn [.dealt, .taken] by decide, by rw [P]; rfl, m1, by show cnt rid + 50 < 200; omega⟩)
  have c0 : cnt [] = 0 := by unfold cnt; rfl
  have whole : Trail O w T (.new pair) l y := by
    rw [show l = _ from hm, msgs]
    refine .cons (y' := { Helper.new pair with stage := .nonces }) (fun a => ⟨_, by simp only [Helper.round, Helper.new, (hw a).2.2.1, if_true]; rfl⟩)
      ⟨fun _ _ => rfl, .inl ⟨(if_pos rfl).mpr hT, rfl⟩⟩ (.cons (y' := y₂) (fun a => ?_) ⟨fun _ e => by simp [nonces] at e, .inr (m2.trans (congrArg (· + 1) c0).symm)⟩ t)
    have own : (nonces.drop (64 * (w a).me)).take 64 = (w a).nonce O := by
      have := (w a).me.2
      rw [nonces, List.drop_replicate, List.take_replicate, min_eq_left (by change _ < 2 at this; omega)]
      simp only [Part.nonce, O, oracles, if_neg (show label "nonce" ≠ label "batch" by decide), if_neg (show label "nonce" ≠ label "common" by decide)]
      exact (List.ofFn_const 64 0).symm
    have n (u : Helper pair) (e : u.view = []) : u.node O (w a) = .deal z.randoms z.covers (.take (inner 0 z c)) := by
      rw [node_eq' hw]; simp only [e, takesIn, P]; rfl
    refine Exists.intro ?_ ?_
    swap
    simp only [Helper.round, Helper.new, own, ne_eq, not_true, if_false, (hw a).2.1, (hw a).2.2.1, named, i1, hr]
    rw [if_neg (by simp [nonces]), Helper.speak, n _ rfl]
    rfl
  have tk : 1 ≤ takesIn y.view := by rw [v]; exact takes_more (V := [.dealt, .taken]) _ (by decide)
  refine ⟨y, whole, p, ⟨x, hx, fun a => ((alike hw 0).node a y tk).trans e⟩, ⟨fun a => ⟨by rw [(held_eq _ y).1, if_pos tk], (held_eq _ y).2⟩,
    whole.authentic fun u => by rw [node_eq' hw, node_eq' hw], ?_⟩, fun V r q => ?_⟩
  · have small (a l₀ b) (q : l₀ ++ [b] <+: l) : cnt ((w a).after O l₀).dg < 200 := by
      obtain ⟨u, e⟩ := q
      have le : ∀ {u₀ k u₁}, Trail O w T u₀ k u₁ → cnt u₁.dg ≤ cnt u₀.dg + k.length := fun t => by
        induction t with
        | nil => omega
        | cons _ s _ ih => rcases s.2 with ⟨-, e⟩ | e <;> rw [e] at ih <;> simp only [List.length_cons] <;> omega
      rw [← e, List.append_assoc] at whole
      obtain ⟨u₀, e₀, t₀, -⟩ := whole.split
      have t₁ := whole
      have part : ∀ {u₀ k₀ k₁ u₁}, Trail O w T u₀ (k₀ ++ k₁) u₁ → Trail O w T u₀ k₀ (goOn O (w a) u₀ k₀) := fun {u₀ k₀ k₁ u₁} t => by
        induction k₀ generalizing u₀ with
        | nil => exact .nil _
        | cons b k ih => cases t with | cons r s t => obtain ⟨_, q⟩ := r a; rw [goOn, List.foldl_cons, q]; exact .cons r s (ih t)
      have := le (part whole)
      have l1 := congrArg List.length e
      simp only [List.length_append] at l1
      rw [show (Helper.new pair).dg = [] from rfl, c0] at this
      exact this.trans_lt (by omega)
    have mem {l₀ b} (q : l₀ ++ [b] <+: l) : b ∈ l := q.subset (by simp)
    have val (n k : ℕ) (hn : n < 2 ^ 32) (hk : k < 2 ^ 32) (e : enc n = enc k) : n = k := by rw [← number_enc hn, e, number_enc hk]
    have common (d b) : O.digest (label "common") [d, b] = enc (number d % 256 + 256 * (3 * (cnt d + 1) + if Quiet d b then 1 else 2)) :=
      List.ofFn_injective (next_eq d b)
    rintro ⟨_, _, ⟨a, -, l₀, b, q, rfl | rfl⟩, ⟨a', -, l₁, b', q', rfl | rfl⟩, ne, e⟩ <;>
      simp only [(hw _).2.1, (hw _).2.2.1, named, common] at ne e <;>
      have i := List.idxOf_lt_length_of_mem (mem q) <;> have i' := List.idxOf_lt_length_of_mem (mem q') <;>
      have s := small a l₀ b q <;> have s' := small a' l₁ b' q' <;>
      replace e := val _ _ (by first | omega | (split_ifs <;> omega)) (by first | omega | (split_ifs <;> omega)) e
    · exact ne (by rw [(List.idxOf_inj (mem q)).1 (show l.idxOf b = l.idxOf b' by omega)])
    · split_ifs at e <;> omega
    · split_ifs at e <;> omega
    · obtain ⟨e1, e2⟩ := whole.apart (a := a) (a' := a') q q' (by split_ifs at e <;> omega) (by split_ifs at e with c1 c2 c2 <;> first | omega | simp [c1, c2])
      exact ne (by rw [e1, e2])
  · rw [v] at q
    match V, q with
    | [], q => cases (List.cons_prefix_cons.1 q).1
    | [_], q => cases (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 q).2).1
    | e₁ :: e₂ :: U, q =>
      obtain ⟨e₃, q⟩ := List.cons_prefix_cons.1 q
      obtain ⟨e₄, q⟩ := List.cons_prefix_cons.1 q
      rw [e₃, e₄]
      exact hg.coins _ _ _ U r q
end Refine.GyreHelpedBatch.Witness.Crew
