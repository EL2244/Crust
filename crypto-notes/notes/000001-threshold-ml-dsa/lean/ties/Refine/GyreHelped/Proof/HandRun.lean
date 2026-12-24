import Refine.GyreHelped.Proof.HandAccept
/-! # The run of an honest hand-off -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, mapM_ok fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem mapM_some {α β γ : Type} {f : β → Option γ} {e : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, f (e a) = some (g a)) → (l.map e).mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.mapM_cons, h a List.mem_cons_self, mapM_some fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem ofFn_getD {α : Type} {n : ℕ} {l : List α} (h : l.length = n) (d : α) : (ofFn fun i : Fin n => l.getD i d) = l :=
  List.ext_getElem (by simp [h]) fun i _ h2 => by simp [List.getElem?_eq_getElem h2]
theorem ofFn_at {α : Type} {n : ℕ} {l : List α} (h : l.length = n) : (ofFn fun i : Fin n => l[i.val]'(h ▸ i.2)) = l :=
  List.ext_getElem (by simp [h]) fun i _ h2 => by simp

variable (O : Oracles) {P : Setting} (B : Batch P)
def labelIn : Dig := labelOf O P B.rid B.r B.shown
def valuesOf (a : Fin P.m) : List Fq :=
  B.r.groups.flatMap fun n => (B.sender a).sent O B.r (labelIn O B) n (B.group n (P.points.helper a))
def replyOf (a : Fin P.m) : Bytes :=
  wire (valuesOf O B a) ++ (B.r.S P).flatMap fun j => mac O ((B.sender a).key.holder j) a j (labelIn O B)
def laneOf (p : Fin B.r.groups.length) (s : Fin P.k) : Lane :=
  ((B.lane B.r.groups[p] s).1, fun c => .ofNat 1024 ((B.lane B.r.groups[p] s).2 c).val)
def readOf (a : Fin P.m) : (Fin (B.r.groups.length * P.width) → Fq) × (Fin P.T → Fin 32 → Fin 256) :=
  (fun i => (valuesOf O B a).getD i 0, fun j => fix 32 (((B.r.S P).map fun j => mac O ((B.sender a).key.holder j) a j (labelIn O B)).getD j []))
def handedOf : Handed P :=
  ⟨labelIn O B, B.r, laneOf B, fun p s => .of (B.r.S P) fun c => Handoff.coordShare P.points (B.r.H' P)
      (fun a => ((((B.r.A P).map (readOf O B))[(B.r.A P).idxOf a]?.bind fun x => (ofFn x.1)[p * P.width + c]?).getD 0)) s,
    ofFn fun j : Fin P.T => B.r.bytes ++ B.rid ++ B.shown ++ xorAll (((B.r.A P).map (readOf O B)).map fun x => ofFn (x.2 j))⟩
def takenBy (j : Fin P.N) : List (Attempt P) := (List.finRange _).flatMap fun p => ((List.finRange P.k).filter fun s =>
  !(laneOf B p s).1).map (attemptOf O (B.signer j).key B.r (labelIn O B) B.r.groups[p] (laneOf B p))

theorem shown_eq : B.shown = shownBytes (laneOf B) := by
  rw [Batch.shown, shownBytes, List.flatMap_def, List.flatMap_def, List.map_ofFn]
  conv_lhs => rw [← ofFn_at (l := B.r.groups) rfl, List.map_ofFn]
  refine congrArg (fun f => (ofFn f).flatten) (funext fun p => ?_)
  simp only [Function.comp, Ready.shown, shownBytes, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl
theorem values_length (a) : (valuesOf O B a).length = B.r.groups.length * P.width := by
  rw [valuesOf, flatMap_length (w := P.width) _ _ fun _ _ => sent_length .., mul_comm]
theorem values_get (a) (p : Fin B.r.groups.length) {c : ℕ} (hc : c < P.width) : (valuesOf O B a).getD (p * P.width + c) 0 =
    ((B.sender a).sent O B.r (labelIn O B) B.r.groups[p] (B.group B.r.groups[p] (P.points.helper a))).getD c 0 := by
  rw [valuesOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, mul_comm]
  have := flatMap_ofFn_get (fun i : Fin B.r.groups.length => B.r.groups[i.val]) (fun n => (B.sender a).sent O B.r (labelIn O B) n
    (B.group n (P.points.helper a))) (fun _ => sent_length ..) p hc
  rw [ofFn_at rfl] at this
  rw [this]; rfl

variable {B} (hB : B.Honest)
include hB
theorem handOff_eq {a} (ha : a ∈ B.r.A P) : ((B.sender a).handOff O B.r.bytes).1 = .ok (replyOf O B a) := by
  obtain ⟨h1, h2, -, h4, -⟩ := hB.senders a ha
  have named : (B.r.groups.filterMap fun n => (B.sender a).groups[n.val]?.map fun g => (n, g.1)) =
      B.r.groups.map fun n => (n, B.group n (P.points.helper a)) := by
    rw [← List.filterMap_eq_map]
    exact List.filterMap_congr fun n hn => by rw [h4 n hn]; rfl
  rw [Sender.handOff, if_neg (not_not.2 (hB.kid a ha).symm), readRequest_bytes hB.fits]
  simp only
  rw [if_pos ⟨hB.rules, h1.symm ▸ ha, fun n hn => ⟨_, h4 n hn⟩⟩, named, List.flatMap_map, List.flatMap_map, h2, h1]
  rfl
theorem reply_eq (a) : replyOf O B a = replyBytes _ _ (readOf O B a) := by
  have f3 := hB.rules.facts.2.2.1
  rw [replyBytes_eq, replyOf, readOf, ofFn_getD (values_length O B a), List.flatMap_def]
  congr 2
  refine (ofFn_getD (n := P.T) (by simp [f3]) []).symm.trans (congrArg ofFn (funext fun j => (ofFn_fix _ _ ?_).symm))
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  exact mac_length ..
theorem collect_eq : collect O P B.rid B.shown B.r.bytes ((B.r.A P).map (replyOf O B)) = .ok (handedOf O B) := by
  have big : B.r.groups.length * P.width ≤ 1024 * 20000 :=
    Nat.mul_le_mul hB.fits.1 (by have := P.signers; unfold Setting.width; omega)
  rw [collect, readRequest_bytes hB.fits]
  simp only
  rw [if_neg (not_not.2 hB.rules), show read shownBytes B.shown = some (laneOf B) by
    rw [shown_eq]; exact read_enc fun _ e => shownBytes_injective e,
    mapM_some (g := readOf O B) fun a _ => by rw [reply_eq O hB]; exact read_enc fun _ e => replyBytes_inj (by omega) e]
  simp only
  rw [if_neg (not_not.2 (by rw [List.length_map, hB.rules.facts.2.2.2.1]))]
  rfl
theorem accept_eq {j} (hj : j ∈ B.r.S P) : (accept O (B.signer j).key (B.signer j).nonces
    ((handedOf O B).takes.getD ((B.r.S P).idxOf j) [])).1 = .ok (takenBy O B j) := by
  obtain ⟨h1, h2⟩ := hB.signers j hj
  have f3 := hB.rules.facts.2.2.1
  have lt : (B.r.S P).idxOf j < P.T := f3 ▸ List.idxOf_lt_length_iff.2 hj
  let given := xorAll ((B.r.A P).map fun a => mac O ((B.signer j).key.helper a) a j (labelIn O B))
  have e : (handedOf O B).takes.getD ((B.r.S P).idxOf j) [] = takeBytes P.k ⟨(B.r, B.rid, B.shown, given), hB.fits, hB.rid,
      by rw [shown_eq, shownBytes_length], foldl_xor2_length _ _ (by simp) fun x hx => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact mac_length ..⟩ := by
    rw [handedOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos lt, Option.getD_some, takeBytes, List.map_map]
    refine congrArg (fun l => _ ++ xorAll l) (List.map_congr_left fun a ha => ?_)
    have : ((B.r.S P).map fun j => mac O ((B.sender a).key.holder j) a j (labelIn O B)).getD ((B.r.S P).idxOf j) [] =
        mac O ((B.signer j).key.helper a) a j (labelIn O B) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hj, Option.map_some, Option.getD_some,
        (hB.senders a ha).2.2.2.2 j hj]
    simp only [Function.comp, readOf, this]
    exact ofFn_fix _ _ (mac_length ..)
  rw [e, accept, read_enc fun _ e => takeBytes_inj _ e]
  simp only
  rw [if_neg (not_not.2 ⟨hB.rules, h1.symm ▸ hj⟩), show read shownBytes B.shown = some (laneOf B) by
    rw [shown_eq]; exact read_enc fun _ e => shownBytes_injective e]
  simp only
  rw [if_neg (not_not.2 (by rw [h1]; exact h2)), if_neg (not_not.2 (by rw [h1]; rfl))]
  rfl
theorem ran : B.Ran O ((B.r.A P).map (replyOf O B)) (handedOf O B) (takenBy O B) :=
  ⟨mapM_ok fun _ ha => handOff_eq O hB ha, collect_eq O hB, rfl, fun _ hj => accept_eq O hB hj⟩
theorem ran_unique {replies h got} (hr : B.Ran O replies h got) : h = handedOf O B ∧ ∀ j ∈ B.r.S P, got j = takenBy O B j := by
  obtain ⟨h1, h2, -, h4⟩ := hr
  obtain rfl := Except.ok.inj (h1.symm.trans (ran O hB).1)
  obtain rfl := Except.ok.inj (h2.symm.trans (collect_eq O hB))
  exact ⟨rfl, fun j hj => Except.ok.inj ((h4 j hj).symm.trans (accept_eq O hB hj))⟩

theorem flat_of_get (f : ℕ → Fq) {c : ℕ} (hc : c < P.width) : (Share.flat (B.r.S P) (.of (B.r.S P) f)).getD c 0 = f c := by
  obtain ⟨-, -, f3, -, f5, -⟩ := hB.rules.facts
  rw [Share.flat_of f5, f3, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show c < 3764 + 11 * P.T from hc)]; rfl
omit hB in
theorem taken_mem (j) (p) (s) (h : (laneOf B p s).1 = false) :
    attemptOf O (B.signer j).key B.r (labelIn O B) B.r.groups[p] (laneOf B p) s ∈ takenBy O B j :=
  List.mem_flatMap.2 ⟨p, List.mem_finRange _, List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_finRange _, by simp [h]⟩, rfl⟩⟩
end Refine.GyreHelped.Hand
