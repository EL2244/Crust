import Model.AR.LiteB
import Model.SK.Fair2
/-! A walk over the steps of the honest parties. -/
namespace E2E.AR.Li
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {s : RWorld K} {P : RProc K} {A : Party → Prop}

/-- Keys of parties in A only, at most n entries of sums, and p at the end. -/
def NK (A : Party → Prop) (p : α → Prop) : BP K α → Nat → Prop
  | .ret x, _ => p x
  | .ask q k, n => (∀ u, who q = some u → A u) ∧ vkLen q ≤ n ∧ ∀ a, NK A p (k a) (n - vkLen q)
  | .coin _ k, n => ∀ b, NK A p (k b) n
def Z (A : Party → Prop) (T : BP K α) : Prop := NK A (fun _ => True) T 0
def dull : BQ K → Bool | .vkey .. => false | .ek _ => false | .enc .. => false | .dec .. => false | _ => true
theorem z_fail {p : α → Prop} {n} : NK A p (Prog.fail : BP K α) n := fun b => b.elim
theorem z_ask {q : BQ K} {k : BA K → BP K α} (h : dull q = true) (hk : ∀ a, Z A (k a)) : Z A (.ask q k) := by
  cases q <;> first | (cases h; done) | exact ⟨nofun, Nat.le_refl _, hk⟩
theorem Z.bind {T : BP K α} {f : α → BP K β} {p n} (h : Z A T) (hf : ∀ x, NK A p (f x) n) : NK A p (T.bind f) n := by
  induction T with
  | ret x => exact hf x
  | ask q k ih =>
    have e := Nat.le_zero.1 h.2.1
    exact ⟨h.1, e ▸ Nat.zero_le _, fun a => by rw [e]; exact ih a (by have := h.2.2 a; rwa [e] at this)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Z.map {T : BP K α} (h : Z A T) (f : α → β) : Z A (T.map f) := h.bind fun _ => trivial
theorem NK.fin {T : BP K α} {f : α → β} {p n} (h : NK A (fun _ => True) T n) (hf : ∀ x, p (f x)) : NK A p (T.map f) n := by
  induction T generalizing n with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Z.fin {T : BP K α} {f : α → β} {p n} (h : Z A T) (hf : ∀ x, p (f x)) : NK A p (T.map f) n := h.bind hf
theorem z_ite {c : Prop} [Decidable c] {a b : BP K α} {p n} (ha : NK A p a n) (hb : NK A p b n) : NK A p (if c then a else b) n := by
  split
  · exact ha
  · exact hb
theorem z_note (y : Y) : Z A (note (K := K) y) := z_ask rfl fun _ => trivial
theorem z_ret (x : α) : Z A (.ret x : BP K α) := trivial
theorem z_each {f : α → BP K β} (h : ∀ a, Z A (f a)) : ∀ l, Z A (RO.each f l)
  | [] => trivial
  | a :: l => (h a).bind fun _ => (z_each h l).map _
section
variable {q : BQ K} (hq : dull q = true)
include hq
theorem z_getY : Z A (getY q) := z_ask hq fun a => by cases a <;> first | trivial | exact z_fail
theorem z_getBig : Z A (getBig q) := z_ask hq fun a => by cases a <;> first | trivial | exact z_fail
theorem z_getH : Z A (getH q) := z_ask hq fun a => by cases a <;> first | trivial | exact z_fail
theorem z_getBit : Z A (getBit q) := z_ask hq fun a => by cases a <;> first | trivial | exact z_fail
theorem z_getBytes : Z A (getBytes q) := z_ask hq fun a => by cases a <;> first | trivial | exact z_fail
end
theorem z_getEk {p : Party} (h : A p) : Z A (getEk (K := K) p) :=
  ⟨fun _ e => by cases e; exact h, Nat.le_refl _, fun a => by cases a <;> first | trivial | exact z_fail⟩
theorem z_getCt {q : BQ K} (hq : dull q = true) : Z A (getCt q) :=
  z_ask hq fun a => by cases a <;> first | trivial | exact z_fail
theorem z_hashP (c : PCall) : Z A (hashP (K := K) c) := (z_getBig rfl).map _
theorem z_liftB (T : Prog Bytes Y α) : Z A (liftB (K := K) T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact (z_getY rfl).bind ih
  | coin d k ih => exact ih
theorem z_tags (pk i th l) : Z A (mkTags (K := K) pk i th l) := z_each (fun _ => (z_getBig rfl).map _) _
theorem z_checks (pk i th nm snd e tags) : Z A (checks (K := K) pk i th nm snd e tags) := (z_each (fun _ => z_getBit rfl) _).map _
theorem z_hashes (y w G) : Z A (tagHashes P y w G) := z_each (fun _ => (z_getH rfl).bind fun _ => (z_getBig rfl).map _) _
theorem z_each' {f : α → BP K β} : ∀ l, (∀ a ∈ l, Z A (f a)) → Z A (RO.each f l)
  | [], _ => trivial
  | a :: l, h => (h a List.mem_cons_self).bind fun _ => (z_each' l fun b m => h b (List.mem_cons_of_mem _ m)).map _
theorem z_vkey {th i w} {l : List (Id × Nat)} {f : Nat → BP K α} {p n} (h : l.length ≤ n) (hf : ∀ x m, NK A p (f x) m) :
    NK A p ((getH (.vkey th i w l)).bind f) n := ⟨nofun, h, fun a => by cases a <;> first | exact hf _ _ | exact fun b => b.elim⟩
theorem z_wrap (y w) {G : List Id} (h : G.length ≤ 255) (m hs) : NK A (fun _ => True) (wrap P y w G m hs) 255 :=
  (z_each (fun _ => (z_getBig rfl).map _) _).bind fun _ => z_vkey (by rwa [List.length_map]) fun _ _ => (z_getBytes rfl).fin fun _ => trivial
theorem z_vtags (y out G) : Z A (vtags P y out G) := z_each (fun _ => (z_getBig rfl).map _) _
theorem z_runHash (k rid a b) : Z A (runHash (K := K) k rid a b) := (z_getH rfl).bind fun _ => z_getBig rfl
theorem z_agrees (k st) : Z A (agrees (K := K) k st) := by
  unfold agrees; split
  · exact (z_getH rfl).bind fun _ => (z_getBig rfl).map _
  · exact z_getBit rfl
  · exact (z_runHash ..).map _
  · exact (z_getBig rfl).map _
theorem z_ticketed (k st tk) : Z A (ticketed (K := K) k st tk) := by
  unfold ticketed; split
  · exact z_getBit rfl
  · trivial
theorem z_notes (pk cx me who G) : Z A (notes (K := K) pk cx me who G) := z_each (fun _ => (z_getBig rfl).map _) _
theorem z_vouched (pk f cx me i G sl) : Z A (vouched (K := K) pk f cx me i G sl) := (z_each (fun _ => z_getBit rfl) _).map _
theorem z_printed (k st) : Z A (printed (K := K) k st) := (z_runHash ..).map _
theorem z_hear (p name x) : Z A (rhear U s p name x) := by
  unfold rhear rhearBy; split
  · refine z_ite ?_ trivial
    cases x with
    | row => exact (z_each (fun _ => (z_runHash ..).map _) _).bind fun _ => (z_hashP _).bind fun _ => (z_hashP _).bind fun _ => (z_notes ..).map _
    | accuse st tk =>
      exact z_ite trivial ((z_ticketed ..).bind fun _ => z_ite trivial ((z_agrees ..).bind fun _ => z_ite trivial ((z_printed ..).bind fun _ =>
        z_ite trivial ((z_hashP _).bind fun _ => (z_hashP _).bind fun _ => (z_notes ..).map _))))
    | witness i j dg t => exact z_ite trivial ((z_hashP _).bind fun _ => (z_getBit rfl).bind fun _ => z_ite trivial ((z_notes ..).map _))
    | «show» st sl =>
      exact z_ite trivial ((z_hashP _).bind fun _ => (z_hashP _).bind fun _ => (z_vouched ..).bind fun _ => z_ite trivial
        ((z_printed ..).bind fun _ => z_ite trivial ((z_agrees ..).bind fun _ => z_ite trivial (z_ask rfl fun a => by cases a <;> trivial))))
    | held i dg sl => exact z_ite trivial ((z_hashP _).bind fun _ => (z_vouched ..).map _)
  · trivial
theorem len255 {l : List Id} (h : l.Nodup) (i : Id) : (l.filter (· ≠ i)).length ≤ 255 := by
  have : (i :: l.filter (· ≠ i)).Nodup := List.nodup_cons.2 ⟨fun m => by simpa using (List.mem_filter.1 m).2, h.filter _⟩
  have := this.length_le_of_subset (l₂ := List.finRange 256) fun j _ => List.mem_finRange j
  rw [List.length_cons, List.length_finRange] at this; omega
theorem peers255 {hd} (h : (U.par hd).places.Nodup) (i r) : (peers U hd i r).length ≤ 255 := by
  refine len255 ?_ i
  split
  · exact (List.nodup_append.1 h).2.1
  · unfold listed; split
    · exact (List.nodup_append.1 h).1
    · exact h
theorem places_nodup {hd : Head} (h : hd.S.Pairwise (· < ·)) : (U.par hd).places.Nodup := by
  have a : (hd.S.map oldId).Pairwise (· < ·) := List.pairwise_map.2 (h.imp fun x => x)
  by_cases k : hd.kind = .reshare
  · have eN : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos k
    have b : (U.par hd).N.Pairwise (· < ·) ∧ ∀ j ∈ (U.par hd).N, 128 ≤ j.val := by
      rw [eN]
      refine ⟨List.pairwise_map.2 (((List.pairwise_lt_finRange 128).sublist List.filter_sublist).imp fun x => ?_), fun j hj => ?_⟩
      · exact Nat.add_lt_add_left x 128
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hj; exact Nat.le_add_right _ _
    unfold Par.places
    rw [SK.S_eq U (by rw [k]; exact fun e => nomatch e)]
    refine List.nodup_append.2 ⟨a.imp fun x => Fin.ne_of_lt x, b.1.imp fun x => Fin.ne_of_lt x, fun u hu w hw e => ?_⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hu
    have := b.2 w hw; have := y.isLt
    rw [← e] at *; simp only [oldId] at *; omega
  · rw [SK.places_old U k]; exact a.imp fun x => Fin.ne_of_lt x

end E2E.AR.Li
