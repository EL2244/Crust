import Honest.BRead
import Honest.Stmt
/-! The coordinator writes bytes, and reads the messages of the places only. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical

theorem ib_nil : IsBytes [] := fun _ h => nomatch h
theorem ib_app {a b : Bytes} (ha : IsBytes a) (hb : IsBytes b) : IsBytes (a ++ b) :=
  fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)
theorem ib_cons {a : Nat} {b : Bytes} (ha : a < 256) (hb : IsBytes b) : IsBytes (a :: b) :=
  fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ha) (hb x)
theorem ib_flat {α : Type} {l : List α} {f : α → Bytes} (h : ∀ a ∈ l, IsBytes (f a)) : IsBytes (l.flatMap f) :=
  fun x hx => by obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx; exact h a ha x hx
theorem ib_le (n x : Nat) : IsBytes (le n x) := le_lt n x
theorem ib_encP (l : List FP) : IsBytes (encP l) := encP_lt l
theorem ib_encQ (l : List Fq) : IsBytes (encQ l) := encQ_lt l
theorem ib_bytesOf {n : Nat} (y : Fin n → Fin 256) : IsBytes (bytesOf y) := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
theorem ib_flatY (l : List Y) : IsBytes (flatY l) := ib_flat fun a _ => ib_bytesOf a
theorem ib_encV (v : E2E.Vec) : IsBytes (encV v) := ib_app (ib_app (ib_le _ _) (ib_le _ _)) (ib_app (ib_encP _) (ib_encQ _))
theorem ib_encE (e : Place → E2E.Vec) : IsBytes (encE e) := ib_app (ib_le _ _) (ib_flat fun j _ => ib_cons j.isLt (ib_encV _))
theorem ib_encT {t : Place → Bytes} (h : ∀ j, IsBytes (t j)) : IsBytes (encT t) := ib_app (ib_le _ _) (ib_flat fun j _ => ib_cons j.isLt (h j))
theorem ib_cut {b : Bytes} (h : IsBytes b) (o n : Nat) : IsBytes (cut b o n) :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem ib_sumOf {l : List Bytes} (h : ∀ x ∈ l, IsBytes x) : IsBytes (sumOf l) := by
  unfold sumOf
  induction l with
  | nil => exact fun x hx => by rw [List.eq_of_mem_replicate hx]; omega
  | cons a l ih => exact xor_bytes (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
def WordB (w : Word) : Prop := ∀ b, w = .salt b → IsBytes b
theorem ib_encW {w : Word} (h : WordB w) : IsBytes (encW w) := by
  cases w with
  | salt b => exact ib_cons (by omega) (h b rfl)
  | wrnd w => exact ib_cons (by omega) (ib_app (ib_le _ _) (ib_encQ _))
  | vals w => exact ib_cons (by omega) (ib_app (ib_le _ _) (ib_encP _))
  | _ => exact ib_cons (by omega) ib_nil
theorem ib_encC {c : Common} (h : WordB c.word) : IsBytes (encC c) := ib_app (ib_app (ib_encV _) (ib_encE _)) (ib_encW h)
theorem ib_wire (pl : Plan) {c : Common} {v : Priv} {tg : Place → Bytes} {sum : Bytes} {rc : List Y} (hw : WordB c.word)
    (ht : ∀ j, IsBytes (tg j)) (hs : IsBytes sum) : IsBytes (pl.wire (⟨⟨c, v⟩, tg⟩, sum, rc)) := by
  refine ib_app (ib_app (ib_app (ib_encC ?_) ?_) hs) (ib_flatY _)
  · split <;> exact hw
  · exact ib_app (ib_app (ib_app (ib_app (ib_app (ib_encE _) (ib_encE _)) (ib_encE _)) (ib_encV _)) (ib_encV _)) (ib_encT ht)
theorem lookup_mem {l : List (Place × Bytes)} {j : Place} {x : Bytes} (h : l.lookup j = some x) : ∃ y ∈ l, y.2 = x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · exact ⟨_, List.mem_cons_self .., Option.some.inj h⟩
    · obtain ⟨y, hy, e⟩ := ih h; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
theorem ib_tag (F : Form) (b : Bytes) (j : Place) : IsBytes ((F.read b).tag j) := by
  rcases F.read_fits b with h | h
  · unfold Text.tag
    cases e : (F.read b).tags.lookup j with
    | none => exact ib_nil
    | some x =>
      obtain ⟨y, hy, rfl⟩ := lookup_mem e
      exact (h.2.2.2.2.2.2.2.2.2.2 y hy).2
  · rw [h]; exact ib_nil
theorem ib_sumFor {G : Place → List Place} {L : List Place} {b : Place → Bytes} (hG : ∀ i, ∀ x ∈ G i, x ∈ L) (hb : ∀ i ∈ L, IsBytes (b i))
    (j : Place) : IsBytes (sumFor G b j) := ib_sumOf fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact ib_cut (hb i (hG j i hi)) _ _
theorem sumFor_congr {G : Place → List Place} {L : List Place} {b b' : Place → Bytes} (hG : ∀ i, ∀ x ∈ G i, x ∈ L) (h : ∀ i ∈ L, b i = b' i) :
    sumFor G b = sumFor G b' := funext fun j => congrArg sumOf (List.map_congr_left fun i hi => by rw [h i (hG j i hi)])
theorem inside_congr (o : Ops) {G : Place → List Place} {L : List Place} {b b' : Place → Bytes} (hG : ∀ i, ∀ x ∈ G i, x ∈ L)
    (h : ∀ i ∈ L, b i = b' i) (th : Y) (w : Wt) (skip : Nat) {i : Place} (hi : i ∈ L) : inside o G b th w skip i = inside o G b' th w skip i := by
  unfold inside; rw [h i hi, sumFor_congr hG h]
theorem keyPlaces_sub (R : Par) (j : Place) : ∀ x ∈ keyPlaces R j, x ∈ R.places := fun x hx => by
  unfold keyPlaces at hx
  split at hx
  · cases hx
  · exact List.mem_append_left _ (List.mem_filter.1 hx).1
  · split at hx
    · exact List.mem_append_right _ hx
    · exact (List.mem_filter.1 hx).1
theorem peers_sub (U : Setup) (hd : E2E.Head) (n : Nat) (i : Place) : ∀ x ∈ peers U hd i n, x ∈ (U.par hd).places := fun x hx => by
  have := (List.mem_filter.1 hx).1
  split at this
  · exact List.mem_append_right _ this
  · unfold listed at this
    split at this
    · exact List.mem_append_left _ this
    · exact this
theorem speaks_places {R : Par} {n : Nat} {j : Place} (h : Speaks R n j) : j ∈ R.places := by
  unfold Speaks at h
  split at h
  · exact h.1
  · unfold grp at h
    split at h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h

section
variable (o : Ops) (U : Setup) (hd : E2E.Head) (salt : Nat → Bytes) (n : Nat) (s : RS)
noncomputable def sumR (b : Place → Bytes) (j : Place) : Bytes :=
  if n = 2 then [] else if Speaks (U.par hd) n j then sumFor (fun i => peers U hd i n) b j else List.replicate 48 0
noncomputable def textR (b : Place → Bytes) (i : Place) : Text :=
  let R := U.par hd; let r := n - 2; let G := fun i => peers U hd i n
  if ¬ Speaks R n i then ({} : Text) else (if r < inner R then runForm R r i else postForm (grp R) (post R (r - inner R)) i).read
    (if n = 2 then b i else inside o G b s.th false (if Goes R n i then 64 * (G i).length else 0) i)
noncomputable def laterOf (sum : Place → Bytes) (t : Place → Text) : RS × (Place → Bytes) :=
  let R := U.par hd; let r := n - 2; let run := r < inner R; let x := post R (r - inner R)
  let m : Msgs := fun i => (t i).m; let h := if run then s.h ++ [m] else s.h
  let c := if run then com R (o.E.xa (rhoAt hd.kh)) s.cs h (side o U hd salt s.rid) else postCom (grp R) x m
  let c' := if run ∧ R.pk ∧ r = 1 then { c with word := .salt (salt 1) } else c
  let v := fun j => if ¬ Hears R n j then noPriv else if run then prv R s.cs h (side o U hd salt s.rid) j else postPrv (grp R) (dg R) x m j
  let tg := fun j i => if Hears R n j then (t i).tag j else []
  let rc := (listed U hd n).map fun j => (o.ro (.key [] (.rcpt (.later (v j) (tg j)) (sum j)))).y
  ({ s with th := pubH o (.view s.th { c' with aux := [rc] }), h := h
            cs := if run then s.cs ++ [{ c with aux := if r = 0 then [s.rc, rc] else if R.kind = .reshare ∧ r = 4 then [] else [rc] }] else s.cs },
   fun j => ({ roots := decide (r = 1 ∧ R.kind = .keygen), rc := 0 } : Plan).wire (⟨⟨c', v j⟩, tg j⟩, sum j, rc))
theorem later_split (b : Place → Bytes) : coordinatorLater o U hd salt n s b = laterOf o U hd salt n s (sumR U hd n b) (textR o U hd n s b) := rfl
variable {salt}
theorem wordB_side (hs : ∀ r, Octs 64 (salt r)) (rid : Y) (r : Nat) : WordB ((side o U hd salt rid).wd r) := fun b e => by
  simp only [side] at e
  split at e
  · cases e; exact (hs 0).2
  · unfold auditOf at e
    split at e <;> cases e
theorem wordB_com (R : Par) (A : Mat) (cs : List Common) (h : List Msgs) {sd : Side} (H : ∀ r, WordB (sd.wd r)) : WordB (com R A cs h sd).word := by
  simp only [com]
  repeat' split
  all_goals first | exact H _ | exact fun _ e => nomatch e
theorem laterOf_bytes (hs : ∀ r, Octs 64 (salt r)) {sum : Place → Bytes} {t : Place → Text} (h1 : ∀ j, IsBytes (sum j))
    (h2 : ∀ i j, IsBytes ((t i).tag j)) (j : Place) : IsBytes ((laterOf o U hd salt n s sum t).2 j) := by
  refine ib_wire _ ?_ (fun i => ?_) (h1 j)
  · split
    · exact fun b e => by cases e; exact (hs 1).2
    · split
      · exact wordB_com _ _ _ _ (wordB_side o U hd hs _)
      · exact fun _ e => nomatch e
  · show IsBytes (if _ then _ else _)
    split
    · exact h2 _ _
    · exact ib_nil
end

section
variable (o : Ops) (U : Setup) (hd : E2E.Head) (name : Option Y) {salt : Nat → Bytes} (n : Nat) (s : RS) {b b' : Place → Bytes}
theorem coordinator_bytes (hs : ∀ r, Octs 64 (salt r)) (hb : ∀ i ∈ (U.par hd).places, IsBytes (b i)) (j : Place) :
    IsBytes ((coordinator o U hd name salt n s b).2 j) := by
  unfold coordinator
  split
  · refine ib_app (ib_app (ib_flatY _) fun x hx => ?_) (ib_flatY _)
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    exact ib_cut (hb i (keyPlaces_sub _ _ i hi)) _ _ x hx
  · rw [later_split]
    refine laterOf_bytes o U hd n s hs (fun j => ?_) (fun i j => ?_) j
    · unfold sumR
      split
      · exact ib_nil
      · split
        · exact ib_sumFor (peers_sub U hd n) hb j
        · exact fun x hx => by rw [List.eq_of_mem_replicate hx]; omega
    · simp only [textR]
      split
      · exact ib_nil
      · exact ib_tag _ _ _
theorem coordinator_eq (h : ∀ i ∈ (U.par hd).places, b i = b' i) : coordinator o U hd name salt n s b = coordinator o U hd name salt n s b' := by
  unfold coordinator
  split
  · have e1 : ((U.par hd).places.map fun i => yAt (b i) 0) = (U.par hd).places.map fun i => yAt (b' i) 0 :=
      List.map_congr_left fun i hi => by rw [h i hi]
    have e2 : (fun j => (keyPlaces (U.par hd) j).map fun i => cut (b i) (64 + 1088 * (keyPlaces (U.par hd) i).idxOf j) 1088) =
        fun j => (keyPlaces (U.par hd) j).map fun i => cut (b' i) (64 + 1088 * (keyPlaces (U.par hd) i).idxOf j) 1088 :=
      funext fun j => List.map_congr_left fun i hi => by rw [h i (keyPlaces_sub _ _ i hi)]
    have e3 := fun j => congrFun e2 j
    simp only [coordinatorFirst, e1, e3]
  · have e1 : sumR U hd n b = sumR U hd n b' := by
      unfold sumR; rw [sumFor_congr (peers_sub U hd n) h]
    have e2 : textR o U hd n s b = textR o U hd n s b' := funext fun i => by
      by_cases sp : Speaks (U.par hd) n i
      · have hi := speaks_places sp
        simp only [textR]
        rw [h i hi, inside_congr o (peers_sub U hd n) h _ _ _ hi]
      · simp only [textR, sp, not_false_eq_true, if_true]
    rw [later_split, later_split, e1, e2]
theorem coordinator_congr (h : ∀ i ∈ (U.par hd).places, b i = b' i) :
    (coordinator o U hd name salt n s b).1 = (coordinator o U hd name salt n s b').1 ∧
    ∀ j ∈ (U.par hd).places, (coordinator o U hd name salt n s b).2 j = (coordinator o U hd name salt n s b').2 j := by
  rw [coordinator_eq o U hd name n s h]; exact ⟨rfl, fun _ _ => rfl⟩
theorem hears_places {R : Par} {n : Nat} {j : Place} (h : Hears R n j) : j ∈ R.places := speaks_places h.1
end
section
variable (o : Ops) (R : Par) (rs : RS) {t : Nat} {I : List Nat} (M : Bytes) {b b' : Place → Bytes}
theorem codeBytes_bytes (I : List Nat) : IsBytes (codeBytes I) := ib_flat fun _ _ => ib_le _ _
theorem others_sub : ∀ i, ∀ x ∈ others R i, x ∈ R.S := fun _ _ hx => (List.mem_filter.1 hx).1
theorem echo_bytes (ht : t < 256) (len : Nat) (b : Place → Bytes) {sum : Place → Bytes} {j : Place} (hs : IsBytes (sum j)) :
    IsBytes (echoReply R t len b sum j) := by
  refine ib_cons ht (ib_wire _ (fun _ e => nomatch e) (fun i => ?_) hs)
  show IsBytes ((if _ then _ else _ : Text).tag j)
  split
  · exact ib_tag _ _ _
  · exact ib_nil
theorem phase_bytes (ht : t < 256) (hI : Shape I) (hb : ∀ i ∈ R.S, IsBytes (b i)) (j : Place) :
    IsBytes (reply1 o R rs t I M b j) ∧ IsBytes (reply2 R t I b j) ∧ IsBytes (freeIn o R t I b j) := by
  refine ⟨echo_bytes R ht _ _ (ib_sumFor (others_sub R) hb j), echo_bytes R ht _ _ ib_nil, ?_⟩
  unfold freeIn
  split
  · next g e =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some e)
    have l : (nonces I).length ≤ 4 := by
      have := hI.2.2.1
      simp only [nonces, List.length_map, List.length_dropLast]; omega
    exact ib_cons ht (ib_cons (by omega) (ib_encP _))
  · exact ib_cons ht (ib_cons (by omega) (ib_encP _))
theorem echo_congr (len : Nat) (h : ∀ i ∈ R.S, b i = b' i) (sum : Place → Bytes) : echoReply R t len b sum = echoReply R t len b' sum := by
  have e : (fun i => if i ∈ R.S then (postForm R.S (.echo, len, 0) i).read (b i) else ({} : Text)) =
      fun i => if i ∈ R.S then (postForm R.S (.echo, len, 0) i).read (b' i) else ({} : Text) := funext fun i => by
    split
    · next hi => rw [h i hi]
    · rfl
  have e' := fun i => congrFun e i
  funext j
  simp only [echoReply, e']
theorem valV_congr {G : List Place} {e e' : Place → E2E.Vec} (h : ∀ i ∈ G, e i = e' i) (len : Nat × Nat) : valV G e len = valV G e' len := by
  have h1 : valAt ptP G (fun j => (e j).p) = valAt ptP G fun j => (e' j).p := funext fun n => interp_congr (fun i hi => by simp only [h i hi]) _
  have h2 : valAt ptQ G (fun j => (e j).q) = valAt ptQ G fun j => (e' j).q := funext fun n => interp_congr (fun i hi => by simp only [h i hi]) _
  unfold valV; rw [h1, h2]
theorem sumV_congr {G : List Place} {e e' : Place → E2E.Vec} (h : ∀ i ∈ G, e i = e' i) (len : Nat × Nat) : sumV G len e = sumV G len e' := by
  have h1 : (fun n => lsum G fun i => (e i).p.getD n 0) = fun n => lsum G fun i => (e' i).p.getD n 0 :=
    funext fun n => lsum_congr fun i hi => by rw [h i hi]
  have h2 : (fun n => lsum G fun i => (e i).q.getD n 0) = fun n => lsum G fun i => (e' i).q.getD n 0 :=
    funext fun n => lsum_congr fun i hi => by rw [h i hi]
  unfold sumV; rw [h1, h2]
theorem phase_congr (h : ∀ i ∈ R.S, b i = b' i) :
    (∀ j, reply1 o R rs t I M b j = reply1 o R rs t I M b' j ∧ reply2 R t I b j = reply2 R t I b' j ∧ freeIn o R t I b j = freeIn o R t I b' j) ∧
    psiOf o R rs I M b = psiOf o R rs I M b' ∧ keyFrom R b = keyFrom R b' ∧ chalIxOf o R I b = chalIxOf o R I b' ∧
    ∀ ψ g, response o R rs I ψ b g = response o R rs I ψ b' g := by
  have e1 : ∀ i ∈ R.S, opened1 o R rs I M b i = opened1 o R rs I M b' i := fun i hi => inside_congr o (others_sub R) h _ _ _ hi
  have e2 : keyFrom R b = keyFrom R b' := by
    funext i g
    unfold keyFrom
    rw [sumV_congr (e' := fun l => (({ sum := (60 * R.S.length, 0) } : Form).read (b' l)).m.sum) fun l hl => by rw [h l hl]]
  have e3 : ∀ i ∈ R.S, ∀ g, unlock o R I b i g = unlock o R I b' i g := fun i hi g => by unfold unlock; rw [h i hi, e2]
  have e4 : chalIxOf o R I b = chalIxOf o R I b' := by
    have : (fun g => decide (∀ i, EncResps R I g i → (unlock o R I b i g).take 32 = List.replicate 32 0)) =
        fun g => decide (∀ i, EncResps R I g i → (unlock o R I b' i g).take 32 = List.replicate 32 0) :=
      funext fun g => decide_eq_decide.2 (forall_congr' fun i => forall_congr' fun hl => by rw [e3 i hl.1])
    unfold chalIxOf; rw [this]
  refine ⟨fun j => ⟨?_, ?_, ?_⟩, ?_, e2, e4, fun ψ g => funext fun n => ?_⟩
  · unfold reply1; rw [echo_congr R 10 e1, sumFor_congr (others_sub R) h]
  · unfold reply2; rw [echo_congr R _ h]
  · unfold freeIn; rw [e4, e2]
  · unfold psiOf
    rw [valV_congr (e' := fun i => ((postForm R.S (.echo, 10, 0) i).read (opened1 o R rs I M b' i)).m.ent) fun i hi => by rw [e1 i hi]]
  · unfold response
    rw [interp_congr (w := fun i => nat (num (cut (unlock o R I b' i g) (32 + 3 * n) 3))) fun i hi => by rw [e3 i (List.mem_filter.1 hi).1]]
end
end Threshold.Moulin.Hon
