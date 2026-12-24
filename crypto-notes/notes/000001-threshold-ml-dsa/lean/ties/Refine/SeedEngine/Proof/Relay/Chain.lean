import Refine.SeedEngine.Proof.Relay.Base
/-! # The coordinator and the targets have one chain -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}

theorem mem_ranks {j : ℕ} : j ∈ ranks P ↔ j < (allTargets P).length := List.mem_range
theorem map_holder (P : Plan) : (ranks P).map (holder P) = allTargets P :=
  List.ext_getElem (by simp [ranks]) fun i h1 h2 => by simp [ranks, holder, h2]
theorem holder_inj {j v : ℕ} (hj : j ∈ ranks P) (hv : v ∈ ranks P) (e : holder P j = holder P v) : j = v := by
  rw [mem_ranks] at hj hv
  rw [holder, holder, getElem!_pos (allTargets P) j hj, getElem!_pos (allTargets P) v hv] at e
  exact (List.Nodup.getElem_inj_iff (listed_nodup _)).1 e
theorem holder_mem {j : ℕ} (hj : j ∈ ranks P) : holder P j ∈ allTargets P := map_holder P ▸ List.mem_map_of_mem hj
theorem mem_senders {s : Step} {j : ℕ} : j ∈ sendersOf P s ↔ j ∈ ranks P ∧ Sends s (holder P j) := by simp [sendersOf]
theorem senders_nodup (s : Step) : (sendersOf P s).Nodup := List.nodup_range.filter _
/-- The senders of a place, as holders. -/
theorem senders_holders (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) :
    (sendersOf P (step P p)).map (holder P) = listed (step P p).senders.val := by
  have e : (sendersOf P (step P p)).map (holder P) = (allTargets P).filter fun j => decide (Sends (step P p) j) := by
    conv_rhs => rw [← map_holder P, List.filter_map]
    rfl
  rw [e, allTargets, listed, listed, List.filter_filter]
  refine List.filter_congr fun j _ => ?_
  by_cases c : Sends (step P p) j
  · have := h.sender_prepares hp c
    have c' : (step P p).senders.val.testBit j = true := c
    simp [c, c', this]
  · have c' : (step P p).senders.val.testBit j = false := by simpa [Sends] using c
    simp [c, c']

theorem unpacked_of_kind (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (h1 : (step P p).kind ≠ .Kept) (h2 : (step P p).kind ≠ .Open) :
    (step P p).packed = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h.steps p hp
  cases e : (step P p).packed with
  | none => rfl
  | some k => rcases (hk k e).2.2.2.2.2 with c | c <;> contradiction
theorem sent_of_kind (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (h1 : (step P p).kind ≠ .Kept) (h2 : (step P p).kind ≠ .Open) :
    sent (step P p) = size (step P p) := by simp [sent, unpacked_of_kind h hp h1 h2]
theorem ringBytes_pos {ring : Ring} (hr : RingOk ring) {c : ℕ} (hc : 0 < c) : 0 < ringBytes ring c := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨n, rfl | rfl, p, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp only [ringBytes]
  any_goals omega
  · have := Nat.mul_pos hc p; omega
  · exact Nat.mul_pos (by omega) hc
/-- A holder gets bytes from the sum of a place exactly if Gets says so. -/
theorem replied_pos (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (v : ℕ) : 0 < replied (step P p) v ↔ Gets (step P p) v := by
  have pos := ringBytes_pos (h.sized hp).ring (h.sized hp).pos
  have hs := sent_of_kind h hp
  have ok := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hc := (h.sized hp).pos
  unfold replied Gets
  unfold size at hs ⊢
  cases e : (step P p).kind with
  | Cut k =>
    simp only [e] at ok
    have : 0 < (step P p).count.val * k.kept.val := Nat.mul_pos hc ok.2.2.2.2.2.1
    simp only [iff_true]
    omega
  | Kept => simpa using pos
  | Open => simpa using pos
  | Sum => simpa using pos
  | Input j => simp only [e] at hs; rw [hs nofun nofun]; dsimp only; split <;> simp_all
  | Note j => simp only [e] at hs; rw [hs nofun nofun]; dsimp only; split <;> simp_all
  | Loose j => simp only [e] at hs; rw [hs nofun nofun]; dsimp only; split <;> simp_all

theorem place_lt (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {i : ℕ} (hi : i < (places P r).length) :
    (places P r)[i]! < P.steps.val.length := by
  rw [getElem!_pos (places P r) i hi]
  exact ((h.mem_places h1 h2).1 (List.getElem_mem hi)).1
/-- The part of a sender lies in a message of the stated length. -/
theorem part_fits {r i j : ℕ} (hi : i < (places P r).length) (hj : Sends (step P (places P r)[i]!) j) :
    sentBy P r j ((places P r).take i) + sent (step P (places P r)[i]!) ≤ sentBy P r j (places P r) := by
  have e : (places P r).take (i + 1) = (places P r).take i ++ [(places P r)[i]!] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos (places P r) i hi]; rfl
  have := sentBy_mono (P := P) r j (List.take_sublist (i + 1) (places P r))
  rwa [e, sentBy_append, if_pos hj] at this
theorem part_length {r : ℕ} {m : List Bytes} (hf : Fits P r m) {i j : ℕ} (hi : i < (places P r).length)
    (hj : j ∈ sendersOf P (step P (places P r)[i]!)) : (partIn P r m i j).length = sent (step P (places P r)[i]!) := by
  obtain ⟨a, b⟩ := mem_senders.1 hj
  exact piece_length ((hf j a).1 ▸ (part_fits hi b).trans (Nat.le_add_right ..))
theorem has_sumOf {ring : Ring} (hr : RingOk ring) {c : ℕ} {parts : List Bytes} {v : Vec} (e : sumOf ring c parts = some v) : v.Has ring c := by
  obtain ⟨l, e', rfl⟩ := Option.map_eq_some_iff.1 e
  rw [mapM_some] at e'
  have all : ∀ x ∈ l, x.Has ring c := fun x hx => by
    have : some x ∈ parts.map (decode ring c) := e' ▸ List.mem_map_of_mem hx
    obtain ⟨b, -, hb⟩ := List.mem_map.1 this
    exact has_of_decode hr hb
  have fold (l : List Vec) (z : Vec) (hz : z.Has ring c) (all : ∀ x ∈ l, x.Has ring c) : (l.foldl Vec.add z).Has ring c := by
    induction l generalizing z with
    | nil => exact hz
    | cons x l ih => exact ih _ (hz.add (all x (by simp))) fun y hy => all y (by simp [hy])
  exact fold l _ (Vec.has_zero ring c) all
theorem has_unpacked (r : ℕ) (m : List Bytes) (i : ℕ) (hr : (step P (places P r)[i]!).ring = .Bit ∨ (step P (places P r)[i]!).ring = .Residue ∨
    (∃ n, (step P (places P r)[i]!).ring = .Z n) ∨ (step P (places P r)[i]!).ring = .Short) :
    (unpacked P r m i).Has (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val := by
  unfold unpacked
  generalize step P (places P r)[i]! = s at *
  rcases hr with c | c | ⟨n, c⟩ | c
  · simp [c, Vec.Has, Vec.ks]
  · simp [c, Vec.Has, Vec.qs]
  · simp only [c, reduceCtorEq, if_false, numbersOf_eq]
    exact two_has _ (by simp)
  · simp [c, Vec.Has, Vec.ss]
/-- The answer at a place that is not cut. -/
theorem whole_answer (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} {i : ℕ} (hi : i < (places P r).length) {a : Answer}
    (e : answer P r m i = some a) (hk : ∀ k, (step P (places P r)[i]!).kind ≠ .Cut k) :
    a.place = step P (places P r)[i]! ∧ a.lists = [] ∧ a.sum.length = size (step P (places P r)[i]!) ∧
    ((step P (places P r)[i]!).packed = none → ∃ v, a.sum = encode (deg P) (step P (places P r)[i]!).ring v ∧
      sumOf (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val
        ((sendersOf P (step P (places P r)[i]!)).map (partIn P r m i)) = some v) := by
  have hp := place_lt h h1 h2 hi
  have hpk := (h.steps _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sz : size (step P (places P r)[i]!) = ringBytes (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val := by
    unfold size; split
    · exact absurd ‹_› (hk _)
    · rfl
  unfold answer at e
  dsimp only at e
  split at e
  · exact absurd ‹_› (hk _)
  obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  refine ⟨rfl, rfl, ?_, fun c => ⟨v, rfl, by rwa [if_neg (by rw [c]; simp)] at e'⟩⟩
  rw [sz]
  refine Vec.Has.encode_length ?_ (h.sized hp).ring
  split at e'
  · rename_i c
    obtain ⟨k, c⟩ := Option.isSome_iff_exists.1 c
    cases e'
    exact has_unpacked r m i (hpk k c).2.2.2.2.1
  · exact has_sumOf (h.sized hp).ring e'
/-- The answer at a cut place. -/
theorem cut_answer {r : ℕ} {m : List Bytes} {i : ℕ} {a : Answer} (e : answer P r m i = some a) {k : Cut}
    (hk : (step P (places P r)[i]!).kind = .Cut k) :
    a.place = step P (places P r)[i]! ∧ a.sum.length = ((step P (places P r)[i]!).count.val * k.kept.val + 7) / 8 ∧
    a.lists = (sendersOf P (step P (places P r)[i]!)).map fun j => (j, (partIn P r m i j).take (listBytes (step P (places P r)[i]!) k)) := by
  unfold answer at e
  simp only [hk] at e
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨rfl, by simp, by simp⟩
theorem list_length (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {k : Cut} (hk : (step P (places P r)[i]!).kind = .Cut k) {j : ℕ}
    (hj : j ∈ sendersOf P (step P (places P r)[i]!)) : listBytes (step P (places P r)[i]!) k ≤ sent (step P (places P r)[i]!) ∧
    ((partIn P r m i j).take (listBytes (step P (places P r)[i]!) k)).length = listBytes (step P (places P r)[i]!) k := by
  have : listBytes (step P (places P r)[i]!) k ≤ sent (step P (places P r)[i]!) := by
    rw [sent_of_kind h (place_lt h h1 h2 hi) (by rw [hk]; nofun) (by rw [hk]; nofun), size]
    simp only [hk, listBytes]
    omega
  exact ⟨this, by rw [List.length_take, part_length hf hi hj, Nat.min_eq_left this]⟩
theorem others_card (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {v : ℕ} (hv : v ∈ ranks P) :
    ((sendersOf P (step P p)).filter (· ≠ v)).length = ((members (step P p).senders.val).erase (holder P v)).card := by
  have e : ((sendersOf P (step P p)).filter (· ≠ v)).map (holder P) = (listed (step P p).senders.val).filter (· ≠ holder P v) := by
    rw [← senders_holders h hp, List.filter_map]
    congr 1
    refine List.filter_congr fun j hj => ?_
    have := holder_inj (mem_senders.1 hj).1 hv
    by_cases c : j = v
    · simp [c]
    · simp [c, mt this c]
  rw [← List.length_map (holder P), e, ← List.toFinset_card_of_nodup ((listed_nodup _).filter _)]
  congr 1
  ext j
  simp [← listed_toFinset, and_comm]
/-- What one answer adds to the reply to rank v has the length that the plan states. -/
theorem answer_length (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {a : Answer} (e : answer P r m i = some a) {v : ℕ} (hv : v ∈ ranks P) :
    a.place = step P (places P r)[i]! ∧ (replyTo P [a] v).length = replied (step P (places P r)[i]!) (holder P v) := by
  have hp := place_lt h h1 h2 hi
  rw [replyTo, List.flatMap_singleton, List.length_append]
  by_cases c : ∃ k, (step P (places P r)[i]!).kind = .Cut k
  · obtain ⟨k, hk⟩ := c
    obtain ⟨e1, e2, e3⟩ := cut_answer e hk
    refine ⟨e1, ?_⟩
    rw [e1, if_pos (by rw [Gets, hk]; trivial), e2, e3, List.filter_map, List.flatMap_map, replied]
    simp only [hk]
    rw [← others_card h hp hv, List.flatMap_def, flatten_length (n := listBytes (step P (places P r)[i]!) k), List.length_map, Nat.mul_comm]
    · rfl
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact (list_length h h1 h2 hf hi hk (List.mem_of_mem_filter hj)).2
  · obtain ⟨e1, e2, e3, -⟩ := whole_answer h h1 h2 hi e fun k hk => c ⟨k, hk⟩
    refine ⟨e1, ?_⟩
    have hs := sent_of_kind h hp
    rw [e1, e2]
    unfold replied Gets
    cases hk : (step P (places P r)[i]!).kind with
    | Cut k => exact absurd ⟨k, hk⟩ c
    | Kept => simpa using e3
    | Open => simpa using e3
    | Sum => simpa using e3
    | Input j => simp only [hk] at hs; rw [hs nofun nofun]; dsimp only; split <;> simp_all
    | Note j => simp only [hk] at hs; rw [hs nofun nofun]; dsimp only; split <;> simp_all
    | Loose j => simp only [hk] at hs; rw [hs nofun nofun]; dsimp only; split <;> simp_all

/-- The pieces l take exactly these bytes of the reply and of the own lists, and give e. -/
def Splits (l : List (Bool × ℕ × Bool)) (reply own e : Bytes) : Prop :=
  ∀ l' reply' own', rebuild (l ++ l') (reply ++ reply') (own ++ own') = e ++ rebuild l' reply' own'
theorem Splits.nil : Splits [] [] [] [] := fun _ _ _ => rfl
theorem Splits.own {len : ℕ} {c : Bool} {b : Bytes} (h : b.length = len) : Splits [(true, len, c)] [] b b := fun l' reply' own' => by
  simp only [List.singleton_append, List.nil_append, rebuild, List.take_left' h, List.drop_left' h]
theorem Splits.reply {len : ℕ} {c : Bool} {b : Bytes} (h : b.length = len) : Splits [(false, len, c)] b [] (if c then b else []) :=
  fun l' reply' own' => by simp only [List.singleton_append, List.nil_append, rebuild, List.take_left' h, List.drop_left' h]
theorem Splits.append {l l' a a' b b' e e'} (h : Splits l a b e) (h' : Splits l' a' b' e') : Splits (l ++ l') (a ++ a') (b ++ b') (e ++ e') :=
  fun x y z => by simp only [List.append_assoc, h _ _ _, h' _ _ _]
theorem Splits.flatMap {α : Type} {L : List α} {f : α → _} {g o e : α → Bytes} (h : ∀ x ∈ L, Splits (f x) (g x) (o x) (e x)) :
    Splits (L.flatMap f) (L.flatMap g) (L.flatMap o) (L.flatMap e) := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))
theorem flatMap_single {L : List ℕ} (hL : L.Nodup) (v : ℕ) (f : ℕ → Bytes) :
    (L.flatMap fun j => if j = v then f j else []) = if v ∈ L then f v else [] := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, ih hL.2]
    by_cases c : x = v
    · subst c; simp [hL.1]
    · simp [c, Ne.symm c]
theorem flatMap_filter {L : List ℕ} (v : ℕ) (f : ℕ → Bytes) :
    (L.filter (· ≠ v)).flatMap f = L.flatMap fun j => if j = v then [] else f j := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases c : x = v <;> simp_all [List.filter_cons]
@[simp] theorem piece_zero (b : Bytes) (a : ℕ) : piece b a 0 = [] := by simp [piece]
/-- The own list of a place, as ownLists reads it. -/
def ownAt (P : Plan) (r v : ℕ) (b : Bytes) (i : ℕ) : Bytes :=
  let s := step P (places P r)[i]!
  piece b (sentBy P r v ((places P r).take i)) (if Sends s v then match s.kind with
    | .Input _ | .Note _ => size s
    | .Cut k => listBytes s k
    | _ => 0 else 0)
/-- The sum of a list is the part of its one sender. -/
theorem list_sum (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} {i : ℕ} (hi : i < (places P r).length) {a : Answer}
    (e : answer P r m i = some a) {v : ℕ} (hv : v ∈ ranks P) (hk : ∀ k, (step P (places P r)[i]!).kind ≠ .Cut k)
    (k1 : (step P (places P r)[i]!).kind ≠ .Kept) (k2 : (step P (places P r)[i]!).kind ≠ .Open)
    (hs : (step P (places P r)[i]!).senders.val = 2 ^ holder P v) : a.sum = partIn P r m i v := by
  have hp := place_lt h h1 h2 hi
  obtain ⟨y, e1, e2⟩ := (whole_answer h h1 h2 hi e hk).2.2.2 (unpacked_of_kind h hp k1 k2)
  have one : sendersOf P (step P (places P r)[i]!) = [v] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (senders_nodup _) (List.nodup_singleton v)).2 fun j => ?_)
    rw [mem_senders, Sends, hs, List.mem_singleton, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun c => holder_inj c.1 hv c.2.symm, fun c => by subst c; exact ⟨hv, rfl⟩⟩
  rw [one] at e2
  obtain ⟨l, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
  rw [mapM_some] at e3
  obtain ⟨x, rfl⟩ : ∃ x, l = [x] := List.length_eq_one_iff.1 (by simpa using (congrArg List.length e3).symm)
  have e3 : decode _ _ (partIn P r m i v) = some x := (List.cons.inj e3).1
  rw [e1, List.foldl_cons, List.foldl_nil, (has_of_decode (h.sized hp).ring e3).zero_add, (encode_decode' h.degree (h.sized hp).ring e3).1]
theorem place_splits (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {a : Answer} (e : answer P r m i = some a) {v : ℕ} (hv : v ∈ ranks P) :
    Splits (portions (step P (places P r)[i]!) (holder P v)) (replyTo P [a] v) (ownAt P r (holder P v) m[v]! i) (chained [a]) := by
  have hp := place_lt h h1 h2 hi
  have len := (answer_length h h1 h2 hf hi e hv).2
  have ok := (h.steps _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have whole := whole_answer h h1 h2 hi e
  have one := list_sum h h1 h2 hi e hv
  have hs := sent_of_kind h hp
  rw [replyTo, List.flatMap_singleton] at len ⊢
  rw [chained, List.flatMap_singleton]
  unfold portions ownAt
  have list (j : Usize) (hk : (step P (places P r)[i]!).kind = .Input j ∨ (step P (places P r)[i]!).kind = .Note j)
      (hj : (step P (places P r)[i]!).senders.val = 2 ^ j.val) :
      Splits [(decide (j.val = holder P v), size (step P (places P r)[i]!), true)]
        ((a.lists.filter (·.1 ≠ v)).flatMap (·.2) ++ if Gets a.place (holder P v) then a.sum else [])
        (piece m[v]! (sentBy P r (holder P v) ((places P r).take i))
          (if Sends (step P (places P r)[i]!) (holder P v) then size (step P (places P r)[i]!) else 0))
        (a.lists.flatMap (·.2) ++ if IsLoose a.place then [] else a.sum) := by
    have k0 : ∀ k, (step P (places P r)[i]!).kind ≠ .Cut k := fun k => by rcases hk with c | c <;> rw [c] <;> nofun
    have k1 : (step P (places P r)[i]!).kind ≠ .Kept := by rcases hk with c | c <;> rw [c] <;> nofun
    have k2 : (step P (places P r)[i]!).kind ≠ .Open := by rcases hk with c | c <;> rw [c] <;> nofun
    obtain ⟨e1, e2, e3, -⟩ := whole k0
    have g : Gets a.place (holder P v) ↔ j.val ≠ holder P v := by rw [e1, Gets]; rcases hk with c | c <;> rw [c]
    have l : ¬ IsLoose a.place := by rw [e1]; rintro ⟨t, ht⟩; rcases hk with c | c <;> rw [c] at ht <;> cases ht
    have s : Sends (step P (places P r)[i]!) (holder P v) ↔ j.val = holder P v := by
      rw [Sends, hj, Nat.testBit_two_pow, decide_eq_true_eq]
    rw [e2, if_neg l]
    by_cases c : j.val = holder P v
    · rw [if_neg (g.not.2 (not_not.2 c)), if_pos (s.2 c), decide_eq_true c, ← hs k1 k2, ← partIn, ← one k0 k1 k2 (c ▸ hj)]
      exact .own (e3.trans (hs k1 k2).symm)
    · rw [if_pos (g.2 c), if_neg (s.not.2 c), decide_eq_false c, piece_zero]
      exact .reply (c := true) e3
  have rest (k0 : ∀ k, (step P (places P r)[i]!).kind ≠ .Cut k) (g : Gets (step P (places P r)[i]!) (holder P v))
      (l : ¬ IsLoose (step P (places P r)[i]!)) : Splits [(false, size (step P (places P r)[i]!), true)]
        ((a.lists.filter (·.1 ≠ v)).flatMap (·.2) ++ if Gets a.place (holder P v) then a.sum else [])
        (piece m[v]! (sentBy P r (holder P v) ((places P r).take i)) (if Sends (step P (places P r)[i]!) (holder P v) then 0 else 0))
        (a.lists.flatMap (·.2) ++ if IsLoose a.place then [] else a.sum) := by
    obtain ⟨e1, e2, e3, -⟩ := whole k0
    rw [e1, e2, if_pos g, if_neg l, ite_self, piece_zero]
    exact .reply (c := true) e3
  cases hk : (step P (places P r)[i]!).kind with
  | Input j => simp only [hk] at ok ⊢; exact list j (.inl hk) ok.2.1
  | Note j => simp only [hk] at ok ⊢; exact list j (.inr hk) ok.2.1
  | Kept => simp only [hk]; exact rest (by rw [hk]; nofun) (by rw [Gets, hk]; trivial) (by unfold IsLoose; rw [hk]; nofun)
  | Open => simp only [hk]; exact rest (by rw [hk]; nofun) (by rw [Gets, hk]; trivial) (by unfold IsLoose; rw [hk]; nofun)
  | Sum => simp only [hk]; exact rest (by rw [hk]; nofun) (by rw [Gets, hk]; trivial) (by unfold IsLoose; rw [hk]; nofun)
  | Loose t =>
    obtain ⟨e1, e2, -, -⟩ := whole (by rw [hk]; nofun)
    simp only [hk, ite_self, piece_zero]
    rw [if_pos (show IsLoose a.place from ⟨t, e1 ▸ hk⟩)]
    have := Splits.reply (c := false) len
    rwa [e2] at this ⊢
  | Cut k =>
    obtain ⟨e1, e2, e3⟩ := cut_answer e hk
    have ll := fun j => list_length h h1 h2 hf hi hk (j := j)
    simp only [hk]
    rw [e1, if_pos (show Gets _ _ by rw [Gets, hk]; trivial), if_neg (show ¬ IsLoose _ by unfold IsLoose; rw [hk]; nofun), e3, ← senders_holders h hp, List.map_map,
      List.filter_map, List.flatMap_map, List.flatMap_map, List.map_eq_flatMap]
    have own : piece m[v]! (sentBy P r (holder P v) ((places P r).take i))
        (if Sends (step P (places P r)[i]!) (holder P v) then listBytes (step P (places P r)[i]!) k else 0) =
        ((sendersOf P (step P (places P r)[i]!)).flatMap fun j =>
          if j = v then (partIn P r m i j).take (listBytes (step P (places P r)[i]!) k) else []) ++ [] := by
      rw [flatMap_single (senders_nodup _), List.append_nil]
      by_cases c : Sends (step P (places P r)[i]!) (holder P v)
      · have hm := mem_senders.2 ⟨hv, c⟩
        rw [if_pos c, if_pos hm, partIn, piece, piece, List.take_take, Nat.min_eq_left (ll v hm).1]
      · rw [if_neg c, if_neg fun hm => c (mem_senders.1 hm).2, piece_zero]
    rw [own]
    refine Splits.append ?_ (.reply (c := true) e2)
    refine (congrArg (Splits _ · _ _) (flatMap_filter v _)).mpr (.flatMap fun j hj => ?_)
    by_cases c : j = v
    · subst c
      simpa using Splits.own (c := true) (ll j hj).2
    · have : holder P j ≠ holder P v := mt (holder_inj (mem_senders.1 hj).1 hv) c
      simpa [c, this] using Splits.reply (c := true) (ll j hj).2

/-- If a round passes, there is one answer for each place. -/
theorem answers_of_passes {r : ℕ} {m : List Bytes} (h : Passes P r m) :
    ∃ A : ℕ → Answer, (∀ i < (places P r).length, answer P r m i = some (A i)) ∧ answers P r m = (List.range (places P r).length).map A := by
  let A : ℕ → Answer := fun i => (answer P r m i).getD ⟨default, [], [], id⟩
  have hA : ∀ i < (places P r).length, answer P r m i = some (A i) := fun i hi => by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (h.2.1 i hi)
    simp [A, e]
  refine ⟨A, hA, ?_⟩
  rw [answers, if_pos h.1, List.takeWhile_eq_self_iff.2 fun i hi => h.2.1 i (List.mem_range.1 hi), ← List.filterMap_eq_map]
  exact List.filterMap_congr fun i hi => hA i (List.mem_range.1 hi)
theorem range_places (l : List ℕ) : l = (List.range l.length).map (l[·]!) :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [h1]
theorem toward_length {rings : List Ring} (hr : ∀ x ∈ rings, RingOk x) {senders m v b} (e : toward P rings senders m v = some b) :
    b.length = eachBytes rings := by
  obtain ⟨L, e', rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  have e := mapM_some.1 e'
  have ll : L.length = rings.length := by simpa using (congrArg List.length e).symm
  rw [List.length_flatten, eachBytes]
  refine congrArg List.sum (List.ext_getElem (by simp [ll]) fun i h1 h2 => ?_)
  have hi : i < rings.length := by simpa using h2
  have := List.getElem_of_eq e (i := i) (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this ⊢
  obtain ⟨y, d, ey⟩ := Option.map_eq_some_iff.1 this
  have ok := hr _ (List.getElem_mem hi)
  rw [getElem!_pos rings i hi] at d ey
  rw [← ey, (has_sumOf ok d).encode_length ok]
/-- A batch has no Verdict inside a round. -/
theorem verdictTo_batch (h : Regular P) (hb : P.run = false) (r m v) : verdictTo P r m v = some [] := by rw [verdictTo, h.ringsIn_batch hb]; rfl
theorem shortPoints_none {r : ℕ} (h : bundle P r .Short = 0) (b : Bytes) : shortPoints P r b = some [] := by
  simp [shortPoints, h, ringBytes, piece, unpackS, unpack, number, split]
theorem oneChain_holds : OneChain := by
  intro P h r m h1 h2 hp v hv
  obtain ⟨A, hA, e⟩ := answers_of_passes hp
  have e1 : replyTo P (answers P r m) v = (List.range (places P r).length).flatMap fun i => replyTo P [A i] v := by
    rw [e, replyTo, List.flatMap_map]; simp only [replyTo, List.flatMap_singleton]
  have e2 : chained (answers P r m) = (List.range (places P r).length).flatMap fun i => chained [A i] := by
    rw [e, chained, List.flatMap_map]; simp only [chained, List.flatMap_singleton]
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 (hp.2.2 v hv)
  have lb := toward_length (fun x hx => (h.ringsIn_check hx).ok) eb
  simp only [eb, Option.getD_some, List.length_append, lb, tailBytes, Nat.add_right_cancel_iff]
  constructor
  · rw [e1, repliedTo, List.length_flatMap]
    conv_rhs => rw [range_places (places P r), List.map_map]
    exact congrArg List.sum (List.map_congr_left fun i hi =>
      (answer_length h h1 h2 hp.1 (List.mem_range.1 hi) (hA i (List.mem_range.1 hi)) hv).2)
  · have := Splits.flatMap (L := List.range (places P r).length) (fun i hi =>
      place_splits h h1 h2 hp.1 (List.mem_range.1 hi) (hA i (List.mem_range.1 hi)) hv) [] b []
    simp only [List.append_nil, rebuild] at this
    rw [e1, e2, ← this, rebuilt]
    congr 1
    conv_lhs => rw [range_places (places P r), List.flatMap_map]

end Refine.SeedEngine.Batch.Proof.Relay
