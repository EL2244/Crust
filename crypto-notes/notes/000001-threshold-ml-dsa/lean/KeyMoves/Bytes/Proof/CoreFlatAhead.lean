import KeyMoves.Bytes.Proof.CoreBase

/-! # The calls ahead of an act go to oracles only, and their number is bounded by the strings of the act -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type} {n m : ℕ} {ok : Call F → Prop}

theorem sum_filter_le {X : Type} (l : List X) (p : X → Bool) (w : X → ℕ) : ((l.filter p).map w).sum ≤ (l.map w).sum :=
  (List.filter_sublist.map w).sum_le_sum fun _ _ => Nat.zero_le _
theorem sum_add_const {X : Type} (l : List X) (a : ℕ) (w : X → ℕ) : (l.map fun x => a + w x).sum = a * l.length + (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
/-- The code makes calls that meet `ok` only, at most `n` on each path. -/
structure Asks (ok : Call F → Prop) (c : Code F α) (n : ℕ) : Prop where out : Flat ok (fun _ => 1) c.run n
/-- Calls for strings and decapsulations are allowed. -/
class Lets (ok : Call F → Prop) : Prop where (str : ∀ o, ok (.str o)) («open» : ∀ p c, ok (.kem (.open p c)))
namespace Asks
variable {c : Code F α} {f : α → Code F β}
theorem mono (h : Asks ok c n) (le : n ≤ m) : Asks ok c m := ⟨h.out.mono le⟩
theorem bind (h : Asks ok c n) (hf : ∀ a, Asks ok (f a) m) : Asks ok (c >>= f) (n + m) := ⟨h.out.bind fun | none => trivial | some a => (hf a).out⟩
theorem free (h : Asks ok c 0) (hf : ∀ a, Asks ok (f a) m) : Asks ok (c >>= f) m := (h.bind hf).mono (by omega)
theorem pure (a : α) : Asks ok (pure a : Code F α) n := ⟨trivial⟩
theorem failure : Asks ok (failure : Code F α) n := ⟨trivial⟩
theorem guard (p : Prop) [Decidable p] : Asks ok (guard p : Code F Unit) n := by unfold _root_.guard; split <;> exact ⟨trivial⟩
theorem need (x : Option α) : Asks ok (need x : Code F α) n := ⟨trivial⟩
theorem map {g : α → β} (h : Asks ok c n) : Asks ok (g <$> c) n := by rw [← bind_pure_comp]; exact h.bind (m := 0) fun _ => pure _
theorem given {x : Option α} (h : ∀ a, x = some a → Asks ok (f a) m) : Asks ok (Bytes.need x >>= f) m := by
  cases x
  exacts [⟨trivial⟩, h _ rfl]
theorem ask {c : Call F} (h : ok c) : Asks ok (ask c) 1 := ⟨h, le_rfl, fun _ => trivial⟩
theorem mapM {X : Type} {g : X → Code F α} {w : X → ℕ} (l : List X) (h : ∀ x, Asks ok (g x) (w x)) : Asks ok (l.mapM g) (l.map w).sum := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind (m := 0) fun _ => pure _
theorem forM {X : Type} {g : X → Code F Unit} {w : X → ℕ} (l : List X) (h : ∀ x, Asks ok (g x) (w x)) : Asks ok (l.forM g) (l.map w).sum := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact (h a).bind fun _ => ih
end Asks
variable [Lets ok]
theorem asks_str (o) : Asks ok (str o) 1 := .map (.ask (Lets.str o))
theorem asks_hash (w) : Asks ok (hash w) 1 := asks_str _
theorem asks_prf (k w) : Asks ok (prf k w) 2 := (asks_hash _).bind fun _ => .map (asks_str _)
theorem asks_mac (k w) : Asks ok (mac k w) 2 := (asks_hash _).bind fun _ => asks_str _
theorem asks_nonce (p i) : Asks ok (nonce p i) 1 := .map (.map (asks_str _))
theorem asks_sentLeaf (v nc a) : Asks ok (sentLeaf v nc a) 2 := (asks_str _).bind fun _ => (asks_str _).bind (m := 0) fun _ => .pure _
theorem asks_suOf (K kind L heard list) : Asks ok (suOf K kind L heard list) 2 := (asks_hash _).bind fun _ => asks_hash _
omit [Lets ok] in
theorem asks_seat (st p) : Asks ok (seat st p) 0 := .free (.guard _) fun _ => .need _
omit [Lets ok] in
theorem asks_member (st p) : Asks ok (member st p) 0 := .free (asks_seat ..) fun _ => .free (.need _) fun _ => .pure _
/-- The call for this encapsulation is allowed. -/
def Again (ok : Call F → Prop) (P : Public) (p : Place) (own K : Com (On T)) (j i : ℕ) : Prop := match slot P F p own K j i with
  | some x => ok (.kem (.link x))
  | none => ok (.coins p K j i)
omit [Lets ok] in
theorem asks_encaps {P p own K j i} (h : Again ok P p own K j i) : Asks ok (encaps P p own K j i) 1 := by
  refine .free (.guard _) fun _ => ?_
  unfold Again at h
  dsimp only; split <;> rename_i e <;> rw [e] at h
  exacts [(Asks.ask h).bind (m := 0) fun _ => .pure _, (Asks.ask h).map.bind (m := 0) fun _ => .pure _]
theorem member_eq (st : State (On T)) (p) : ∃ o, member (F := F) st p = need o ∧ ∀ y ∈ o, p < F.n ∧ (st.place p).seat = some (y.1, y.2.1) := by
  unfold member seat _root_.guard
  split
  · rename_i h
    rcases (st.place p).seat with _ | y; · exact ⟨none, rfl, nofun⟩
    rcases (st.place p).gen with _ | g
    exacts [⟨none, rfl, nofun⟩, ⟨some (y.1, y.2, g), rfl, by rintro _ ⟨⟩; exact ⟨h.1, rfl⟩⟩]
  · exact ⟨none, rfl, nofun⟩
theorem asks_decaps (p c) : Asks ok (decaps p c) 1 := by
  unfold decaps; split
  exacts [.map (.ask (Lets.open ..)), .failure]
theorem asks_runKey (r l) : Asks ok (runKey r l) 4 := by
  unfold runKey; split
  exacts [(asks_prf ..).bind fun _ => (asks_prf ..).bind (m := 0) fun _ => .pure _, .pure _]
theorem asks_stream (r l g x) : Asks ok (stream r l g x) 8 := ((asks_runKey ..).bind fun _ => asks_prf ..).bind fun _ => asks_prf ..
theorem asks_cover (k ks) : Asks ok (cover k ks) ks.length :=
  (Asks.mapM (w := fun _ => 1) _ fun _ => .map (asks_str _)).mono (by simp)
variable (P : Public) (st : State (On T)) (x : Act (On T))
theorem asks_needs (h : ∀ p i K j y, p < F.n → (st.place p).seat = some (K, j) → (st.place p).asked i = some y → Again ok P p K y.1.K (y.2 % 256) (y.2 / 256)) :
    Asks ok (needs (F := F) P st x) 3 := by
  cases x
  case openCoins => exact .free (.need _) fun _ => .free (.need _) fun _ => (asks_nonce ..).bind fun _ => (asks_sentLeaf ..).bind (m := 0) fun _ => .pure _
  case admit => exact .free (asks_seat ..) fun _ => .map ((asks_suOf ..).mono (by omega))
  case holdBare => exact .free (asks_member ..) fun _ => (asks_hash _).bind (m := 2) fun _ => .map ((asks_hash _).mono (by omega))
  case holdPadded => exact .free (asks_member ..) fun _ => (asks_hash _).bind fun _ => (asks_hash _).bind fun _ => .map (asks_hash _)
  case file p i _ =>
    obtain ⟨o, e, f⟩ := member_eq (F := F) st p
    simp only [needs, e]
    exact .given fun y hy => .given fun z hz => (asks_encaps (h p i _ _ z (f y hy).1 (f y hy).2 hz)).bind (m := 2) fun _ => .pure _
  all_goals exact .pure _
theorem asks_call (y : Need T) : Asks ok (y.call (F := F)) 2 := by
  cases y
  exacts [asks_mac .., (asks_hash _).mono (by omega)]
theorem asks_pads : Asks ok (pads' (F := F) P st x) (1025 + 2 * x.strings.length) := by
  cases x
  case roots p i part =>
    refine .free (.need _) fun r => (Asks.forM (w := fun g => 8 + (part g).keys.length) _ fun g =>
      (asks_stream ..).bind fun _ => (asks_cover ..).bind (m := 0) fun _ => .pure _).mono ((sum_filter_le ..).trans ?_)
    simp only [sum_add_const, Act.strings, List.length_flatMap, List.length_map, show lines.length = 128 from List.length_range']
    omega
  case file p i a =>
    refine .free (asks_member ..) fun _ => .free (.need _) fun _ => .free (.need _) fun _ => .free (.guard _) fun _ =>
      ((asks_decaps ..).bind fun _ => Asks.forM (w := fun y : ℕ × Cell (On T) × Wrap (On T) => 2 + y.2.2.keys.length) _ fun y =>
        (asks_prf ..).bind fun _ => (asks_cover ..).bind (m := 0) fun _ => .pure _).mono ((Nat.add_le_add_left (sum_filter_le ..) _).trans ?_)
    simp only [sum_add_const, Act.strings, Answer.strings, List.length_append, List.length_flatMap, List.length_cons, List.length_map, add_comm _ 1]
    omega
  all_goals exact .pure _
theorem ahead_asks (h : ∀ p i K j y, p < F.n → (st.place p).seat = some (K, j) → (st.place p).asked i = some y → Again ok P p K y.1.K (y.2 % 256) (y.2 / 256)) :
    Flat ok (fun _ => 1) (ahead (F := F) P st x) (16 * (256 + x.strings.length)) := by
  have a : Asks ok (do ((← needs P st x).take (256 + x.strings.length)).forM fun y => do let _ ← y.call : Code F Unit) (3 + 2 * (256 + x.strings.length)) :=
    (asks_needs P st x h).bind fun l => (Asks.forM (w := fun _ => 2) _ fun y => (asks_call y).bind (m := 0) fun _ => .pure _).mono (by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_take]; omega)
  exact (a.out.bind fun _ => (asks_pads P st x).out.bind (m := 0) (f := fun _ => pure ()) fun _ => trivial).mono (by omega)
theorem ahead_flat : Flat (·.isOracle = true) (fun _ => 1) (ahead (F := F) P st x) (16 * (256 + x.strings.length)) :=
  haveI : Lets (F := F) (·.isOracle = true) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  ahead_asks P st x fun _ _ _ _ _ _ _ _ => by unfold Again; split <;> rfl

end KeyMoves.Bytes
