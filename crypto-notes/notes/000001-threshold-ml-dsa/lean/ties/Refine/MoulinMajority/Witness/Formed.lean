import Refine.MoulinMajority.Witness.Machine
import Refine.MoulinMajority.Witness.Room
import MoulinMajority.Witness.NonzeroKeyOnBytes.Script
open MoulinMajority
/-! # The messages of the honest run parse, and the model's coordinator forms the replies of the run from them -/
noncomputable section
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign MoulinMajority.ByteMove.Run.Walk
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills fills_pack fills_bytes split fold_split split_flat)
open MoulinMajority.Linking (passAt)
open MoulinMajority.Linking.Keep (mem_getD)
open MoulinMajority.Witness (tb servedLog)
open Coordinator (formK partsK formedK)

/-! ## Wider caps -/
section
variable {G : Setup}
def fieldUp : MoulinMajority.Field G → MoulinMajority.Field (roomy G)
  | .nonces => .nonces | .ciphertexts a b => .ciphertexts a b | .deal b => .deal b | .sum a f => .sum a f | .list f => .list f
  | .echo n a b f m => .echo n a b f m | .batched n x => .batched n x | .toCoordinator a f => .toCoordinator a f | .octets a => .octets a
  | .word n => .word n | .image n => .image n | .packed n => .packed n | .clear n => .clear n
theorem partsK_eq (l : Link G) (j d) : partsK l j d = (cutBy (l.fields.flatMap (formK l j)) d).map (split (fun f => (formK l j f).length) l.fields) :=
  congrArg (Option.map · _) (funext fun q => (fold_split _ _ [] q).trans (List.nil_append _))
theorem split_up {n : MoulinMajority.Field G → ℕ} {n'} (e : ∀ f, n' (fieldUp f) = n f) : ∀ F q, split n' (F.map fieldUp) q = (split n F q).map (Prod.map fieldUp id)
  | [], _ => rfl
  | f :: F, q => by rw [List.map_cons, split, split, e, split_up e]; rfl
end
variable {t : MoulinMajority.Task Tri} {n : ℕ} {B : Sit → Message Tri} {ν : Sit → Bytes} {ct : Sit → Sit → Bytes}
theorem toCoordinator_up (p : ByteBlame.Parts Tri) : ByteBlame.Parts.toCoordinator (G := roomy Tri) (p.map (Prod.map fieldUp id)) = p.toCoordinator := by
  simp only [ByteBlame.Parts.toCoordinator, ByteBlame.Parts.values, List.findSome?_map]
  congr 2; funext ⟨f, x⟩; cases f <;> rfl
section
variable {t' : MoulinMajority.Task (roomy Tri)} (e : t = .keygen 0 ∧ t' = .keygen 0 ∨ ∃ key, t = tb key ∧ t' = .batch univ key 4)
include e
theorem fields_up (j : Sit) : (linkAt (G := roomy Tri) t' n j).fields = (linkAt t n j).fields.map fieldUp := by
  have : t'.rounds = t.rounds.map (List.map fieldUp) := by rcases e with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
  simp only [linkAt, Link.fields, if_true, this]
  exact List.getD_map _ [] (List.map fieldUp)
theorem partsIn_up (i : Sit) (y) : partsIn (G := roomy Tri) t' n i y = (partsIn t n i y).map (Prod.map fieldUp id) := by
  have fk (f) : formK (linkAt (G := roomy Tri) t' n i) i (fieldUp f) = formK (linkAt t n i) i f := by rcases e with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases f <;> rfl
  rw [partsIn, partsIn, partsK_eq, partsK_eq, fields_up e, List.flatMap_map, funext fk]
  cases cutBy ((linkAt t n i).fields.flatMap (formK (linkAt t n i) i)) y
  exacts [rfl, split_up (fun f => congrArg List.length (fk f)) ..]
theorem replyIn_up (word y j) : replyIn (G := roomy Tri) t' n word y j = replyIn t n word y j := by
  have at₁ (p : ByteBlame.Parts Tri) (k : ℕ) : (p.map (Prod.map fieldUp id))[k]?.elim [] (·.2) = p[k]?.elim [] (·.2) := by rw [List.getElem?_map]; cases p[k]? <;> rfl
  simp only [replyIn, partsIn_up e, show ∀ G t j, (linkAt (G := G) t n j).n = n from fun _ _ _ => rfl, formedK, ByteBlame.formReply, fields_up e, List.zipIdx_map, List.flatMap_map, at₁, toCoordinator_up, apply_ite ByteBlame.View.common, apply_ite ByteBlame.View.own, ite_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> refine List.flatMap_congr fun ⟨f, _⟩ _ => ?_ <;>
    rcases e with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases f <;> rfl
end

/-! ## The forms -/
/-- The coordinator's own bytes in reply n + 1. -/
def wordFor (t : MoulinMajority.Task Tri) (n : ℕ) : Bytes := if n = 3 then MoulinMajority.pack [(true, 1536 * t.attempts)] 0 else zeros 64
/-- In a batched opening the entries are the codeword of the values for the coordinator. -/
def Spread (t : MoulinMajority.Task Tri) (n : ℕ) (B : Sit → Message Tri) : Prop :=
  ∀ w x, at' t n = [.batched w x] → ∀ i j, (B i).entry j = codeword t.f (cut (span x) (B i).toCoordinator) (Tri.point j)
/-- What the rounds of the two tasks hold. -/
def Plainly (t : MoulinMajority.Task Tri) (n : ℕ) : MoulinMajority.Field Tri → Prop
  | .packed _ | .clear _ => False | .word k => (n ≠ 3 ∧ k = 64) ∧ n ≠ 0 ∧ t.attempts ≠ 0 | .image k => (n = 3 ∧ k = 1536 * t.attempts) ∧ t.attempts ≠ 0 | .sum a _ => a = t.partyList
  | f@(.batched ..) => at' t n = [f] | .ciphertexts .. => n = 0 ∧ t.attempts = 0 | _ => True
def Lately (t : MoulinMajority.Task Tri) (F : List (MoulinMajority.Field Tri)) : MoulinMajority.Field Tri → Prop
  | .packed _ | .clear _ | .word _ | .image _ | .ciphertexts .. => False | .sum a _ => a = t.partyList | f@(.batched ..) => F = [f] | _ => True
theorem plainly (k : Script.Kind t) : ∀ f ∈ at' t n, Plainly t n f := by
  have d := k.dealers_eq
  by_cases c : n < 4
  · rcases k with rfl | ⟨_, _, rfl⟩ <;> interval_cases n <;> simp [at', Task.rounds, Plainly, Task.attempts, d] <;> rfl
  · obtain ⟨n, rfl⟩ : ∃ e, n = e + 4 := ⟨n - 4, by omega⟩
    have : ∀ f ∈ at' t (n + 4), Lately t (at' t (n + 4)) f := by
      rw [show at' t (n + 4) = (t.rounds.drop 4).getD n [] by simp [at', Nat.add_comm]]
      refine mem_getD (P := fun F => ∀ f ∈ F, Lately t F f) ?_ (by simp)
      rcases k with rfl | ⟨_, _, rfl⟩ <;> simp [Task.rounds, checkRounds, d, Lately]
    intro f m
    have := this f m
    cases f <;> first | exact this | exact this.elim
variable (t ν ct) in
structure Lengths : Prop where
  (kind : Script.Kind t) (nonce : ∀ i, (ν i).length = 64) (sealed : t.attempts = 0 → ∀ i j, i ≠ j → (ct i j).length = 1568)
variable {l : Link Tri} (a : l.task = t) (b : l.n = n) (c : l.attempts = 0)
theorem fills_all {x : List Bytes} {k m : ℕ} (u : x.length = k) (v : ∀ z ∈ x, z.length = m) : List.Forall₂ Fills (.replicate k ([], m)) x := by
  subst u; induction x with
  | nil => exact .nil
  | cons z x ih => exact .cons (fills_bytes (v z List.mem_cons_self)) (ih fun y m => v y (List.mem_cons_of_mem _ m))
include a b in
theorem Wrote.fills (Z : Lengths t ν ct) {i p} (W : Wrote t n (ν i) (ct i) (B i) i p) : ∀ x ∈ p, List.Forall₂ Fills (formK l i x.1) x.2 := by
  rintro ⟨f, x⟩ m
  have u := W.2 _ m
  have mf : f ∈ at' t n := W.1 ▸ List.mem_map.2 ⟨_, m, rfl⟩
  have pl := plainly Z.kind f mf
  have oc {R} (e : f = .octets R) := octets_at Z.kind (e ▸ mf : MoulinMajority.Field.octets R ∈ at' t n)
  subst a b
  dsimp only [Piece] at u ⊢
  have same {ι : Type} {I : List ι} {g : ι → Form × ℕ} {y : ι → Bytes} (v : ∀ j ∈ I, Fills (g j) (y j)) : List.Forall₂ Fills (I.map g) (I.map y) :=
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 v))
  by_cases s : i ∈ f.senders l.task
  swap
  · rw [if_pos s] at u; subst u
    have : formK l i f = [] := by cases f <;> simp only [formK, sentForm, s, not_false_eq_true, if_true, if_false]
    rw [this]; exact .nil
  rw [if_neg (not_not.2 s)] at u
  cases f
  case ciphertexts S T =>
    subst u; rw [formK, if_pos s]
    exact same fun j m => fills_bytes (Z.sealed pl.2 i j fun e => by
      subst e
      obtain ⟨-, ne, -⟩ := (shape Z.kind).caps (.ciphertexts S T) (pl.1 ▸ mf) i i (List.mem_filter.2 ⟨s, decide_eq_true m⟩)
      exact ne rfl)
  case octets R =>
    simp only [formK, sentForm, s, not_true_eq_false, if_false]
    rcases oc rfl with e | e | e <;> simp only [e] at u ⊢
    exacts [fills_all u.1 u.2, by rw [List.map_const']; exact fills_all u.1 u.2, fills_all u.1 u.2]
  case packed | clear => exact pl.elim
  case word | image => cases s
  all_goals subst u; simp only [formK, sentForm, s, not_true_eq_false, if_false]
  case nonces => exact .cons (fills_bytes (Z.nonce i)) .nil
  case deal => exact same fun _ _ => fills_pack ..
  case echo | batched => exact .cons (fills_pack ..) (same fun _ _ => fills_bytes List.length_replicate)
  all_goals exact .cons (fills_pack ..) .nil
include a b c in
theorem Wrote.parts (Z : Lengths t ν ct) {i p} (W : Wrote t n (ν i) (ct i) (B i) i p) : partsK l i (ByteBlame.Road.flat p) = some p := by
  obtain ⟨u, v⟩ := split_flat p (W.fills a b Z)
  have e : l.fields = p.map (·.1) := by rw [W.1]; simp [Link.fields, a, b, c, at']
  rw [partsK_eq, e, ByteBlame.Road.flat, cut_complete _ _ v, Option.map_some, u]
theorem Said.plain {n ν ct ct' b j y} (k : Script.Kind t) (z : t.attempts ≠ 0) (u : Said t n ν ct b j y) : Said t n ν ct' b j y := by
  obtain ⟨p, ⟨a, c⟩, e⟩ := u
  refine ⟨p, ⟨a, fun x m => ?_⟩, e⟩
  have v := plainly k x.1 (a ▸ List.mem_map_of_mem m)
  have := c x m
  revert this v; rcases x with ⟨f, x⟩
  cases f <;> first | exact fun _ => id | exact fun v => (z v.2).elim
theorem Wrote.partsIn (Z : Lengths t ν ct) {i p} (W : Wrote t n (ν i) (ct i) (B i) i p) : partsIn t n i (ByteBlame.Road.flat p) = p := by
  rw [Moulin.partsIn, W.parts rfl rfl rfl Z]; rfl
theorem Said.length (Z : Lengths t ν ct) {i y} (u : Said t n (ν i) (ct i) (B i) i y) : y.length ≠ 1 := by
  obtain ⟨p, W, rfl⟩ := u
  rw [ByteBlame.Road.flat, List.length_flatten]
  refine ByteBlame.Road.sum_ne_one fun _ m => ?_
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨x, mx, my⟩ := List.mem_flatMap.1 m'
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 my
  have u := W.fills (l := linkAt t n i) rfl rfl Z x mx
  obtain ⟨v, e, e1, e2⟩ := u.get (u.length_eq ▸ hk) hk
  have a : ∀ z ∈ formK (linkAt t n i) i x.1, z.2 ≠ 1 := fun z m => by
    rcases x with ⟨f, _⟩
    cases f
    case ciphertexts => simp only [formK] at m; split_ifs at m <;> simp at m; simp [m]
    all_goals simp only [formK] at m; exact ByteBlame.Road.tails _ z m
  have a := a _ (List.get_mem _ ⟨k, u.length_eq ▸ hk⟩)
  have c := ByteBlame.Road.size_ne_one ((formK (linkAt t n i) i x.1).get ⟨k, u.length_eq ▸ hk⟩).1
  rw [show x.2[k] = _ from e1, List.length_append, pack_length, e2]
  omega
theorem third_values (a f y₁ s l l' y₂ c f' y) (w : ByteBlame.Parts Tri) :
    ByteBlame.Parts.toCoordinator ((.sum a f, y₁) :: (.echo s l l', y₂) :: (.toCoordinator c f', [y]) :: w) = unpack f' y := rfl
theorem rounding_zero {key} (e : t = tb key) (Z : Lengths t ν ct) {i y} (u : Said t 2 (ν i) (ct i) (B i) i y) (z : ∀ g, ((B i).toCoordinator g).2 = 0) (g : ℕ) :
    ((partsIn t 2 i y).toCoordinator g).2 = 0 := by
  obtain ⟨p, W, rfl⟩ := u
  rw [W.partsIn Z]
  subst e
  obtain ⟨⟨_, _⟩, _, rfl, rfl, a⟩ := List.map_eq_cons_iff.1 W.1
  obtain ⟨⟨_, _⟩, _, rfl, rfl, a'⟩ := List.map_eq_cons_iff.1 a
  obtain ⟨⟨_, x⟩, _, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 a'
  have := (if_neg (not_not.2 ((Finset.mem_sort _).2 (rounds Z.kind i)))).mp (W.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  dsimp only at this
  subst this
  refine (congrArg (· g |>.2) ((third_values ..).trans (unpack_pack _ _))).trans ?_
  simp only [cut]; split_ifs; exacts [z g, rfl]
theorem getD_at {ι : Type} [DecidableEq ι] {I : List ι} {j} (m : j ∈ I) (g : ι → Bytes) : (I.map g).getD (I.idxOf j) [] = g j := by
  simp [List.idxOf_lt_length_of_mem m]
theorem replyIn_parts (Z : Lengths t ν ct) (sp : Spread t n B) {p : Sit → ByteBlame.Parts Tri} (W : ∀ i, Wrote t n (ν i) (ct i) (B i) i (p i))
    {word} (hw : t.attempts ≠ 0 → word = wordFor t n) (j : Sit) :
    replyIn t n word (fun i => ByteBlame.Road.flat (p i)) j = (commonOf t (at' t n) B ν, privateOf t (at' t n) B ct j) := by
  let l := linkAt t n j
  have k := Z.kind
  have fe : l.fields = at' t n := by simp [l, linkAt, Link.fields, at']
  have pc {f k} (m : (f, k) ∈ (at' t n).zipIdx) (i) : Piece t n (ν i) (ct i) (B i) i f ((p i)[k]?.elim [] (·.2)) := by
    have e := List.mem_zipIdx_iff_getElem?.1 m
    rw [← (W i).1, List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨y, hy, rfl⟩ := e
    rw [hy]; exact (W i).2 y (List.mem_of_getElem? hy)
  have back {g : MoulinMajority.Field Tri × ℕ → Bytes} {g' : MoulinMajority.Field Tri → Bytes} (e : ∀ x ∈ (at' t n).zipIdx, g x = g' x.1) :
      (at' t n).zipIdx.flatMap g = (at' t n).flatMap g' := by
    rw [List.flatMap_congr e, ← List.flatMap_map (f := Prod.fst), List.zipIdx_map_fst]
  have yes {f} {i : Sit} (s : i ∈ MoulinMajority.Field.senders t f) : ¬ i ∉ MoulinMajority.Field.senders t f := not_not.2 s
  have common (word) (hw : n ≠ 0 → t.attempts ≠ 0 → word = wordFor t n) : (ByteBlame.formReply l p word).common = commonOf t (at' t n) B ν := by
    simp only [ByteBlame.formReply, fe]
    refine back fun ⟨f, x⟩ m => ?_
    have pl := plainly k f (List.fst_mem_of_mem_zipIdx m)
    cases f
    case nonces | list | echo => exact List.flatMap_congr fun i s => by rw [(if_neg (yes s)).mp (pc m i)]; rfl
    case sum S φ =>
      obtain rfl : S = t.partyList := pl
      dsimp only
      rw [List.map_congr_left fun i s => show MoulinMajority.unpack φ _ = cut φ.span (B i).sum by rw [(if_neg (yes s)).mp (pc m i)]; exact unpack_pack ..,
        ← pack_cut φ (∑ j ∈ _, _), ← List.sum_toFinset _ (show t.partyList.Nodup from Finset.sort_nodup ..)]
      exact congrArg _ (funext fun e => Prod.ext (by simp only [cut, Finset.sum_apply, Prod.fst_sum]; split_ifs <;> simp)
        (by simp only [cut, Finset.sum_apply, Prod.snd_sum]; split_ifs <;> simp))
    case word w => rw [pl.1.2]; exact (hw pl.2.1 pl.2.2).trans (if_neg pl.1.1)
    case image w => rw [pl.1.2]; exact (hw (by have := pl.1.1; omega) pl.2).trans (if_pos pl.1.1)
    case clear | packed => exact pl.elim
    all_goals rfl
  have own (u : n ≠ 0) : (ByteBlame.formReply l p word).own j = privateOf t (at' t n) B ct j := by
    simp only [ByteBlame.formReply, fe]
    refine back fun ⟨f, x⟩ m => List.flatMap_congr fun i s => ?_
    have pl := plainly k f (List.fst_mem_of_mem_zipIdx m)
    cases f
    case packed => exact pl.elim
    case ciphertexts => exact (u pl.1).elim
    all_goals obtain ⟨s, v⟩ := List.mem_filter.1 s; replace v := of_decide_eq_true v
    case deal => dsimp only; rw [(if_neg (yes s)).mp (pc m i)]; exact getD_at v _
    case echo => dsimp only; rw [(if_neg (yes s)).mp (pc m i)]; exact getD_at v _
    case batched w y _ =>
      obtain ⟨z, e⟩ := ByteBlame.Road.one_part ((W i).1.trans pl)
      have q := (if_neg (yes s)).mp ((W i).2 (.batched w y, z) (e ▸ List.mem_singleton_self _))
      dsimp only at q ⊢
      rw [(if_neg (yes s)).mp (pc m i), sp w y pl i j, e, q, ← ByteBlame.Road.span_one, ← unpack_pack]
      exact congrArg₂ (· ++ ·) rfl (getD_at v _)
    all_goals cases v
  simp only [replyIn, fun i => (W i).partsIn Z]
  split_ifs with u
  swap; · exact Prod.ext (common _ fun _ => hw) (own u)
  rw [formedK, if_neg (show ¬ (linkAt t n j).n ≠ 0 from not_not.2 u)]
  refine Prod.ext (common [] fun e => (e u).elim) ?_
  simp only [show (linkAt t n j).fields = _ from fe]
  refine back fun ⟨f, x⟩ m => List.flatMap_congr fun i s => ?_
  obtain ⟨-, -, S, T, rfl⟩ := (shape k).caps f (u ▸ List.fst_mem_of_mem_zipIdx m) _ _ s
  obtain ⟨s, v⟩ := List.mem_filter.1 s
  dsimp only; rw [(if_neg (yes s)).mp (pc m i)]; exact getD_at (of_decide_eq_true v) _

/-! ## Batched openings -/
/-- Each batched message of the program after k replies holds the codeword of its values. -/
def Coded (g : Oracles) (t : MoulinMajority.Task Tri) (x : Bool × ℕ) : ℕ → PostCommit Tri (Option ReadyBatch) → Prop
  | 0, p => ∀ m k, (servedLog g p).2 = .send m k → ∀ o j, (m.body o).entry j = codeword t.f (cut (span x) (m.body o).toCoordinator) (Tri.point j)
  | n + 1, p => ∀ m k, (servedLog g p).2 = .send m k → ∀ r l, Coded g t x n (k r l)
theorem spread_of {S : Sc} {q₀} (F : Full S q₀) {e x w} (lt : e < S.N) (one : ∀ n w' x', at' S.t n = [.batched w' x'] → n = passAt S.t + e ∧ x' = x)
    (_ : at' S.t (passAt S.t + e) = [.batched w x]) (cd : ∀ j, Coded S.g S.t x e (q₀ j)) (n : ℕ) : Spread S.t n (S.B n) := fun w' x' u i j => by
  obtain ⟨rfl, rfl⟩ := one n w' x' u
  obtain ⟨l0, _, ll⟩ := F.late
  have go : ∀ d ≤ e, ∃ p, servedLog S.g p = (S.A d i, S.q d i) ∧ Coded S.g S.t x' (e - d) p := by
    intro d hd
    induction d with
    | zero => exact ⟨_, l0 i, cd i⟩
    | succ d ih =>
      obtain ⟨p, a, c⟩ := ih (by omega)
      obtain ⟨m, k, q, -, -, nx⟩ := ll d (by omega) i
      rw [show e - d = e - (d + 1) + 1 by omega] at c
      exact ⟨_, nx { sum := _, list := _, audited := _ } ⟨rfl, rfl, rfl, rfl, rfl⟩, c m k (by rw [a]; exact q) _ _⟩
  obtain ⟨p, a, c⟩ := go e le_rfl
  obtain ⟨m, k, q, b, -⟩ := ll e lt i
  rw [Nat.sub_self] at c
  exact b ▸ c m k (by rw [a]; exact q) _ j
theorem cut_cut (x : ℕ × ℕ) (v : Vals) : cut x (cut x v) = cut x v := funext fun n => by simp only [cut]; split_ifs <;> rfl
theorem spread_key {S : Sc} (e : S.t = .keygen 0) (N : S.N = 5) {sid} (F : Full S fun j => (fun _ => none) <$> keygenFinish (.keygen 0) j sid 0 0) (n : ℕ) :
    Spread S.t n (S.B n) := by
  refine spread_of (e := 2) (w := "Tz") (x := (false, 1536)) F (by omega) (fun n w x u => ?_) (by rw [e]; rfl) (fun j => ?_) n
  · rw [e] at u ⊢
    by_cases c : n < 28
    · interval_cases n <;> simp [at', Task.rounds, checkRounds] at u
      exact ⟨rfl, u.2.symm⟩
    · rw [at', List.getD_eq_default _ _ (by simp [Task.rounds, checkRounds]; omega)] at u; cases u
  · rw [e]
    simp only [Coded, keygenFinish, openChecked, listing, openBatched, exchange, ask, fitted, PartySteps.bind_eq, PartySteps.bind, Functor.map, servedLog]
    rintro _ _ ⟨⟩ r l _ _ ⟨⟩ r' l' m k
    simp only [Function.comp_apply, PartySteps.bind]
    cases fit Tri.point (MoulinMajority.Task.keygen (G := Tri) 0).parties (MoulinMajority.Task.keygen (G := Tri) 0).f l'
    · exact fun c => by cases c
    rintro ⟨⟩ o j
    exact (if_pos (show j ∈ Tri.members 0 from on_zero ▸ mem_univ j)).trans (congrArg (codeword _ · _) (cut_cut ..).symm)
theorem spread_batch {S : Sc} {key} (e : S.t = tb key) (N : S.N = 2) {word} {told : Sit → _} (F : Full S fun j => some <$> openMaskedKey (tb key) j key word (told j)) (n : ℕ) :
    Spread S.t n (S.B n) := by
  refine spread_of (e := 0) (w := "load") (x := (false, 2816)) F (by omega) (fun n w x u => ?_) (by rw [e]; rfl) (fun j => ?_) n
  · rw [e] at u ⊢
    by_cases c : n < 19
    · interval_cases n <;> simp [at', tb, Task.rounds, checkRounds] at u
      exact ⟨rfl, u.2.symm⟩
    · rw [at', List.getD_eq_default _ _ (by simp [tb, Task.rounds, checkRounds]; omega)] at u; cases u
  · rw [e]
    simp only [Coded, openMaskedKey, openBatched, exchange, PartySteps.bind_eq, PartySteps.bind, Functor.map, servedLog]
    rintro _ _ ⟨⟩ o j
    exact (if_pos (mem_univ j)).trans (congrArg (codeword _ · _) (cut_cut ..).symm)
end Refine.Moulin.Honest
