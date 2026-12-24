import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyPlain
import Refine.MoulinMajorityFull.Proof.ReplayHash
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Batch Fitted Fills Same lockAt)
variable {G : Setup} {X : Tables} {H : Here G} {b : Message G} {l : Link G} {t : MoulinMajority.Task G} {j : Party G} {p : ByteBlame.Parts G} {n : ℕ}

def Before (t : MoulinMajority.Task G) (n : ℕ) : MoulinMajority.Field G → Prop
  | .nonces => n = 0 | .ciphertexts .. | .batched .. => False | .packed m => m = n + 1 ∧ t.slots ≠ 0 ∧ 2 ≤ m ∧ m ≤ 11 | .deal _ => n = 1 ∧ t.slots = 0
  | .octets s => (n = 0 ∨ n = 3) ∧ s = t.rounders.sort (· ≤ ·) ∨ n = 1 ∧ s = t.partyList
  | .echo w a c .. => 2 ≤ n ∧ a = t.partyList ∧ (t.slots = 0 → c = t.partyList) ∧ (w = "locked" → n = lockAt t) | .list _ => 2 ≤ n | _ => True
theorem kinds (hb : Batch t) : (∃ S key K, t = .batch S key ⟨K, 0, 0⟩) ∨ ∃ S key K k w, t = .batch S key ⟨K, k + 1, w⟩ := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := hb.form
  · exact .inl (Plain.form ⟨hb, rfl⟩)
  · exact .inr ⟨S, key, K, k, w, rfl⟩
theorem commit_le (t : MoulinMajority.Task G) : lockAt t ≤ 17 ∧ 16 ≤ lockAt t := by unfold lockAt; split_ifs <;> omega
theorem before (hb : Batch t) (hn : n ≤ lockAt t) : ∀ f ∈ t.rounds.getD n [], Before t n f := by
  obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb
  · change n ≤ 16 at hn
    interval_cases n <;> simp [Task.rounds, checkRounds, Before, Task.slots, lockAt]
  · change n ≤ 17 at hn
    interval_cases n <;> simp [Task.rounds, Before, Task.slots, lockAt]
theorem fields_of (h : l.attempts = 0) : l.fields = l.task.rounds.getD l.n [] := if_pos h

def entryV (X : Tables) (H : Here G) (b : Message G) : MoulinMajority.Field G → Bytes
  | .nonces => H.l.nonce
  | f@(.ciphertexts ..) => (f.targets H.l.task H.l.party).flatMap fun j => (H.sent j).1
  | f@(.deal d) => (f.targets H.l.task H.l.party).flatMap fun j => MoulinMajority.pack (dealForm H.l.task d) (b.deal d j)
  | .sum _ f => MoulinMajority.pack f b.sum | .toCoordinator _ f => MoulinMajority.pack f b.toCoordinator | .batched _ x => MoulinMajority.pack [x] b.toCoordinator
  | .octets _ => match H.l.n with
    | 0 => (H.seeds.zipIdx.map fun y => (X.gOf "seed" (y.1 :: [H.l.nonce, le 2 (H.l.task.number H.l.party), le 2 y.2])).read 0 192).flatten
    | 1 => ((H.l.task.partners H.l.party).map fun j =>
        (X.gOf "key" (H.runs j :: H.l.sid :: (H.l.ends j).map (le 2 ∘ H.l.task.number))).read 0 192).flatten
    | _ => (H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []
  | .packed n => (packing H.l.task H.l.party n b).flatMap fun x => MoulinMajority.pack [x.1] x.2
  | f => MoulinMajority.pack (f.entry H.l.task H.l.party) (b.entry H.l.party)
theorem computes_entry (f : MoulinMajority.Field G) : Computes X (H.entry b f) (entryV X H b f) := by
  cases f <;> try exact computes_pure _
  unfold Here.entry entryV
  rcases H.l.n with _ | _ | n
  · exact (computes_mapM _ fun y _ => (computes_g _ _).map _).map _
  · exact (computes_mapM _ fun y _ => (computes_g _ _).map _).map _
  · exact computes_pure _
def msgV (X : Tables) (H : Here G) (b : Message G) : Bytes := ((H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).map (entryV X H b)).flatten
theorem computes_message (h : H.bare = true) : Computes X (H.message b) (msgV X H b) := by
  refine (computes_mapM _ fun f _ => (computes_entry f).bind ?_).map _
  cases f <;> first | exact computes_pure _ | (simp only [h, if_true]; exact computes_pure _)

def bareOf (x : MoulinMajority.Field G × List Bytes) : Bytes := match x.1 with | .echo .. | .batched .. => x.2.headD [] | _ => x.2.flatten
def sameAt (t : MoulinMajority.Task G) (i : Party G) (b : Message G) (x : MoulinMajority.Field G × List Bytes) : Prop := match x.1 with
  | .sum _ f => x.2.take 1 ⊆ [MoulinMajority.pack f b.sum] | .toCoordinator _ f => x.2.take 1 ⊆ [MoulinMajority.pack f b.toCoordinator]
  | .deal d => x.2 ⊆ [] ∨ x.2 = (x.1.targets t i).map fun j => MoulinMajority.pack (dealForm t d) (b.deal d j)
  | .packed n => x.2 = (packing t i n b).map fun y => MoulinMajority.pack [y.1] y.2
  | .list _ | .echo .. => x.2.take 1 ⊆ [MoulinMajority.pack (x.1.entry t i) (b.entry i)] | _ => True
theorem flatten_packs {ι : Type} {f : Form} {w : ι → Vals} : ∀ {L : List ι} {x : List Bytes}, List.Forall₂ Fills (L.map fun _ => (f, 0)) x →
    x.flatten.length = (L.flatMap fun i => MoulinMajority.pack f (w i)).length ∧ (x.flatten = L.flatMap (fun i => MoulinMajority.pack f (w i)) ↔ x = L.map fun i => MoulinMajority.pack f (w i))
  | [], _, h => by cases h; simp
  | i :: L, _, h => by
    cases h with
    | cons u h =>
      obtain ⟨v, rfl⟩ := u.values
      have e : (MoulinMajority.pack f v).length = (MoulinMajority.pack f (w i)).length := by rw [Byte.pack_length, Byte.pack_length]
      obtain ⟨a, c⟩ := flatten_packs (w := w) h
      refine ⟨by simp only [List.flatten_cons, List.flatMap_cons, List.length_append, e, a], ?_⟩
      rw [List.flatten_cons, List.flatMap_cons, List.map_cons, List.cons.injEq, ← c]
      exact ⟨fun u => List.append_inj u e, fun u => by rw [u.1, u.2]⟩
theorem flatten_forms : ∀ {L L' : List ((Bool × ℕ) × Vals)} {x : List Bytes}, L.map (·.1) = L'.map (·.1) →
    List.Forall₂ Fills (L.map fun y => ([y.1], 0)) x → x.flatten.length = (L'.flatMap fun y => MoulinMajority.pack [y.1] y.2).length ∧
      (x.flatten = L'.flatMap (fun y => MoulinMajority.pack [y.1] y.2) ↔ x = L'.map fun y => MoulinMajority.pack [y.1] y.2)
  | [], [], _, _, h => by cases h; simp
  | y :: L, y' :: L', _, e, h => by
    obtain ⟨e₁, e⟩ := List.cons.inj e
    cases h with
    | cons u h =>
      obtain ⟨v, rfl⟩ := u.values
      have e' : (MoulinMajority.pack [y.1] v).length = (MoulinMajority.pack [y'.1] y'.2).length := by rw [Byte.pack_length, Byte.pack_length, show y.1 = y'.1 from e₁]
      obtain ⟨a, c⟩ := flatten_forms e h
      refine ⟨by simp only [List.flatten_cons, List.flatMap_cons, List.length_append, e', a], ?_⟩
      rw [List.flatten_cons, List.flatMap_cons, List.map_cons, List.cons.injEq, ← c]
      exact ⟨fun u => List.append_inj u e', fun u => by rw [u.1, u.2]⟩
theorem packing_forms (t : MoulinMajority.Task G) (j n) (b b' : Message G) : (packing t j n b).map (·.1) = (packing t j n b').map (·.1) := by
  unfold packing; split_ifs <;> simp [Function.comp_def]
variable (ht : H.l.task = l.task) (hj : H.l.party = j) (n1 : 1 ≤ n)
include ht hj n1
theorem piece_iff (ho : j ∈ l.task.partyList) {x : MoulinMajority.Field G × List Bytes} (hf : Before l.task n x.1) (u : List.Forall₂ Fills (sentForm l j x.1) x.2)
    (oct : x.1 matches .octets _ → j ∈ x.1.senders l.task → x.2.flatten = entryV X H b x.1) :
    let e := if j ∈ x.1.senders l.task then entryV X H b x.1 else []
    (bareOf x).length = e.length ∧ (bareOf x = e ↔ sameAt l.task j b x) := by
  obtain ⟨f, x⟩ := x
  dsimp only at *
  unfold sentForm at u
  dsimp only at u
  by_cases c : j ∈ f.senders l.task
  swap
  · rw [if_pos c] at u; cases u; rw [if_neg c]; cases f <;> first | exact hf.elim | exact (c ho).elim | simp [bareOf, sameAt]
  rw [if_neg (not_not.2 c)] at u; rw [if_pos c]
  have one {F : Form} {y : Bytes} {v} (w : Fills (F, 0) y) : y.length = (MoulinMajority.pack F v).length ∧ (y = MoulinMajority.pack F v ↔ [y] ⊆ [MoulinMajority.pack F v]) := by
    obtain ⟨v', rfl⟩ := w.values
    exact ⟨by rw [Byte.pack_length, Byte.pack_length], by simp⟩
  cases f with
  | nonces => exact absurd hf (by simp only [Before]; omega)
  | ciphertexts => exact hf.elim
  | batched => exact hf.elim
  | packed m => simpa only [bareOf, sameAt, entryV, ht, hj] using flatten_forms (packing_forms l.task j m {} b) u
  | clear => cases c
  | word => cases c
  | image => cases c
  | octets s => have := oct rfl c; simp only [bareOf, sameAt, this, and_self]
  | deal d =>
    obtain ⟨a, e⟩ := flatten_packs (w := b.deal d) u
    simp only [bareOf, sameAt, entryV, ht, hj]
    refine ⟨a, e.trans ⟨.inr, fun h => h.elim (fun h => ?_) id⟩⟩
    obtain rfl := List.subset_nil.1 h
    rw [List.map_eq_nil_iff.1 (List.forall₂_nil_right_iff.1 u)]; rfl
  | sum s F => cases u with | cons w u => cases u; simpa only [bareOf, sameAt, entryV, List.flatten_cons, List.flatten_nil, List.append_nil, List.take_succ_cons, List.take_nil] using one w
  | toCoordinator s F => cases u with | cons w u => cases u; simpa only [bareOf, sameAt, entryV, List.flatten_cons, List.flatten_nil, List.append_nil, List.take_succ_cons, List.take_nil] using one w
  | list F => cases u with | cons w u => cases u; simpa only [bareOf, sameAt, entryV, List.flatten_cons, List.flatten_nil, List.append_nil, ht, hj, List.take_succ_cons, List.take_nil] using one w
  | echo => cases u with | cons w u => simpa only [bareOf, sameAt, entryV, ht, hj, List.headD_cons, List.take_succ_cons, List.take_zero] using one w
variable (hF : H.l.fields = l.fields) (F : Road.Formed l j p) (hf : ∀ f ∈ l.fields, Before l.task n f)
  (oct : ∀ x ∈ p, x.1 matches .octets _ → j ∈ x.1.senders l.task → x.2.flatten = entryV X H b x.1)
include hF F hf oct
omit n1 F hf oct in
theorem msgV_eq (e : p.map (·.1) = l.fields) : msgV X H b = p.flatMap fun x => if j ∈ x.1.senders l.task then entryV X H b x.1 else [] := by
  rw [msgV, hF, ← e, ht, hj]
  clear e
  induction p with
  | nil => rfl
  | cons x p ih => by_cases c : j ∈ x.1.senders l.task <;> simp [List.filter_cons, c, ← ih]
theorem met_iff (ho : j ∈ l.task.partyList) : (untagged p = msgV X H b ↔ Same l.task j b p) ∧
    (Same l.task j b p → ∀ x ∈ p, j ∈ x.1.senders l.task → bareOf x = entryV X H b x.1) := by
  have each (x) (hx : x ∈ p) := piece_iff (X := X) (b := b) ht hj n1 ho (hf _ (F.1 ▸ List.mem_map_of_mem hx)) (F.2 x hx) (oct x hx)
  rw [msgV_eq ht hj hF F.1]
  refine ⟨⟨fun e x hx => (each x hx).2.1 (flatMap_inj (f := bareOf) p (fun x hx => (each x hx).1) e x hx),
    fun s => List.flatMap_congr (f := bareOf) fun x hx => (each x hx).2.2 (s x hx)⟩, fun s x hx c => ?_⟩
  simpa only [if_pos c] using (each x hx).2.2 (s x hx)
end Refine.MoulinMajorityFull.Coordinator.Again
