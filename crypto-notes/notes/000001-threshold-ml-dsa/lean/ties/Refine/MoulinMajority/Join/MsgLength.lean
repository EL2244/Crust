import Refine.MoulinMajority.Join.Quiet
import Refine.MoulinMajority.Join.SettleEarlySend
import Refine.MoulinMajority.Join.SettleLocal
import Refine.MoulinMajority.Join.StartPass
import Refine.MoulinMajority.Join.TakeSpent
import MoulinMajority.Proof.CallFormParts
open MoulinMajority MoulinMajority.Packed
/-! # No message is taken for a complaint

A complaint has one byte. The messages of key generation and resharing after the first round, and the fourth message of a
batch, never have that length. -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (sum_ne_one size_ne_one read_size)
variable {G : Setup} {β γ : Type} (X : Tables)

/-- The fields whose entries are bytes that the party holds. -/
def Raw : MoulinMajority.Field G → Prop | .nonces | .ciphertexts .. | .octets _ => True | _ => False
theorem flatten_ne_one {L : List Bytes} (h : ∀ y ∈ L, y.length ≠ 1) : L.flatten.length ≠ 1 := by
  rw [List.length_flatten]; exact sum_ne_one fun n m => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact h y hy
theorem pack_ne_one (f : Form) (v : Vals) : (MoulinMajority.pack f v).length ≠ 1 := by rw [Byte.pack_length]; exact size_ne_one f
theorem append_ne_one {a b : Bytes} (ha : a.length ≠ 1) (hb : b.length ≠ 1) : (a ++ b).length ≠ 1 := by
  rw [List.length_append]; omega
/-- The least length of a party's part of a field. -/
def least (t : MoulinMajority.Task G) : MoulinMajority.Field G → ℕ
  | .toCoordinator _ f => f.size | .packed n => if n ≠ 2 then Form.size [(false, openedIn t n)] else 0 | _ => 0

theorem entry_length (H : Here G) (b : Message G) (f : MoulinMajority.Field G) : ∃ y, (∀ L, EndsP X (H.entry b f) L (.ok y) L) ∧
    (¬ Raw f → y.length ≠ 1) ∧ least H.l.task f ≤ y.length := by
  have flat {ι : Type} (l : List ι) (g : ι → Bytes) (h : ∀ i, (g i).length ≠ 1) : (l.flatMap g).length ≠ 1 :=
    flatten_ne_one fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact h i
  cases f
  case nonces | ciphertexts | octets =>
    obtain ⟨y, h⟩ := gives_entry X H b _
    exact ⟨y, h, fun u => absurd trivial u, Nat.zero_le _⟩
  case deal => exact ⟨_, endsP_pure _, fun _ => flat _ _ fun _ => pack_ne_one _ _, Nat.zero_le _⟩
  case packed n =>
    refine ⟨_, endsP_pure _, fun _ => flat _ _ fun _ => pack_ne_one _ _, ?_⟩
    unfold least packing
    by_cases h : n = 2
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (Byte.pack_length _ _).ge
  case toCoordinator => exact ⟨_, endsP_pure _, fun _ => pack_ne_one _ _, (Byte.pack_length _ _).ge⟩
  all_goals exact ⟨_, endsP_pure _, fun _ => pack_ne_one _ _, Nat.zero_le _⟩

/-- The fields that the party sends hold packed values and tags alone, or one of them has two bytes or more. -/
def Long (l : Link G) : Prop := (∀ f ∈ l.fields, ¬ Raw f) ∨ ∃ f ∈ l.fields, l.party ∈ f.senders l.task ∧ 2 ≤ least l.task f
theorem message_length (H : Here G) (b : Message G) (h : Long H.l) :
    ∃ m, (∀ L, EndsP X (H.message b) L (.ok m) L) ∧ m.length ≠ 1 := by
  have tags (f : MoulinMajority.Field G) (x : Bytes) (w : String) (y : Party G → Bytes) : ∃ z : Bytes, (∀ L, EndsP X ((x ++ ·.flatten) <$>
      (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)) L (.ok (x ++ z)) L) ∧ z.length ≠ 1 :=
    ⟨_, fun L => endsP_map (endsP_mapM_quiet _ _ _ L fun j _ L => endsP_map (endsP_query (ends_fn _ L)) _) _,
      flatten_ne_one fun z hz => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz; rw [read_size]; decide⟩
  have part (f : MoulinMajority.Field G) : ∃ y, (∀ L, EndsP X (do
      let x ← H.entry b f
      let tags (w : String) (y : Party G → Bytes) : Prg Bytes :=
        (x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)
      match f with
      | .echo w .. => tags w fun _ => x
      | .batched w _ => tags w fun j => MoulinMajority.pack (f.piece H.l.task).1 (b.entry j)
      | _ => pure x) L (.ok y) L) ∧ (¬ Raw f → y.length ≠ 1) ∧ least H.l.task f ≤ y.length := by
    obtain ⟨x, h1, h2, h3⟩ := entry_length X H b f
    cases f
    case echo w _ _ _ _ =>
      obtain ⟨z, u, v⟩ := tags _ x w fun _ => x
      exact ⟨_, fun L => endsP_bind_ok (h1 L) (u L), fun r => append_ne_one (h2 r) v, Nat.zero_le _⟩
    case batched w _ =>
      obtain ⟨z, u, v⟩ := tags _ x w _
      exact ⟨_, fun L => endsP_bind_ok (h1 L) (u L), fun r => append_ne_one (h2 r) v, Nat.zero_le _⟩
    all_goals exact ⟨x, fun L => endsP_bind_ok (h1 L) (endsP_pure _ _), h2, h3⟩
  choose v h1 h2 h3 using part
  refine ⟨_, fun L => endsP_map (endsP_mapM_quiet _ v _ L fun f _ L => h1 f L) _, ?_⟩
  rcases h with h | ⟨f, hf, hs, hl⟩
  · exact flatten_ne_one fun y hy => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy; exact h2 f (h f (List.mem_filter.1 hf).1)
  · have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := v)
      (List.mem_filter.2 ⟨hf, by simpa using hs⟩ : f ∈ H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)))).length_le
    have := h3 f
    omega

/-- Key generation and resharing after the first round. -/
theorem long_keying {l : Link G} (ht : l.task.attempts = 0) (ok : l.task.Ok) (h0 : l.attempts = 0) (hn : 1 ≤ l.n) : Long l := by
  refine .inl fun f hf => ?_
  unfold Link.fields at hf
  rw [if_pos h0] at hf
  obtain ⟨n, e⟩ : ∃ n, l.n = n + 1 := ⟨l.n - 1, by omega⟩
  have tail : ∀ row ∈ l.task.rounds.tail, ∀ f ∈ row, ¬ Raw f := by
    rcases e' : l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [e'] at ht ok
    · simp [Task.rounds, checkRounds, Raw]
    · have := ok.2.2.2.1; have : K.attempts = 0 := ht; omega
    · simp [Task.rounds, Raw]
  rw [e, List.getD_eq_getElem?_getD, ← List.getElem?_tail] at hf
  rcases u : l.task.rounds.tail[n]? with _ | row <;> rw [u] at hf
  · cases hf
  · exact tail row (List.mem_of_getElem? u) f hf
/-- The fourth round of a batch, at a party of its set. -/
theorem long_fourth {l : Link G} (ht : l.task.attempts ≠ 0) (ok : l.task.Ok) (h0 : l.attempts = 0) (hn : l.n = 3) (hs : l.party ∈ l.task.partyList) :
    Long l := by
  have hf : l.fields = l.task.rounds.getD 3 [] := by unfold Link.fields; rw [if_pos h0, hn]
  unfold Long
  rw [hf]
  rcases e : l.task with ρ | ⟨S, key, K, _ | k, w⟩ | ⟨S, key, ρ⟩ <;> rw [e] at ht ok hs
  · exact absurd rfl ht
  · exact .inr ⟨.toCoordinator _ [(false, 40), (true, 40)], by simp [Task.rounds]; rfl, hs, by simp [least, Form.size, MoulinMajority.width]⟩
  · refine .inr ⟨.packed 4, by simp [Task.rounds], hs, ?_⟩
    have h4 : 4 ≤ K := ok.2.2.2.1
    have : 1 ≤ attemptGroups (.batch S key ⟨K, k + 1, w⟩ : MoulinMajority.Task G) := by
      show 1 ≤ (K + (k + 1) - 1) / (k + 1)
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    simp [least, Form.size, MoulinMajority.width, openedIn, Packed.ahead, zeroed]
    omega
  · exact absurd rfl ht

/-- What a step shows, if it waits or ends with a value, is no complaint. -/
def Plainly (out : β → Option Bytes) : Next (Except Halt (β × Here G)) → Prop
  | .wait m _ _ => (m.getD []).length ≠ 1
  | .done (.ok (v, _)) _ => ((out v).getD []).length ≠ 1
  | .done (.error _) _ => True
/-- The rest shows a last message as it is, and nothing at the end of the steps. -/
def ShowsLast (out : β → Option Bytes) (rest : Last γ → Run G β) : Prop := ∀ e (H : Here G), ∃ v H',
  ((rest e).run H).run = pure (.ok (v, H')) ∧ (out v).getD [] = match e with | .done _ => [] | .last m => m
variable {X} {K : Kem} {out : β → Option Bytes}
theorem plainly_of {m : Bytes} {c s : Prop} [Decidable c] [Decidable s] {e : Next (Except Halt (β × Here G))} {k L}
    (hm : m.length ≠ 1) (he : Plainly out e) : Plainly out (if c then e else .wait (if s then some m else none) k L) := by
  split_ifs
  exacts [he, hm, by simp [Plainly]]
theorem long_staged {H : Here G} (h0 : H.l.attempts = 0) (h : Long H.l) (st : Step) : Long (H.staged st).l := by
  have : (H.staged st).l.fields = H.l.fields := by
    unfold Link.fields; rw [if_pos h0, if_pos (show (H.staged st).l.attempts = 0 from h0)]; rfl
  unfold Long at h ⊢; rw [this]; exact h
theorem long_passed {H : Here G} (h0 : H.l.attempts = 0) (h : Long H.l) : Long H.passed.l := by
  unfold Here.passed
  split
  · exact h
  · next hk =>
    refine .inl fun f hf => ?_
    unfold Link.fields at hf
    rw [if_pos h0] at hf
    dsimp only at hf
    obtain ⟨S, key, K, k, w, e⟩ := Task.packed hk
    rw [e] at hf
    simp [Task.afterCommit, Task.rounds, checkRounds] at hf
    subst hf; exact id
theorem late_plainly {keep : OutputShares} {rest : Last γ → Run G β} (hr : ShowsLast out rest) (F : PostCommit G γ) {H : Here G}
    (h0 : H.l.attempts = 0) (h : Long H.l) : ∀ L, Plainly out (next X (Run.prog (late K keep (serve keep) F >>= rest) H) L) := by
  induction F with
  | done b =>
    intro L
    obtain ⟨v, H', e, u⟩ := hr (.done b) H
    rw [show Run.prog (late K keep (serve keep) (.done b) >>= rest) H = ((rest (.done b)).run H).run from rfl, e]
    show ((out v).getD []).length ≠ 1
    rw [u]; simp
  | fail => exact fun L => trivial
  | ask x k ih =>
    intro L
    have e : ∃ a L', next X (Run.prog (serve keep x) H) L = .done (.ok (a, H)) L' := by
      by_cases hx : ∀ key sh, x ≠ .store key sh
      · exact ⟨_, _, (serve_ends X keep ⟨[], [], [], [], [], 0⟩ ⟨H.l.party, ⟨H.l.task, []⟩, (0, keep), [], none, none⟩ x hx H L).2⟩
      · push Not at hx; obtain ⟨key, sh, rfl⟩ := hx; exact ⟨_, _, rfl⟩
    obtain ⟨a, L', e⟩ := e
    rw [show late K keep (serve keep) (.ask x k) = serve keep x >>= fun y => late K keep (serve keep) (k y) from rfl,
      LawfulMonad.bind_assoc, next_run_bind, e]
    exact ih a L'
  | send s k _ =>
    intro L
    obtain ⟨m, e, hm⟩ := message_length X (H.staged s.step) (s.body keep) (long_staged h0 h _)
    rw [late_send_next X K keep _ s k rest H L rfl m (e L).1]
    refine plainly_of hm ?_
    obtain ⟨v, H', e, u⟩ := hr (.last m) _
    rw [Run.prog, e]
    show ((out v).getD []).length ≠ 1
    rwa [u]
/-- The early steps F, where P says what holds of the rest. -/
theorem early_plainly {rest : Last (PrepResult G) → Run G β} (F : PreCommit G (PrepResult G)) {H : Here G} (h0 : H.l.attempts = 0) (h : Long H.l)
    (hd : ∀ κ, F = .done κ → ∀ L, Plainly out (next X (Run.prog (rest (.done κ)) H) L))
    (hl : ∀ m (H' : Here G) L, m.length ≠ 1 → Plainly out (next X (Run.prog (rest (.last m)) H') L)) (L : Line) :
    Plainly out (next X (Run.prog (early K F >>= rest) H) L) := by
  cases F with
  | done κ => exact hd κ rfl L
  | fail => trivial
  | ask x => exact x.elim
  | send s k =>
    obtain ⟨m, e, hm⟩ := message_length X (H.staged s.step) (s.body H.own) (long_staged h0 h _)
    rw [early_send_next X K s k rest H L rfl m (e L).1]
    exact plainly_of hm (hl m _ L hm)
/-- A step that starts with the take of a reply goes on from a state that counts it. -/
theorem take0_plainly {H : Here G} (c p : Bytes) (g : Broadcast G × (Party G → Vals) → Run G β)
    (h : ∀ y H', Filing.Took H H' → ∀ L, Plainly out (next X (Run.prog (g y) H') L)) (L : Line) :
    Plainly out (next X (Run.prog (Here.take0 K c p >>= g) H) L) := by
  rcases (Filing.take0_leads (X := X) K (H := H) c p).then g L with ⟨e, L', u, -⟩ | ⟨y, H', L', a, -, u⟩ <;> rw [u]
  exacts [trivial, h y H' a L']
theorem take_plainly {H : Here G} (c p : Bytes) (g : Broadcast G × (Party G → Vals) → Run G β)
    (h : ∀ y H', Filing.Took H H' → ∀ L, Plainly out (next X (Run.prog (g y) H') L)) (L : Line) :
    Plainly out (next X (Run.prog (Here.take K c p >>= g) H) L) := by
  rcases take_spent X K c p g H L with ⟨L', u⟩ | u <;> rw [u]
  exacts [trivial, take0_plainly c p g h L]
end Refine.Moulin
