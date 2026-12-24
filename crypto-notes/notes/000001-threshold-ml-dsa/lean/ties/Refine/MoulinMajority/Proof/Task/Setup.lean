import Refine.MoulinMajority.Proof.Prepare.Program
import Refine.MoulinMajority.Proof.Task.Reads
import Refine.MoulinMajority.Proof.Wire.Cuts
import Refine.MoulinMajority.Proof.Wire.Tasks
import Shared.Games.Base.Mean
open Common MoulinMajority
/-! # The start of a session as a plain value -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Refine.Moulin.Ev
variable {β : Type}

/-- The fields of the first round. -/
def firstFields : MoulinMajority.Task G → List (MoulinMajority.Field G)
  | t@(.keygen _) => [.nonces, .ciphertexts t.partyList t.partyList]
  | t@(.batch ..) => [.nonces, .octets (t.rounders.sort (· ≤ ·))]
  | t@(.reshare ..) => [.nonces, .ciphertexts t.partyList t.receiverList, .ciphertexts t.receiverList (t.partyList ++ t.receiverList)]
theorem round_one {l : Link G} (hn : l.n = 0) (h0 : l.attempts = 0) : l.fields = firstFields l.task := by
  rw [Link.fields, if_pos h0, hn]
  rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
variable {t : MoulinMajority.Task G} {j : Party G}
theorem Sound.apart (hs : Sound t) (ho : j ∈ t.parties) : j ∉ t.receivers := fun hn =>
  List.disjoint_of_nodup_append hs.nodup (mem_olds.2 ho) (mem_news.2 hn)
theorem first_targets (hs : Sound t) (hj : j ∈ partyList t) :
    ((firstFields t).filter (j ∈ ·.senders t)).flatMap (·.targets t j) = greeted t j := by
  have hj' := mem_partiesOf.1 hj
  cases t with
  | keygen ρ =>
    have : j ∈ (Task.keygen ρ : MoulinMajority.Task G).partyList := mem_olds.2 (hj'.resolve_right (by simp [Task.receivers]))
    simp [firstFields, Field.senders, Field.targets, greeted, this]
  | batch S key K => simp [firstFields, List.filter_cons, greeted]; split_ifs <;> simp [Field.targets]
  | reshare S key ρ =>
    by_cases ho : j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties
    · have hn : j ∉ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := fun u => hs.apart ho (mem_news.1 u)
      simp [firstFields, Field.senders, Field.targets, greeted, mem_olds.2 ho, ho, hn]
    · have hn := mem_news.2 (hj'.resolve_left ho)
      simp [firstFields, Field.senders, Field.targets, greeted, mem_olds, ho, hn, partyList]
theorem filter_erase {s : List (Party G)} (hs : s.Nodup) {r : List (Party G)} (hr : r.Nodup) (hj : j ∈ r) {D : ∀ i, Decidable (j ∈ r.erase i)} :
    s.filter (fun i => @decide _ (D i)) = s.erase j := by
  rw [hs.erase_eq_filter]
  exact List.filter_congr fun i _ => by simp [hr.mem_erase_iff, hj, eq_comm, Bool.beq_eq_decide_eq, bne]
theorem first_sources (hs : Sound t) (hj : j ∈ partyList t) : (firstFields t).flatMap (·.sources t j) = greeted t j := by
  have hj' := mem_partiesOf.1 hj
  have hnd := hs.nodup
  have h1 : t.partyList.Nodup := sort_nodup _ _
  have h2 : t.receiverList.Nodup := sort_nodup _ _
  cases t with
  | keygen ρ =>
    have : j ∈ (Task.keygen ρ : MoulinMajority.Task G).partyList := mem_olds.2 (hj'.resolve_right (by simp [Task.receivers]))
    simp [firstFields, Field.sources, Field.senders, Field.targets, greeted]
    exact filter_erase h1 h1 this
  | batch S key K => simp [firstFields, Field.sources, Field.targets, greeted]
  | reshare S key ρ =>
    by_cases ho : j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties
    · have hn : j ∉ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := fun u => hs.apart ho (mem_news.1 u)
      simp only [firstFields, List.flatMap_cons, Field.sources, Field.senders, Field.targets, greeted, if_pos ho]
      simp only [List.not_mem_nil, decide_false, List.filter_false, List.nil_append, List.flatMap_nil, List.append_nil, Bool.false_eq_true, if_false]
      exact (congrArg₂ _ (List.filter_eq_nil_iff.2 fun i _ u => hn (List.mem_of_mem_erase (of_decide_eq_true u)))
        (filter_erase h2 hnd hj)).trans (List.erase_of_not_mem hn)
    · have hn := mem_news.2 (hj'.resolve_left ho)
      have ho' : j ∉ (Task.reshare S key ρ : MoulinMajority.Task G).partyList := fun u => ho (mem_olds.1 u)
      simp only [firstFields, List.flatMap_cons, Field.sources, Field.senders, Field.targets, greeted, if_neg ho]
      simp only [List.not_mem_nil, decide_false, List.filter_false, List.nil_append, List.flatMap_nil, List.append_nil, Bool.false_eq_true, if_false]
      refine (congrArg₂ _ (filter_erase h1 h2 hn) (filter_erase h2 hnd hj)).trans ?_
      rw [partyList, List.erase_append_right _ ho', List.erase_of_not_mem ho']
theorem greeted_sub : greeted t j ⊆ partyList t := by
  cases t with
  | keygen ρ => exact fun i h => List.mem_append_left _ (List.mem_of_mem_erase h)
  | batch S key K => simp [greeted]
  | reshare S key ρ =>
    simp only [greeted]; split
    · exact List.subset_append_right _ _
    · exact List.erase_subset
theorem greeted_nodup (hs : Sound t) : (greeted t j).Nodup ∧ j ∉ greeted t j := by
  cases t with
  | keygen ρ => exact ⟨(sort_nodup _ _).erase _, (sort_nodup _ _).not_mem_erase⟩
  | batch S key K => simp [greeted]
  | reshare S key ρ =>
    simp only [greeted]; split
    · exact ⟨sort_nodup _ _, fun u => hs.apart ‹_› (mem_news.1 u)⟩
    · exact ⟨hs.nodup.erase _, hs.nodup.not_mem_erase⟩
theorem greeted_batch (hs : Sound t) (h : t.attempts ≠ 0) : greeted t j = [] := by cases t <;> first | rfl | exact absurd rfl h

/-- The ciphertexts to the parties xs, on the coins from byte p on. -/
def sentList (d : Duty G) (u : MoulinMajority.Stream) : List (Party G) → ℕ → List (Party G × Bytes × Coins)
  | [], _ => []
  | i :: xs, p => (i, X.K.enc (d.hostKey i) (fix 32 (u.read p 32))) :: sentList d u xs (p + 32)
theorem greet_gives (d : Duty G) (u : MoulinMajority.Stream) (l : Line) : ∀ (xs : List (Party G)) (accept : List (Party G × Bytes × Coins) × ℕ),
    GivesOn X l (xs.foldlM (fun (accept : List (Party G × Bytes × Coins) × ℕ) i => do
      need (X.K.key (d.hostKey i)) .refused
      let y := X.K.enc (d.hostKey i) (fun c => (u.read accept.2 32).getD c 0)
      pure (accept.1 ++ [(i, y.1, y.2)], accept.2 + 32)) accept)
      (if ∀ i ∈ xs, X.K.key (d.hostKey i) then .ok (accept.1 ++ sentList X d u xs accept.2, accept.2 + 32 * xs.length) else .error .refused)
  | [], accept => by simpa [sentList] using pure' _
  | i :: xs, accept => by
    rw [List.foldlM_cons]
    by_cases h : X.K.key (d.hostKey i)
    · refine bind' (bind' (need_of h) (pure' _)) ?_
      have := greet_gives d u l xs (accept.1 ++ [(i, X.K.enc (d.hostKey i) (fix 32 (u.read accept.2 32)))], accept.2 + 32)
      convert this using 1
      · rfl
      · simp [h, sentList, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 32]
    · rw [if_neg fun u => h (u i List.mem_cons_self)]
      exact bind_err (bind_err (need_not h))
theorem sent_find (d : Duty G) (u : MoulinMajority.Stream) (i : Party G) : ∀ (xs : List (Party G)) (p : ℕ),
    (((sentList X d u xs p).find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0) =
      if i ∈ xs then X.K.enc (d.hostKey i) (fix 32 (u.read (p + 32 * xs.idxOf i) 32)) else ([], 0)
  | [], _ => rfl
  | a :: xs, p => by
    by_cases e : a = i
    · subst e; simp [sentList]
    · have := sent_find d u i xs (p + 32)
      simp only [sentList, List.find?_cons, e, decide_false, this, List.mem_cons, Ne.symm e, false_or, List.idxOf_cons_ne _ e]
      rw [show p + 32 + 32 * List.idxOf i xs = p + 32 * (List.idxOf i xs).succ by rw [Nat.mul_succ]; omega]
theorem setup_next (d : Duty G) (hs : Sound t) (hj : j ∈ partyList t) (parts : List Bytes) (l : Line) (f : Unit → Run G β) :
    next X ((setup X.K d >>= f).run (Here.begin j t parts)).run l = if ∀ i ∈ greeted t j, X.K.key (d.hostKey i) then
      next X ((f ()).run (setupAt X d l.host (Here.begin j t parts))).run { l with host := if t.attempts = 0 then l.host.later.later else l.host.later }
      else .done (.error .refused) { l with host := l.host.later } := by
  have hf : (Here.begin j t parts).l.fields = firstFields t := round_one rfl rfl
  have g := greet_gives X d (l.host.source X) { l with host := l.host.later } (greeted t j) ([], 0)
  unfold setup
  simp only [LawfulMonad.bind_assoc]
  rw [get_bind]
  show next X (((lift _ : Run G _) >>= _).run (Here.begin j t parts)).run { l with host := l.host.later } = _
  rw [hf, show (Here.begin j t parts).l.task = t from rfl, show (Here.begin j t parts).l.party = j from rfl, first_targets hs hj]
  by_cases hv : ∀ i ∈ greeted t j, X.K.key (d.hostKey i)
  swap
  · rw [if_neg hv] at g ⊢; exact lift_err g _ _
  rw [if_pos hv] at g ⊢
  refine (lift_ok g _ _).trans ?_
  have hsent := funext fun i => sent_find X d (l.host.source X) i (greeted t j) 0
  simp only [List.nil_append, Nat.zero_add] at hsent ⊢
  by_cases h : t.attempts = 0
  · have e : (if (Here.begin j t parts).l.task.attempts = 0 then l.host.later.source X else l.host.source X) = l.host.later.source X := if_pos h
    simp only [if_pos h, hsent, setupAt, e]; rfl
  · have e : (if (Here.begin j t parts).l.task.attempts = 0 then l.host.later.source X else l.host.source X) = l.host.source X := if_neg h
    have e' : (greeted t j).length = 0 := by rw [greeted_batch hs h]; rfl
    simp only [if_neg h, hsent, setupAt, e, e', Nat.mul_zero]; rfl
theorem begun_fields (d : Duty G) (h : Host) (parts : List Bytes) : (begun X d h j t parts).l.fields = firstFields t := round_one rfl rfl
/-- The first step of a session: a refusal if a key that the party greets is not valid, and else the first message. -/
theorem start_eq (d : Duty G) (rest : Last (PrepResult G) → Run G β) {j : Party G} {t : MoulinMajority.Task G} (hs : Sound t) (hj : j ∈ partyList t)
    (parts : List Bytes) (l : Line) :
    next X ((startRun X.K d rest).run (Here.begin j t parts)).run l =
      if ∀ i ∈ greeted t j, X.K.key (d.hostKey i) then
        .wait (some ((begun X d l.host j t parts).messageAt X {}))
          (earlyK X (begun X d l.host j t parts) (fun _ _ => afterFirst t j) false rest)
          { l with host := if t.attempts = 0 then l.host.later.later else l.host.later }
      else .done (.error .refused) { l with host := l.host.later } := by
  rw [startRun, setup_next X d hs hj]
  split
  swap; · rfl
  rw [get_bind, show (setupAt X d l.host (Here.begin j t parts)).l.task = t from rfl, show (setupAt X d l.host (Here.begin j t parts)).l.party = j from rfl,
    member_eq, early_send]
  have h1 : ¬ (begun X d l.host j t parts).IsLast := by
    rw [Here.IsLast, begun_fields]; cases t <;> simp [firstFields]
  have h2 : (begun X d l.host j t parts).Sends := ⟨.nonces, by rw [begun_fields]; cases t <;> simp [firstFields], hj⟩
  exact (if_neg h1).trans (by erw [if_pos h2]; rfl)
/-- Each ciphertext in a first reply that passed the test of form has the length that the scheme asks. -/
theorem first_ct (hK : Sized X.K) {H : Here G} (hs : Sound H.l.task) (hn : H.l.n = 0) (h0 : H.l.attempts = 0) {common private' : Bytes} {x : Cut G}
    (hx : H.l.cut common private' = some x) : ∀ p ∈ x.ps, X.K.ct p.2 := first_sized (roundOk_session hs h0) X.K hK.ct hn h0 x hx
/-- The first round lists no values. -/
theorem begun_readsBack (d : Duty G) (h : Host) (j : Party G) (t : MoulinMajority.Task G) (parts : List Bytes) :
    (begun X d h j t parts).ReadsBack X := fun _ _ _ _ _ hl => absurd hl (by simp [begun, Here.sending])
/-- The private part of the first reply lists one piece for each party that was greeted. -/
theorem first_ps {H : Here G} (hs : Sound H.l.task) (hj : H.l.party ∈ partyList H.l.task) (hn : H.l.n = 0) (h0 : H.l.attempts = 0)
    {common private' : Bytes} {x : Cut G} (hx : H.l.cut common private' = some x) : x.ps.map (·.1.2) = greeted H.l.task H.l.party := by
  rw [cut_ps (roundOk_session hs h0) hx, ← first_sources hs hj, round_one hn h0, List.map_flatMap]
  simp [Function.comp_def]
theorem lookup_get {κ γ δ : Type} [BEq κ] [LawfulBEq κ] (key : δ → κ) (f : δ → γ) : ∀ (l : List δ), (l.map key).Nodup → ∀ k (hk : k < l.length),
    (l.map fun p => (key p, f p)).lookup (key l[k]) = some (f l[k])
  | a :: l, _, 0, _ => by simp
  | a :: l, h, k + 1, hk => by
    have hk' : k < l.length := by simpa using hk
    have hne : key l[k] ≠ key a := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_map_of_mem (List.getElem_mem hk'))
    simp only [List.map_cons, List.getElem_cons_succ, List.lookup_cons, beq_false_of_ne hne]
    exact lookup_get key f l (List.nodup_cons.1 h).2 k hk'
theorem lookup_not {κ γ δ : Type} [BEq κ] [LawfulBEq κ] (key : δ → κ) (f : δ → γ) (l : List δ) {i : κ} (h : i ∉ l.map key) :
    (l.map fun p => (key p, f p)).lookup i = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  have : i ≠ key a := fun e => h (e ▸ List.mem_map_of_mem ha)
  simpa using this
theorem keys_afterAt {H : Here G} (hn : H.l.n = 0) (h : Host) (x : Cut G) (common : Bytes) : (H.afterAt X h x common).keys = fun i =>
    ((x.ps.map fun p => (p.1.2, Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed p.1.2 p.2)).lookup i).getD (H.keys i) := by
  simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]; rfl
theorem pairKey_length (H : Here G) (seed : Dig) (i : Party G) (ct : Bytes) : (H.pairKeyAt X seed i ct).length = 64 := by
  simp [Here.pairKeyAt, xor64, Stream.read]
/-- After the first reply of key generation or resharing, the party holds a key of 64 bytes for each party that it greeted,
and its other keys stand. -/
theorem keys_first {H : Here G} (hs : Sound H.l.task) (hj : H.l.party ∈ partyList H.l.task) (hn : H.l.n = 0) (h0 : H.l.attempts = 0)
    {common private' : Bytes} {x : Cut G} (hx : H.l.cut common private' = some x) (h : Host) (i : Party G) :
    if i ∈ greeted H.l.task H.l.party then ((H.afterAt X h x common).keys i).length = 64 else (H.afterAt X h x common).keys i = H.keys i := by
  have e := first_ps hs hj hn h0 hx
  rw [keys_afterAt X hn]
  split
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (e ▸ ‹i ∈ _› : i ∈ x.ps.map (·.1.2))
    have := lookup_get (·.1.2) (fun p => Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed p.1.2 p.2) x.ps
      (e ▸ (greeted_nodup hs).1) k (by simpa using hk)
    simp only [List.getElem_map, this, Option.getD_some, pairKey_length]
  · rename_i hi
    have := lookup_not (·.1.2) (fun p => Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed p.1.2 p.2) x.ps (by rw [e]; exact hi)
    simp only [this, Option.getD_none]
end Refine.Moulin
