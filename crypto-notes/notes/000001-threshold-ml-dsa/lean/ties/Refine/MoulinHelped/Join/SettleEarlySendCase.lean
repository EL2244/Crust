import Refine.MoulinHelped.Join.SettlePost
import Refine.MoulinHelped.Join.SettleReply
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem world_own_nil (w : World G) (a : PrepRun G) (ht : w.tables = []) :
    w.own a = ⟨fun j => (a.own.1.named j).getD 0, a.own.1.received, a.own.2⟩ := by
  unfold World.own
  simp only [ht, List.lookup_nil]
  congr 1
  funext j
  cases a.own.1.named j with
  | some y => rfl
  | none => simp only [Option.getD_none]; split_ifs <;> rcases a.transcript.sid with _ | I <;> rfl

def takenOf (t : MoulinHelped.Task G) (r : Broadcast G) (live : ℕ) : ℕ :=
  (MoulinMajority.fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1

def lastW (L : Link G) : Bool :=
  L.fields.any fun | .echo w _ to' .. => decide (L.party ∉ to' ∧ (L.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (L.attempts ≠ 0) | .sum .. => if L.fast then decide (L.n = L.start + 3) else if L.task.receivers = ∅ then decide (L.n = 19 ∧ L.task.attempts ≠ 0) else decide (L.party ∈ L.task.parties) | _ => false

theorem replyTail_sent_inl (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (r : Broadcast G) (B : Message G) (e : ℕ) (he : l.runBelow = .inl e)
    (w : Wires G) (W : World G) (st : State G) (S : Safe G) (R : KemState G) (f : Feed) (msg : Bytes)
    (hm : ∀ w', Msg.runW k X ch ({ l with taken := takenOf t r l.live, picks := [] }.message B) w' ((W, st), S, R) f =
      ((some msg, w'), ((W, st), S, R), f)) :
    Msg.runW k X ch (replyTail c t l r (st.runs.map (·.log.head?.elim .other (·.1.step)), st.stored.map fun y => (y.1, y.2.1))
      (.sent B)) w ((W, st), S, R) f =
      ((some msg, { w with links := w.links.set c { l with taken := takenOf t r l.live, last := B, picks := [], isOpen :=
        !(lastW ({ l with taken := takenOf t r l.live, picks := [] } : Link G)) } }), ((W, st), S, R), f) := by
  obtain ⟨seat, t0, parts, at', first, keys, nonce, sid, dg, nu, seeds, sent, runs, apart, n, start, attempts, live, taken, last,
    audited, open', picks, brisk⟩ := l
  simp only at he
  subst he
  unfold replyTail
  simp only [Msg.runW_bind]
  rw [runW_down, vaultAt_look]
  simp only [lt_self_iff_false, ↓reduceIte, Sum.getRight?_inl, Option.bind_none]
  exact runW_put_sent k X ch _ c B w ((W, st), S, R) f msg hm

theorem staged_of_not_gv (H : Here G) (step : Step) (hng : (step matches .testValue _) = false) (hp : H.l.picks = []) : H.staged step = H := by
  cases step with
  | testValue y => simp at hng
  | _ => show ({ H with l := { H.l with live := H.l.live, taken := H.l.taken, picks := [] } } : Here G) = H; rw [← hp]

theorem staged_clears (H : Here G) (step : Step) (hng : (step matches .testValue _) = false) :
    H.staged step = { H with l := { H.l with picks := [] } } := by
  cases step with
  | testValue y => simp at hng
  | _ => rfl

theorem same_taken {l l' : Link G} (hS : Same l l') (ht : l.attempts = 0) (v v' : ℕ) :
    Same { l with taken := v } { l' with taken := v' } := by
  have ht' : l'.attempts = 0 := hS.attempts ▸ ht
  refine ⟨hS.party, hS.t, hS.parts, hS.nonce, hS.rid, hS.dg, hS.nu, hS.n, hS.start, hS.attempts, hS.live, ?_, hS.last,
    hS.audited, hS.open', hS.side, hS.picks, hS.short⟩
  have e1 : ({ l with taken := v } : Link G).fields = l.fields := by unfold Link.fields; simp only [ht]; rfl
  have e2 : ({ l' with taken := v' } : Link G).fields = l'.fields := by unfold Link.fields; simp only [ht']; rfl
  rw [e1, e2, hS.fields]

theorem safeW_hedge (l : Link G) (x : Cut G) (common : Bytes) (s : Safe G) (r : KemState G) :
    (safeW k X l x common s r).hedge = s.hedge := by
  unfold safeW; split_ifs <;> rfl

theorem fields_last (L : Link G) (ht : L.attempts = 0) (hs : L.fast = false) (hn : L.n < Linking.passAt L.task) : lastW L = LastAt L.task L.party L.n := by
  unfold lastW
  unfold Link.fields LastAt
  simp only [ht, hs, ↓reduceIte]
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true]
  refine exists_congr fun fd => and_congr_right fun hfd => ?_
  cases fd <;> try simp
  revert hn hfd
  rcases L.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> intro hn hfd
  · simp [Task.receivers, Task.attempts]
  · have : L.n ≠ 19 := by unfold Linking.passAt at hn; dsimp only at hn; split at hn <;> omega
    simp [Task.receivers, this]
  · exfalso
    change L.n < 3 at hn
    generalize L.n = n at hn hfd
    interval_cases n <;> simp [Task.rounds] at hfd

theorem same_last_open {l l' : Link G} (hS : Same l l') (B : Message G) (o : Bool) (ho : o = l'.isOpen) :
    Same { l with last := B, isOpen := o } { l' with last := B } :=
  ⟨hS.party, hS.t, hS.parts, hS.nonce, hS.rid, hS.dg, hS.nu, hS.n, hS.start, hS.attempts, hS.live, hS.fields, rfl, hS.audited, ho,
    hS.side, hS.picks, hS.short⟩

theorem cut_ps_src {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    ∀ z ∈ x.ps, z.1.1 ∈ l.fields ∧ z.1.2 ∈ z.1.1.sources l.task l.party := by
  intro y hy
  have hz : ∃ z : List Bytes, x.ps = (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).zip z := by
    unfold Link.cut at hx
    dsimp only at hx
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨z1, -, z2, -, hx⟩ := hx
    exact ⟨z2, by rw [← hx]⟩
  obtain ⟨z, hz⟩ := hz
  rw [hz] at hy
  obtain ⟨fd, hfd, hy2⟩ := List.mem_flatMap.1 (List.of_mem_zip hy).1
  obtain ⟨j, hj, hyj⟩ := List.mem_map.1 hy2
  rw [← hyj]
  exact ⟨hfd, hj⟩

theorem sources_targets_first (t : MoulinHelped.Task G) (hnd : (t.partyList ++ t.receiverList).Nodup) (i j : Party G) (fd : MoulinHelped.Field G)
    (hf : fd ∈ t.rounds.getD 0 []) (hj : j ∈ fd.sources t i) :
    j ∈ ((t.rounds.getD 0 []).filter (i ∈ ·.senders t)).flatMap (·.targets t i) := by
  have hS : t.partyList.Nodup := (List.nodup_append.1 hnd).1
  have hN : t.receiverList.Nodup := (List.nodup_append.1 hnd).2.1
  have mem (g : MoulinHelped.Field G) (hg : g ∈ t.rounds.getD 0 []) (hi : i ∈ g.senders t) (hjt : j ∈ g.targets t i) :
      j ∈ ((t.rounds.getD 0 []).filter (i ∈ ·.senders t)).flatMap (·.targets t i) :=
    List.mem_flatMap.2 ⟨g, List.mem_filter.2 ⟨hg, decide_eq_true hi⟩, hjt⟩
  have hj' : j ∈ (fd.senders t).filter (fun x => decide (i ∈ fd.targets t x)) := by
    cases fd with
    | packed n => exfalso; rcases t with ρ | ⟨S0, key, ⟨K, _ | k, w, T⟩⟩ | ⟨S0, key, ρ⟩ <;> simp [Task.rounds] at hf
    | _ => simpa [Field.sources] using hj
  obtain ⟨hjs, hit⟩ := List.mem_filter.1 hj'
  have hit' := of_decide_eq_true hit
  rcases t with ρ | ⟨S0, key, K⟩ | ⟨S0, key, ρ⟩
  · have hf' : fd = .nonces ∨ fd = .ciphertexts (Task.keygen (G := G) ρ).partyList (Task.keygen ρ).partyList := by
      simpa [Task.rounds] using hf
    rcases hf' with rfl | rfl
    · simp [Field.targets] at hit'
    · simp only [Field.senders, Field.targets] at hjs hit'
      have hx := (hS.mem_erase_iff).1 hit'
      refine mem (.ciphertexts (Task.keygen ρ).partyList (Task.keygen ρ).partyList) (by simp [Task.rounds]) hx.2 ?_
      simp only [Field.targets]
      exact (hS.mem_erase_iff).2 ⟨fun h => hx.1 h.symm, hjs⟩
  · obtain ⟨K, k, w, T⟩ := K
    have hf' : fd = .nonces ∨ fd = .octets ((Task.batch (G := G) S0 key ⟨K, k, w, T⟩).rounders.sort (· ≤ ·)) := by
      cases k <;> simpa [Task.rounds] using hf
    rcases hf' with rfl | rfl <;> simp [Field.targets] at hit'
  · have hA := hnd
    have hf' : fd = .nonces ∨ fd = .ciphertexts (Task.reshare (G := G) S0 key ρ).partyList (Task.reshare S0 key ρ).receiverList ∨
        fd = .ciphertexts (Task.reshare (G := G) S0 key ρ).receiverList ((Task.reshare S0 key ρ).partyList ++ (Task.reshare S0 key ρ).receiverList) := by
      simpa [Task.rounds] using hf
    rcases hf' with rfl | rfl | rfl
    · simp [Field.targets] at hit'
    · simp only [Field.senders, Field.targets] at hjs hit'
      have hx := (hN.mem_erase_iff).1 hit'
      refine mem (.ciphertexts (Task.reshare S0 key ρ).receiverList ((Task.reshare S0 key ρ).partyList ++ (Task.reshare S0 key ρ).receiverList))
        (by simp [Task.rounds]) hx.2 ?_
      simp only [Field.targets]
      exact (hA.mem_erase_iff).2 ⟨fun h => hx.1 h.symm, List.mem_append_left _ hjs⟩
    · simp only [Field.senders, Field.targets] at hjs hit'
      have hx := (hA.mem_erase_iff).1 hit'
      rcases List.mem_append.1 hx.2 with hio | hin
      · refine mem (.ciphertexts (Task.reshare S0 key ρ).partyList (Task.reshare S0 key ρ).receiverList) (by simp [Task.rounds]) hio ?_
        simp only [Field.targets]
        exact (hN.mem_erase_iff).2 ⟨fun h => hx.1 h.symm, hjs⟩
      · refine mem (.ciphertexts (Task.reshare S0 key ρ).receiverList ((Task.reshare S0 key ρ).partyList ++ (Task.reshare S0 key ρ).receiverList))
          (by simp [Task.rounds]) hin ?_
        simp only [Field.targets]
        exact (hA.mem_erase_iff).2 ⟨fun h => hx.1 h.symm, List.mem_append_right _ hjs⟩

theorem replies_cons {A B : List (Broadcast G)} (hlen : A.length = B.length)
    (hAB : ∀ i, (A.reverse.getD i {}).sid = (B.reverse.getD i {}).sid ∧ (A.reverse.getD i {}).word = (B.reverse.getD i {}).word)
    (r r' : Broadcast G) (hr : r.sid = r'.sid) (hw : r.word = r'.word) :
    ∀ i, ((r :: A).reverse.getD i {}).sid = ((r' :: B).reverse.getD i {}).sid ∧
      ((r :: A).reverse.getD i {}).word = ((r' :: B).reverse.getD i {}).word := by
  intro i
  simp only [List.reverse_cons]
  rcases lt_trichotomy i A.length with h | h | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_append _ _ _ _ (by simpa [← hlen] using h)]
    exact hAB i
  · subst h
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp [hlen])]
    simp [hlen, hr, hw]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp [← hlen]; omega)]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp [← hlen]; omega)]
    exact ⟨rfl, rfl⟩
end Refine.Helped
