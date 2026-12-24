import Refine.ChainRelay.Proof.StoredSteps
/-! The bytes that are held, and the number of peers. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State} {now : ℕ}

theorem readVarint_short {l : Bytes} {i x j : ℕ} (h : readVarint l i = some (x, j)) : j ≤ i + 10 := by
  obtain ⟨last, e, -, -, rfl⟩ := readVarint_iff.1 h
  have := (List.findIdx?_eq_some_iff_getElem.1 e).1
  simp at this; omega
theorem readSubject_short {l : Bytes} {payload : ℕ} {x : Subject} (h : readSubject l payload = some x) :
    x.len ≤ 31 + payload := by
  obtain ⟨b, i, j, -, -, e1, e2, -, e⟩ := readSubject_iff.1 h
  have a := readVarint_short e1
  have b := readVarint_short e2
  split at e
  · omega
  · obtain ⟨y, k, e3, e⟩ := e
    have := readVarint_short e3
    omega
theorem cut_alone {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k) :
    cut C now x m [] = some { k with heard := [] } := by
  simp only [cut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨a, h1, frame, h2, sh, h3, u, h4, h⟩ := h
  cases h
  exact ⟨a, h1, frame, h2, sh, h3, u, h4, rfl⟩
theorem sum_le_mul {l : List ℕ} {n b : ℕ} (hl : l.length ≤ n) (h : ∀ x ∈ l, x ≤ b) : l.sum ≤ n * b :=
  (by simpa using List.sum_le_card_nsmul l b h : _ ≤ l.length * b).trans (Nat.mul_le_mul_right _ hl)
theorem sum_first {g : ℕ → ℕ} {n b : ℕ} (h : ∀ p, g p ≤ if p < n then b else 0) :
    ∀ m, ((List.range m).map g).sum ≤ min m n * b
  | 0 => by simp
  | m + 1 => by
    have a := sum_first h m
    have := h m
    rw [List.range_succ, List.map_append, List.sum_append]
    split at this
    · rw [min_eq_left (by omega)] at a ⊢; rw [Nat.succ_mul]; simpa using Nat.add_le_add a this
    · rw [min_eq_right (by omega)] at a ⊢; simpa using Nat.add_le_add a this
/-- Votes are remembered for the `C.n` validators alone, at most `C.votes` for each. -/
theorem Inv.votes_le (h : Inv C s) : (s.peers.flatMap (·.votes)).length ≤ C.n * C.votes := by
  rw [List.length_flatMap, peers_eq s, List.map_map]
  exact (sum_first h.2.votes _).trans (Nat.mul_le_mul_right _ (min_le_right ..))
/-- Each offer is listed as an announcement of its validator. -/
theorem Inv.offers_le (h : Inv C s) : (s.wants.flatMap (·.offers)).length ≤ 2 * C.n * C.announced := by
  have nd : (s.wants.flatMap fun x => (x.offers.map (·.peer)).map (x.slot, ·)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun x hx => (h.1.wants x hx).2.1.map fun _ _ e => (Prod.mk.inj e).2, ?_⟩
    refine h.2.wants.1.imp fun e y h1 h2 => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, e'⟩ := List.mem_map.1 h2
    exact below_ne e (Prod.mk.inj e').1.symm
  have := (List.subperm_of_subset nd (l₂ := (List.range C.n).flatMap fun p => (s.peer p).announced.map (·, p))
    fun y hy => by
      obtain ⟨x, hx, h1⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h2
      exact List.mem_flatMap.2 ⟨o.peer, List.mem_range.2 ((h.1.wants x hx).1 o ho).1,
        List.mem_map_of_mem ((h.2.offers _ _).2 ⟨x, hx, rfl, o, ho, rfl⟩)⟩).length_le
  simp only [List.length_flatMap, List.length_map] at this ⊢
  refine this.trans ((sum_range_le (b := 2 * C.announced) _ fun p hp => ?_).trans (by ring_nf; rfl))
  simpa [hp] using (h.2.announced p).1

theorem stored_run (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Stored C events (run C events).1 := by
  have inv := inv_run f h
  refine ⟨fun c v g hc hv hg => ?_, fun count hn hp => ?_⟩
  · have z := sized_run (K := (· ≤ c)) (V := (·.length ≤ 41 + C.payload + v))
      (O := fun a b => a.length + b.length ≤ 31 + C.payload + g) (c := 2 ^ 32) f h (f.n.2.trans (by norm_num))
      (fun e he => by have := h e he; cases e <;> simp_all [Event.Small, Event.peer])
      (fun t m e x hx _ k hk => hc t m { k with heard := [] } ⟨e, x, hx, cut_alone hk⟩)
      (fun m p x i e1 e2 e3 => by
        have a := readSubject_short e1
        have b := readVarint_short e2
        have := hv _ e3
        simp only [List.length_drop] at this; omega)
      fun subject frame y e1 e2 e3 => by
        have a := readSubject_short e1
        have := hg _ e3
        omega
    generalize (run C events).1 = s at inv z
    refine (min_le_left ..).trans (Nat.add_le_add (Nat.add_le_add (sum_le_mul ?_ ?_) (sum_le_mul ?_ ?_))
      (sum_le_mul ?_ ?_))
    · simpa using inv.2.kept.1
    · simpa using z.kept
    · simpa [List.length_flatMap] using inv.votes_le
    · intro x hx
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
      exact z.votes p u (by rwa [peer_of_get (List.getElem?_eq_getElem hp)])
    · simpa [List.length_flatMap] using inv.offers_le
    · intro x hx
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact z.offers y hy u hu
  · have z := (sized_run (K := fun _ => True) (V := fun _ => True) (O := fun _ _ => True) f h hn hp
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => trivial).len
    exact ⟨z, inv.waiting_le.trans (Nat.mul_le_mul_right _ z)⟩

end Refine.ChainRelay.Spec
