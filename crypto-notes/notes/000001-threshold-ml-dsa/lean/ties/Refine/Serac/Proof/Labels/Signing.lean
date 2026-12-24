import Refine.Serac.Proof.Labels.Entry
noncomputable section
namespace Refine.Serac.Proof.Trails
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Signing
open serac.party (Party Approval)
open Refine.NunatakCores (Ident out keyBytes)
open Refine.Serac.Model (Approves)
open Common (Bytes)

variable {P : Party} {A : Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State} {i : ℕ} {a : Opened Flying} {x : Flying} {b M : Bytes} {t : Trail}
theorem stage_on {r} (e : stage P σ i a x = some (r, σ')) : Sub σ.mem σ'.mem ∧ σ'.mem.attempts = σ.mem.attempts ∧
    ∀ y, r = .ok y → ∃ rest own, y.2 = { x with rest, own } := by
  unfold stage at e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;> split at e <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;>
      cases e <;> exact ⟨(spend_sub c).1, (spend_sub c).2.1, fun _ u => by cases u; exact ⟨_, _, rfl⟩⟩
  · cases e
    exact ⟨(spend_sub ‹_›).1, (spend_sub ‹_›).2.1, nofun⟩
  · cases e
    exact ⟨.refl _, rfl, nofun⟩
theorem release_on {r} (e : release P secrets σ i a x = some (r, σ')) : Sub σ.mem σ'.mem ∧ σ'.mem.attempts = σ.mem.attempts := by
  rcases release_some e with ⟨rfl, -⟩ | ⟨-, h, m, c, rfl⟩
  exacts [⟨.refl _, rfl⟩, ⟨(spend_sub c).1, (spend_sub c).2.1⟩]
theorem release_sends {more} (ha : σ.mem.attempts[i]? = some a) (n1 : stages P.share.group.profile < x.sent)
    (hκ : ∀ κ ∈ x.kit, κ.2.signers.val = a.signers) (part : ∀ h ∈ σ.mem.items, a.names[0]? = some h.id → partOf h.item = 0)
    (e : release P secrets σ i a x = some (.ok more, σ')) :
    ∃ y, (∀ z ∈ y, z ∈ σ.mem.items.map (·.item)) ∧ sent P secrets σ.mem a x y = some more := by
  unfold release at e
  split at e
  · cases e
  rename_i κ c
  split at e
  · split at e
    · cases e
    rename_i n _ h m q
    obtain ⟨r, e1, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    refine ⟨some h.item, fun z hz => by cases hz; exact List.mem_map.2 ⟨_, (spend_sub q).2.2.1, rfl⟩,
      released_sends n1 c (hκ κ c) (iff_of_true n ?_) ?_ e1⟩
    · have := part h (spend_sub q).2.2.1 ((spend_sub q).2.2.2 a ha)
      cases v : h.item with
      | Nonce y pool => exact ⟨y, pool, rfl⟩
      | Block y => rw [v, partOf] at this; omega
    · obtain ⟨j, -, q⟩ := Option.bind_eq_some_iff.1 q
      obtain ⟨g, -, q⟩ := Option.bind_eq_some_iff.1 q
      cases q
      rfl
  · obtain ⟨r, e1, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨none, nofun, released_sends (spent := none) n1 c (hκ κ c) (iff_of_false ‹_› nofun) rfl e1⟩
theorem takeKit_items {x'} (e : takeKit P σ i a x b = .ok (x', σ')) : σ'.mem.items = σ.mem.items := by
  unfold takeKit at e
  obtain ⟨-, -, e⟩ := bind_ok e
  obtain ⟨k, -, e⟩ := bind_ok e
  obtain ⟨κ, -, e⟩ := bind_ok e
  split at e
  · obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    rfl
  · cases e

/-- advance, the model of next in party.rs, keeps flights on trails, and sends the message of its step. -/
theorem advance_on {r} (h : Trailed P.share σ.mem) (ha : σ.mem.attempts[i]? = some a) (on : On P.share a x t) (w : x.waits = false)
    (e : advance P secrets σ i a x b = some (r, σ')) : Trailed P.share σ'.mem ∧ ∀ len more, r = .ok (len, more) →
      (∀ h ∈ σ.mem.items, a.names[0]? = some h.id → partOf h.item = 0) →
      ∃ t' x' y, On P.share a x' t' ∧ t'.replies = min (stages P.share.group.profile + 1) (x.sent + 1) ∧ x'.sent = x.sent + 1 ∧
        (t' = t ∨ ∃ κ, t' = .kit t κ) ∧ (x' = { x with sent := x.sent + 1, waits := true } ∨
          ∃ σ₁, takeKit P σ i a { x with sent := x.sent + 1, waits := true } b = .ok (x', σ₁)) ∧
        (∀ z ∈ y, z ∈ σ.mem.items.map (·.item)) ∧ sent P secrets σ.mem a x' y = some more := by
  have rep : t.replies = min (stages P.share.group.profile + 1) (x.sent + 1) := by simpa [w] using on.replies
  have up : On P.share a { x with sent := x.sent + 1, waits := true } t := ⟨on.formed, on.d, on.names, rep, on.view, on.kit⟩
  unfold advance at e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨⟨s, σ2⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
    have h2 := trailed_sub h (release_on e1).1
    cases s <;> cases e
    · exact ⟨trailed_sub h2 (close_sub _ _), nofun⟩
    · refine ⟨by split; exacts [trailed_sub h2 (close_sub _ _), trailed_fly h2 ((release_on e1).2 ▸ ha) up], fun _ _ q part => ?_⟩
      cases q
      obtain ⟨y, u, v⟩ := release_sends (x := { x with sent := x.sent + 1, waits := true }) ha c on.kit part e1
      exact ⟨t, _, y, up, rep, rfl, .inl rfl, .inl rfl, u, v⟩
  rename_i c
  split at e
  · cases e
    exact ⟨trailed_sub h (close_sub _ _), nofun⟩
  rename_i x1 σ1 q
  have k : Sub σ.mem σ1.mem ∧ σ1.mem.attempts = σ.mem.attempts ∧ x1.sent = x.sent + 1 ∧ σ1.mem.items = σ.mem.items ∧
      ∃ t1, On P.share a x1 t1 ∧ t1.replies = t.replies ∧ (t1 = t ∨ ∃ κ, t1 = .kit t κ) ∧ (x1 = { x with sent := x.sent + 1, waits := true } ∨
        ∃ σ₁, takeKit P σ i a { x with sent := x.sent + 1, waits := true } b = .ok (x1, σ₁)) := by
    split at q
    · obtain ⟨s, u, n, v, κ, o⟩ := takeKit_on (x := { x with sent := x.sent + 1, waits := true }) h
        ⟨on.formed, on.d, on.names, by simpa using rep, on.view, on.kit⟩ q
      exact ⟨s, u, n, takeKit_items q, .kit t κ, ⟨o.formed, o.d, o.names, by rw [v, n]; exact rep, o.view, o.kit⟩, rfl, .inr ⟨κ, rfl⟩, .inr ⟨_, q⟩⟩
    · cases q
      exact ⟨.refl _, rfl, rfl, rfl, t, up, rfl, .inl rfl, .inl rfl⟩
  obtain ⟨s1, u1, n1, i1, t1, o1, r1, a1, b1⟩ := k
  obtain ⟨⟨s, σ2⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨s2, u2, v⟩ := stage_on e1
  have h2 := trailed_sub h (s1.trans s2)
  cases s <;> cases e
  · exact ⟨trailed_sub h2 (close_sub _ _), nofun⟩
  · obtain ⟨rest, own, z⟩ := v _ rfl
    refine ⟨trailed_fly (t := t1) h2 (u2 ▸ u1 ▸ ha) (by rw [z]; exact ⟨o1.formed, o1.d, o1.names, o1.replies, o1.view, o1.kit⟩), fun _ _ q _ => ?_⟩
    cases q
    obtain ⟨y, u, v⟩ := stage_sends (secrets := secrets) (by omega) (by omega) σ.mem e1
    exact ⟨t1, x1, y, o1, r1.trans rep, n1, a1, b1, i1 ▸ u, v⟩

theorem entry_on {r} (ap : Approves P.share M (bytes A.message.val) (bytes A.mu.val)) (h : Trailed P.share σ.mem)
    (e : entry P A secrets σ b = some (r, σ')) : Trailed P.share σ'.mem ∧ ∀ len more, r = .ok (len, more) → more ≠ [] →
      (∀ a ∈ σ.mem.attempts, ∀ x ∈ a.flight, x.sent < lastStep P.share.group.profile) →
      (∀ a ∈ σ.mem.attempts, ∀ h ∈ σ.mem.items, a.names[0]? = some h.id → partOf h.item = 0) →
      ∃ a ∈ σ.mem.attempts, ∃ t x y, let n := a.flight.elim 0 (·.sent + 1)
        Sending P.share t n ∧ On P.share a x t ∧ x.sent = n ∧ (a.flight = none → t = .start a.key M) ∧
        (∀ x₀ ∈ a.flight, (∃ t₀, On P.share a x₀ t₀ ∧ (t = t₀ ∨ ∃ κ, t = .kit t₀ κ)) ∧ let x₁ := { x₀ with sent := n, waits := true }
          x = x₁ ∨ ∃ i σ₁, takeKit P σ i a x₁ (b.drop 10) = .ok (x, σ₁)) ∧
        (∀ z ∈ y, z ∈ σ.mem.items.map (·.item)) ∧ sent P secrets σ.mem a x y = some more := by
  have quiet {τ : State} {r} (q : Quiet r) (g : Trailed P.share τ.mem) {Z : ℕ → Bytes → Prop} :
      Trailed P.share τ.mem ∧ ∀ len more, r = .ok (len, more) → more ≠ [] → Z len more := ⟨g, fun _ _ c n => (n (q _ _ c)).elim⟩
  unfold entry at e
  dsimp only at e
  split at e
  · cases e
    exact quiet (fun _ _ c => by cases c) h
  rename_i c0
  split at e
  · cases e
    exact quiet (fun _ _ c => by split at c <;> cases c; rfl) h
  rename_i i a c
  obtain ⟨i', hi, c1⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨a', ha, c1⟩ := Option.map_eq_some_iff.1 c1
  cases c1
  have mem := List.mem_of_getElem? ha
  split at e
  · cases e
    exact quiet (fun _ _ c => by cases c; rfl) (trailed_sub h (close_sub _ _))
  rename_i c2
  split at e
  · cases e
    exact quiet (fun _ _ c => by cases c) h
  rename_i c3
  split at e
  · rename_i c4
    have e := Option.some.inj e
    unfold Signing.start at e
    dsimp only at e
    split at e <;> cases e
    · exact quiet (fun _ _ c => by cases c) h
    rename_i c5
    have none := Option.not_isSome_iff_eq_none.1 c5
    have formed : (Trail.start a.key M).Formed := by
      obtain ⟨hk, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at ha
      exact ⟨h.1 _ (List.mem_append_left _ (List.mem_map_of_mem mem)), by rw [← ha, (of_decide_eq_true q).1]; exact Fin.is_lt _⟩
    have d : (Trail.start a.key M).d = first a.key.1 a.key.2 (bytes A.message.val) := by rw [ap.1]; rfl
    have on : On P.share a ⟨bytes A.message.val, opening P.share.group.profile a.signers (nats a.data.difference.val) (bytes A.mu.val),
        first a.key.1 a.key.2 (bytes A.message.val), 0, true, .replicate 1536 0, .none, 0, 0, []⟩ (.start a.key M) :=
      ⟨formed, d, ⟨rfl, ap.1.symm, rfl⟩, rfl, by rw [ap.2]; rfl, nofun⟩
    refine ⟨trailed_fly h ha on, fun _ _ q _ _ _ => ?_⟩
    cases q
    exact ⟨a, mem, _, _, .none, by rw [none]; exact ⟨formed, Nat.zero_le _, rfl⟩, on, by rw [none]; rfl, fun _ => rfl,
      fun _ c => (by rw [none] at c; cases c), nofun, congrArg some (by rw [seal_eq, top_eq])⟩
  rename_i c4
  split at e
  · cases e
    exact quiet (fun _ _ c => by cases c) h
  rename_i x c5
  obtain ⟨hx, c6⟩ := Option.filter_eq_some_iff.1 c5
  have c6 := of_decide_eq_true c6
  obtain ⟨t, on⟩ := h.2 a mem x hx
  split at e
  · exact quiet (reply_cases (Option.some.inj e)).1 (reply_trailed h ha on (c6.2.2 ‹_›) (Option.some.inj e))
  rename_i c7
  obtain ⟨g, k⟩ := advance_on h ha on (by simpa using mt c6.2.1 c7) e
  refine ⟨g, fun len more q _ early part => ?_⟩
  obtain ⟨t', x', y, k1, k2, k3, k4, k5, k6, k7⟩ := k len more q (part a mem)
  refine ⟨a, mem, t', x', y, ?_⟩
  rw [hx]
  refine ⟨⟨k1.formed, early a mem x hx, k2⟩, k1, k3, nofun, fun _ c => ?_, k6, k7⟩
  cases c
  exact ⟨⟨t, on, k4⟩, k5.imp id fun ⟨_, c⟩ => ⟨_, _, c⟩⟩

theorem entries_on (ap : Approves P.share M (bytes A.message.val) (bytes A.mu.val)) :
    ∀ n σ b sent r σ', Trailed P.share σ.mem → entries P A secrets n σ b sent = some (r, σ') → Trailed P.share σ'.mem
  | _, _, [], _, _, _, h, e => by unfold entries at e; cases e; exact h
  | 0, _, _ :: _, _, _, _, h, e => by unfold entries at e; cases e; exact trailed_sub h (closeFlights_sub _)
  | n + 1, σ, y :: l, sent, r, σ', h, e => by
    unfold entries at e
    obtain ⟨⟨s, τ⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have g := (entry_on ap h e1).1
    cases s with
    | ok z => exact entries_on ap n _ _ _ _ _ g e
    | error _ => cases e; exact trailed_sub g (closeFlights_sub _)

theorem trails_holds : Trails := fun P A secrets M ap => ⟨fun _ _ => trailed_of, fun b x σ h e => by
    unfold signs at e
    dsimp only at e
    split at e
    · exact entries_on ap _ _ _ _ _ _ h e
    · cases e; exact trailed_sub h (closeFlights_sub _),
  fun _ _ _ _ h e => entry_on ap h e⟩

end Refine.Serac.Proof.Trails
