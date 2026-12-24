import Refine.Seed.Proof.SessionTop.CarriesRead

/-! # With no forgery and no meeting of inputs, each post that Log reads counts in the game, and each proof has T signers -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop Refine.Seed.Session.Proof
open _root_.Seed.Session (Member Body Ctx Step Inbox Post Part Joins Dealing File dom members)
open _root_.Seed.Session.Real (Draws In Secrets Tab Read Counts Parses Signed joinList)

theorem nats_lt (b : Slice U8) : ∀ y ∈ Rust.nats b.val, y < 256 := fun y hy => by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
  exact u.hBounds
theorem word_val (j : F) : (word j).val = j.val := by
  have := j.val_lt
  show (BitVec.ofNat 16 j.val).toNat = _
  rw [BitVec.toNat_ofNat]
  omega
theorem signedBy_ring {H : Log.Calls} {l : List (F × mldsa.verify.PublicKey)} {j c m s}
    (h : Log.signedBy H (ringOf l) j c m s) : ∃ y ∈ l, y.1.val = j ∧ H.verify y.2 c m s := by
  unfold Log.signedBy ringOf vec at h
  by_cases hl : l.length ≤ Usize.max
  · rw [dif_pos (by simpa using hl), dif_pos (by simpa using hl)] at h
    obtain ⟨k, hk, hv⟩ := (Option.any_eq_true _ _).1 h
    obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hk
    simp only [alloc.vec.Vec.from_val] at hk ha
    obtain ⟨h1, h2, -⟩ := List.idxOf?_eq_some_iff.1 ha
    obtain ⟨h3, hk⟩ := List.getElem?_eq_some_iff.1 hk
    rw [List.length_map] at h3
    refine ⟨l[a], List.getElem_mem h3, ?_, ?_⟩
    · simpa [Rust.nats, word_val] using h2
    · rw [List.getElem_map] at hk; rw [hk]; exact hv
  · rw [dif_neg (by simpa using hl)] at h
    simp [Rust.nats] at h

theorem bodyOf_shape {H : Calls} {st : setup.Setup} {π : Process} {m : Member (model st) (types st)} {i x y}
    (h : bodyOf H st π m i x = some y) :
    (∀ d, y.1 = .deal d → m.last = some .deal ∧ d.1 = digestsOf H st x.parts) ∧
    (∀ s, y.1 = .state s → ∀ j ∉ dom (p := model st) () m.joins, s j = none) ∧
    ∀ u, y.1 = .spread (some u) → m.last = some .spread ∧ u.1 = digestsOf H st x.parts := by
  unfold bodyOf at h
  dsimp only at h
  split at h <;> rename_i hl
  · cases h
  · split_ifs at h <;> cases h <;> exact ⟨nofun, nofun, nofun⟩
  · split_ifs at h
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨fun d e => by cases e; exact ⟨hl, rfl⟩, nofun, nofun⟩
  · cases h
    exact ⟨nofun, fun s e j hj => by cases e; exact if_neg fun c => hj c.2.1, nofun⟩
  · cases h; exact ⟨nofun, nofun, nofun⟩
  · split_ifs at h <;> cases h <;> exact ⟨nofun, nofun, nofun⟩
  · split_ifs at h; cases h; exact ⟨nofun, nofun, nofun⟩
  · cases h; exact ⟨nofun, nofun, nofun⟩
  · split_ifs at h <;> cases h
    · exact ⟨nofun, nofun, nofun⟩
    · exact ⟨nofun, nofun, fun u e => by cases e; exact ⟨hl, rfl⟩⟩
  · cases h; exact ⟨nofun, nofun, nofun⟩
  · cases h; exact ⟨nofun, nofun, nofun⟩

variable {Pr : Type} {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}
  {m : Member (model st) (τ st G)} {π : Pr}

theorem inboxUp_some {ms j y} (h : inboxUp vk z T m π ms j = some y) : ∃ s y₀, ms j = some s ∧
    bodyOf (reading vk z T m) st (proc G π 0) (down vk z m) j s = some y₀ ∧
    y.1 = bodyUp vk z (dom (p := model st) () m.joins) j y₀.1 ∧ ∀ δ, y.1 ≠ .show δ := by
  obtain ⟨h2, hs⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨y₀, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨s, h1, h4⟩ := Option.bind_eq_some_iff.1 h3
  refine ⟨s, y₀, h1, h4, rfl, fun δ e => ?_⟩
  dsimp only at e hs
  rw [e] at hs
  simp at hs

theorem messages_some (hn : st.n.val ≤ 128) {c} {b : Slice U8} {ms j s}
    (h : messages vk z T m π c (Rust.nats b.val) = some ms) (hs : ms j = some s) : j ∈ (model st).committee () ∧
    Log.signedBy G.base.toCalls (if m.last = some .join then lastingRing (st := st) vk else
      ringOf (present (rising (dom (p := model st) () m.joins)) fun j =>
        (joinsDown vk m.joins j).bind fun x => G.base.phaseKey (x.2.take 2592))) j.val Log.context (Log.bytesOf s.id)
      s.sig := by
  unfold messages at h
  dsimp only at h
  generalize (if m.last = some Step.join then lastingRing (st := st) vk else _) = ring at h ⊢
  split_ifs at h
  · cases h; cases hs
  obtain ⟨ps, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hs
  have e : (p.sender : F) = j := by simpa using List.find?_some hp
  obtain ⟨p1, p2, -, p4⟩ := Log.Proof.posts_mem (nats_lt b) he (List.mem_of_find?_eq_some hp)
  obtain ⟨-, q, hq, -, pt, -, ep⟩ := Log.Proof.firstOf_some p4
  have e1 : p.sender = q.sender := congrArg (·.sender) ep
  have e2 : p.id = q.id := congrArg (·.id) ep
  have e3 : p.sig = q.sig := congrArg (·.sig) ep
  obtain ⟨en, -, ha⟩ := List.mem_filterMap.1 hq
  obtain ⟨a1, -, -, a4, -⟩ := Log.Proof.accept_some (nats_lt b) ha
  dsimp only
  have v : j.val = p.sender := by rw [← e]; exact val_cast (by omega)
  exact ⟨(mem_committee hn).2 (by omega), by rw [v, e1, e2, e3, a1]; exact a4⟩

variable (vk) in
/-- Joins and held posts come from the committee, and a process that a join names has keys. -/
def Tidy (m : Member (model st) (τ st G)) : Prop := (∀ j, (m.joins j).isSome → j ∈ (model st).committee ()) ∧
  (∀ i, (m.held i).isSome → i ∈ (model st).committee ()) ∧
  ∀ j ek ρ, m.joins j = some (ek, .inl ρ) → (joinKey st G vk ρ).isSome
variable (vk) in
/-- A session's verification key is empty or has 2,592 bytes. -/
def KeyLen : Prop := ∀ ρ v, vk (.inl ρ) = .inr v → v ≠ [] → v.length = 2592
theorem joinKey_some (hl : KeyLen vk) {ρ u} (h : joinKey st G vk ρ = some u) : vk (.inl ρ) = .inr (u.take 2592) := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hv, hne⟩ := Option.filter_eq_some_iff.1 hv
  have e : vk (.inl ρ) = .inr v := Sum.getRight?_eq_some_iff.1 hv
  have l := hl ρ v e (by simpa using hne)
  rw [e]
  split_ifs at h
  · cases h; rw [List.take_of_length_le l.le]
  · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.take_left' l]
theorem keyLen (hl : Laws G.base) (sd : Pr ⊕ Party → Key) : KeyLen (keysOf G sd) := fun ρ v e hne => by
  have e : ((G.base.phasePair (sd (.inl ρ))).map (·.2)).getD [] = v := Sum.inr.inj e
  rcases hp : G.base.phasePair (sd (.inl ρ)) with _ | y <;> rw [hp] at e
  · exact absurd e.symm hne
  · exact e ▸ hl.2.2.1 _ y hp
theorem joinList_names {ms j ek ρ} (h : joinList (w := frame st G) () (inboxUp vk z T m π ms) j = some (ek, .inl ρ)) :
    (joinKey st G vk ρ).isSome := by
  unfold joinList at h
  split at h
  · rename_i ek' v r hy
    split_ifs at h
    cases h
    obtain ⟨s, ⟨B, y₀⟩, -, -, e, -⟩ := inboxUp_some hy
    dsimp only at e
    cases B <;> simp only [bodyUp, reduceCtorEq, Body.join.injEq] at e
    obtain ⟨-, e⟩ := e
    unfold nameOf at e
    split_ifs at e with c
    cases e
    rw [c.choose_spec]; rfl
  · cases h

variable [Fintype Pr] {x : Secrets (frame st G)} {g : Ghost x}

theorem parses_of {ms j y} (h : inboxUp vk z T m π ms j = some y) : Parses (w := secured x) (z.to _) () y.1 := by
  obtain ⟨s, ⟨B, y₀⟩, -, hb, e, hs⟩ := inboxUp_some h
  obtain ⟨s1, s2, s3⟩ := bodyOf_shape hb
  have dg : ∀ l, ∀ k ∉ (model st).committee (), digestsOf (reading vk z T m) st l k = z.hash (partIn m []) :=
    fun l k hk => if_neg fun c => hk (by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 c
      have := List.mem_range'_1.1 ha
      exact Finset.mem_image.2 ⟨a - 1, Finset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel this.1]⟩)
  rw [e] at hs ⊢
  dsimp only at s1 s2 s3 hs ⊢
  cases B with
  | deal d =>
    intro k hk
    obtain ⟨l, e⟩ := s1 d rfl
    have l : m.last = some .deal := l
    show turn z _ j d.1 k = z.hash (.part none)
    unfold turn
    rw [if_neg fun c => hk (dom_sub _ (Finset.mem_of_mem_erase c)), e, dg _ _ hk, partIn_nil, l]
    rfl
  | state u => exact fun k hk => s2 u rfl k fun c => hk (dom_sub _ c)
  | spread u =>
    rcases u with _ | u
    · trivial
    intro k hk
    obtain ⟨l, e⟩ := s3 u rfl
    have l : m.last = some .spread := l
    show u.1 k = z.hash (.slice none)
    rw [e, dg _ _ hk, partIn_nil, l]
    rfl
  | «show» δ => exact hs δ rfl
  | _ => trivial

variable (vk z T g) in
/-- The call hands in a signature under a's unread key on a message that a did not sign. -/
def Forged (a : Pr ⊕ Party) (c : CCall st G) : Prop := ¬ Read (secured x) g.σ.book a ∧ ∃ o ∈ offered vk z T g c,
  o.1 = a ∧ (sig G a.isRight).verify (vk a) o.2.1 o.2.2 ∧ (a, o.2.1) ∉ g.signed

theorem verify_of {l : Bool} {v : Vk} {k c u s} (hv : G.base.toCalls.verify k c u s)
    (h : v.elim some G.base.phaseKey = some k) : (sig G l).verify v (c, u) (some s) := ⟨k, h, s, rfl, hv⟩
theorem lasting_verify {j : F} {c u s} (h : Log.signedBy G.base.toCalls (lastingRing (st := st) vk) j.val c u s) :
    j ∈ parties st ∧ (sig G true).verify (vk (.inr ((model st).party () j))) (c, u) (some s) := by
  obtain ⟨y, hy, e, hv⟩ := signedBy_ring h
  obtain ⟨h1, h2⟩ := mem_present.1 hy
  obtain rfl : y.1 = j := ZMod.val_injective _ e
  refine ⟨h1, y.2, ?_, s, rfl, hv⟩
  rw [Sum.getLeft?_eq_some_iff.1 h2]; rfl

theorem counts_of (hn : st.n.val ≤ 128) (hl : KeyLen vk) (ht : Tidy (G := G) vk (g.σ.mem π)) {b : Slice U8}
    (hf : ∀ a, ¬ Forged vk z T g a (.round π b)) (hm : ¬ Meets vk z T π g (Rust.nats b.val)) {ms j y}
    (hms : messages vk z T (g.σ.mem π) π (contextAt z π g) (Rust.nats b.val) = some ms)
    (hy : inboxUp vk z T (g.σ.mem π) π ms j = some y) : Counts (z.to (secured x)) g.σ π j y.1 := by
  obtain ⟨s, -, hs, -⟩ := inboxUp_some hy
  obtain ⟨hj, hv⟩ := messages_some hn hms hs
  by_contra hc
  have read : ∀ a, holder (G := G) (g.σ.mem π) j = some a →
      (sig G a.isRight).verify (vk a) (Log.context, Log.bytesOf s.id) (some s.sig) → Read (secured x) g.σ.book a :=
    fun a ha v => by_contra fun hr => hf a ⟨hr, (a, (Log.context, Log.bytesOf s.id), some s.sig), by
      unfold offered
      dsimp only
      rw [hms]
      exact List.mem_flatMap.2 ⟨ms, List.mem_singleton_self _, List.mem_filterMap.2 ⟨j, (mem_parties hn).2 hj, by
        rw [hs, Option.bind_some, ha]; rfl⟩⟩, rfl, v,
      fun c => hm (.inr ⟨ms, hms, .inr ⟨j, y, hy, s, hs, hc, a, ha, c⟩⟩)⟩
  apply hc
  unfold Counts
  by_cases l : (g.σ.mem π).last = some .join
  · rw [if_pos l] at hv ⊢
    exact ⟨hj, .inl (read (.inr _) (if_pos l) (lasting_verify hv).2)⟩
  · rw [if_neg l] at hv ⊢
    obtain ⟨k, hk, e, hw⟩ := signedBy_ring hv
    obtain ⟨-, h2⟩ := mem_present.1 hk
    obtain rfl : k.1 = j := ZMod.val_injective _ e
    obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨⟨ek, v⟩, hv', rfl⟩ := Option.map_eq_some_iff.1 hu
    refine ⟨_, hv', fun ρ e => .inl ?_⟩
    dsimp only at e h2
    subst e
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (ht.2.2 _ _ _ hv')
    simp only [unname, Sum.elim_inl, hu, Option.getD_some] at h2
    have v := verify_of (l := false) (v := vk (.inl ρ)) hw (by rw [joinKey_some hl hu]; exact h2)
    have hh : holder (G := G) (g.σ.mem π) k.1 = some (.inl ρ) := (if_neg l).trans (by rw [hv']; rfl)
    exact read _ hh v

theorem signers_of (hn : st.n.val ≤ 128) {t : Tab (frame st G) Dig} {b : Slice U8}
    (hf : ∀ a, ¬ Forged vk z T g a (.fix t b)) (hm : ¬ ∃ j ∈ (model st).committee (),
      ¬ Signed g.σ () j (.show (z.hash (.root t))) ∧
        (.inr ((model st).party () j), rootMsg (st := st) T (z.hash (.root t)) j.val) ∈ g.signed)
    (h : Proof st G vk T (z.hash (.root t)) b) :
    st.t.val ≤ Finset.card {j ∈ (model st).committee () | Signed g.σ () j (.show (z.hash (.root t)))} := by
  obtain ⟨-, h2, h3⟩ := h
  dsimp only at h2 h3
  have rise := List.pairwise_map.1 (List.pairwise_cons.1 (List.isChain_iff_pairwise.1 h2)).2
  have one : ∀ k < st.t.val, ∃ j ∈ (model st).committee (), j.val = (Rust.nats b.val).getD (3310 * k) 0 ∧
      Signed g.σ () j (.show (z.hash (.root t))) := fun k hk => by
    have h := h3 k hk
    obtain ⟨y, hy, e, -⟩ := signedBy_ring h
    have hj := (mem_parties hn).1 (mem_present.1 hy).1
    have r := (mem_committee hn).1 hj
    refine ⟨y.1, hj, e, by_contra fun hs => hf (.inr ((model st).party () y.1)) ⟨fun c => hs ⟨hj, .inl c⟩, _,
      List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, ?_, ?_, fun c => hm ⟨y.1, hj, hs, ?_⟩⟩⟩
    · dsimp only; rw [← e, cast_val]
    · rw [← e] at h ⊢
      unfold Log.idOf at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact (lasting_verify h).2
    · rw [e]; exact c
  choose! f f1 f2 f3 using one
  rw [← Finset.card_range st.t.val]
  refine Finset.card_le_card_of_injOn f (fun k hk => ?_) fun k hk k' hk' e => ?_
  · have hk := Finset.mem_range.1 hk
    exact Finset.mem_filter.2 ⟨f1 k hk, f3 k hk⟩
  · have hk := Finset.mem_range.1 hk
    have hk' := Finset.mem_range.1 hk'
    have lt : ∀ a c, a < c → c < st.t.val → (Rust.nats b.val).getD (3310 * a) 0 < (Rust.nats b.val).getD (3310 * c) 0 :=
      fun a c h1 h2 => by
        have := List.pairwise_iff_getElem.1 rise a c (by simp; omega) (by simpa using h2) h1
        simpa using this
    have q := (f2 k hk).symm.trans ((congrArg ZMod.val e).trans (f2 k' hk'))
    rcases lt_trichotomy k k' with c | c | c
    · exact absurd q (lt _ _ c hk').ne
    · exact c
    · exact absurd q (lt _ _ c hk).ne'

end Refine.Seed.SessionTop.Proof.Wrap
