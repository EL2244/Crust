import Nunatak.Engine.Keygen.Proof.Bind.Twins
import Nunatak.Engine.Keygen.Proof.Bind.Rare
/-! # The invariants of the two sides, and a broken pair stays broken -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable {c : Party} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) {K : Party → ℕ} {w : Draws κ}
theorem Broken.more {s s' : List (Run G κ Y)} (h : Broken c K w (s.map Run.note)) (m : More s s') :
    Broken c K w (s'.map Run.note) := by
  obtain ⟨i, hi, n, e, h⟩ := h
  obtain ⟨r, er, rfl⟩ := note_at e
  obtain ⟨r', er', g⟩ := m _ r er
  refine ⟨i, hi, _, at_note er', ?_⟩
  rcases h with h | ⟨x, h, ne⟩ | ⟨a, h, ne⟩ | ⟨n', e', ne⟩
  · exact .inl (g.opened i h)
  · exact .inr (.inl ⟨x, g.peer i x h, ne⟩)
  · exact .inr (.inr (.inl ⟨a, g.passed i a h, ne⟩))
  · obtain ⟨v, ev, rfl⟩ := note_at e'
    obtain ⟨v', ev', g'⟩ := m _ v ev
    exact .inr (.inr (.inr ⟨_, at_note ev', by rw [g.roles, g'.roles]; exact ne⟩))
theorem Broken.unclean {N : List (Note κ)} (h : Broken c K w N) (o : Owns c K w N) : ¬ Clean c N K := by
  intro cl
  obtain ⟨i, hi, n, e, h⟩ := h
  obtain ⟨a₁, a₂, a₃, a₄⟩ := cl i hi n e
  rcases h with h | ⟨x, h, ne⟩ | ⟨a, h, ne⟩ | ⟨n', e', ne⟩
  · exact a₁ h
  · obtain ⟨n', e', ow⟩ := a₂ x h
    exact ne (o _ (third_facts i c hi).1 n' x e' ow)
  · exact ne (a₃ a h)
  · exact ne (a₄ n' e')
theorem getElem?_set_cases {β : Type} {l : List β} {k m : ℕ} {a b : β} (e : (l.set k b)[m]? = some a) :
    k = m ∧ a = b ∨ k ≠ m ∧ l[m]? = some a := by
  by_cases x : k = m
  · subst x
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e).1)] at e
    exact .inl ⟨rfl, (Option.some.inj e).symm⟩
  · exact .inr ⟨x, (List.getElem?_set_ne x).symm.trans e⟩
theorem Owns.set {s : List (Run G κ Y)} (o : Owns c K w (s.map Run.note)) {k : ℕ} {r u : Run G κ Y} (e : s[k]? = some r)
    (h : ∀ j ≠ c, k = K j → ∀ x, u.note.own j = some x → r.note.own j = some x ∨ x = greeting w j) :
    Owns c K w ((s.set k u).map Run.note) := fun j hj n x en ow => by
  obtain ⟨v, ev, rfl⟩ := note_at en
  rcases getElem?_set_cases ev with ⟨a, rfl⟩ | ⟨-, a⟩
  · exact (h j hj a x ow).elim (o j hj _ x (at_note (a ▸ e))) id
  · exact o j hj _ x (at_note a) ow
theorem Owns.append {s : List (Run G κ Y)} (o : Owns c K w (s.map Run.note)) (u : Keygen.Run G κ Y) (ρ : Roles) :
    Owns c K w ((s ++ [(⟨u, blank ρ⟩ : Run G κ Y)]).map Run.note) := fun j hj n x en ow => by
  obtain ⟨v, ev, rfl⟩ := note_at en
  rcases getElem?_snoc ev with a | ⟨-, rfl⟩
  · exact o j hj _ x (at_note a) ow
  · cases ow
theorem noteAfter_own {i j : Party} {bad : Option (Msg G κ)} {peer src} {o : Option (Sent G κ)} {round : ℕ} {ok : Prop}
    {n : Note κ} {g x} (h : (noteAfter c i bad peer src o round ok n g).own j = some x) :
    n.own j = some x ∨ j = i ∧ round = 0 ∧ helloOf ((o.bind (· c)).bind Sum.getLeft?) = some x := by
  unfold noteAfter at h
  split_ifs at h with a b e
  · exact .inl h
  · by_cases y : j = i
    · subst y; exact .inr ⟨rfl, b, (update_self j _ n.own).symm.trans h⟩
    · exact .inl ((update_of_ne y _ n.own).symm.trans h)
  · exact .inl h
  · exact .inl h
theorem Left.step {s s' : List (Run G κ Y)} (h : Left c K w s) (n : Next c (fun v => ∃ v', v = planted c K w s.length v') s s') :
    Left c K w s' ∧ More s s' := by
  obtain ⟨ti, m⟩ := n.tidy h.tidy
  refine ⟨?_, m⟩
  cases n with
  | still => exact h
  | start ρ v hv =>
    obtain ⟨v, rfl⟩ := hv
    refine ⟨ti, h.owns.append _ _, fun i hi r e => ?_⟩
    rcases getElem?_snoc e with a | ⟨a, rfl⟩
    · exact h.seeded i hi r a
    · exact ⟨if_pos ⟨a.symm, hi⟩, fun _ => congrArg (PState.init i ρ) (if_pos ⟨a.symm, hi⟩)⟩
  | @deliver k r i bad peer d src y g e hi live hy =>
    refine ⟨ti, h.owns.set e fun j hj a x ow => (noteAfter_own ow).imp_right ?_, fun j hj u eu => ?_⟩
    · rintro ⟨rfl, z, ow⟩
      obtain ⟨cs, st⟩ := h.seeded j hj r (a ▸ e)
      rw [hy.2.1 z, own_zero hi (by rw [st z]; rfl), cs, st z] at ow
      exact (Option.some.inj ow).symm
    rcases getElem?_set_cases eu with ⟨a, rfl⟩ | ⟨-, a⟩
    swap; · exact h.seeded j hj u a
    obtain ⟨cs, st⟩ := h.seeded j hj r (a ▸ e)
    refine ⟨(congrFun (after_coins ..) j).trans cs, ?_⟩
    dsimp only [nextRun]
    by_cases x : j = i
    · subst x
      intro z
      rcases hy.1 with rfl | ⟨_, out, st', rfl, f, -⟩ <;> simp only [Run.after, update_self] at z
      · cases hy.2.1 z
      · exact absurd (f.2.1.symm.trans z) (Nat.succ_ne_zero _)
    · rw [after_party_ne _ x, noteAfter_roles]
      exact st
  | @opens k r i e =>
    refine ⟨ti, h.owns.set e fun _ _ _ _ ow => .inl ow, fun j hj u eu => ?_⟩
    rcases getElem?_set_cases eu with ⟨a, rfl⟩ | ⟨-, a⟩
    exacts [h.seeded j hj r (a ▸ e), h.seeded j hj u a]
variable [Fintype Yb] [Nonempty Yb]
theorem Left.next {s : Runs G κ Yb L} (h : Left c K w s) (x) :
    Leaves (fun y => Left c K w y.2 ∧ More s y.2) (hostOn c C nm Mac F expandA dg (plant c K w) x s) :=
  leaves_mono (host_next c C nm Mac F expandA dg (W := fun v => ∃ v', v = planted c K w s.length v')
    (leaves_map _ (leaves_all (fun v => ⟨v, rfl⟩) _)) x) fun _ n => h.step n
variable (c K) in
/-- The ask is no delivery to an instance of the pair that takes input. -/
def Outside (s : Runs G κ Yb L) (x : Call G κ ⊕ Ask G κ Yb) : Prop := ∀ k i bad peer d src xs,
  x = .inr (.deliver k i bad peer d src xs) → ∀ r, s[k]? = some r → k ≠ K i ∨ i = c ∨ (r.run.party i).done
theorem host_owns {s : Runs G κ Yb L} (o : Owns c K w (s.map Run.note)) (new) {x} (hx : Outside c K s x) :
    Leaves (fun y => Owns c K w (y.2.map Run.note)) (hostOn c C nm Mac F expandA dg new x s) := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => o
  · exact leaves_map _ (leaves_all (fun _ => o.append _ _) _)
  · simp only [hostOn]
    rcases e : s[k]? with _ | r
    · exact o
    dsimp only
    split
    · exact o
    next n =>
    have ne : k ≠ K i := (hx _ _ _ _ _ _ _ rfl r e).resolve_right n
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
    rw [mark_eq, Functor.map_map]
    exact leaves_map _ (leaves_all (fun g => o.set e fun j _ a x ow =>
      .inl ((noteAfter_own ow).resolve_right fun b => ne (a.trans (congrArg K b.1)))) _)
  iterate 3 exact o
  simp only [hostOn]
  rcases e : s[k]? with _ | r
  · exact o
  dsimp only
  split
  · exact o
  · exact o.set e fun _ _ _ _ ow => .inl ow
theorem right_alone {u : Both G κ Yb L} (t : ∀ r ∈ u.1.1, Tidy r) (o : Owns c K w (u.1.1.map Run.note)) {x}
    (hx : Outside c K u.1.1 x) (b : u.1.1.length + (isStart x).toNat ≤ low c K → u.2 = [])
    (k : low c K < u.1.1.length + (isStart x).toNat → ∀ i ≠ c, ∀ ρ, u.1.2 i = some (plain c i (ahead w ρ i).1)) :
    Leaves (fun y => Right c K w y.2 ∧ More u.1.1 y.2.1.1) (alone c C nm Mac F expandA dg x u) := by
  refine leaves_map _ (leaves_mono (leaves_and (host_next c C nm Mac F expandA dg (W := fun _ => True)
    (leaves_all (fun _ => trivial) _) x) (leaves_and (host_owns C nm Mac F expandA dg o _ hx)
    (host_length c C nm Mac F expandA dg _ x u.1.1))) fun y ⟨n, o', l⟩ => ?_)
  exact ⟨⟨(n.tidy t).1, o', fun a => b (l ▸ a), fun a => k (l ▸ a)⟩, (n.tidy t).2⟩
theorem Right.next {u : Both G κ Yb L} (h : Right c K w u) (x) :
    Leaves (fun y => Right c K w y.2 ∧ More u.1.1 y.2.1.1) (sideOn c C nm Mac F expandA dg K (pure w) x u) := by
  have own {x} (hx : Outside c K u.1.1 x) (hs : isStart x = false) :
      Leaves (fun y => Right c K w y.2 ∧ More u.1.1 y.2.1.1) (alone c C nm Mac F expandA dg x u) :=
    right_alone C nm Mac F expandA dg h.tidy h.owns hx (by rw [hs]; exact h.before) (by rw [hs]; exact h.kept)
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact own nofun rfl
  · by_cases l : u.1.1.length = low c K
    · rw [start_low C nm Mac F expandA dg ρ l (h.before l.le)]
      refine right_alone C nm Mac F expandA dg (u := ((u.1.1, fun i => if i = c + 1 then some (plain c (c + 1) (ahead w ρ (c + 1)).1)
        else some (plain c (c + 2) (ahead w ρ (c + 2)).1)), [greeted c w ρ])) (x := .inr (.start ρ)) h.tidy h.owns
        (fun _ _ _ _ _ _ _ a => by cases a) (fun a => ?_) fun _ i hi ρ' => ?_
      · exact absurd a (by show ¬ u.1.1.length + 1 ≤ _; omega)
      · rcases honest_cases c i hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact if_pos rfl
        · exact if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)
    · simp only [sideOn, if_neg l]
      refine right_alone C nm Mac F expandA dg h.tidy h.owns nofun (fun a => h.before (le_self_add.trans a)) fun a => h.kept ?_
      have : low c K < u.1.1.length + 1 := a
      omega
  · simp only [sideOn]
    rcases e : u.1.1[k]? with _ | r
    · exact ⟨h, .refl _⟩
    dsimp only
    split
    · next n =>
      refine own (fun _ _ _ _ _ _ _ a v ev => ?_) rfl
      cases a
      cases e.symm.trans ev
      exact n
    next n =>
    simp only [not_or, not_not] at n
    obtain ⟨rfl, hi, live⟩ := n
    have l : low c K < u.1.1.length := (low_le hi).trans_lt (List.getElem?_eq_some_iff.1 e).1
    have tr := h.tidy r (List.mem_of_getElem? e)
    refine leaves_bind (P := fun a => (r.run.party i).stage = 0 → a.1 = u.1.2 i) ?_ fun a ha => ?_
    · split
      · exact fun _ => rfl
      · next z => exact leaves_all (fun _ y => absurd y z) _
    rw [mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun g => ⟨⟨fun v hv => (List.mem_or_eq_of_mem_set hv).elim (h.tidy v) fun b => b ▸ ?_,
      h.owns.set e fun j hj _ x ow => (noteAfter_own ow).imp_right ?_, fun b => ?_, fun _ => h.kept l⟩,
      more_set e (noteAfter_grows c bad peer src a.1 (tr _ fun x => live (.inl x)) _ g)⟩) _)
    · refine tr.next c bad peer src a.1 live (moved_after _ _ _ fun x hx => ?_) _ g
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      rfl
    · rintro ⟨rfl, z, ow⟩
      rw [ha z, h.kept l j hj r.note.roles] at ow
      exact (Option.some.inj ((own_zero hi (st := .init j r.note.roles (w.1 j)) rfl _).symm.trans ow)).symm
    · exact absurd (List.length_set ▸ b : u.1.1.length ≤ low c K) l.not_ge
  iterate 3
    · simp only [sideOn]
      split
      exacts [⟨h, .refl _⟩, own (fun _ _ _ _ _ _ _ a => by cases a) rfl]
  exact own (fun _ _ _ _ _ _ _ a => by cases a) rfl
end Nunatak.Engine.Keygen.Bind
