import Nunatak.Whole.Late.Proof.Stack
import Nunatak.Whole.Late.Proof.Forget
/-! # The reduction for one pair: its invariant, and the asks that lose the pair -/
noncomputable section
namespace Nunatak.Whole.Late.Steps
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)
open Nunatak.Engine.Keygen.Bind (Outside Breaks low_le honest_cases)
variable {c} {K : Party → ℕ} {w : Draws κ} {s : Instances G κ L L'} {z : Party → Option (Keygen.Bind.Sent G κ)}
/-- The programs of the reduction over the asks of the byte game. -/
abbrev Above (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ) := Keygen.GProg G κ (Keygen.Wire.Ask G κ (Raw L)) Keygen.Wire.Ask.Reply
theorem any {Q β γ : Type} {R : Q → Type} {P : γ → Prop} (p : Prog Q R β) {f : β → Prog Q R γ} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
theorem others_next (x) (t : ∀ r ∈ s, Tidy r) (o : Owns c K w (s.map (·.note)))
    (kept : low c K < s.length → ∀ i ≠ c, ∀ ρ, z i = some (plain c i (ahead w ρ i).1)) :
    Leaves (fun y => (∀ r ∈ y.2.1, Tidy r) ∧ Owns c K w (y.2.1.map (·.note)) ∧ More s y.2.1 ∧
      (¬ (Keygen.Bind.isStart x ∧ s.length = low c K) → y.2.2 = z)) (Keygen.Bind.others c D nm Mac prf expandA dg K x (s, z)) := by
  have own {x} (hx : Outside c K s x) (z' : Party → Option (Keygen.Bind.Sent G κ)) :
      Leaves (fun y => (∀ r ∈ y.2.1, Tidy r) ∧ Owns c K w (y.2.1.map (·.note)) ∧ More s y.2.1 ∧ y.2.2 = z')
        ((fun y => (y.1, y.2, z')) <$> Keygen.Bind.host (X := Keygen.Wire.Ask G κ (Raw L)) (RX := Keygen.Wire.Ask.Reply)
          c D nm Mac prf expandA dg x s) := by
    rw [Keygen.Bind.host_eq]
    exact leaves_map _ (leaves_via (leaves_mono (Keygen.Bind.leaves_and (Keygen.Bind.host_next c D nm Mac prf expandA dg
      (W := fun _ => True) (leaves_all (fun _ => trivial) _) x) (Keygen.Bind.host_owns D nm Mac prf expandA dg o _ hx))
      fun y ⟨n, o'⟩ => ⟨(n.tidy t).1, o', (n.tidy t).2, rfl⟩) _)
  have own' {x} (hx : Outside c K s x) := leaves_mono (own hx z)
    (P' := fun y => (∀ r ∈ y.2.1, Tidy r) ∧ Owns c K w (y.2.1.map (·.note)) ∧ More s y.2.1 ∧
      (¬ (Keygen.Bind.isStart x ∧ s.length = low c K) → y.2.2 = z)) fun y h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;> simp only [Keygen.Bind.others]
  · exact own' nofun
  · split
    · next l =>
      exact any _ fun _ => any _ fun _ => any _ fun _ => leaves_map _ (leaves_mono (own (x := .inr (.start ρ)) nofun z)
        fun y h => ⟨h.1, h.2.1, h.2.2.1, fun n => absurd ⟨trivial, l⟩ n⟩)
    · exact leaves_mono (own (x := .inr (.start ρ)) nofun z) fun y h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
  · rcases e : s[k]? with _ | r
    · exact ⟨t, o, .refl _, fun _ => rfl⟩
    dsimp only
    split
    · next n =>
      refine own' fun _ _ _ _ _ _ _ a v ev => ?_
      cases a
      cases e.symm.trans ev
      exact n
    next n =>
    simp only [not_or, not_not] at n
    obtain ⟨rfl, hi, live⟩ := n
    have l : low c K < s.length := (low_le hi).trans_lt (List.getElem?_eq_some_iff.1 e).1
    have tr := t r (List.mem_of_getElem? e)
    have last (a) (ha : (r.run.party i).stage = 0 → a = z i) : Leaves (fun y => (∀ r ∈ y.2.1, Tidy r) ∧
        Owns c K w (y.2.1.map (·.note)) ∧ More s y.2.1 ∧ y.2.2 = z) ((fun y => (y.1, s.set (K i) y.2, z)) <$>
          ((Keygen.Bind.mark c dg s r i bad peer d src a (Keygen.Bind.shadow r.run i a)).via Keygen.oracle : Above G κ L _)) := by
      rw [Keygen.Bind.mark_eq, via_map, Functor.map_map]
      refine leaves_map _ (leaves_all (fun g => ⟨fun v hv => (List.mem_or_eq_of_mem_set hv).elim (t v) fun b => b ▸ ?_,
        o.set e fun j hj _ x ow => (Keygen.Bind.noteAfter_own ow).imp_right ?_,
        Keygen.Bind.more_set e (Keygen.Bind.noteAfter_grows c bad peer src a (tr _ fun x => live (.inl x)) _ g), rfl⟩) _)
      · refine tr.next c bad peer src a live (Keygen.Bind.moved_after _ _ _ fun x hx => ?_) _ g
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
        rfl
      · rintro ⟨rfl, y, ow⟩
        rw [ha y, kept l j hj r.note.roles] at ow
        exact (Option.some.inj ((Keygen.Bind.own_zero hi (st := .init j r.note.roles (w.1 j)) rfl _).symm.trans ow)).symm
    split
    · exact leaves_mono (last _ fun _ => rfl) fun y h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
    · next n => exact any _ fun a => leaves_mono (last a fun y => absurd y n) fun y h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
  iterate 3
    · split
      exacts [fun _ => ⟨t, o, .refl _, fun _ => rfl⟩, own' (fun _ _ _ _ _ _ _ a => by cases a)]
  exact own' (fun _ _ _ _ _ _ _ a => by cases a)
theorem lower_oracle (new) (p : OProg G κ α) (u : Simulated G κ L L') :
    (p.via Keygen.oracle : Above G κ L α).serve (lowerOn c D nm Mac prf expandA pk new) u = (·, u) <$> p := by
  rw [serve_via]
  exact (serve_still call p u).trans (by rw [via_self])
/-- Before the first run of the pair starts, the simulated run stands still. -/
theorem others_still (hK : ∀ i, low c K ≤ K i) (new x) (u : Simulated G κ L L') (l : s.length + (Keygen.Bind.isStart x).toNat ≤ low c K) :
    Leaves (fun y => y.2 = u) ((Keygen.Bind.others c D nm Mac prf expandA dg K x (s, z)).serve (lowerOn c D nm Mac prf expandA pk new) u) := by
  have own (x) : Leaves (fun y => y.2 = u) (((fun y => (y.1, y.2, z)) <$> Keygen.Bind.host (X := Keygen.Wire.Ask G κ (Raw L))
      (RX := Keygen.Wire.Ask.Reply) c D nm Mac prf expandA dg x s).serve (lowerOn c D nm Mac prf expandA pk new) u) := by
    rw [Keygen.Bind.host_eq, serve_map, lower_oracle, Functor.map_map]
    exact leaves_map _ (leaves_all (fun _ => rfl) _)
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;> simp only [Keygen.Bind.others]
  · exact own _
  · rw [if_neg fun h => by have : s.length + 1 ≤ min _ _ := l; omega]
    exact own _
  · rcases e : s[k]? with _ | r
    · rfl
    dsimp only
    rw [if_pos (by_contra fun n => by
      simp only [not_or, not_not] at n
      have := hK i
      have := (List.getElem?_eq_some_iff.1 e).1
      omega)]
    exact own _
  iterate 3
    · rw [if_neg fun h => by have := hK i; omega]
      exact own _
  exact own _
variable {k}
theorem low_pair (i : Party) : low c (pairAt c k) ≤ pairAt c k i := by
  have ne : c + 2 ≠ c + 1 := (by decide : ∀ c : Party, c + 2 ≠ c + 1) c
  simp only [Keygen.Bind.low, pairAt, Keygen.Bind.pair, if_true, if_neg ne]
  split
  exacts [min_le_left _ _, min_le_right _ _]
theorem planted_next (x) {u : Kept G κ L L' × Simulated G κ L L'} (h : Planted c k w u) :
    Leaves (fun y => Planted c k w y.2 ∧ (Lost c k w u → Lost c k w y.2)) (plantOn c D nm Mac prf expandA dg pk k (pure w) x u) := by
  have len := trim_length (c := c) (k := k) x u.1
  have a := leaves_served (Keygen.Bind.leaves_and (others_next D nm Mac prf expandA dg (K := pairAt c k) (w := w)
    (s := (trim c k x u.1).1) (z := (trim c k x u.1).2) x (trim_tidy x h.tidy) (by rw [trim_notes]; exact h.owns)
    fun l i hi ρ => (trim_kept x u.1 hi).trans (h.kept (len ▸ l) i hi ρ))
    (Keygen.Bind.others_length c D nm Mac prf expandA dg _ x _ _)) (lowerOn c D nm Mac prf expandA pk (pure w)) u.2
  have b : Leaves (fun y => u.1.1.length + (Keygen.Bind.isStart x).toNat ≤ low c (pairAt c k) → y.2.2 = u.2)
      (plantOn c D nm Mac prf expandA dg pk k (pure w) x u) := by
    by_cases l : u.1.1.length + (Keygen.Bind.isStart x).toNat ≤ low c (pairAt c k)
    · exact leaves_map _ (leaves_mono (others_still D nm Mac prf expandA dg pk low_pair _ x u.2 (len ▸ l)) fun _ e _ => e)
    · exact leaves_all (fun _ e => absurd e l) _
  have d : Leaves (fun y => Keygen.Bind.isStart x ∧ u.1.1.length = low c (pairAt c k) →
      ∀ i ≠ c, ∀ ρ', y.2.1.2 i = some (plain c i (ahead w ρ' i).1)) (plantOn c D nm Mac prf expandA dg pk k (pure w) x u) := by
    by_cases l : Keygen.Bind.isStart x ∧ u.1.1.length = low c (pairAt c k)
    swap
    · exact leaves_all (fun _ e => absurd e l) _
    obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
      rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases l.1
    obtain ⟨t, ζ⟩ := u
    obtain rfl : ζ = image' c [] := h.before l.2.le
    exact leaves_mono (plant_low c D nm Mac prf expandA dg pk k w ρ l.2) fun _ e _ => e
  refine leaves_mono (Keygen.Bind.leaves_and (leaves_map (P := fun y : BindReply G κ L x × Kept G κ L L' × Simulated G κ L L' =>
    ((∀ r ∈ y.2.1.1, Tidy r) ∧ Owns c (pairAt c k) w (y.2.1.1.map (·.note)) ∧ More (trim c k x u.1).1 y.2.1.1 ∧
      (¬ (Keygen.Bind.isStart x ∧ (trim c k x u.1).1.length = low c (pairAt c k)) → y.2.1.2 = (trim c k x u.1).2)) ∧
      y.2.1.1.length = (trim c k x u.1).1.length + (Keygen.Bind.isStart x).toNat) _ a) (Keygen.Bind.leaves_and b d)) ?_
  rintro y ⟨⟨⟨t, o, m, e⟩, l⟩, b, d⟩
  rw [len] at l e
  refine ⟨⟨t, o, fun x => (b (l ▸ x)).trans (h.before (le_self_add.trans (l ▸ x))), fun g i hi ρ => ?_⟩, ?_⟩
  · by_cases n : Keygen.Bind.isStart x ∧ u.1.1.length = low c (pairAt c k)
    · exact d n i hi ρ
    rw [e n, trim_kept x u.1 hi]
    refine h.kept ?_ i hi ρ
    have := Bool.toNat_le (Keygen.Bind.isStart x)
    by_contra f
    refine n ⟨?_, by omega⟩
    by_contra q
    rw [Bool.not_eq_true] at q
    rw [q] at l
    simp at l
    omega
  · rw [Lost, ← trim_notes (k := k) x u.1]
    rintro (g | ⟨a, n, en, pa, ne⟩)
    · exact .inl (g.more m)
    · obtain ⟨r, er, rfl⟩ := Keygen.Bind.note_at en
      obtain ⟨r', er', gr⟩ := m a r er
      exact .inr ⟨a, _, Keygen.Bind.at_note er', gr.passed _ _ pa, ne⟩
/-- A delivery that breaks the pair. -/
theorem plant_breaks (new) {u : Kept G κ L L' × Simulated G κ L L'} {i r bad peer d src xs} (hi : i ≠ c)
    (e : (u.1.1.mapIdx (forget c (pairAt c k)))[pairAt c k i]? = some r) (live : ¬ (r.run.party i).done)
    (h : Breaks c (pairAt c k) w (r.run.party i).stage (Keygen.Bind.Checks c (u.1.1.mapIdx (forget c (pairAt c k))) r i d src) i peer src) :
    Leaves (fun y => Lost c k w y.2) (plantOn c D nm Mac prf expandA dg pk k new (.inr (.deliver (pairAt c k i) i bad peer d src xs)) u) := by
  refine leaves_map _ (leaves_mono (leaves_served (P := fun y : _ × Kept G κ L L' => Broken c (pairAt c k) w (y.2.1.map (·.note)))
    ?_ _ _) fun _ => Or.inl)
  simp only [trim, Keygen.Bind.others, e]
  rw [if_neg (by simp [hi, live])]
  split
  · exact leaves_map _ (leaves_via (h.mark dg hi e ..) _)
  · exact any _ fun _ => leaves_map _ (leaves_via (h.mark dg hi e ..) _)
/-- A third instance passes its check on the digest of the pair's instance of party `c + 1`. -/
theorem plant_rival (new) {u : Kept G κ L L' × Simulated G κ L L'} {a r bad peer d xs} (ne : a ≠ pairAt c k (c + 2))
    (e : (u.1.1.mapIdx (forget c (pairAt c k)))[a]? = some r) (live : ¬ (r.run.party (c + 2)).done)
    (two : (r.run.party (c + 2)).stage = 2)
    (h : Keygen.Bind.Checks c (u.1.1.mapIdx (forget c (pairAt c k))) r (c + 2) d (some (pairAt c k (c + 1)))) :
    Leaves (fun y => Lost c k w y.2) (plantOn c D nm Mac prf expandA dg pk k new
      (.inr (.deliver a (c + 2) bad peer d (some (pairAt c k (c + 1))) xs)) u) := by
  have hi : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  refine leaves_map _ (leaves_mono (leaves_served (P := fun y : _ × Kept G κ L L' => ∃ n, (y.2.1.map (·.note))[a]? = some n ∧
    n.passed (c + 2) = some (pairAt c k (c + 1))) ?_ _ _) fun _ ⟨n, x, y⟩ => Or.inr ⟨a, n, x, y, ne⟩)
  simp only [trim, Keygen.Bind.others, e]
  rw [if_pos (.inl ne), Keygen.Bind.host_eq]
  refine leaves_map _ (leaves_via ?_ _)
  simp only [Keygen.Bind.hostOn, e]
  rw [if_neg (by simp [hi, live])]
  refine any _ fun y => ?_
  rw [Keygen.Bind.mark_eq, Functor.map_map]
  refine leaves_map _ (leaves_all (fun g => ⟨_, Keygen.Bind.at_note (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), ?_⟩) _)
  dsimp only
  rw [Keygen.Bind.noteAfter, if_neg (by omega), if_neg (by omega), if_pos ⟨two, h⟩]
  exact update_self ..
end Nunatak.Whole.Late.Steps
