import MoulinUnaided.Proof.Whole.Channels.LateNetSound
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop} {b b' : Book G It} {v v' : View G It} {s s' : Λ.σ}

def Book.root (b : Book G It) (d : Chain G It) : Option (Moulin.Engine.Task G × Sid) :=
  if h : ∃ y : ℕ × Started G, b.runs[y.1]? = some y.2 ∧ b.rid y.1 = some d.1 then some (h.choose.2.task, d.1) else none
variable (A B) in
def Book.stored (b : Book G It) (s : Λ.σ) (n : Fin 4) (d : Chain G It) : Option (Pairs G Long) :=
  if h : ∃ k, b.Key A B k n d then B.pads s h.choose.1 h.choose.2 else none
variable (A nb B Good Has) in
structure Fine (b : Book G It) (s : Λ.σ) : Prop where
  good : Good s
  sound : b.Sound A nb B
  has : ∀ y ∈ b.sent, y.name = .inl .one → Has s y.seat y.hold.d
  pads : ∀ g L, B.pads s g L ≠ none → g < b.gates.length
variable (A nb B Good view Has) in
def ghost : Ghost ((sight (I := I) A B).tabled (τ := Tab Λ.V)) where
  Good z := Fine A nb B Good Has z.2.1.1 z.2.1.2
  lost z := z.1.1.Lost A B
  Aims z x a := a = z.2.1.1.aim A B (view z.2.1.2) x
  born z c := z.2.1.1.runs[c]?.map fun y => (y.seat, y.task)
  rid z := z.2.1.1.rid
  root z := z.2.1.1.root
  met z c := c ∈ z.2.1.1.met
  passed z ρ := ∃ g ∈ z.2.1.1.gates, g.rid = ρ
  stored z := z.2.1.1.stored A B z.2.1.2
theorem root_eq (hG : G.Ok) (hs : b.Sound A nb B) (hl : ¬ b.Lost A B) {c y} {d : Chain G It} (hy : b.runs[c]? = some y)
    (hr : b.rid c = some d.1) : b.root d = some (y.task, d.1) := by
  have h : ∃ y : ℕ × Started G, b.runs[y.1]? = some y.2 ∧ b.rid y.1 = some d.1 := ⟨(c, y), hy, hr⟩
  rw [Book.root, dif_pos h, (rid_eq hG hs (names_of hl) h.choose_spec.2 hr h.choose_spec.1 hy).1]
theorem stored_eq (hS : Splits A B) (hs : b.Sound A nb B) {k n d} (h : b.Key A B k n d) : b.stored A B s n d = B.pads s k.1 k.2 := by
  have h' : ∃ k, b.Key A B k n d := ⟨k, h⟩
  rw [Book.stored, dif_pos h', key_eq hS hs h'.choose_spec h]
theorem Book.Key.mono (le : b.Le b') {k n d} (h : b.Key A B k n d) : b'.Key A B k n d :=
  let ⟨g, hg, h⟩ := h; ⟨g, prefix_get le.gates hg, h⟩
theorem filter_true {γ : Type} (o : Option γ) : (o.filter fun _ => true) = o := by cases o <;> rfl
abbrev trip (B : Stack G It Pad Share Long Λ.σ R) (y : Deed G It B.Other) (v' : View G It) (o : Option B.Out) :=
  (moved B.wave y v'.waves).filter fun _ => o.any B.padded
theorem note_pad {x off y o N} (hd : b.deed A B nb v off x = some y) :
    (∀ w ∈ trip B y v' o, b.note A B v v' o N x = b.pad A B (some w) ∧
      ((match y with | .net g' .. => w.2.1 = g' | .turn c _ => ∃ w' ∈ v.waves[c]?, w.2.1 = w'.2.1 | _ => True) →
        w.2.1 < b.gates.length)) ∧ (trip B y v' o = none → ∀ n d, (b.note A B v v' o N x).1 ≠ .wave n d) := by
  have lt {r j y} (h : b.through v r j = some y) : r < b.gates.length := (List.getElem?_eq_some_iff.1 (of_through h).1).1
  have other (h : moved B.wave y v'.waves = none) (h' : ∀ n d, (b.note A B v v' o N x).1 ≠ .wave n d) :
      (∀ w ∈ trip B y v' o, b.note A B v v' o N x = b.pad A B (some w) ∧ ((match y with
        | .net g' .. => w.2.1 = g' | .turn c _ => ∃ w' ∈ v.waves[c]?, w.2.1 = w'.2.1 | _ => True) → w.2.1 < b.gates.length)) ∧
      (trip B y v' o = none → ∀ n d, (b.note A B v v' o N x).1 ≠ .wave n d) :=
    ⟨fun w hw => by { rw [trip, h] at hw; cases hw }, fun _ => h'⟩
  have quiet (h : ∀ r j i, x ≠ .net r j i) (h' : ∀ c i, x ≠ .turn c i) (n d) : (b.note A B v v' o N x).1 ≠ .wave n d := by
    have := noting (A := A) (B := B) (b := b) (v := v) (v' := v') o N x
    generalize b.note A B v v' o N x = m at this
    cases this with
    | opened => exact (h _ _ _ rfl).elim
    | turned => exact (h' _ _ rfl).elim
    | next c r ns held y d e d' e' ρ n x => rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;>
        rw [e] <;> nofun
    | _ => nofun
  cases x with
  | net r j i =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hd
    rcases o with _ | o
    · exact ⟨by simp [trip], fun _ => nofun⟩
    simp only [trip, moved, Book.note, hz, Option.bind_some, Option.any_some]
    split_ifs with h1 h2
    · refine ⟨fun w hw => ⟨by rw [(Option.filter_eq_some_iff.1 hw).1]; rfl, fun e => e ▸ lt hz⟩, fun h => ?_⟩
      rw [show v'.waves.getLast? = none by rwa [h2, filter_true] at h]; nofun
    · exact ⟨by simp [h2], fun _ => nofun⟩
    · exact ⟨by simp, fun _ => by cases later _ _ _ <;> nofun⟩
  | turn c i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨w', hw', ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 ha
    simp only [trip, moved, Book.note]
    split_ifs with h1
    · refine ⟨fun w hw => ⟨by rw [(Option.filter_eq_some_iff.1 hw).1], fun ⟨w'', h, e⟩ => ?_⟩, fun h => ?_⟩
      · cases hw'.symm.trans h; exact e ▸ lt hz
      · rw [show v'.waves[c]? = none by rwa [h1, filter_true] at h]; nofun
    · exact ⟨by simp [h1], fun _ => nofun⟩
  | start j t name => cases (Option.ite_none_right_eq_some.1 hd).2; exact other rfl (quiet nofun nofun)
  | reply c r ns held => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact other rfl (quiet nofun nofun)
  | gate c => obtain ⟨_, _, _, -, -, -, -, rfl, -⟩ := of_deed_gate hd; exact other rfl (quiet nofun nofun)
  | relay r j l g last => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact other rfl (quiet nofun nofun)
  | early c l g => cases hd
  | other y => cases hd; exact other rfl (quiet nofun nofun)
theorem pad_key {w n d} (h : b.Key A B (w.2.1, w.2.2) n d) : b.pad A B (some w) = (.wave n d, { b with step := w }) := by
  obtain ⟨g, hg, h1, h2, rfl⟩ := h
  have h3 : tally B w.2.2 < 4 := h2 ▸ n.2
  obtain rfl : n = ⟨_, h3⟩ := Fin.ext h2.symm
  rw [Book.pad, Option.bind_some, show b.gates[w.2.1]? = some g from hg, Option.bind_some, dif_pos ⟨by exact h1, h3⟩]; rfl
theorem key_of_pad {w n d} (h : (b.pad A B (some w)).1 = .wave n d) : b.Key A B (w.2.1, w.2.2) n d := by
  rcases pad_cases (A := A) (B := B) (b := b) (some w) with e | ⟨y, hy, g, hg, h1, e⟩ <;> rw [e] at h <;> cases h
  cases hy; exact ⟨g, hg, h1.1, rfl, rfl⟩
theorem Noting.sent {o N x n} (h : Noting A B b v v' o N x n) : ∀ y ∈ n.2.sent, y ∈ b.sent ∨ y.name ≠ .inl .one ∨
    ∃ c r ns held, x = .reply c r ns held ∧ o.isSome ∧ v'.runs[c]? = some (y.seat, y.hold.d, some .one) := by
  have pad (w) : ∀ y ∈ (b.pad A B w).2.sent, y ∈ b.sent := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact fun _ => id
  cases h with
  | first c r ns held y d e d' x h0 _ _ h1 =>
    exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inr ⟨c, r, ns, held, rfl, h0, e ▸ (of_sees h1).2.1⟩)) .inl
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, h, _, e⟩ <;> rw [e]
    · exact fun _ => .inl
    · exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inl (e ▸ fun e => h (Sum.inl.inj e)))) .inl
  | opened | turned => exact fun y hy => .inl (pad _ y hy)
  | told => exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inl (e ▸ nofun))) .inl
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inl (e ▸ nofun))) .inl
  | _ => exact fun _ => .inl
variable (hG : G.Ok) (hS : Splits A B) (hB : B.Lawful Λ Good view Has) (hz : Fine A nb B Good Has b s) {T x off y N}
  {o : Option B.Out × Λ.σ × Tab Λ.V} (hd : b.deed A B nb (view s) off x = some y) (ho : o ∈ (run Λ (B.act y) (s, T)).support)
include hB hz hd ho
theorem pads_step : B.pads o.2.1 = B.pads s ∧ trip B y (view o.2.1) o.1 = none ∨ ∃ w ∈ trip B y (view o.2.1) o.1,
    w.2.1 < b.gates.length ∧ b.note A B (view s) (view o.2.1) o.1 N x = b.pad A B (some w) ∧
    (∀ g L, (g, L) ≠ w.2 → B.pads o.2.1 g L = B.pads s g L) ∧ ∃ π ∈ B.pads o.2.1 w.2.1 w.2.2,
      (∀ π₀ ∈ B.pads s w.2.1 w.2.2, π = π₀) ∧ ∃ m ∈ o.1, B.repad w.2.1 w.2.2 w.1 π o.2.1 = (m, o.2.1) := by
  have h := hB.pads y (s, T) hz.good o ho
  have h' := (note_pad (v' := view o.2.1) (o := o.1) (N := N) hd).1
  unfold trip at h' ⊢
  rcases e : (moved B.wave y (view o.2.1).waves).filter fun _ => o.1.any B.padded with _ | ⟨j, g, L⟩ <;> rw [e] at h h'
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨_, rfl, (h' _ rfl).2 (by cases y <;> exact h.2.2), (h' _ rfl).1, h.1, h.2.1⟩
theorem Fine.step : Fine A nb B Good Has (b.note A B (view s) (view o.2.1) o.1 N x).2 o.2.1 := by
  have hn := noting (A := A) (B := B) (b := b) (v := view s) (v' := view o.2.1) o.1 N x
  have hk := hB.keeps y (s, T) hz.good o ho
  refine ⟨hk.1, hn.sound hz.sound hd, fun t ht e => ?_, fun g L h => lt_of_lt_of_le ?_ hn.le.gates.length_le⟩
  · rcases hn.sent t ht with h | h | ⟨c, r, ns, held, rfl, h1, h2⟩
    · exact (hk.2.2 _ _ (hz.has t h e)).1
    · exact absurd e h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      exact hB.has _ _ _ _ (s, T) hz.good o ho h1 _ _ h2
  · rcases pads_step (N := N) hB hz hd ho with ⟨e, -⟩ | ⟨w, -, h1, -, h2, -⟩
    · exact hz.pads g L (e ▸ h)
    · by_cases hk : (g, L) = w.2
      · exact (congrArg Prod.fst hk).trans_lt h1
      · exact hz.pads g L (h2 g L hk ▸ h)
include hS in
theorem stored_step (n d) : let m := b.note A B (view s) (view o.2.1) o.1 N x
    m.2.stored A B o.2.1 n d = b.stored A B s n d ∨ m.1 = .wave n d ∧ b.stored A B s n d = none := by
  intro m
  have le : b.Le m.2 := (noting ..).le
  have hs' : m.2.Sound A nb B := (Fine.step hB hz hd ho).sound
  by_cases hk : ∃ k, m.2.Key A B k n d
  swap
  · exact .inl (by rw [Book.stored, Book.stored, dif_neg hk, dif_neg fun ⟨k, h⟩ => hk ⟨k, h.mono le⟩])
  obtain ⟨k, hk⟩ := hk
  rw [stored_eq hS hs' hk]
  by_cases hl : k.1 < b.gates.length
  · have hk' : b.Key A B k n d := let ⟨g, hg, h⟩ := hk
      ⟨g, (List.getElem?_eq_getElem hl).trans ((prefix_get le.gates (List.getElem?_eq_getElem hl)).symm.trans hg), h⟩
    rw [stored_eq hS hz.sound hk']
    rcases pads_step (N := N) hB hz hd ho with ⟨e, -⟩ | ⟨w, -, -, h1, h2, π, h3, h4, -⟩
    · exact .inl (by rw [e])
    by_cases hw : k = w.2
    · subst hw
      rcases h : B.pads s w.2.1 w.2.2 with _ | π₀
      · exact .inr ⟨(congrArg Prod.fst h1).trans (congrArg Prod.fst (pad_key hk')), rfl⟩
      · exact .inl (by rw [show B.pads o.2.1 w.2.1 w.2.2 = some π from h3, h4 π₀ h])
    · exact .inl (h2 k.1 k.2 hw)
  · have h0 : B.pads s k.1 k.2 = none := by_contra fun h => hl (hz.pads _ _ h)
    refine .inl (Eq.trans ?_ (dif_neg fun ⟨k', h⟩ => hl ?_).symm)
    · rcases pads_step (N := N) hB hz hd ho with ⟨e, -⟩ | ⟨w, -, h1, -, h2, -⟩
      · rw [e, h0]
      · rw [h2 k.1 k.2 fun e => hl ((congrArg Prod.fst e).symm ▸ h1), h0]
    · obtain ⟨g, hg, -⟩ := key_eq hS hs' (h.mono le) hk ▸ h
      exact (List.getElem?_eq_some_iff.1 hg).1
end MoulinUnaided.Whole.DigestLayer
