import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFirstB
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMoves
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {t : Task G} {l : Seen G} {o o' : Origin G}

/-! ## Names of keys -/
theorem mem_of_lookup {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a c} (h : L.lookup a = some c) : (a, c) ∈ L := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem mates_ne (h : j ∈ mates i t) : j ≠ i ∨ i ∉ everyone t := by
  cases t with
  | batch => cases h
  | keygen => exact .inl (mem_erase.1 h).1
  | reshare S key ρ =>
    simp only [mates] at h; split_ifs at h with c
    exacts [.inl (mem_erase.1 h).1, .inl fun e => c (e ▸ h)]
theorem mates_sub (h : j ∈ mates i t) : j ∈ everyone t := by
  cases t with
  | batch => cases h
  | keygen => exact mem_union_left _ (mem_erase.1 h).2
  | reshare S key ρ =>
    simp only [mates] at h; split_ifs at h with c
    exacts [(mem_erase.1 h).2, mem_union_right _ h]
theorem mates_symm (hi : i ∈ everyone t) (h : j ∈ mates i t) : i ∈ mates j t := by
  cases t with
  | batch => cases h
  | keygen => exact mem_erase.2 ⟨(mem_erase.1 h).1.symm, by simpa [everyone, Task.receivers] using hi⟩
  | reshare S key ρ =>
    simp only [mates] at h ⊢
    by_cases c : i ∈ (Task.reshare S key ρ : Task G).receivers <;> by_cases d : j ∈ (Task.reshare S key ρ : Task G).receivers <;> simp only [c, d, if_true, if_false] at h ⊢
    exacts [mem_erase.2 ⟨(mem_erase.1 h).1.symm, hi⟩, mem_erase.2 ⟨fun e => c (e ▸ d), hi⟩]
/-- Two parties of a run that make no new key are old parties of a sharing. -/
theorem not_mates (hi : i ∈ everyone t) (hj : j ∈ everyone t) (ne : i ≠ j) (h : j ∉ mates i t) : i ∈ t.parties ∧ j ∈ t.parties ∧ ∃ key, keyIn t = some key := by
  cases t with
  | batch => exact ⟨by simpa [everyone, Task.receivers] using hi, by simpa [everyone, Task.receivers] using hj, _, rfl⟩
  | keygen => exact (h (mem_erase.2 ⟨ne.symm, by simpa [everyone, Task.receivers] using hj⟩)).elim
  | reshare S key ρ =>
    simp only [mates] at h; split_ifs at h with c
    exacts [(h (mem_erase.2 ⟨ne.symm, hj⟩)).elim, ⟨(mem_union.1 hi).resolve_right c, (mem_union.1 hj).resolve_right h, _, rfl⟩]
theorem handle_ext {h h' : Handle G} (ne : i ≠ j) (a : h.1 = h'.1) (b : h.from i j = h'.from i j) (c : h.from j i = h'.from j i) : h = h' := by
  rcases lt_or_gt_of_ne ne with u | u <;> simp only [Handle.from, u, u.not_gt, if_true, if_false] at b c
  exacts [Prod.ext a (Prod.ext b c), Prod.ext a (Prod.ext c b)]
/-- An honest party took the reply to round 1, on the log l. -/
def Pre (w : Both W) (l : Seen G) (o : Origin G) : Prop := o.x.i ∉ G.corrupt ∧ o.x.i ∈ everyone o.t ∧
  ∃ κ₀, heldIn W (w.S.desk o.x.i).named o.x.i o.t o.parts = some (o.share, κ₀) ∧ Tied w.g l w.s.sends κ₀ o o.x.th []
theorem pre_of {v H} (a : w.At i o v H) (u : w.s.seen ⊆ l) : Pre w l o := by
  obtain ⟨rfl, b, -, c, ⟨κ, d, e⟩, -⟩ := a; exact ⟨b, c, κ, d, e.root.mono u (List.Subset.refl _)⟩
theorem tied_ring {g : Fix G} {n κ} (h : Tied g l n κ o o.x.th []) : (∀ j ∉ mates o.x.i o.t, o.ring j = κ j) ∧ ∀ j ∈ mates o.x.i o.t, ∃ h', o.ring j = some h' ∧ h'.1 = ⟨context g o.t o.parts, o.t.committee, target o.t⟩ ∧
    ((o.x.i, o.x.s, o.deal, j), h'.from o.x.i j) ∈ n := by
  generalize e : o.x.th = v at h
  cases h with
  | batch x s b r => exact ⟨fun _ _ => by rw [r], fun j m => by generalize o.t = t at b m; cases t <;> first | cases m | cases b⟩
  | key x s cts sent b c d e f g₁ sn r =>
    refine ⟨fun j n => by rw [r, ringAfter_not n], fun j m => ⟨_, by rw [r, ringAfter_mem m], by split_ifs <;> rfl, ?_⟩⟩
    have := sn j m
    unfold Handle.from; split_ifs <;> exact this
theorem tied_named {g : Fix G} {n κ v H} (h : Tied g l n κ o v H) : ∃ nonces : Nonces G, nonces o.x.i = o.x.nonce ∧ nonces.parts = o.parts ∧
    (.inl (.rid o.t nonces), o.x.rid) ∈ l ∧ (.inr (.inl (o.x.i, o.x.s)), o.x.nonce) ∈ l := by
  induction h with
  | batch x s a b c d e f => exact ⟨x, c.1, c.2, e, d⟩
  | key x s ct st a b c d e f g₁ k => exact ⟨x, b.1, b.2, d, c⟩
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
variable {s : Mid G} (A : s.seen.Apart) (sn : s.sends = w.s.sends)
include sn in
/-- The own ciphertext of a party makes its name a true one for the other end. -/
theorem Pre.hint (p : Pre w s.seen o) (hi : i ∈ everyone o.t) : s.toChest.Hint i o.x.i (o.ring i) o.x.rid := by
  obtain ⟨-, -, κ, -, td⟩ := p
  obtain ⟨nonces, e, ep, r, n⟩ := tied_named td
  refine ⟨_, nonces, r, ?_⟩
  by_cases c : o.x.i ∈ mates i o.t
  · obtain ⟨h, a, -, b⟩ := (tied_ring td).2 i (mates_symm hi c)
    exact .inr ⟨h, a, o.x.s, e ▸ n, by rw [sn, ep]; exact b⟩
  · exact .inl c
include A sn in
/-- Under one identifier a pair has one true name. -/
theorem Pre.one (h : w.Inv m) (p : Pre w s.seen o) (p' : Pre w s.seen o') (e : o.x.rid = o'.x.rid) {j j'} (q : pairOf o.x.i j = pairOf o'.x.i j')
    (a : s.toChest.Hint o.x.i j (o.ring j) o.x.rid) (a' : s.toChest.Hint o'.x.i j' (o'.ring j') o'.x.rid) : o.ring j = o'.ring j' := by
  obtain ⟨hi, mi, κ, hd, td⟩ := id p
  obtain ⟨hi', mi', κ', hd', td'⟩ := id p'
  obtain ⟨et, es⟩ := td.rid A td' e
  obtain ⟨nonces, -, -, r, -⟩ := td.named
  have F := h.static.seen.sends
  have true' {i j : Party G} {x rid} (a : s.toChest.Hint i j x rid) (r : (.inl (.rid o.t nonces), rid) ∈ s.seen) (c : j ∈ mates i o.t) :
      ∃ h' ∈ x, ∃ u, (.inr (.inl (j, u)), nonces j) ∈ s.seen ∧ ((j, u, ⟨bare o.t, nonces.parts⟩, i), h'.from j i) ∈ w.s.sends := by
    obtain ⟨t, n, r', a⟩ := a
    cases A.eq r r'
    exact sn ▸ a.resolve_left (not_not.2 c)
  by_cases c : j ∈ mates o.x.i o.t
  · have ne : o.x.i ≠ j := ((mates_ne c).resolve_right (not_not.2 mi)).symm
    obtain ⟨x, e₁, e₂, -⟩ := (tied_ring td).2 j c
    obtain ⟨_, ⟨⟩, u₁, n₁, s₁⟩ := true' (e₁ ▸ a) r c
    obtain ⟨_, ⟨⟩, u₂, n₂, s₂⟩ := true' (e₁ ▸ p.hint sn (mates_sub c)) r (mates_symm mi c)
    have both : s.toChest.Hint o.x.i j (o'.ring j') o.x.rid ∧ s.toChest.Hint j o.x.i (o'.ring j') o.x.rid ∧ j' ∈ mates o'.x.i o'.t := by
      rcases pair_cases q with ⟨u, rfl⟩ | ⟨rfl, u⟩
      · exact ⟨by rw [u, e]; exact a', by rw [u, e]; exact p'.hint sn (et ▸ mates_sub c), by rw [← u, ← et]; exact c⟩
      · exact ⟨by rw [u, e]; exact p'.hint sn (et ▸ mi), by rw [u, e]; exact a', by rw [← u, ← et]; exact mates_symm mi c⟩
    obtain ⟨x', e₁', e₂', -⟩ := (tied_ring td').2 j' both.2.2
    obtain ⟨_, ⟨⟩, u₃, n₃, s₃⟩ := true' (e₁' ▸ both.1) r c
    obtain ⟨_, ⟨⟩, u₄, n₄, s₄⟩ := true' (e₁' ▸ both.2.1) r (mates_symm mi c)
    cases (A.source n₁ n₃).2; cases (A.source n₂ n₄).2
    rw [e₁, e₁', handle_ext ne (by rw [e₂, e₂', et, td.titled A td' e]) (F _ s₂ _ s₄ rfl) (F _ s₁ _ s₃ rfl)]
  rcases pair_cases q with ⟨u, rfl⟩ | ⟨rfl, u⟩
  · rw [(tied_ring td).1 j c, (tied_ring td').1 j (by rw [← u, ← et]; exact c)]
    rw [← u, ← et, ← td.titled A td' e, hd] at hd'; rw [(Prod.mk.inj (Option.some.inj hd')).2]
  · subst u
    by_cases ne : o.x.i = o'.x.i
    · rw [(tied_ring td).1 _ c, (tied_ring td').1 _ (by rw [← et, ne]; rw [ne] at c; exact c), ne]
      rw [← ne, ← et, ← td.titled A td' e, hd] at hd'; rw [(Prod.mk.inj (Option.some.inj hd')).2]
    obtain ⟨a₁, a₂, key, k⟩ := not_mates mi (et ▸ mi') ne c
    rw [(tied_ring td).1 _ c, (tied_ring td').1 _ fun v => c (et ▸ mates_symm mi' v)]
    obtain ⟨z, mz, ez⟩ := heldIn_mem hd a₁ k; obtain ⟨z', mz', ez'⟩ := heldIn_mem hd' (et ▸ a₂) (et ▸ k)
    exact (ez _).trans ((h.stores.rings _ hi _ hi' _ mz _ mz' rfl ne).trans (ez' _).symm)
theorem hint_mono {s' : Mid G} {x rid} (h : s.toChest.Hint i j x rid) (u : s.seen ⊆ s'.seen) (v : s.sends ⊆ s'.sends) : s'.toChest.Hint i j x rid :=
  let ⟨t, n, r, a⟩ := h; ⟨t, n, u r, a.imp_right fun ⟨h', e, y, b, c⟩ => ⟨h', e, y, u b, v c⟩⟩
variable (up : w.s.seen ⊆ s.seen)
/-- The names that a start reads from the records are in use, toward members of the committee. -/
theorem held_entered (h : w.Inv m) (hi : i ∉ G.corrupt) {pt x} {κ : Ring G} (hd : heldIn W (w.S.desk i).named i t pt = some (x, κ)) (j) :
    Entered w.s.toChest i j (κ j) ∧ ((κ j).isSome → j ∈ G.members t.committee) := by
  obtain ⟨name, -, ⟨-, e⟩ | ⟨key, z, k, -, u, e⟩⟩ := heldIn_iff.1 hd
  · cases e; exact ⟨entered_none, nofun⟩
  obtain ⟨-, o, v, H, a, -, -, e', -⟩ := h.stores.made i hi _ (mem_of_lookup u)
  rw [show κ = _ from e, show z = _ from e']; dsimp only; split
  · exact ⟨a.1 ▸ (a.2.2.2.2.2 j).1, fun _ => by cases t <;> cases k <;> assumption⟩
  · exact ⟨entered_none, nofun⟩
/-- A party of a run holds names toward members of its committees alone. -/
theorem Pre.inside (h : w.Inv m) (p : Pre w l o) (ok : o.t.Ok) (j) : Inside l o.x.i j (o.ring j) o.x.rid := by
  obtain ⟨hi, mi, κ, hd, td⟩ := p
  obtain ⟨n, -, -, r, -⟩ := td.named
  refine ⟨_, n, r, ok, mi, fun u => ?_⟩
  by_cases c : j ∈ mates o.x.i o.t
  · exact everyone_sub ok (mates_sub c)
  · exact mem_union_left _ ((held_entered h hi hd j).2 ((tied_ring td).1 j c ▸ u))
/-- What holds when a batch has its identifier and its first hash. -/
theorem keyed_start {l} (A : Seen.Apart l) (up : w.s.seen ⊆ l) (h : w.Inv m) (p : Pre w l o) (bt : isBatch o.t) :
    Keyed' o.x.i o.ring o.x.rid o.x.th { w.s with seen := l } { w.s with seen := l } := by
  obtain ⟨hi, -, κ, hd, td⟩ := p
  have k := td.kind; rw [bt] at k
  have no {x} (k : Kind l x false) (c : Kind w.s.seen x true) : False := Bool.noConfusion (k.unique A (c.mono up))
  refine ⟨⟨fun c => no k.1 (h.names.kinds _ c), fun c => no k.2 (h.names.kinds _ c), fun j => ?_, fun y u => ?_⟩, [], [], [], by simp, nofun, nofun⟩
  · rw [(tied_ring td).1 j fun c => by generalize o.t = t at bt c; cases t <;> first | cases c | cases bt]; exact (held_entered h hi hd j).1
  · obtain ⟨r, a, b⟩ := h.names.flows y u; exact ⟨r, fun e => no k.1 (e ▸ b), a⟩
/-- A batch reads under its identifier the name that was read first. -/
theorem name_at (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (bt : isBatch o.t) (hj : j ∉ G.corrupt) :
    w.s.names.lookup (o.x.rid, pairOf i j) = some (o.ring j) := by
  have sh := h.static.shut a.2.1 hj
  have f := (a.2.2.2.2.2 j).2; rw [if_pos bt, a.1] at f
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (f.2.1.resolve_right sh)
  obtain ⟨i', j', o', a', bt', u₀⟩ := (h.names.names _ (mem_of_lookup e)).2 sh
  obtain ⟨u₁, rfl⟩ := Prod.mk.inj u₀
  obtain ⟨u, q⟩ := Prod.mk.inj u₁
  have free {o : Origin G} (p : Pre w w.s.seen o) (bt : isBatch o.t) (j) : w.s.toChest.Hint o.x.i j (o.ring j) o.x.rid := by
    obtain ⟨-, -, κ, -, td⟩ := p
    obtain ⟨n, -, -, r, -⟩ := td.named
    exact ⟨_, n, r, .inl fun c => by generalize o.t = t at bt c; cases t <;> first | cases c | cases bt⟩
  have p := pre_of a (List.Subset.refl _); have p' := pre_of a' (List.Subset.refl _)
  rw [e, p.one A rfl h p' u (by rw [a.1, a'.1]; exact q) (free p bt j) (free p' bt' j')]
include A sn up in
/-- In a key run no second name of a standing pair has the hint. -/
theorem no_hint (h : w.Inv m) (p : Pre w s.seen o) (hj : j ∉ G.corrupt) {x} (ne : x ≠ o.ring j) (u : ((o.x.rid, pairOf o.x.i j), x) ∈ w.s.truth) :
    ¬ s.toChest.Hint o.x.i j (o.ring j) o.x.rid := fun c => by
  obtain ⟨i', j', o', a, -, -, u₀, b⟩ := (h.names.truth _ u).2 (h.static.shut p.1 hj)
  obtain ⟨u₁, rfl⟩ := Prod.mk.inj u₀
  obtain ⟨u, q⟩ := Prod.mk.inj u₁
  exact ne (p.one A sn h (pre_of a up) u (by rw [a.1]; exact q) c (by rw [a.1]; exact hint_mono b up (sn ▸ List.Subset.refl _))).symm
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
