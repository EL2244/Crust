import MoulinMajority.Sealed.OnBytes.Moves.Proof.CoreFirstB
import MoulinMajority.Sealed.OnBytes.Moves.Proof.CoreTied
import MoulinMajority.Sealed.OnBytes.Moves.Proof.CoreMoves
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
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
theorem Pre.hint (p : Pre w s.seen o) (hi : i ∈ everyone o.t) : s.Hint i o.x.i (o.ring i) o.x.rid := by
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
    (a : s.Hint o.x.i j (o.ring j) o.x.rid) (a' : s.Hint o'.x.i j' (o'.ring j') o'.x.rid) : o.ring j = o'.ring j' := by
  obtain ⟨hi, mi, κ, hd, td⟩ := id p
  obtain ⟨hi', mi', κ', hd', td'⟩ := id p'
  obtain ⟨et, es⟩ := td.rid A td' e
  obtain ⟨nonces, -, -, r, -⟩ := td.named
  have F := h.static.seen.sends
  have true' {i j : Party G} {x rid} (a : s.Hint i j x rid) (r : (.inl (.rid o.t nonces), rid) ∈ s.seen) (c : j ∈ mates i o.t) :
      ∃ h' ∈ x, ∃ u, (.inr (.inl (j, u)), nonces j) ∈ s.seen ∧ ((j, u, ⟨bare o.t, nonces.parts⟩, i), h'.from j i) ∈ w.s.sends := by
    obtain ⟨t, n, r', a⟩ := a
    cases A.eq r r'
    exact sn ▸ a.resolve_left (not_not.2 c)
  by_cases c : j ∈ mates o.x.i o.t
  · have ne : o.x.i ≠ j := ((mates_ne c).resolve_right (not_not.2 mi)).symm
    obtain ⟨x, e₁, e₂, -⟩ := (tied_ring td).2 j c
    obtain ⟨_, ⟨⟩, u₁, n₁, s₁⟩ := true' (e₁ ▸ a) r c
    obtain ⟨_, ⟨⟩, u₂, n₂, s₂⟩ := true' (e₁ ▸ p.hint sn (mates_sub c)) r (mates_symm mi c)
    have both : s.Hint o.x.i j (o'.ring j') o.x.rid ∧ s.Hint j o.x.i (o'.ring j') o.x.rid ∧ j' ∈ mates o'.x.i o'.t := by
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
theorem hint_mono {s' : Mid G} {x rid} (h : s.Hint i j x rid) (u : s.seen ⊆ s'.seen) (v : s.sends ⊆ s'.sends) : s'.Hint i j x rid :=
  let ⟨t, n, r, a⟩ := h; ⟨t, n, u r, a.imp_right fun ⟨h', e, y, b, c⟩ => ⟨h', e, y, u b, v c⟩⟩
variable (up : w.s.seen ⊆ s.seen) (nn : ∀ y v, (.inr (.inl y), v) ∈ s.seen → (.inr (.inl y), v) ∈ w.s.seen)
include A sn up nn in
/-- A log that gains no nonce gains no hint under an old identifier. -/
theorem hint_back {v H x} (a : w.At i o v H) {k j} (h : s.Hint k j x o.x.rid) : w.s.Hint k j x o.x.rid := by
  obtain ⟨n, -, -, r, -⟩ := a.named
  obtain ⟨t, n', r', b⟩ := h
  cases A.eq (up r) r'
  exact ⟨_, _, r, b.imp_right fun ⟨h', e, y, c, d⟩ => ⟨h', e, y, nn _ _ c, sn ▸ d⟩⟩
include A sn up in
/-- A batch reads under its identifier the names that were read before. -/
theorem clear (h : w.Inv m) (p : Pre w s.seen o) (bt : isBatch o.t) (ek : s.keys = w.K) (e₁ : s.kinds = w.s.kinds) (e₂ : s.names = w.s.names) :
    Clear o.x.i w.K o.ring o.x.rid o.x.th s := by
  obtain ⟨-, -, κ, -, td⟩ := id p
  have k := td.kind
  have no {x} (k : Kind s.seen x (!isBatch o.t)) (c : (x, true) ∈ s.kinds) : False := by
    have := k.unique A ((h.names.kinds _ (e₁ ▸ c)).mono up); rw [bt] at this; cases this
  refine ⟨ek, no k.1, no k.2, fun j x e => ?_⟩
  obtain ⟨i', j', o', a, bt', u₀⟩ := h.names.names _ (e₂ ▸ mem_of_lookup e)
  obtain ⟨u₁, rfl⟩ := Prod.mk.inj u₀
  obtain ⟨u, q⟩ := Prod.mk.inj u₁
  have free {o : Origin G} (p : Pre w s.seen o) (bt : isBatch o.t) (j) : s.Hint o.x.i j (o.ring j) o.x.rid := by
    obtain ⟨-, -, κ, -, td⟩ := p
    obtain ⟨n, -, -, r, -⟩ := td.named
    exact ⟨_, n, r, .inl fun c => by generalize o.t = t at bt c; cases t <;> first | cases c | cases bt⟩
  exact (p.one A sn h (pre_of a up) u (by rw [a.1]; exact q) (free p bt j) (free (pre_of a up) bt' j')).symm
include A sn up nn in
/-- In a key run a name counts as true when the hint holds. -/
theorem true_iff (h : w.Inv m) (p : Pre w s.seen o) (ea : w.s.early = false) (e₁ : s.truth = w.s.truth) (e₂ : s.offs = w.s.offs) :
    s.True o.x.i j (o.ring j) o.x.rid ↔ s.Hint o.x.i j (o.ring j) o.x.rid := by
  have mi := p.2.1
  have et {o' i'} (a : w.At i' o' o'.x.th []) (e : o.x.rid = o'.x.rid) : o.t = o'.t := by
    obtain ⟨-, -, κ, -, td⟩ := p; obtain ⟨-, -, κ', -, td'⟩ := pre_of a up; exact (td.rid A td' e).1
  refine ⟨fun c => c.elim (fun c => ?_) (·.2.2), fun c => ?_⟩
  · obtain ⟨i', j', o', a, -, -, u₀, b⟩ := h.names.truth _ (e₁ ▸ mem_of_lookup c)
    obtain ⟨u₁, e⟩ := Prod.mk.inj u₀
    obtain ⟨u, q⟩ := Prod.mk.inj u₁
    rcases pair_cases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e, u]; exact hint_mono b up (sn ▸ List.Subset.refl _)
    · rw [e, u, ← a.1]; exact (pre_of a up).hint sn (et a u ▸ mi)
  rcases e : s.truth.lookup (o.x.rid, pairOf o.x.i j) with _ | x
  · refine .inr ⟨e, fun v => ?_, c⟩
    obtain ⟨i', j', o', a, -, -, u₀, b⟩ := h.names.offs _ (e₂ ▸ v)
    obtain ⟨u, q₀⟩ := Prod.mk.inj u₀
    obtain ⟨q, e⟩ := Prod.mk.inj q₀
    refine b ea (hint_back A sn up nn a ?_)
    rcases pair_cases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← e, ← u]; exact c
    · rw [← e, ← u]; exact p.hint sn (et a u ▸ a.2.2.2.1)
  · obtain ⟨i', j', o', a, -, -, u₀, b⟩ := h.names.truth _ (e₁ ▸ mem_of_lookup e)
    obtain ⟨u₁, rfl⟩ := Prod.mk.inj u₀
    obtain ⟨u, q⟩ := Prod.mk.inj u₁
    exact .inl (by rw [e, p.one A sn h (pre_of a up) u (by rw [a.1]; exact q) c (by rw [a.1]; exact hint_mono b up (sn ▸ List.Subset.refl _))])
include A sn up nn in
/-- The books see the hint. -/
theorem rights_truth (h : w.Inv m) (p : Pre w s.seen o) {nonces σ} (r : (.inl (.rid o.t (rowBy o.t o.parts nonces)), o.x.rid) ∈ s.seen) {b : Books W}
    (eb : b.drawn = w.B.drawn) : rights w.g (b.truth o.x.i j o.deal nonces (o.ring j)) σ = .pure (decide (s.Hint o.x.i j (o.ring j) o.x.rid), σ) := by
  obtain ⟨-, mi, κ, -, td⟩ := p
  unfold Books.truth
  rw [show mates o.x.i o.deal.t = mates o.x.i o.t from mates_bare ..]
  by_cases c : j ∈ mates o.x.i o.t
  swap; · rw [if_pos c, decide_eq_true ⟨_, _, r, .inl c⟩]; exact rights_pure ..
  obtain ⟨x, e, -⟩ := (tied_ring td).2 j c
  have nj : rowBy o.t o.parts nonces j = nonces j := if_pos (mates_sub c)
  have form : s.Hint o.x.i j (some x) o.x.rid ↔ ∃ u, (.inr (.inl (j, u)), nonces j) ∈ w.s.seen ∧ ((j, u, o.deal, o.x.i), x.from j o.x.i) ∈ w.s.sends := by
    refine ⟨fun ⟨t, n, r', a⟩ => ?_, fun ⟨u, a, b⟩ => ⟨_, _, r, .inr ⟨x, rfl, u, nj ▸ up a, sn ▸ b⟩⟩⟩
    cases A.eq r r'
    obtain ⟨_, ⟨⟩, u, a, b⟩ := a.resolve_left (not_not.2 c)
    exact ⟨u, nj ▸ nn _ _ a, sn ▸ b⟩
  rw [if_neg (not_not.2 c), e, eb]
  rcases d : w.B.drawn.lookup (j, nonces j, o.deal) with _ | src
  · rw [decide_eq_false fun v => ?_]; · exact rights_pure ..
    obtain ⟨u, a, b⟩ := form.1 v
    obtain ⟨-, u', a', b'⟩ := h.names.sends _ b
    cases h.static.seen.fun _ a _ a' rfl
    rw [show w.B.drawn.lookup _ = none from d] at b'; cases b'
  · obtain ⟨a, b⟩ := h.names.drawn _ _ _ _ d
    obtain ⟨y, b⟩ := Option.isSome_iff_exists.1 (b _ ((mates_bare ..).symm ▸ mates_symm mi c))
    have val := h.static.seen.2 _ (mem_of_lookup b)
    have : extraAt w.g (.sent j src o.deal o.x.i) = x.from j o.x.i ↔ s.Hint o.x.i j (some x) o.x.rid := by
      rw [form]; constructor
      · intro v; refine ⟨src, a, ?_⟩; rw [← v, ← show y = _ from val]; exact mem_of_lookup b
      · rintro ⟨u, a', b'⟩; cases (A.source (up a) (up a')).2; exact (h.static.seen.2 _ b').symm
    exact (rights_map _ (rights_extra ..)).trans (congrArg (fun v => PMF.pure (v, σ)) (decide_eq_decide.2 this))
end MoulinMajority.Sealed.OnBytes.Moves.Core.First
