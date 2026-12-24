import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreHalf
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFrame
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyRun
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lockAt lookup_ne lookup_at lookup_mem gave_cons mem_others)
variable {new : Mades G}
theorem guard_tags {t : Task G} {d} (h : isBatch t ∨ d < writeK t) : guards t ⊆ tagging t d := by
  cases t with
  | batch => exact OnBytes.Core.Both.signers_taggers
  | keygen ρ => rw [tagging_keygen]; exact (everyone_keygen ρ).le
  | reshare => exact (tagging_early (by simp [isBatch]) (by have := h.resolve_left (by simp [isBatch]); simp only [writeK] at this; omega)).ge
theorem some_honest (hG : G.Ok) {ρ} {S : Finset (Party G)} (sub : S ⊆ G.members ρ) (ne : (G.members ρ).Nonempty) (big : G.threshold ρ ≤ #S ∨ S = G.members ρ) :
    ∃ j, j ∈ S \ G.corrupt := by
  by_contra h
  have a := (hG.2 ρ).2.1
  have b := (hG.2 ρ).2.2.resolve_left ne.ne_empty
  have c := card_le_card (show S ⊆ G.members ρ ∩ G.corrupt from fun x v => mem_inter.2 ⟨sub v, by_contra fun n => h ⟨x, mem_sdiff.2 ⟨v, n⟩⟩⟩)
  have d : G.threshold ρ ≤ #S := big.elim id fun e => e ▸ b.2.1
  unfold Setup.f at a; omega
theorem honest_old (hG : G.Ok) {t : Task G} (ok : t.Ok) : ∃ j, j ∈ t.parties \ G.corrupt := some_honest hG ok.1 (ok.2.1.mono ok.1) (.inl ok.2.2.1)
theorem honest_storer (hG : G.Ok) {t : Task G} (ok : t.Ok) (kb : ¬ isBatch t) : ∃ j, j ∈ storers t \ G.corrupt := by
  cases t with
  | batch => exact (kb rfl).elim
  | keygen ρ => exact some_honest hG (fun _ => id) ok.2.1 (.inr rfl)
  | reshare S k ρ => exact some_honest hG (fun _ => id) ok.2.2.2.2.2 (.inr rfl)
namespace Both
theorem on_batch (b : isBatch o.t) : w.A o H = batchAt (formOf W) (seenBy w.g w.K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) :=
  if_pos (by cases e : o.t <;> simp_all [isBatch])
theorem run_keyed (kb : ¬ isBatch o.t) : w.A o H = ((keyRun w.g o (streams w.g w.K o) H).1, (keyRun w.g o (streams w.g w.K o) H).2.1) ∧
    w.wrote o H = (keyRun w.g o (streams w.g w.K o) H).2.2 := by
  have n {β : Type} (x y : β) : (if o.t matches .batch .. then x else y) = y := if_neg (by cases e : o.t <;> simp_all [isBatch])
  exact ⟨n _ _, n _ _⟩
theorem Sent.batch (b : isBatch o.t) (s : w.Sent o H) :
    OnBytes.Core.Sent (formOf W) (seenBy w.g w.K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) :=
  let ⟨y, e⟩ := s; ⟨y, (congrArg (·.1.1) (on_batch (w := w) (H := H) b)).symm.trans e⟩
theorem Sent.goes (kb : ¬ isBatch o.t) (s : w.Sent o H) : Goes w.g o (streams w.g w.K o) H := by
  obtain ⟨b, e⟩ := s
  exact ⟨b, (congrArg (·.1.1) (run_keyed (w := w) (H := H) kb).1).symm.trans e⟩
/-- A message that follows no write lies before the depth of the write. -/
theorem At.unwritten (a : w.At j o v H) (s : w.Sent o H) (n : w.wrote o H = none) : isBatch o.t ∨ H.length + 1 < writeK o.t := by
  refine or_iff_not_imp_left.2 fun kb => ?_
  obtain ⟨-, -, le, -, -, -, -, -, -, -, -, wr, -⟩ := Goes.stage kb a.2.2.1 a.mem (s.goes kb)
  rw [← (run_keyed kb).2, n] at wr
  exact le.lt_of_ne fun e => by cases wr.2 e
theorem At.no_write (a : w.At j o v H) {H'} (d : isBatch o.t ∨ H'.length + 1 ≠ writeK o.t) : w.wrote o H' = none := by
  by_cases kb : isBatch o.t
  · exact if_pos (by cases e : o.t <;> simp_all [isBatch])
  refine Option.eq_none_iff_forall_ne_some.2 fun y e => d.resolve_left kb ?_
  exact (key_wrote kb a.2.2.1 a.mem ((run_keyed kb).2.symm.trans e)).2.1
/-- An open message has a run in the game behind it. -/
theorem Inv.fed (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) (ne : H ≠ []) (op : w.Open j o v H) : (w.B.dealt.lookup (o.x.rid, j)).isSome := by
  obtain ⟨g, out⟩ := op.resolve_left ne
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, br⟩ := h.records.view v j f a.2.1 u
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  rw [if_pos out] at br
  exact br.2.2
/-- Below an open hash lies an open hash at each lower depth. -/
theorem Inv.below (h : w.Inv m) (A : w.s.seen.Apart) {g} {t : Task G} (hg : g ∈ guards t \ G.corrupt) {n} (pos : 0 < n) : ∀ (k : ℕ) {j o v H}, w.At j o v H → o.t = t →
    H.length = n + k → (isBatch t ∨ H.length + 1 < writeK t) → w.Open j o v H →
    ∃ j' o' v' H', w.At j' o' v' H' ∧ o'.t = t ∧ o'.x.rid = o.x.rid ∧ H'.length = n ∧ w.Open j' o' v' H' := by
  intro k
  induction k with
  | zero => exact fun a e len _ op => ⟨_, _, _, _, a, e, rfl, len, op⟩
  | succ k ih =>
    intro j o v H a e len d op
    have ne : H ≠ [] := fun c => by rw [c] at len; simp at len
    obtain ⟨o₁, H₁, a₁, e₁, e₂, l₁, ps, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 (op.gave ne (g := g) (mem_sdiff.2 ⟨e ▸ guard_tags d (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩))
    obtain _ | ⟨x, H₀⟩ := H₁
    · simp at l₁; omega
    rw [List.length_cons] at l₁
    obtain ⟨j', o', v', H', p₁, p₂, p₃, p₄⟩ := ih a₁.tail.1 (e₁.trans e) (by omega) (d.imp_right fun _ => by omega) (ps _ _ rfl).2.2.2.1
    exact ⟨j', o', v', H', p₁, p₂, p₃.trans e₂, p₄⟩
variable (h : w.Inv m) (A : w.s.seen.Apart) (s : w.Sending i o v r H f new)
  (all : ∀ k ∈ tagging o.t (H.length + 2) \ G.corrupt, k = i ∨ w.B.Gave .view v k)
include h A s all
/-- Before i sends, no open hash of the session that follows no write lies as deep as v. -/
theorem Inv.shallow {j o' v' H'} (a : w.At j o' v' H') (e : o'.x.rid = o.x.rid) (op : w.Open j o' v' H') (ne : H' ≠ [])
    (d : isBatch o'.t ∨ H'.length + 1 < writeK o'.t) : H'.length ≤ H.length := by
  obtain ⟨g, hg, ln⟩ := s.good
  have et : o'.t = o.t := (a.rid A s.at' e).1
  rw [et] at d
  by_contra c
  obtain ⟨j₁, o₁, v₁, H₁, a₁, t₁, e₁, l₁, op₁⟩ := h.below A hg (n := H.length + 1) (by omega) (H'.length - (H.length + 1)) a et (by omega) d op
  have ne₁ : H₁ ≠ [] := fun c => by rw [c] at l₁; simp at l₁
  have mem : g ∈ tagging o.t (H.length + 2) \ G.corrupt := mem_sdiff.2 ⟨guard_tags (d.imp_right fun _ => by omega) (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  have gave {k} (u : k ∈ tagging o.t (H.length + 2) \ G.corrupt) : w.B.Gave .view v₁ k := op₁.gave ne₁ (by rw [t₁, l₁]; exact u)
  obtain ⟨o₃, H₃, a₃, -, e₃, l₃, -⟩ := h.gave_at A a₁ (mem_sdiff.1 hg).2 (gave mem)
  rcases all g mem with rfl | u
  · have := (s.top ln).2 v₁ o₃ H₃ (gave mem) a₃ (e₃.trans (e₁.trans e)); omega
  · obtain ⟨o₂, H₂, a₂, -, e₂, l₂, -⟩ := h.gave_at A s.at' (mem_sdiff.1 hg).2 u
    cases h.records.line g v o₂ H₂ v₁ o₃ H₃ (e₂ ▸ ln) u (gave mem) a₂ a₃ (by rw [e₃, e₁, e₂, e]) (by rw [l₃, l₁, l₂]; rfl)
    exact s.fresh (gave (mem_sdiff.2 ⟨s.mem, s.at'.2.1⟩))
omit all in
/-- No message on v is open before i has sent. -/
theorem Inv.unsaid {j o' H'} (a : w.At j o' v H') : w.B.said.lookup (v, j) = none := Option.eq_none_iff_forall_ne_some.2 fun y u => by
  rcases h.tags.true v j y a.2.1 u with ⟨o₀, H₀, a₀, op, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨e₁, -, -, -, len, -⟩ := a₀.across A s.at'
    exact s.fresh (op.gave (fun c => by rw [c] at len; cases len) (by rw [e₁, len]; exact mem_sdiff.2 ⟨s.mem, s.at'.2.1⟩))
  · exact a.ne_led A b₀.2.2.2.2.2.2.2 ld
/-- The runs of the game stand at the hash before v. -/
theorem Inv.tip (hG : G.Ok) {j o' e H'} (a : w.At j o' v (e :: H')) (ps : w.Passed j o' (e :: H')) (st : w.Sent o' (e :: H')) (kn : w.Known o') :
    w.Tip j o' v e H' := by
  obtain ⟨et, e₂, -, -, len, -⟩ := a.across A s.at'
  replace len : H'.length = H.length := by simpa using len
  obtain ⟨au, -, -⟩ := a.tail
  obtain ⟨q₁, -, q₃, q₄, -⟩ := ps _ _ rfl
  have dl (c : H' ≠ [] ∨ isBatch o'.t) : (w.B.dealt.lookup (o'.x.rid, j)).isSome :=
    c.elim (fun c => h.fed A au c q₄) fun c => a.1 ▸ kn.1 (everyone_batch c ▸ a.mem)
  refine ⟨h.unsaid A s a, fun u => ?_, dl, fun nf nw => ?_⟩
  · obtain ⟨κ, u⟩ := Option.isSome_iff_exists.1 u
    obtain ⟨⟨t₀', n₀, rc₀, -, b₀, -, wf⟩, -⟩ := h.records.failed _ j κ u
    obtain ⟨_, _, -, rc₁, -⟩ := a.named
    obtain rfl : t₀' = o'.t := (Hashed.rid.inj (A.eq rc₀ rc₁)).1
    have b : isBatch o.t := et ▸ b₀
    refine ⟨b₀, ?_⟩
    obtain ⟨g, hg, ln⟩ := s.good
    have sg : g ∈ o.t.signers := by have := (mem_sdiff.1 hg).1; rwa [guards, if_pos b] at this
    obtain ⟨y, u, -⟩ := wf g (mem_sdiff.2 ⟨by rw [et]; exact signers_sub sg, (mem_sdiff.1 hg).2⟩)
    rcases all g (mem_sdiff.2 ⟨guard_tags (.inl b) (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩) with rfl | gv
    · exact ((s.top ln).1 (by rw [Books.Gave, ← e₂, show List.lookup _ _ = _ from u]; rfl)).elim
    obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 gv
    obtain ⟨o₂, v₂, H₂, a₂, b₂, r₂, -, s₂, p₂, c₂, -, -, -, bd, -⟩ := h.records.fail _ g y (mem_sdiff.1 hg).2 u
    have t₂ : o₂.t = o'.t := (a₂.rid A a r₂).1
    have le := bd (e₂ ▸ ln) v o₁ H₁ gv a₁ e₁
    rw [on_batch b₂] at p₂ c₂
    obtain ⟨s₁, s₃, -⟩ := OnBytes.Core.Sent.stage (a₂.admits b₂) (s₂.batch b₂)
    rw [show (flat H₂).length = H₂.length from List.length_map _] at s₁ s₃
    have n₁ : ¬ lockAt o₂.t < H₂.length + 1 := fun c => by have := s₁.2 c; rw [p₂] at this; cases this
    have n₂ : H₂.length + 1 ≠ lockAt o₂.t := fun c => c₂ (s₃.2 c)
    rw [List.length_cons] at l₁
    rw [← t₂]; omega
  have dp := a.unwritten st nw
  rw [List.length_cons] at dp
  have short {j₀ o₀ v₀ H₀} (a₀ : w.At j₀ o₀ v₀ H₀) (e₀ : o₀.x.rid = o'.x.rid) (op : w.Open j₀ o₀ v₀ H₀) (ne : H₀ ≠ []) (s₀ : w.Sent o₀ H₀)
      (n₀ : w.wrote o₀ H₀ = none) : H₀.length ≤ H'.length := len ▸ h.shallow A s all a₀ (e₀.trans e₂) op ne (a₀.unwritten s₀ n₀)
  have sent {j₀ o₀ v₀ H₀} (a₀ : w.At j₀ o₀ v₀ H₀) (op : w.Open j₀ o₀ v₀ H₀) (ne : H₀ ≠ []) : w.Sent o₀ H₀ := by
    obtain ⟨o₁, H₁, a₁, -, -, -, -, s₁, -⟩ := h.gave_at A a₀ a₀.2.1 (op.resolve_left ne).1
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a₀ a₁
    exact s₁
  have ns : o'.x.rid ∉ w.B.stored := fun c => by
    obtain ⟨t, root, rt, kb, each'⟩ := h.stores.began _ c
    obtain ⟨⟨n, rec⟩, ok, -⟩ := h.runs.roots _ _ _ rt
    obtain ⟨_, _, -, rec', -⟩ := a.named
    obtain rfl : t = o'.t := (Hashed.rid.inj (A.eq rec rec')).1
    obtain ⟨k, mk⟩ := honest_storer hG ok kb
    obtain ⟨o₀, v₀, H₀, a₀, e₀, op, s₀, l₀⟩ := each' k mk
    have t₀ : o₀.t = o'.t := (a₀.rid A a e₀).1
    have dp := dp.resolve_left kb
    have := short a₀ e₀ op (fun c => by rw [c] at l₀; simp at l₀; omega) s₀ (a₀.no_write (.inr (by rw [t₀]; omega)))
    omega
  have rooted {k} (u : (w.B.dealt.lookup (o'.x.rid, k)).isSome) : ∃ root, w.B.roots.lookup o'.x.rid = some (o'.t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 u)
    obtain ⟨t₀, root, rt, -⟩ := h.runs.based _ k p hp
    obtain ⟨⟨n, rc₀⟩, -⟩ := h.runs.roots _ _ _ rt
    obtain ⟨_, _, -, rc₁, -⟩ := a.named
    exact ⟨root, (Hashed.rid.inj (A.eq rc₀ rc₁)).1 ▸ rt⟩
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o'.x.rid = some (o'.t, root) := by
    by_cases c : H' ≠ [] ∨ isBatch o'.t
    · exact rooted (dl c)
    obtain ⟨c, kb⟩ := not_or.1 c
    obtain ⟨k, mk⟩ := honest_old hG a.2.2.1
    have z : H.length = 0 := by rw [← len, not_not.1 c]; rfl
    rcases all k (mem_sdiff.2 ⟨by rw [← et, tagging_early kb (by omega)]; exact mem_union_left _ (mem_sdiff.1 mk).1, (mem_sdiff.1 mk).2⟩) with rfl | g
    · exact rooted (e₂ ▸ s.at'.1 ▸ s.known.1 (s.at'.1.symm ▸ et ▸ (mem_sdiff.1 mk).1))
    · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 g
      obtain ⟨o₀, r₀, H₀, a₀, -, k₀, -⟩ := h.records.view v k y (mem_sdiff.1 mk).2 u
      obtain ⟨t₀, e₀, -⟩ := a₀.across A a
      exact rooted (e₀ ▸ a₀.1 ▸ k₀.1 (a₀.1.symm ▸ t₀ ▸ (mem_sdiff.1 mk).1))
  refine ⟨ns, root, rt, ?_⟩
  rcases hp : w.B.base.lookup (o'.x.rid, j) with _ | p
  · refine ⟨fun v' o₀ H₀ _ a₀ e₀ ne op _ => ?_, nofun⟩
    have := (h.runs.dealt _).1 (h.fed A a₀ ne op)
    rw [e₀, hp] at this; cases this
  obtain ⟨o₀, root₀, v₀, H₀, rt₀, -, a₀, e₀, -, -, rest⟩ := h.runs.base _ j p a.2.1 hp
  obtain ⟨op₀, s₀, n₀, mx, br⟩ := rest nf
  obtain ⟨t₀, same⟩ := a₀.rid A a e₀
  obtain rfl : root₀ = root := (Prod.mk.inj (Option.some.inj (rt₀.symm.trans rt))).2
  have unready (b : isBatch o₀.t) (c : H₀ = [] ∨ ∃ e, w.Sent o₀ (e :: H₀)) : p.ready = false := by
    by_contra n
    rw [if_neg (not_not.2 b), if_pos (by simpa using n)] at br
    obtain ⟨r', _, th, -, rd, -⟩ := br
    rw [on_batch b] at rd
    obtain ⟨x₁, x₂, -⟩ := OnBytes.Core.ready_stage (a₀.admits b) (s₀.batch b) rd
    rcases c with rfl | ⟨e, c⟩
    · unfold lockAt at x₁; split_ifs at x₁ <;> simp [flat] at x₁
    · exact x₂ (e.1, e.2.1) (c.batch b)
  by_cases c : H' = []
  · subst c
    obtain rfl : H₀ = [] := by_contra fun ne => ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short a₀ e₀ op₀ ne s₀ n₀)))
    refine ⟨fun v' o₁ H₁ _ a₁ e₁ ne op n₁ => (ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short a₁ e₁ op ne (sent a₁ op ne) n₁)))).elim, fun p' u => ?_⟩
    cases u
    have ei : o'.x.i = o₀.x.i := a.1.trans a₀.1.symm
    by_cases b : isBatch o₀.t
    · have nr := unready b (.inl rfl)
      rw [if_neg (not_not.2 b), if_neg (by simp [nr])] at br
      refine ⟨nr, ?_⟩
      rw [if_neg fun u => u.1 (t₀ ▸ b)]
      obtain ⟨-, -, sh, rg⟩ := same rfl
      have : w.A o' [] = w.A o₀ [] := by
        have ad := a₀.admits b
        rw [on_batch b, on_batch (t₀ ▸ b), ei, ← (rg b).1, ← t₀, show o'.recs = o₀.recs by rw [Origin.recs, Origin.recs, t₀, ei, sh]]
        exact OnBytes.Core.batch_nil ad ei e₀.symm
      rw [this]; exact br.2
    · rw [if_pos b, if_pos rfl] at br
      refine ⟨br.1, ?_⟩
      rw [if_pos ⟨t₀ ▸ b, rfl⟩]
      have := br.2
      unfold Dealt at this ⊢
      rwa [key_nil ei t₀.symm, ei, ← e₀]
  obtain ⟨sf, rfl⟩ := mx _ o' H' au rfl c q₄ (au.no_write (dp.imp_right fun _ => by omega))
  obtain rfl : H' = H₀ := sf.eq_of_length_le (short a₀ rfl op₀ (fun e => c (List.eq_nil_of_suffix_nil (e ▸ sf))) s₀ n₀)
  refine ⟨fun v' o₁ H₁ _ => mx v' o₁ H₁, fun p' u => ?_⟩
  cases u
  rw [if_neg fun u => c u.2]
  by_cases b : isBatch o'.t
  · have nr := unready b (.inr ⟨e, st⟩)
    rw [if_neg (not_not.2 b), if_neg (by simp [nr])] at br
    exact ⟨nr, br.2⟩
  · rw [if_pos b, if_neg c, if_neg fun u => ns u.1] at br
    exact br
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
