import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreHalf
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFrame
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTail
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinHelped.Sealed.OnBytes.Core (lockAt lookup_ne lookup_at lookup_mem gave_cons mem_others)
variable {new : Mades G}
theorem guard_tags {t : Task G} {d} (n : ¬ Trails t d) : guards t ⊆ tagging t d := by
  unfold guards; split_ifs with b
  · rw [tagging_batch b]; exact OnBytes.Core.Both.signers_taggers
  · cases t with
    | keygen ρ => rw [tagging_keygen, everyone_keygen]
    | batch => exact (b rfl).elim
    | reshare => unfold tagging; dsimp only; rw [if_neg fun u => n ⟨rfl, u⟩]
theorem some_honest (hG : G.Ok) {ρ} {S : Finset (Party G)} (sub : S ⊆ G.members ρ) (ne : (G.members ρ).Nonempty) (big : G.threshold ρ ≤ #S ∨ S = G.members ρ) :
    ∃ j, j ∈ S \ G.corrupt := by
  by_contra h
  have a := (hG.2 ρ).2.1
  have b := (hG.2 ρ).2.2.resolve_left ne.ne_empty
  have c := card_le_card (show S ⊆ G.members ρ ∩ G.corrupt from fun x v => mem_inter.2 ⟨sub v, by_contra fun n => h ⟨x, mem_sdiff.2 ⟨v, n⟩⟩⟩)
  have d : G.threshold ρ ≤ #S := big.elim id fun e => e ▸ (le_max_left ..).trans b.2.1
  have := b.1.2; omega
theorem honest_old (hG : G.Ok) {t : Task G} (ok : t.Ok) : ∃ j, j ∈ t.parties \ G.corrupt := some_honest hG ok.1 (ok.2.1.mono ok.1) (.inl (by
  have := ok.2.2.1
  cases t with
  | batch => exact (le_max_left ..).trans this.1
  | keygen => exact (le_max_left ..).trans this
  | reshare => exact this))
theorem honest_storer (hG : G.Ok) {t : Task G} (ok : t.Ok) (kb : ¬ isBatch t) : ∃ j, j ∈ storers t \ G.corrupt := by
  cases t with
  | batch => exact (kb rfl).elim
  | keygen ρ => exact some_honest hG (fun _ => id) ok.2.1 (.inr rfl)
  | reshare S k ρ => exact some_honest hG (fun _ => id) ok.2.2.2.2.2 (.inr rfl)
namespace Both
theorem on_batch (b : isBatch o.t) : w.A o H = batchAt (formOf W) (narrow w.g) (keysOf w.g w.K o.x.i o.ring) o.recs o.t o.x (flat H) :=
  if_pos (by cases e : o.t <;> simp_all [isBatch])
theorem run_keyed (kb : ¬ isBatch o.t) : w.A o H = ((keyRun w.g o (streams w.g w.K o) H).1, (keyRun w.g o (streams w.g w.K o) H).2.1) ∧
    w.wrote o H = (keyRun w.g o (streams w.g w.K o) H).2.2 := by
  have n {β : Type} (x y : β) : (if o.t matches .batch .. then x else y) = y := if_neg (by cases e : o.t <;> simp_all [isBatch])
  exact ⟨n _ _, n _ _⟩
theorem Sent.batch (b : isBatch o.t) (s : w.Sent o H) :
    OnBytes.Core.Sent (formOf W) (narrow w.g) (keysOf w.g w.K o.x.i o.ring) o.recs o.t o.x (flat H) :=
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
  obtain ⟨o₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, br⟩ := h.records.view v j f u
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  rw [if_pos out] at br
  exact br.2.2
/-- An open message is said, and the reply before it passed. -/
theorem Inv.opened (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) (ne : H ≠ []) (op : w.Open j o v H) :
    w.Passed j o H ∧ w.Says o H ∧ w.Spoke v j (w.word o H) := by
  obtain ⟨g, out⟩ := op.resolve_left ne
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o₀, r, H₀, a₀, ps, -, sn, -, -, -, -, -, -, -, -, -, -, -, -, br⟩ := h.records.view v j f u
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  rw [if_pos out] at br
  exact ⟨ps, sn, br.1⟩
/-- Below an open hash lies an open hash at each lower depth. -/
theorem Inv.below (h : w.Inv m) (A : w.s.seen.Apart) {n} (pos : 0 < n) : ∀ (k : ℕ) {v H}, w.At j o v H → H.length = n + k → w.Open j o v H →
    ∃ v' H', w.At j o v' H' ∧ H' <:+ H ∧ H'.length = n ∧ w.Open j o v' H' := by
  intro k
  induction k with
  | zero => exact fun a len op => ⟨_, _, a, List.suffix_refl _, len, op⟩
  | succ k ih =>
    intro v H a len op
    obtain _ | ⟨x, H₀⟩ := H
    · simp at len
    rw [List.length_cons] at len
    obtain ⟨v', H', p₁, p₂, p₃⟩ := ih a.tail.1 (by omega) ((h.opened A a nofun op).1 _ _ rfl).2.2.2.1
    exact ⟨v', H', p₁, p₂.trans (List.suffix_cons ..), p₃⟩
/-- Two open messages of one party at one depth of a key run are equal. -/
theorem Inv.twin (h : w.Inv m) (A : w.s.seen.Apart) {o' v' H'} (a : w.At j o v H) (a' : w.At j o' v' H') (e : o'.x.rid = o.x.rid) (kb : ¬ isBatch o.t)
    (ne : H ≠ []) (len : H'.length = H.length) (op : w.Open j o v H) (op' : w.Open j o' v' H') (lt : H.length + 1 < writeK o.t) :
    o' = o ∧ gist o.t H' = gist o.t H ∧ w.word o' H' = w.word o H := by
  have ne' : H' ≠ [] := fun c => ne (List.eq_nil_of_length_eq_zero (by rw [← len, c]; rfl))
  have et := (a'.rid A a e).1
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (h.fed A a ne op))
  obtain ⟨o₀, root₀, v₀, H₀, -, -, a₀, e₀, -, -, rest⟩ := h.runs.base _ j p hp
  obtain ⟨-, -, -, mx, br⟩ := rest (Option.eq_none_iff_forall_ne_some.2 fun κ u =>
    let ⟨_, a₁, b, e₁, _⟩ := h.records.failed _ _ κ u; kb ((a₁.rid A a e₁).1 ▸ b))
  obtain ⟨s₁, rfl⟩ := mx v o H a rfl ne op (a.no_write (.inr lt.ne))
  obtain ⟨s₂, rfl⟩ := mx v' o' H' a' e ne' op' (a'.no_write (.inr (by rw [len, et]; exact lt.ne)))
  rw [if_pos kb] at br
  have nr (c : p.ready = true) : False := by rw [br.1.1] at c; cases c
  have g : gist o'.t H' = gist o'.t H := (List.suffix_of_suffix_length_le (s₂.resolve_right fun c => nr c.1) (s₁.resolve_right fun c => nr c.1)
    (by rw [gist_length, gist_length, len])).eq_of_length (by rw [gist_length, gist_length, len])
  refine ⟨rfl, g, ?_⟩
  rw [Both.word, Both.word, (word_key kb).1, (word_key kb).1]
  exact (Core.Says.sent kb (h.opened A a' ne' op').2.1).same (Core.Says.sent kb (h.opened A a ne op).2.1) a.2.2.1 a.mem g
/-- What a party has said on two hashes of one depth in a key run. -/
theorem Inv.echoed (h : w.Inv m) (A : w.s.seen.Apart) {k o' v' H' b b'} (a : w.At j o v H) (a' : w.At i o' v' H') (e : o'.x.rid = o.x.rid) (kb : ¬ isBatch o.t)
    (ne : H ≠ []) (len : H'.length = H.length) (lt : H.length + 1 < writeK o.t) (s : w.Spoke v k b) (s' : w.Spoke v' k b') : b' = b := by
  rcases h.tags.true _ _ _ s with ⟨o₁, H₁, a₁, op₁, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, bg, -, ld, -⟩
  swap; · exact (a.ne_led A bg.seen ld).elim
  rcases h.tags.true _ _ _ s' with ⟨o₂, H₂, a₂, op₂, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, bg, -, ld, -⟩
  swap; · exact (a'.ne_led A bg.seen ld).elim
  obtain ⟨t₁, r₁, -, -, l₁, -⟩ := a₁.across A a
  obtain ⟨-, r₂, -, -, l₂, -⟩ := a₂.across A a'
  exact (h.twin A a₁ a₂ (by rw [r₁, r₂, e]) (t₁ ▸ kb) (fun c => ne (List.eq_nil_of_length_eq_zero (by rw [← l₁, c]; rfl))) (by omega) op₁ op₂
    (by rw [t₁, l₁]; exact lt)).2.2
/-- Two replies from round 6 of a resharing on that pass after the same bare replies have one bare form. -/
theorem Inv.bare (hG : G.Ok) (h : w.Inv m) (A : w.s.seen.Apart) {e e' v' H'} (a : w.At j o v (e :: H)) (a' : w.At j o v' (e' :: H')) (ps : w.Passed j o (e :: H))
    (ps' : w.Passed j o (e' :: H')) (s : w.Sent o (e :: H)) (s' : w.Sent o (e' :: H')) (g : gist o.t H' = gist o.t H) (tr : Trails o.t (H.length + 2))
    (hi : H.length < 7) : gist o.t (e' :: H') = gist o.t (e :: H) := by
  have len : H'.length = H.length := by rw [← gist_length (t := o.t), g, gist_length]
  have kb := not_batch tr.1; have lo := tr.2
  have nd := s.stays a.2.2.1 a.mem (by rw [List.length_cons]; omega)
  have wk : writeK o.t = 8 := by obtain ⟨t, _⟩ := o; cases t <;> first | rfl | exact Bool.noConfusion tr.1
  have st : o.t.receivers = storers o.t := by obtain ⟨t, _⟩ := o; cases t <;> first | rfl | exact Bool.noConfusion tr.1
  obtain ⟨-, -, q₃, -, q₅⟩ := ps _ _ rfl
  obtain ⟨-, -, q₃', -, q₅'⟩ := ps' _ _ rfl
  obtain ⟨p₁, p₂⟩ := q₅ _ (q₃.listing a.2.2.1 a.mem tr.1 nd (by omega) hi).1
  obtain ⟨p₁', p₂'⟩ := q₅' _ (q₃'.listing a.2.2.1 a.mem tr.1 nd (by omega) (by omega)).1
  rw [gist_cons, gist_cons, len, if_pos tr, if_pos tr, g,
    pared_eq hG a.2.2.1 a.mem rfl a.mem (s.goes kb) (s'.goes kb) len tr fun k mk => ?_]
  by_cases c : k = j
  · subst c; exact (p₁ rfl).trans ((congrArg (·.entry k) (q₃'.same q₃ a.2.2.1 a.mem g)).symm.trans (p₁' rfl).symm)
  have mk' := mem_erase.2 ⟨c, st ▸ (mem_sdiff.1 mk).1⟩
  rcases h.tags.said _ _ _ _ _ (p₂ k mk' (mem_sdiff.1 mk).2) with ⟨b, sb, eb⟩ | ⟨o₁, x, a₁, -⟩
  swap; · have := (a₁.across A a.tail.1).2.2.2.2.1; simp at this; omega
  rcases h.tags.said _ _ _ _ _ (p₂' k mk' (mem_sdiff.1 mk).2) with ⟨b', sb', eb'⟩ | ⟨o₁, x, a₁, -⟩
  swap; · have := (a₁.across A a'.tail.1).2.2.2.2.1; simp at this; omega
  cases h.echoed A a.tail.1 a'.tail.1 rfl kb (fun c => by rw [c] at lo; simp at lo) len (by omega) sb sb'
  rw [OnBytes.Core.back_said] at eb eb'
  exact eb.trans eb'.symm
variable (h : w.Inv m) (A : w.s.seen.Apart) (s : w.Sending i o v r H f new)
  (all : ∀ k ∈ tagging o.t (H.length + 2) \ G.corrupt, k = i ∨ w.B.Gave .view v k)
include h A s all
/-- Before i sends, no open hash of the session lies as deep as v. -/
theorem Inv.shallow {j o' v' H'} (a : w.At j o' v' H') (e : o'.x.rid = o.x.rid) (op : w.Open j o' v' H') (ne : H' ≠ [])
    (nt : ¬ Trails o.t (H.length + 2)) : H'.length ≤ H.length := by
  obtain ⟨g, hg, ln⟩ := s.good
  have et : o'.t = o.t := (a.rid A s.at' e).1
  by_contra c
  obtain ⟨v₁, H₁, a₁, -, l₁, op₁⟩ := h.below A (n := H.length + 1) (by omega) (H'.length - (H.length + 1)) a (by omega) op
  have ne₁ : H₁ ≠ [] := fun c => by rw [c] at l₁; simp at l₁
  have mem : g ∈ tagging o.t (H.length + 2) \ G.corrupt := mem_sdiff.2 ⟨guard_tags nt (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  have gave {k} (u : k ∈ tagging o.t (H.length + 2) \ G.corrupt) : w.B.Gave .view v₁ k := op₁.gave ne₁ (by rw [et, l₁]; exact u)
  obtain ⟨o₃, H₃, a₃, -, e₃, l₃, -⟩ := h.gave_at A a₁ (gave mem)
  rcases all g mem with rfl | u
  · have := (s.top ln).2 v₁ o₃ H₃ (gave mem) a₃ (e₃.trans e); omega
  · obtain ⟨o₂, H₂, a₂, -, e₂, l₂, -⟩ := h.gave_at A s.at' u
    cases h.records.line g v o₂ H₂ v₁ o₃ H₃ (e₂ ▸ ln) u (gave mem) a₂ a₃ (by rw [e₃, e₂, e]) (by rw [l₃, l₁, l₂]; rfl)
    exact s.fresh (gave (mem_sdiff.2 ⟨s.mem, s.at'.2.1⟩))
omit all in
/-- No message on v is open before i has sent. -/
theorem Inv.unsaid {j o' H'} (a : w.At j o' v H') : w.B.said.lookup (v, j) = none := Option.eq_none_iff_forall_ne_some.2 fun y u => by
  rcases h.tags.true v j y u with ⟨o₀, H₀, a₀, op, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨e₁, -, -, -, len, -⟩ := a₀.across A s.at'
    exact s.fresh (op.gave (fun c => by rw [c] at len; cases len) (by rw [e₁, len]; exact mem_sdiff.2 ⟨s.mem, s.at'.2.1⟩))
  · exact a.ne_led A b₀.seen ld
/-- The runs of the game stand at the hash before v. -/
theorem Inv.tip (hG : G.Ok) {j o' e H'} (a : w.At j o' v (e :: H')) (ps : w.Passed j o' (e :: H')) (kn : w.Known o') :
    w.Tip j o' v e H' := by
  obtain ⟨et, e₂, -, -, len, -⟩ := a.across A s.at'
  replace len : H'.length = H.length := by simpa using len
  obtain ⟨au, -, -⟩ := a.tail
  obtain ⟨q₁, -, q₃, q₄, -⟩ := id ps _ _ rfl
  have dl (c : H' ≠ [] ∨ isBatch o'.t) : (w.B.dealt.lookup (o'.x.rid, j)).isSome :=
    c.elim (fun c => h.fed A au c q₄) fun c => a.1 ▸ kn.1 (everyone_batch c ▸ a.mem)
  refine ⟨h.unsaid A s a, fun u => ?_, dl, fun nf st nw => ?_⟩
  · obtain ⟨κ, u⟩ := Option.isSome_iff_exists.1 u
    obtain ⟨o₀, a₀, b₀, r₀, -, wf⟩ := h.records.failed _ j κ u
    have t₀ : o₀.t = o'.t := (a₀.rid A a r₀).1
    have b : isBatch o.t := et ▸ t₀ ▸ b₀
    refine ⟨t₀ ▸ b₀, ?_⟩
    obtain ⟨g, hg, ln⟩ := s.good
    have sg : g ∈ o.t.signers := by have := (mem_sdiff.1 hg).1; rwa [guards, if_pos b] at this
    obtain ⟨y, u, -⟩ := wf g (mem_sdiff.2 ⟨by rw [t₀, et]; exact OnBytes.signers_sub sg, (mem_sdiff.1 hg).2⟩)
    rcases all g (mem_sdiff.2 ⟨guard_tags (fun u => not_batch u.1 b) (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩) with rfl | gv
    · exact ((s.top ln).1 (by rw [Books.Gave, ← e₂, show List.lookup _ _ = _ from u]; rfl)).elim
    obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A a gv
    obtain ⟨o₂, v₂, H₂, a₂, b₂, r₂, -, s₂, p₂, c₂, -, -, -, bd, -⟩ := h.records.fail _ g y u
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
  by_cases tr : Trails o'.t (H'.length + 2)
  · have kb := not_batch tr.1; have lo := tr.2
    have c : H' ≠ [] := fun c => by rw [c] at lo; simp at lo
    have wk : writeK o'.t = 8 := by obtain ⟨t, _⟩ := o'; cases t <;> first | rfl | exact Bool.noConfusion tr.1
    replace dp := dp.resolve_left kb
    have nd := st.stays a.2.2.1 a.mem (by rw [List.length_cons]; omega)
    have mj : j ∈ storers o'.t := by_contra fun u => nd ((departs_iff kb a.mem).2 (a.1 ▸ u))
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (dl (.inl c)))
    obtain ⟨o₀, root, v₀, H₀, rt, -, a₀, -, -, -, rest⟩ := h.runs.base _ j p hp
    obtain ⟨op₀, s₀, n₀, mx, br⟩ := rest nf
    obtain ⟨sf, rfl⟩ := mx _ o' H' au rfl c q₄ (au.no_write (.inr (by omega)))
    rw [if_pos kb] at br
    have nr (u : p.ready = true) : False := by rw [br.1.1] at u; cases u
    replace sf := sf.resolve_right fun u => nr u.1
    have ge := gist_le sf
    have c₀ : H₀ ≠ [] := fun u => by rw [u] at ge; simp at ge; exact c ge
    rw [if_neg c₀] at br
    by_cases lt : H₀.length ≤ H'.length
    · have eg := gist_eq sf lt
      have ns : o'.x.rid ∉ w.B.stored := fun u => by
        obtain ⟨t, root', rt', -, each'⟩ := h.stores.began _ u
        cases rt.symm.trans rt'
        obtain ⟨o₁, v₁, H₁, a₁, e₁, op₁, -, l₁⟩ := each' j (mem_sdiff.2 ⟨mj, a.2.1⟩)
        have t₁ := (a₁.rid A a e₁).1
        have := gist_le ((mx v₁ o₁ H₁ a₁ e₁ (fun u => by rw [u] at l₁; simp at l₁; omega) op₁ (a₁.no_write (.inr (by rw [t₁]; omega)))).1.resolve_right fun u => nr u.1)
        omega
      refine .inr ⟨ns, root, rt, fun v' o₁ H₁ _ a₁ e₁ n₁ p₁ d₁ => (mx v' o₁ H₁ a₁ e₁ n₁ p₁ d₁).imp_left fun u => eg ▸ u.resolve_right fun u => nr u.1, fun p' u => ?_⟩
      cases hp.symm.trans u
      rw [if_neg kb, if_neg c, eg]
      exact ⟨⟨br.1.1, fun _ => br.1.2.congr eg⟩, .inr ((if_neg (fun u => ns u.1)).mp br.2 |>.resolve_left fun u => nd (a.1.symm ▸ u.1))⟩
    obtain ⟨v₁, H₁, a₁, sf₁, l₁, op₁⟩ := h.below A (n := H'.length + 1) (by omega) (H₀.length - (H'.length + 1)) a₀ (by omega) op₀
    obtain _ | ⟨e₁, H₂⟩ := H₁
    · simp at l₁
    obtain ⟨ps₁, sn₁, sp₁⟩ := h.opened A a₁ nofun op₁
    replace sn₁ := Core.Says.sent kb sn₁
    have l₂ : H₂.length = H'.length := by simpa using l₁
    have g₂ : gist o'.t H₂ = gist o'.t H' := (List.suffix_of_suffix_length_le (gist_suffix ((List.suffix_cons ..).trans sf₁)) sf
      (by rw [gist_length, gist_length, l₂])).eq_of_length (by rw [gist_length, gist_length, l₂])
    have eg := h.bare hG A a a₁ ps ps₁ st sn₁ g₂ tr (by omega)
    have em : w.msg o' (e₁ :: H₂) = w.msg o' (e :: H') := sn₁.same st a.2.2.1 a.mem eg
    have d₁ := a₁.no_write (H' := e₁ :: H₂) (.inr (by rw [List.length_cons]; omega))
    refine .inl ⟨tr, (br.1.2 _ _).2 ⟨tr, _, gist_suffix sf₁, by rw [gist_length, l₁]; rfl, by rw [eg]; exact ((st.gist a.2.2.1 a.mem).2.1).symm⟩, ?_, ⟨p, ?_⟩,
      v₁, _, fun u => ?_, a₁, nofun, op₁, d₁, eg ▸ List.suffix_refl _⟩
    · rcases h.tags.true _ _ _ sp₁ with ⟨o₃, H₃, a₃, -, -, -, tg⟩ | ⟨_, _, _, _, _, _, _, _, bg, -, ld, -⟩
      swap; · exact (a₁.ne_led A bg.seen ld).elim
      obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a₁ a₃
      obtain ⟨root', rt', tg⟩ := tg nf (by
        rw [(word_key kb).2, (sn₁.listing a.2.2.1 a.mem tr.1 nd (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)).2.1]; exact mj) d₁
      exact ⟨root', rt', by rwa [eg, Both.word, (word_key kb).1, show msgAt _ _ _ _ _ = _ from em] at tg⟩
    · have ld {mm : Memory G} (u : Copy w.z (firstOf root o'.x.rid) p mm) (q : (mm.phases 0).isSome) : ∃ c, w.B.base.lookup (o'.x.rid, j) = some p ∧ p.load = some c := by
        unfold Copy at u
        split at u
        · rename_i e _; rw [e] at q; cases q
        · obtain ⟨c, mc, -⟩ := u; exact ⟨c, hp, mc⟩
        · exact u.elim
      have late {P} (u : w.Sent o' P) (q : 2 ≤ P.length) : ((w.A o' P).2.phases 0).isSome := by
        rw [(run_keyed kb).1]; exact (Goes.stage kb a.2.2.1 a.mem (u.goes kb)).1.2 (by
          obtain ⟨t, _⟩ := o'; cases t <;> first | exact Bool.noConfusion tr.1 | (simp only [lockK]; omega))
      have := br.2
      split_ifs at this
      · obtain ⟨r', v', y, w₁, -, -, cp⟩ := this
        exact ld cp (late ((sent_key kb).2 (key_wrote kb a.2.2.1 a.mem ((run_keyed kb).2.symm.trans w₁)).1) (by rw [List.length_cons, gist_length]; omega))
      · exact ld (this.resolve_left fun u => nd (a.1.symm ▸ u.1)) (late (s₀.gist a.2.2.1 a.mem).1 (by rw [gist_length]; omega))
    · subst u
      have := h.unsaid A s a
      rw [show w.B.said.lookup _ = _ from sp₁] at this; cases this
  refine .inr ?_
  have short {j₀ o₀ v₀ H₀} (a₀ : w.At j₀ o₀ v₀ H₀) (e₀ : o₀.x.rid = o'.x.rid) (op : w.Open j₀ o₀ v₀ H₀) (ne : H₀ ≠ []) :
      H₀.length ≤ H'.length := len ▸ h.shallow A s all a₀ (e₀.trans e₂) op ne (by rwa [← et, ← len])
  have ns : o'.x.rid ∉ w.B.stored := fun c => by
    obtain ⟨t, root, rt, kb, each'⟩ := h.stores.began _ c
    obtain ⟨⟨n, rec⟩, ok, -⟩ := h.runs.roots _ _ _ rt
    obtain ⟨_, _, -, rec', -⟩ := a.named
    obtain rfl : t = o'.t := (Hashed.rid.inj (A.eq rec rec')).1
    obtain ⟨k, mk⟩ := honest_storer hG ok kb
    obtain ⟨o₀, v₀, H₀, a₀, e₀, op, -, l₀⟩ := each' k mk
    have dp := dp.resolve_left kb
    have := short a₀ e₀ op (fun c => by rw [c] at l₀; simp at l₀; omega)
    omega
  have rooted {k} (u : (w.B.dealt.lookup (o'.x.rid, k)).isSome) : ∃ root, w.B.roots.lookup o'.x.rid = some (o'.t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 u)
    obtain ⟨o₀, root, v₀, H₀, rt, -, a₀, e₀, -⟩ := h.runs.base _ k p hp
    exact ⟨root, (a₀.rid A a e₀).1 ▸ rt⟩
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o'.x.rid = some (o'.t, root) := by
    by_cases c : H' ≠ [] ∨ isBatch o'.t
    · exact rooted (dl c)
    obtain ⟨c, kb⟩ := not_or.1 c
    obtain ⟨k, mk⟩ := honest_old hG a.2.2.1
    have z : H.length = 0 := by rw [← len, not_not.1 c]; rfl
    rcases all k (mem_sdiff.2 ⟨by rw [← et, tagging_early kb (by omega)]; exact mem_union_left _ (mem_sdiff.1 mk).1, (mem_sdiff.1 mk).2⟩) with rfl | g
    · exact rooted (e₂ ▸ s.at'.1 ▸ s.known.1 (s.at'.1.symm ▸ et ▸ (mem_sdiff.1 mk).1))
    · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 g
      obtain ⟨o₀, r₀, H₀, a₀, -, k₀, -⟩ := h.records.view v k y u
      obtain ⟨t₀, e₀, -⟩ := a₀.across A a
      exact rooted (e₀ ▸ a₀.1 ▸ k₀.1 (a₀.1.symm ▸ t₀ ▸ (mem_sdiff.1 mk).1))
  refine ⟨ns, root, rt, ?_⟩
  rcases hp : w.B.base.lookup (o'.x.rid, j) with _ | p
  · refine ⟨fun v' o₀ H₀ _ a₀ e₀ ne op _ => ?_, nofun⟩
    have := (h.runs.dealt _).1 (h.fed A a₀ ne op)
    rw [e₀, hp] at this; cases this
  obtain ⟨o₀, root₀, v₀, H₀, rt₀, -, a₀, e₀, -, -, rest⟩ := h.runs.base _ j p hp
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
    obtain rfl : H₀ = [] := by_contra fun ne => ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short a₀ e₀ op₀ ne)))
    refine ⟨fun v' o₁ H₁ _ a₁ e₁ ne op n₁ => (ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short a₁ e₁ op ne)))).elim, fun p' u => ?_⟩
    cases u
    have ei : o'.x.i = o₀.x.i := a.1.trans a₀.1.symm
    by_cases b : isBatch o₀.t
    · have nr := unready b (.inl rfl)
      rw [if_neg (not_not.2 b), if_neg (by simp [nr])] at br
      refine ⟨⟨nr, fun u => (u (t₀ ▸ b)).elim⟩, ?_⟩
      rw [if_pos (t₀ ▸ b)]
      obtain ⟨-, -, sh, rg⟩ := same rfl
      have : w.A o' [] = w.A o₀ [] := by
        have ad := a₀.admits b
        rw [on_batch b, on_batch (t₀ ▸ b), ei, ← (rg b).1, ← t₀, show o'.recs = o₀.recs by rw [Origin.recs, Origin.recs, t₀, ei, sh]]
        exact OnBytes.Core.batch_nil ad ei e₀.symm
      rw [this, show lined w.g w.K o' = lined w.g w.K o₀ by rw [lined, lined, ei, ← (rg b).1, e₀], ← t₀]; exact br.2
    · rw [if_pos b, if_pos rfl] at br
      refine ⟨⟨br.1.1, fun _ => kept_nil.2 (e₀ ▸ kept_nil.1 br.1.2)⟩, ?_⟩
      rw [if_neg (t₀ ▸ b), if_pos rfl]
      have := br.2
      unfold Dealt at this ⊢
      rwa [key_nil ei t₀.symm, ei, ← e₀]
  obtain ⟨sf, rfl⟩ := mx _ o' H' au rfl c q₄ (au.no_write (dp.imp_right fun _ => by omega))
  replace sf : H' <:+ H₀ := (suffix_of_gist · fun u => tr (trails_mono u (by omega))) <| sf.resolve_right fun ⟨c₁, c₂⟩ => by
    by_cases b : isBatch o'.t
    swap; · rw [if_pos b] at br; rw [br.1.1] at c₁; cases c₁
    rw [if_neg (not_not.2 b), if_pos c₁] at br
    obtain ⟨r', _, th, -, rd, -⟩ := br
    rw [on_batch b] at rd
    obtain ⟨e', H₂, rfl⟩ := List.exists_cons_of_ne_nil c
    obtain rfl : H₂ = H₀ := c₂
    exact (OnBytes.Core.ready_stage (a₀.admits b) (s₀.batch b) rd).2.1 (e'.1, e'.2.1) (q₃.batch b)
  obtain rfl : H' = H₀ := sf.eq_of_length_le (short a₀ rfl op₀ fun e => c (List.eq_nil_of_suffix_nil (e ▸ sf)))
  have nr : p.ready = false := by
    by_cases b : isBatch o'.t
    exacts [unready b (.inr ⟨e, st⟩), by rw [if_pos b] at br; exact br.1.1]
  refine ⟨fun v' o₁ H₁ _ a₁ e₁ n₁ p₁ d₁ => (mx v' o₁ H₁ a₁ e₁ n₁ p₁ d₁).imp_left (·.resolve_right fun u => by rw [nr] at u; cases u.1), fun p' u => ?_⟩
  cases u
  by_cases b : isBatch o'.t
  · rw [if_neg (not_not.2 b), if_neg (by simp [nr])] at br
    rw [if_pos b]; exact ⟨⟨nr, fun u => (u b).elim⟩, br.2⟩
  · rw [if_pos b, if_neg c, if_neg fun u => ns u.1] at br
    rw [if_neg b, if_neg c]; exact ⟨⟨nr, fun _ => br.1.2⟩, br.2⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
