import Refine.MoulinSealed.Statement.Join
import Refine.MoulinSealed.Proof.Model
import Refine.MoulinSealed.Proof.Layer
import Refine.MoulinSealed.Proof.Wrap
/-! # The join follows from the claims on both sides -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {P V : Type} {I : prepare.Program P}
  {a : Proc G} {s : sealed.party.Prepare P} {L H : List (Party G)} (D : Sealed.Form G V) (l : Sessions.Shares G)

theorem Among.tail {p : prepare.Prepare P} (h : Among R i keys p L H) (t : Octets) : Among R i keys (onChannel p { p.early.ch with tail := t }) L H :=
  ⟨⟨h.seated.rising, h.seated.few, h.seated.old, h.seated.new, h.seated.number, h.seated.me, h.seated.keys⟩, h.batch, h.holders, h.rising, h.plain, h.holds⟩
theorem Among.tagging {p : prepare.Prepare P} (h : Among R i keys p L H) : tagging p.early.ch L [] = L.toFinset := by
  rw [MoulinSealed.tagging, if_neg fun u => h.batch u.1, List.append_nil]
theorem Among.ne {p : prepare.Prepare P} (h : Among R i keys p L H) : L ≠ [] := fun e => by simpa [e] using h.seated.me
theorem Mirrors.reply (M : Mirrors R i keys a s L H) (armed r handed tags sum list) :
    a.take i D l armed (.reply r handed tags sum list) = a.reply i D l r handed tags sum list := by
  simp only [Proc.take, M.live, M.waits, not_true_eq_false, if_false, if_true]
theorem only_flat {t : Finset (Party G)} (e : L.toFinset = t) (list : Party G → Dig) :
    (L.flatMap fun j => List.ofFn (Sealed.only t list j)) = L.flatMap fun j => List.ofFn (list j) :=
  List.flatMap_congr fun j hj => by rw [Sealed.only, if_pos (e ▸ List.mem_toFinset.2 hj)]
theorem reply_eq (a : Proc G) (r handed tags sum list) : let y := innerStep R i keys hedge D l a r handed tags list; let b := nextProc R i keys hedge D l a r handed tags list
    R.runs i keys hedge (a.reply i D l r handed tags sum list) =
      if list i ≠ R.asks i keys hedge (.hash (.part handed tags sum)) ∨ sum ≠ dueAt R i keys a ∨ r.request.1 ≠ [] then some (.nothing, { a with live := false }) else
      match y.1.1 with
      | .sent m => let last := i ∉ a.t.signers ∧ commits y.2
        some (.sealed (R.asks i keys hedge (.close .view b.th (taggers b.t b.depth) last (b.bytes i D m (R.asks i keys hedge (.seeds a.source a.first)) y.1.2))),
          { b with live := ¬ last })
      | .complaint j => some (.complaint j, { b with live := false })
      | _ => some (.nothing, if ready y.2 then b else { b with live := false }) := (model_claim R i keys hedge D l a).replies r handed tags sum list
/-- What a reply that passes gives to the claims on the wrapper and on the inner round. -/
theorem Hands.parts {incoming r handed tags sum list q} (h : Hands R i keys hedge I s incoming r handed tags sum list q) (hl : R.listed = L) (ne : L ≠ []) :
    ∃ inner cut, ∃ tail : Octets, Tested R i keys hedge sum (bytes incoming.val) (.inr (inner, bytes tail.val)) ∧ Cuts incoming cut inner ∧ tail.val ≠ [] ∧
      prepare.Prepare.round (X := R.X.ext) I (onChannel s.inner { s.inner.early.ch with tail := tail }) cut = .ok q ∧ ∀ (v : Array U8 64#usize) t, L.toFinset = t →
        R.X.hashOf "view" [bytes v.val, (unframe (bytes cut.val)).1, bytes tail.val] = R.asks i keys hedge (.hash (.view (digest v) r (Sealed.only t list))) := by
  obtain ⟨inner, cut, tail, W, c, C, ht, e⟩ := h.inner
  have T := Tested.long (i := i) (keys := keys) (hedge := hedge) W rfl
  rw [if_neg (not_not.2 h.own), if_neg (by simp), ← ht] at T
  have ec : bytes cut.val = inner := by rw [C, bytes_take, W.whole, List.append_assoc, List.take_left]
  refine ⟨inner, cut, tail, T, C, fun z => ?_, e, fun v t et => by rw [asks_view, digest_bytes, c, ec, ht, hl, only_flat et]⟩
  have := congrArg List.length ht
  rw [z, flat_length, hl] at this
  rw [bytes_nil, List.length_nil] at this
  exact ne (List.length_eq_zero_iff.1 (by omega))

/-- Before the first reply the inner batch discloses nothing. -/
theorem Begins.silent (S : Begins R i keys a s L H) : letI := R.X.ext; prepare.Prepare.disclose I s.inner = .ok none := by
  have e := S.early; have r := S.round
  unfold prepare.Prepare.disclose prepare.Prepare.is_early
  have lt : s.inner.early.ch.round < 2#usize := by
    show s.inner.early.ch.round.val < (2#usize : Usize).val
    rw [r]; decide
  cases h : s.inner.stage <;> simp_all

theorem join_claim (C : LayerClaim R i keys hedge) (B : BatchClaim R i keys hedge I) (N : InnerClaim R i keys hedge I) : JoinClaim R i keys hedge I D l where
  begins armed a s L H incoming nonces list m p' S hl hn h hr := by
    obtain ⟨inner, cut, tail, T, c, ne, e, hash⟩ := h.parts hl S.among.ne
    obtain ⟨x, hx⟩ : ∃ x, s.inner.stage = .Early x := by have := S.early; split at this <;> simp_all
    obtain ⟨-, two, view⟩ := N.opens (onChannel s.inner { s.inner.early.ch with tail := tail }) x cut _ p' hx S.round ne e
    have A := (N.seats _ cut _ p' L H (S.among.tail tail) e).1
    replace A : Among R i keys p' L H := by simpa only [after, onChannel, hx, Bool.false_eq_true, if_false] using A
    unfold Reading.runs Proc.take Proc.begin
    simp only [S.live, S.fresh.1, not_true_eq_false, if_false, if_true]
    rw [value_bind, value_want, value_ite, if_neg (by simp [hn]; exact h.own)]
    simp only [value_bind, value_want, value_pure]
    refine ⟨_, _, rfl, fun z => by split <;> nofun, rfl, spec_mono (B.passes s L [] _ incoming cut inner tail _ L [] S.sound S.among.seated (by simpa using hl) S.due T c e
      fun m' _ u => by dsimp only at u; omega) ?_⟩
    rintro x ⟨h₁, out, h₂, h₃, h₄⟩
    rw [Leaves, if_neg (by dsimp only; omega)] at h₃
    refine ⟨by rw [h₂, vec_ext h₃.1], fun u w => ?_⟩
    have d : ∀ b : Proc G, b.memory.batch.isSome → b.past = a.past → b.depth = 1 := fun b u v => by rw [Proc.depth, if_pos u, v, S.fresh.2]; rfl
    have d₁ := d _ u rfl
    refine ⟨h₁ ▸ A, by rw [d₁, taggers, if_neg (by omega)]; exact S.parties, d₁.ge, ?_, h₁ ▸ hr, by rw [d₁, h₁]; exact two, ?_, rfl, w, h₄⟩
    · rw [h₁, view]; exact (hr ▸ hash _ _ S.parties).symm
    · rw [dueAt, if_pos d₁, h₃.2]; exact S.due.spent
  drops armed a s L H incoming nonces list S hl bad := by
    have model := (model_claim R i keys hedge D l a).begins nonces list
    dsimp only at model
    rw [if_pos (bad.imp (·.2) (·.1))] at model
    refine ⟨by simpa only [Proc.take, S.live, S.fresh.1, not_true_eq_false, if_false, if_true] using model, ?_⟩
    rcases bad with ⟨⟨inner, W⟩, bad⟩ | ⟨-, e, p', h⟩
    · have T := Tested.long (i := i) (keys := keys) (hedge := hedge) (due := none) W rfl
      rw [if_pos bad] at T
      exact spec_mono (N.refused s L H _ incoming _ S.among hl S.due S.sound T (.inl rfl)) fun x h => ⟨⟨_, h.1⟩, h.2⟩
    · obtain ⟨inner, cut, tail, T, c, ne, q, -⟩ := h.parts hl S.among.ne
      exact spec_mono (B.passes s L [] _ incoming cut inner tail _ L [] S.sound S.among.seated (by simpa using hl) S.due T c q (by simp))
        fun x ⟨h₁, h₂, _, h₃⟩ => ⟨⟨_, h₂⟩, h₃, h₁ ▸ N.ends _ _ _ q nofun⟩
  refuses armed a s L H incoming inner r handed tags sum list M hl W same bad := by
    have T := Tested.long (i := i) (keys := keys) (hedge := hedge) W same
    refine ⟨by rw [M.reply]; exact ((model_claim R i keys hedge D l a).replies r handed tags sum list).trans (if_pos (by tauto)), ?_⟩
    refine spec_mono (N.refused s L H _ incoming _ M.among hl M.due M.sound T (.inl ?_)) fun x h => ⟨⟨_, h.1⟩, h.2⟩
    split_ifs <;> first | rfl | tauto
  seals armed a s L H incoming r handed tags list q m u := by
    intro y b last M hl h req sent hm eq some tg
    obtain ⟨inner, cut, tail, T, c, ne, e, hash⟩ := h.parts hl M.among.ne
    obtain ⟨z, p'⟩ := q
    dsimp only at hm; subst hm
    have bg := M.begun; have rd := M.round
    obtain ⟨view, round, sid, -⟩ := N.moves (onChannel s.inner { s.inner.early.ch with tail := tail }) cut _ p' (by show s.inner.early.ch.round.val ≠ 1; omega) ne e
    have A : Among R i keys p' (after s.inner L H) H := (N.seats _ cut _ p' L H (M.among.tail tail) e).1
    have th : b.th = digest p'.early.ch.view := by rw [view]; exact (M.th ▸ hash _ _ M.tagging).symm
    have dp : b.depth = a.depth + 1 := by
      have : a.memory.batch.isSome := by_contra fun n => by rw [Proc.depth, if_neg n] at bg; omega
      rw [Proc.depth, Proc.depth, if_pos this, if_pos (show b.memory.batch.isSome from some)]; rfl
    have rd' : p'.early.ch.round.val = b.depth + 1 := by rw [round, dp]; exact congrArg (· + 1) rd
    have fits : 48 + m.val.length ≤ 2 ^ 25 := by
      have := congrArg List.length eq
      rw [bytes_length, Proc.bytes, List.length_ofFn] at this
      exact this ▸ D.wire.fits ..
    have model := reply_eq (R := R) (i := i) (keys := keys) (hedge := hedge) D l a r handed tags (dueAt R i keys a) list
    dsimp only at model
    rw [if_neg (by simp [req]; exact h.own), sent, ← M.reply D l armed] at model
    have three : 3 ≤ p'.early.ch.round.val := by omega
    have due : dueAt R i keys b = .some (R.due i keys (digest p'.early.ch.view) (tagging p'.early.ch (after s.inner L H) [])) := by
      rw [dueAt, if_neg (by omega), A.tagging, tg, th]
    refine spec_mono (B.passes s L [] _ incoming cut inner tail _ (after s.inner L H) [] M.sound M.among.seated (by simpa using hl) M.due T c e fun m' h => ?_)
      fun x ⟨h₁, h₂⟩ => ?_
    · obtain rfl : m' = m := by dsimp only at h; split at h <;> simp_all
      exact fun _ => ⟨A.seated, fits⟩
    by_cases k : last
    · have gone := N.ends _ _ _ e (by simp [k])
      simp only [if_pos k] at h₂ ⊢
      obtain ⟨out, e', h, f⟩ := h₂
      rw [Leaves, if_pos three] at h
      exact ⟨_, out, model, e', by rw [h.1, A.tagging, tg, ← th, eq]; exact congrArg (fun c => closedBytes (R.asks i keys hedge (.close .view b.th _ c _))) (decide_eq_true k).symm, f, h₁ ▸ gone⟩
    · simp only [if_neg k] at h₂ ⊢
      obtain ⟨out, e', h, f⟩ := h₂
      rw [Leaves, if_pos three] at h
      exact ⟨_, out, model, e', by rw [h.1, A.tagging, tg, ← th, eq]; exact congrArg (fun c => closedBytes (R.asks i keys hedge (.close .view b.th _ c _))) (decide_eq_false k).symm, fun w =>
        ⟨h₁ ▸ A, tg, by omega, h₁ ▸ th, by rw [h₁, sid]; exact M.rid, h₁ ▸ rd', due ▸ h.2.1, M.live, w, f⟩⟩
  aborts armed a s L H incoming r handed tags list e p' := by
    intro y M hl h bad
    obtain ⟨inner, cut, tail, T, c, ne, q, -⟩ := h.parts hl M.among.ne
    refine ⟨?_, spec_mono (B.passes s L [] _ incoming cut inner tail _ L [] M.sound M.among.seated (by simpa using hl) M.due T c q (by simp))
      fun x ⟨h₁, h₂, _, h₃⟩ => ⟨h₂, h₃, h₁ ▸ N.ends _ _ _ q nofun⟩⟩
    rw [M.reply, reply_eq]
    split
    · exact ⟨_, _, rfl, rfl, .inl rfl⟩
    · next n =>
      have bad := bad.resolve_left (by tauto)
      revert bad
      generalize (innerStep R i keys hedge D l a r handed tags list).1.1 = o
      intro bad
      cases o <;> first | exact bad.elim | exact ⟨_, _, rfl, rfl, .inr ⟨_, rfl, bad⟩⟩ | exact ⟨_, _, rfl, by rw [if_neg bad], .inl rfl⟩
  ready armed a s L H incoming r handed tags list t m p' := by
    intro y b M hl h req n₁ n₂ rd
    obtain ⟨inner, cut, tail, T, c, ne, e, hash⟩ := h.parts hl M.among.ne
    have bg := M.begun; have := M.round
    obtain ⟨view, -, -, k⟩ := N.moves (onChannel s.inner { s.inner.early.ch with tail := tail }) cut _ p' (by show s.inner.early.ch.round.val ≠ 1; omega) ne e
    obtain ⟨k₁, k₂, k₃⟩ := k t m rfl
    refine ⟨?_, k₃, by rw [k₁, view]; exact (M.th ▸ hash s.inner.early.ch.view _ M.tagging :), by rw [k₂]; exact M.rid.symm,
      spec_mono (B.passes s L [] _ incoming cut inner tail _ L [] M.sound M.among.seated (by simpa using hl) M.due T c e (by simp)) fun x h => ⟨h.2.1, h.2.2.2⟩⟩
    rw [M.reply, reply_eq, if_neg (by simp [req]; exact h.own)]
    revert n₁ n₂
    generalize (innerStep R i keys hedge D l a r handed tags list).1.1 = o
    intro n₁ n₂
    cases o <;> first | exact (n₁ _ rfl).elim | exact (n₂ _ rfl).elim | exact congrArg (fun x => some (Word.nothing, x)) (if_pos rd)
  handed armed a s L H tags marks M two e := by
    rw [B.handed, if_neg (by simp [M.sound])]
    simp only [Proc.take, M.live, M.waits, not_true_eq_false, if_false, two, and_self, if_true]
    simpa only [M.live] using (C.handed _ L [] _ _ tags M.among.seated M.due).2 a marks (by rw [dueAt, if_neg (by omega)]; nofun) M.th
      (by rw [List.append_nil, M.tagging]) (by rwa [List.append_nil])
  unbegun armed a s L H rest S e := by
    refine ⟨?_, spec_mono (B.disclose s L [] _ rest S.among.seated S.due.1 e S.silent nofun) fun x h => by simpa using h⟩
    have none : a.memory.batch = none := by
      have := S.fresh.1
      rw [Proc.depth] at this
      split at this
      · omega
      · next n => simpa using n
    simp only [Proc.take, S.live, not_true_eq_false, if_false]
    split
    · next w =>
      refine ((model_claim R i keys hedge D l a).stops).trans (if_pos (.inl ?_))
      rw [Proc.waits, none] at w
      cases h : a.memory.phases 0
      · rw [h] at w; cases w
      · rfl
    · rfl
  stops armed a s L H rest m := by
    intro ask M pt early e₁ e₂ fits eq
    refine ⟨_, ?_, spec_mono (B.disclose s L [] _ rest M.among.seated M.due.1 e₁ e₂ (by simpa using fits)) fun x h => by
      rw [h, if_neg (by simp [M.sound]), Option.map_some]⟩
    simp only [Proc.take, M.live, M.waits, not_true_eq_false, if_false, if_true]
    rw [(model_claim R i keys hedge D l a).stops, if_neg early, eq, List.append_nil, pt, ← M.rid]
  late armed a s L H rest M past h e := by
    refine ⟨?_, spec_mono (B.disclose s L [] _ rest M.among.seated M.due.1 e (N.quiet _ h) nofun) fun x h => by simpa using h⟩
    simp only [Proc.take, M.live, M.waits, not_true_eq_false, if_false, if_true]
    rw [(model_claim R i keys hedge D l a).stops, if_pos past]
end Refine.MoulinSealed
