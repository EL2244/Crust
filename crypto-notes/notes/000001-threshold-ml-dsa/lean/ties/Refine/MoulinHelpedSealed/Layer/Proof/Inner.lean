import Refine.MoulinHelpedSealed.Layer.Proof.Steps
/-! # The inner round of a batch, for each program -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {P : Type} {I : prepare.Program P} {p p' : prepare.Prepare P}
  {L H : List (Party G)} {ch ch' : channel.Channel}

/-- What a step that succeeds has done. -/
theorem step_ok [X : moulin_majority.Ext] {y z} (e : prepare.Prepare.step I p y = ok (.Ok z, p')) : ∃ l c c',
    (if p.stage matches .Early _ ∧ p.early.ch.round = 1#usize then p.early.ch.open p.early.task y else p.early.ch.take y) = ok (.Ok l, c) ∧
    (if p.stage matches .Committed _ then c.narrow = ok c' else c' = c) ∧ Same c' p'.early.ch ∧
    (∀ b m, z = .Done (some b) m → p'.early.ch.rest = ok b.ch ∧ m.val = []) ∧
    ((∃ m, z = .Done none m) ∨ p'.stage matches .Committed _ → p.stage matches .Early _ ∧ ∃ n, c.group.size = ok n ∧ (c.me < n →
      ∃ r, group.position c.group.holders.deref c.me = ok r ∧ (r.val = c.group.holders.val.length ↔ ∃ m, z = .Done none m) ∧
        ((∃ m, z = .Done none m) → p'.stage = .Ended))) := by
  unfold prepare.Prepare.step at e
  rcases hs : p.stage with x | o | ⟨o, w⟩ | o | _ <;> simp only [hs, core.mem.replace, uncurry_apply_pair] at e <;>
    simp only [true_and, false_and, if_false, if_true, Bool.false_eq_true]
  · replace e := of_bind e; obtain ⟨⟨r, q⟩, u, e⟩ := e
    obtain ⟨r₀, c, a₁, a₂, a₄, a₅⟩ := land_of (p := { p with stage := .Ended }) u
    rcases r with l | a <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    swap; · cases Result.ok_injective e
    obtain ⟨rfl, -⟩ := a₅ l rfl
    replace e := of_bind e; obtain ⟨⟨(_ | m) | a, x'⟩, -, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    · (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      replace e := of_bind e; obtain ⟨⟨z', q'⟩, u', e⟩ := e
      cases Result.ok_injective e
      obtain ⟨b₁, m, n, b₃, b₄⟩ := commit_of u'
      obtain ⟨g, me, -⟩ := id a₄
      rw [g, me] at b₄; rw [g] at b₃
      refine ⟨l, c, c, a₁, rfl, a₄.trans b₁, fun b m' h => ?_, fun _ => ⟨n, b₃, fun lt => ?_⟩⟩
      · split at b₄ <;> [(obtain ⟨_, -, b₄⟩ := b₄; split at b₄); skip] <;> simp_all
      · rw [if_pos lt] at b₄
        obtain ⟨r, er, b₄⟩ := b₄
        refine ⟨r, er, ?_⟩
        split at b₄ <;> simp_all
    · replace e := of_bind e; obtain ⟨⟨v, q'⟩, u', e⟩ := e
      cases Result.ok_injective e
      obtain ⟨b₁, b₂, -⟩ := early_send (p := { q with stage := .Early x' }) u'
      exact ⟨l, c, c, a₁, rfl, a₄.trans b₁, nofun, by simp [b₂]⟩
    · cases Result.ok_injective e
  on_goal 4 => cases Result.ok_injective e
  all_goals
    replace e := of_bind e; obtain ⟨⟨l | a, c⟩, u, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair, secret_deref, Std.lift] at e
  on_goal 2 => cases Result.ok_injective e
  on_goal 3 => cases Result.ok_injective e
  on_goal 4 => cases Result.ok_injective e
  · replace e := of_bind e; obtain ⟨⟨v, q⟩, u', e⟩ := e
    cases Result.ok_injective e
    obtain ⟨c', b₁, b₂, _, _, b₄⟩ := load_of u'
    exact ⟨l, c, c', u, b₁, b₂, nofun, by simp [b₄]⟩
  · replace e := of_bind e; obtain ⟨_ | _, -, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
    swap; · cases Result.ok_injective e
    iterate 4 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨⟨_, c'⟩, u', e⟩ := e
    cases Result.ok_injective e
    exact ⟨l, c, c, u, rfl, sent_same u', nofun, by simp⟩
  · replace e := of_bind e; obtain ⟨⟨b | a, q⟩, u', e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e <;> cases Result.ok_injective e
    obtain ⟨b₁, b₂, b₄⟩ := ready_of u'
    exact ⟨l, c, c, u, rfl, b₁ ▸ .rfl' _, fun _ _ h => by cases h; exact ⟨b₁ ▸ b₄ _ rfl, rfl⟩, by simp [b₂]⟩
/-- A step that sends no further message leaves the stage at its end. -/
theorem step_ends [X : moulin_majority.Ext] {y r} (e : prepare.Prepare.step I p y = ok (r, p')) (n : ∀ m, r ≠ .Ok (.Send m)) : p'.stage = .Ended := by
  unfold prepare.Prepare.step at e
  rcases hs : p.stage with x | o | ⟨o, w⟩ | o | _ <;> simp only [hs, core.mem.replace, uncurry_apply_pair] at e
  · replace e := of_bind e; obtain ⟨⟨r, q⟩, u, e⟩ := e
    have a := land_stage u
    rcases r with l | a <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    swap; · cases Result.ok_injective e; assumption
    replace e := of_bind e; obtain ⟨⟨(_ | m) | a, x'⟩, -, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    · (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      replace e := of_bind e; obtain ⟨⟨z', q'⟩, u', e⟩ := e
      cases Result.ok_injective e
      obtain ⟨-, m, _, -, b⟩ := commit_of u'
      split at b <;> [(obtain ⟨_, -, b⟩ := b; split at b); skip]
      · exact b.2.trans a
      all_goals exact (n m (by rw [b.1])).elim
    · replace e := of_bind e; obtain ⟨⟨v, q'⟩, -, e⟩ := e
      cases Result.ok_injective e; exact (n _ rfl).elim
    · cases Result.ok_injective e; assumption
  on_goal 4 => cases Result.ok_injective e; rfl
  all_goals
    replace e := of_bind e; obtain ⟨⟨l | a, c⟩, u, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair, secret_deref, Std.lift] at e
  on_goal 2 => cases Result.ok_injective e; rfl
  on_goal 3 => cases Result.ok_injective e; rfl
  on_goal 4 => cases Result.ok_injective e; rfl
  · replace e := of_bind e; obtain ⟨⟨v, q⟩, -, e⟩ := e
    cases Result.ok_injective e; exact (n _ rfl).elim
  · replace e := of_bind e; obtain ⟨_ | _, -, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
    swap; · cases Result.ok_injective e; rfl
    iterate 4 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨⟨_, c'⟩, -, e⟩ := e
    cases Result.ok_injective e; exact (n _ rfl).elim
  · replace e := of_bind e; obtain ⟨⟨b | a, q⟩, u', e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e <;>
      cases Result.ok_injective e <;> exact (ready_of u').2.1
theorem step_closed [X : moulin_majority.Ext] (y) (h : p.stage = .Ended ∨ p.early.ch.fields.val = []) :
    ∃ q, prepare.Prepare.step I p y = ok (.Err .OutOfTurn, q) ∧ q.stage = .Ended := by
  unfold prepare.Prepare.step
  rcases h with h | h
  · simp [h, core.mem.replace]
  rcases hs : p.stage with x | x | ⟨x, z⟩ | x | _
  · simp only [core.mem.replace]
    unfold prepare.Prepare.land
    by_cases r : p.early.ch.round = 1#usize
    · simp [r, open_closed h, go_off, go_back]
    · simp [r, take_closed h, go_off, go_back]
  all_goals simp [core.mem.replace, take_closed h, go_off, go_back]
theorem commitments_spec (X : Tables) (seeds nonce : Slice U8) (nb) {l : List (Fin 64)} {f : Fin 64 → Dig} (hl : l.map Fin.val = List.range l.length)
    (h : bytes seeds.val = l.flatMap fun c => List.ofFn (f c)) : prepare.seed_commitments (X := X.ext) seeds nonce nb ⦃ r => bytes (show Octets from r).val =
      l.flatMap fun c => List.ofFn (first 192 (X.gOf "seed" [List.ofFn (f c), bytes nonce.val, bytes nb.val, le 2 c])) ⦄ := by
  have kv := key64
  have ls : seeds.val.length = 64 * l.length := by rw [← bytes_length, h, flat_length]
  have at' (k) (hk : k < l.length) : l[k].val = k := by
    have := List.getElem_of_eq hl (i := k) (by simpa)
    rwa [List.getElem_map, List.getElem_range] at this
  have few : l.length ≤ 64 := by_contra fun n => by have := at' 64 (by omega); have := l[64].isLt; omega
  unfold prepare.seed_commitments prepare.seed_commitments_loop
  simp only [empty_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = l.length := by rw [hn, kv]; simp [ls]
  refine index_loop _ (fun k (r : Octets) => bytes r.val = (l.take k).flatMap fun c =>
    List.ofFn (first 192 (X.gOf "seed" [List.ofFn (f c), bytes nonce.val, bytes nb.val, le 2 c]))) _ 0#usize n _ (by simp) rfl ?_ ?_
  · intro k it it' z hk u hI
    have lz : z.val.length ≤ 192 * 64 := by rw [← bytes_length, hI, flat_length]; simp; omega
    simp only [prepare.seed_commitments_loop.body, u, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
    step as ⟨s, hs, _⟩
    have es : bytes s.val = List.ofFn (f l[k.val]) := by
      rw [hs, ha, hc, hb, kv, blockAt_slice, h]; exact block_flat f _ _ (List.getElem?_eq_getElem (hn ▸ hk))
    refine spec_bind (Audit.seed_commitment_spec X _ _ _ k (by omega)) fun w hw => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Code.secret_extend_spec _ _ (by simp; scalar_tac)) fun r e => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e, bytes_append, hI, Array.val_to_slice, hw, es, read_zero, List.take_add_one, List.getElem?_eq_getElem (hn ▸ hk), List.flatMap_append, Option.toList_some,
      List.flatMap_singleton, at']; rfl
  · intro it it' z u hI
    simp only [prepare.seed_commitments_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, List.take_of_length_le hn.ge]⟩
theorem late_of [X : moulin_majority.Ext] (e : prepare.Prepare.draw_seeds I p = ok p') : ∃ nb, ∃ a n : Slice U8, p.early.ch.group.number p.early.ch.me = ok nb ∧
    a.val = (show Octets from p'.early.seeds).val ∧ core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) (show Octets from p.draw).slice
      { «end» := committee.KEY } = ok n ∧ prepare.seed_commitments a n nb = ok p'.late := by
  unfold prepare.Prepare.draw_seeds at e
  simp only [take_secret, secret_deref_mut, secret_deref, secret_new, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair] at e
  replace e := of_bind e; obtain ⟨nb, en, e⟩ := e
  iterate 6 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨_, s⟩, -, e⟩ := e
  replace e := of_bind e; obtain ⟨n, u, e⟩ := e
  replace e := of_bind e; obtain ⟨w, u', e⟩ := e
  cases Result.ok_injective e
  exact ⟨nb, _, n, en, deref_val _, u, u'⟩
theorem Same.seated {c c'} (h : Same c c') (S : Seated R c L [] i keys) : Seated R c' L [] i keys := by
  obtain ⟨g, m, k, -⟩ := h
  exact ⟨S.rising, S.few, g ▸ S.old, g ▸ S.new, S.number, m ▸ S.me, k ▸ S.keys⟩
theorem ended_round [X : moulin_majority.Ext] (y) (h : p.stage = .Ended ∨ p.early.ch.fields.val = []) :
    ∃ q, prepare.Prepare.round I p y = ok (.Err .OutOfTurn, q) ∧ Over q := by
  obtain ⟨q, e, s⟩ := step_closed (I := I) y h
  unfold prepare.Prepare.round
  simp only [e, s, bind_tc_ok, uncurry_apply_pair, if_true, erase_eq, empty_eq, secret_new]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem low_range : ∀ n ≤ 64, ((List.finRange 64).filter fun c => c.val < n).map Fin.val = List.range n := by decide +kernel
theorem Tested.split {due y o} (T : Tested R i keys hedge due y o) : ∀ inner list, o = .inr (inner, list) → list.length ≤ y.length := by
  cases T with
  | short => nofun
  | long w => intro _ _ e; split_ifs at e; cases e; rw [w.whole]; simp; omega
theorem inner_claim (hw : System.Platform.numBits = 64) (B : BatchClaim R i keys hedge I) : InnerClaim R i keys hedge I where
  moves p cut z p' n1 ht e := by
    obtain ⟨q, e, s, -⟩ := round_of (X := R.X.ext) e
    obtain ⟨l, c, c', a₁, a₂, a₃, a₄, -⟩ := step_ok (X := R.X.ext) e
    rw [if_neg fun u => n1 (by rw [u.2]; rfl)] at a₁
    obtain ⟨ec, rd, -, view⟩ := take_of R.X hw a₁
    have k : c'.view = c.view ∧ c'.session = c.session ∧ c'.round = c.round := by
      split_ifs at a₂ <;> [exact narrow_keeps a₂; exact a₂ ▸ ⟨rfl, rfl, rfl⟩]
    obtain ⟨-, -, -, v₁, s₁, r₁⟩ := a₃.trans s
    have sid : c.session = p.early.ch.session := by rw [ec]; rfl
    refine ⟨by rw [v₁, k.1, view ht], by rw [r₁, k.2.2, rd], by rw [s₁, k.2.1, sid], fun b m h => ?_⟩
    obtain ⟨u, w⟩ := a₄ b m h
    obtain ⟨u₁, u₂⟩ := rest_keeps (X := R.X.ext) u
    exact ⟨u₁.trans s.2.2.2.1.symm, by rw [u₂, a₃.2.2.2.2.1, k.2.1, sid], w⟩
  opens p x cut z p' hs r1 ht e := by
    obtain ⟨q, e, s, -⟩ := round_of (X := R.X.ext) e
    obtain ⟨l, c, c', a₁, a₂, a₃, -⟩ := step_ok (X := R.X.ext) e
    rw [if_pos ⟨by rw [hs], UScalar.eq_of_val_eq r1⟩] at a₁
    rw [hs, if_neg (by simp)] at a₂
    subst a₂
    obtain ⟨ec, -, -, -, view⟩ := open_of R.X hw a₁
    obtain ⟨-, -, -, v₁, s₁, r₁⟩ := a₃.trans s
    dsimp only
    rw [v₁, s₁, r₁]
    exact ⟨open_prefix R.X hw a₁, by rw [ec]; rfl, view ht⟩
  seeds p x cut m p' x' L H s rounders n A hs r1 on h₁ h₂ hn hd e hs' := by
    obtain ⟨q, e, -, st, -, same⟩ := round_of (X := R.X.ext) e
    obtain rfl := same (by rw [← st, hs']; nofun)
    unfold prepare.Prepare.step at e
    simp only [hs, core.mem.replace, uncurry_apply_pair] at e
    replace e := of_bind e; obtain ⟨⟨r, q⟩, u, e⟩ := e
    have stq := land_stage (X := R.X.ext) u
    obtain ⟨r₀, c, a₁, -, -, a₅⟩ := land_of (X := R.X.ext) (p := { p with stage := .Ended }) u
    rcases r with l | a <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    swap; · cases Result.ok_injective e
    obtain ⟨rfl, a₆⟩ := a₅ l rfl
    rw [if_pos (UScalar.eq_of_val_eq r1)] at a₁
    obtain ⟨ec, -⟩ := open_of R.X hw a₁
    obtain ⟨c₁, d₁, d₂⟩ := a₆ (by rw [ec])
    have e₁ := derive_of (X := R.X.ext) d₁
    have sm : c₁.group = p.early.ch.group ∧ c₁.me = p.early.ch.me ∧ c₁.pair_keys = p.early.ch.pair_keys ∧ c₁.round = 2#usize := by rw [e₁, ec]; exact ⟨rfl, rfl, rfl, rfl⟩
    have S : Seated R c₁ L [] i keys := let S := A.seated; ⟨S.rising, S.few, sm.1 ▸ S.old, sm.1 ▸ S.new, S.number, sm.2.1 ▸ S.me, sm.2.2.1 ▸ S.keys⟩
    have ld : (show Octets from p.draw).val.length = 128 := by rw [← bytes_length, hd]; simp [drawnBytes]
    unfold landed at d₂
    rw [if_neg fun z => by rw [show (show Octets from p.draw).val = [] from z] at ld; cases ld] at d₂
    replace d₂ := of_bind d₂; obtain ⟨q', w, d₂⟩ := d₂
    cases Result.ok_injective d₂
    obtain ⟨k₁, k₂⟩ := of_spec (seeds_spec (hedge := hedge) (s := s) (rounders := rounders) (n := n) I
      { p with early := { p.early with ch := c₁, dithers := { p.early.dithers with session := c₁.session } }, stage := .Ended } S (sm.1 ▸ h₁) h₂ hn hd) w
    obtain ⟨nb, sa, no, l₁, l₂, l₃, l₄⟩ := late_of (X := R.X.ext) w
    have qc : q.early.ch = c₁ := by rw [k₁]
    replace e := of_bind e; obtain ⟨⟨(_ | m') | a, x''⟩, -, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    · (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      replace e := of_bind e; obtain ⟨⟨z', q'⟩, u', e⟩ := e
      cases Result.ok_injective e
      obtain ⟨-, m, _, -, b⟩ := commit_of (X := R.X.ext) u'
      split at b <;> [(obtain ⟨_, -, b⟩ := b; split at b); skip] <;> first | cases b.1; cases hs'.symm.trans b.2 | cases b.1
    swap; · cases Result.ok_injective e
    replace e := of_bind e; obtain ⟨⟨v, q'⟩, u', e⟩ := e
    cases Result.ok_injective e
    obtain ⟨b₁, -, b₄, b₅, b₆⟩ := early_send (X := R.X.ext) (p := { q with stage := .Early x'' }) u'
    obtain ⟨us, k, w', b₆⟩ := b₆ (qc ▸ sm.2.2.2) (by show q.early.task.sealed = true; rw [k₁]; exact on)
    intro lst sd
    have ev : p'.early.ch.view = c₁.view := b₁.2.2.2.1.trans (congrArg _ qc)
    have es : bytes (show Octets from q.early.seeds).val = lst.flatMap fun c => List.ofFn (sd c) := by
      refine k₂.trans ?_
      show (List.filter (fun c : Fin 64 => decide (c₁.me ∈ rounders.val ∧ c.val < n.val)) _).flatMap (fun c => List.ofFn (R.asks i keys hedge (.seeds s (digest c₁.view)) c)) = _
      rw [sm.2.1, ← ev]
    refine ⟨by rw [b₄]; exact es, by rw [b₅]; show (show Octets from q.draw).val = []; rw [k₁]; rfl, us, q.late, k, w', b₆, ?_⟩
    have en : bytes no.val = List.ofFn (R.asks i keys hedge (.nonce s)) := by
      have : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) (show Octets from p.draw).slice { «end» := committee.KEY } ⦃ r =>
          r.val = (show Octets from p.draw).val.take 64 ⦄ := by
        have kv := key64
        have lz : (show Octets from p.draw).slice.val.length = 128 := ld
        step as ⟨z, hz⟩
        rw [hz, kv]; simp [List.slice]; rfl
      rw [of_spec this l₃, bytes_take, hd, drawnBytes, List.take_left' (by simp)]
    have hl : lst.map Fin.val = List.range lst.length := by
      by_cases c : p.early.ch.me ∈ rounders.val
      · have : lst.map Fin.val = List.range n.val := by simpa [lst, c] using low_range n.val hn
        rw [this, ← List.length_map Fin.val, this, List.length_range]
      · simp [lst, c]
    rw [of_spec (commitments_spec R.X sa no nb hl (l₂ ▸ es)) l₄, en, of_spec (S.grouped.number_spec S.me) l₁]; rfl
  seats p cut z p' L H A e := by
    obtain ⟨q, e, s, st, -⟩ := round_of (X := R.X.ext) e
    obtain ⟨l, c, c', a₁, a₂, a₃, -, a₅⟩ := step_ok (X := R.X.ext) e
    have sm : c.group = p.early.ch.group ∧ c.me = p.early.ch.me ∧ c.pair_keys = p.early.ch.pair_keys := by
      split_ifs at a₁
      · rw [(open_of R.X hw a₁).1]; exact ⟨rfl, rfl, rfl⟩
      · rw [(take_of R.X hw a₁).1]; exact ⟨rfl, rfl, rfl⟩
    have S : Seated R c L [] i keys := let S := A.seated; ⟨S.rising, S.few, sm.1 ▸ S.old, sm.1 ▸ S.new, S.number, sm.2.1 ▸ S.me, sm.2.2 ▸ S.keys⟩
    have t := a₃.trans s
    unfold after
    rcases Classical.em (∃ o, p.stage = .Committed o) with ⟨o, k⟩ | k
    · have hi := A.holds (by rw [k])
      simp only [k, if_true] at a₂ ⊢
      obtain ⟨n₁, n₂, n₃⟩ := narrow_of S (sm.1 ▸ A.holders) A.rising (sm.1 ▸ A.plain) hi (sm.1 ▸ A.batch) a₂
      exact ⟨⟨t.seated n₁, t.1 ▸ n₂, t.1 ▸ n₃, A.rising, fun _ => rfl, fun _ => hi⟩, fun m h u => by simpa [k] using (a₅ (.inl ⟨m, h⟩)).1⟩
    · rw [if_neg (by cases h : p.stage <;> simp_all)] at a₂
      subst a₂
      rw [if_neg (by cases h : p.stage <;> simp_all)]
      have place (h : (∃ m, z = .Done none m) ∨ q.stage matches .Committed _) : (i ∉ H ↔ ∃ m, z = .Done none m) ∧ ((∃ m, z = .Done none m) → q.stage = .Ended) := by
        obtain ⟨-, n, en, h⟩ := a₅ h
        have hn := of_spec S.grouped.size_spec en
        obtain ⟨r, er, h₁, h₂⟩ := h (by have := (List.getElem?_eq_some_iff.1 S.me).1; scalar_tac)
        have pos := held_position S (sm.1 ▸ A.holders) er
        have lh := (held_at (sm.1 ▸ A.holders : c'.group.holders.val.map _ = _)).1
        refine ⟨Iff.trans ⟨fun u => by rw [if_neg u] at pos; omega, fun u v => ?_⟩ h₁, h₂⟩
        rw [if_pos v] at pos; have := (List.getElem?_eq_some_iff.1 pos).1; omega
      have g := t.1.trans sm.1
      refine ⟨⟨t.seated S, g ▸ A.batch, g ▸ A.holders, A.rising, g ▸ A.plain, fun u => by_contra fun v => ?_⟩, fun m h => (place (.inl ⟨m, h⟩)).1.2 ⟨m, h⟩⟩
      rw [st] at u
      have := place (.inr u)
      rw [this.2 (this.1.1 v)] at u; cases u
  ends p y q e n := by
    obtain ⟨q', e, -, -, h, -⟩ := round_of (X := R.X.ext) (r := q.1) (p' := q.2) e
    exact h (step_ends (X := R.X.ext) e n)
  stays p y h := by
    obtain ⟨q, e, o⟩ := ended_round (X := R.X.ext) (I := I) y h
    rw [e]; exact (spec_ok _).2 ⟨rfl, o⟩
  quiet p h := by
    unfold prepare.Prepare.disclose prepare.Prepare.is_early
    cases e : p.stage <;> simp_all
  refused s L H due incoming o A hl W f T h := by
    rcases o with a | ⟨inner, list⟩
    · obtain ⟨q, e, o⟩ := ended_round (X := R.X.ext) (I := I) (p := onChannel s.inner (closed s.inner.early.ch)) (Std.Array.empty U8).to_slice (.inr rfl)
      exact spec_mono (B.refuses s L [] due incoming a _ f A.seated (by simpa using hl) W T e) fun r h => ⟨h.1, h.2.2.2, h.2.1 ▸ o⟩
    · have big := incoming.property
      have len := T.split _ _ rfl
      obtain ⟨tail, -, rfl⟩ := spec_imp_exists (vec_spec list (by simp at len; omega))
      let cut : Slice U8 := .from (incoming.val.take inner.length) (by simp)
      obtain ⟨q, e, o⟩ := ended_round (X := R.X.ext) (I := I) (p := onChannel s.inner { s.inner.early.ch with tail := tail }) cut (.inl (h.resolve_left nofun))
      exact spec_mono (B.passes s L [] due incoming cut inner tail _ L [] f A.seated (by simpa using hl) W T (Slice.from_val ..) e (by simp))
        fun r ⟨h₁, h₂, _, h₃⟩ => ⟨h₂, h₃, h₁ ▸ o⟩
end Refine.HelpedLayer
