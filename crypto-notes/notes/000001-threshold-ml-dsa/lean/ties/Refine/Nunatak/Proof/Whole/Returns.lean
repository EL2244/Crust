import Refine.Nunatak.Proof.Whole.Inv
/-! # No call fails to return, and no party finishes one name twice -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest act said value)
open nunatak (Abort)

abbrev Rp := nunatak.party.Party
def names (x : Rp) : List Bytes := x.seen.val.map fun a => bytes a.val
/-- The names that the party has seen, apart from the one that it runs. -/
def past (x : Rp) : List Bytes := match x.preparing with | some (.Running ..) => (names x).dropLast | _ => names x
theorem past_sub {x : Rp} {a} (h : a ∈ past x) : a ∈ names x := by
  unfold past at h; split at h; exacts [List.dropLast_subset _ h, h]
/-- The call sees no name and starts no exchange. -/
def Unmoved (x x' : Rp) : Prop := x'.seen = x.seen ∧ (x'.preparing = x.preparing ∨ ∀ a b, x'.preparing ≠ some (.Running a b))
/-- The call sees at most one name and loses none. -/
def Onward (x x' : Rp) : Prop := x'.seen.val.length ≤ x.seen.val.length + 1 ∧ ∀ a ∈ past x, a ∈ past x'
theorem Unmoved.onward {x x'} (h : Unmoved x x') : Onward x x' := by
  refine ⟨h.1 ▸ Nat.le_succ _, fun a ha => ?_⟩
  have e : names x' = names x := by unfold names; rw [h.1]
  rcases h.2 with w | w
  · unfold past at ha ⊢; rw [w, e]; exact ha
  · unfold past; split
    · next a b z => exact absurd z (w a b)
    · exact e ▸ past_sub ha
theorem unmoved_self (x : Rp) : Unmoved x x := ⟨rfl, .inl rfl⟩
theorem unmoved_idle (x : Rp) : Unmoved x (idle x) := ⟨rfl, .inr fun _ _ => nofun⟩
theorem unmoved_none {x x' : Rp} (a : x'.seen = x.seen) (b : x'.preparing = none) : Unmoved x x' := ⟨a, .inr fun _ _ h => by rw [b] at h; cases h⟩
theorem _root_.Refine.Nunatak.Drops.idles {x x' : Rp} {plan} (h : Drops x plan x') : x'.seen = x.seen ∧ x'.preparing = none :=
  ⟨congrArg (·.seen) h.2, congrArg (·.preparing) h.2⟩
theorem _root_.Refine.Nunatak.Forgets.kept {x x' : Rp} (h : Forgets x x') : x'.seen = x.seen ∧ x'.preparing = x.preparing :=
  ⟨h.2.1, h.2.2.1⟩
theorem _root_.Refine.Nunatak.Quits.calm {x x' : Rp} (h : Quits x x') : Unmoved x x' := by
  unfold Quits at h; split at h
  exacts [unmoved_none h.idles.1 h.idles.2, unmoved_none h.idles.1 h.idles.2, h ▸ unmoved_idle x]
theorem _root_.Refine.Nunatak.Sees.onward {x x₁ x' : Rp} {sid} (h : Sees x sid x₁) (a : x'.seen = x₁.seen) : Onward x x' := by
  have e : names x' = names x ++ [bytes sid.val] := by unfold names; rw [a, h.1, List.map_append]; rfl
  refine ⟨by rw [a, h.1]; simp, fun b hb => ?_⟩
  unfold past; split <;> rw [e]
  · rw [List.dropLast_concat]; exact past_sub hb
  · exact List.mem_append_left _ (past_sub hb)
section Batch
variable [nunatak.Ext] {x x' : Rp}
theorem _root_.Refine.Nunatak.Opening.calm {plan seed clock r} (h : Opening x plan seed clock r x') : Unmoved x x' := by
  unfold Opening at h
  repeat' split at h
  all_goals first | exact h.2 ▸ unmoved_self x | skip
  obtain ⟨_, _, -, -, -, rfl⟩ := h
  exact ⟨rfl, .inr fun _ _ => nofun⟩
theorem _root_.Refine.Nunatak.Joining.calm {roles msg seed clock r} (h : Joining x roles msg seed clock r x') : Unmoved x x' := by
  unfold Joining at h
  dsimp only at h
  repeat' split at h
  all_goals first | exact h.2 ▸ unmoved_self x | skip
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨rfl, .inr fun _ _ => nofun⟩
theorem _root_.Refine.Nunatak.Asking.calm {y r} (h : Asking x y r x') : Unmoved x x' := by
  unfold Asking at h
  repeat' split at h
  · first | exact h.2 ▸ unmoved_idle x | exact h.2.calm | exact unmoved_none (Drops.idles h.2).1 (Drops.idles h.2).2
  · obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, .inr fun _ _ => nofun⟩
  · exact h.2.calm
theorem _root_.Refine.Nunatak.Taking.onward {y r} (h : Taking x y r x') : Onward x x' := by
  unfold Taking at h
  split at h
  swap; exact h.2.calm.onward
  obtain ⟨sid, -, h⟩ := h
  dsimp only at h
  repeat' split at h
  all_goals first | exact (h.2 ▸ unmoved_idle x : Unmoved x x').onward | skip
  obtain ⟨_, _, _, o, -, -, -, -, h⟩ := h
  split at h
  · exact (h.2 ▸ unmoved_idle x : Unmoved x x').onward
  · obtain ⟨-, x₁, a, rfl⟩ := h
    exact a.onward rfl
theorem _root_.Refine.Nunatak.Goes.ends {plan s m Ends r} (h : Goes x plan s m Ends r x') (e : ∀ z, Ends z → z.seen = x.seen ∧ z.preparing = none)
    (f : nunatak.engine.Signer.finished s = ok true) : x'.seen = x.seen ∧ x'.preparing = none := by
  unfold Goes at h
  rw [if_pos f] at h
  obtain ⟨y, -, -, -, -, -, -, -, h⟩ := h
  split at h
  · obtain ⟨-, _, _, -, -, -, -, -, h⟩ := h
    exact ⟨congrArg (·.seen) h, congrArg (·.preparing) h⟩
  · exact e _ h.2
theorem _root_.Refine.Nunatak.Goes.seen {plan s m Ends r} (h : Goes x plan s m Ends r x') (e : ∀ z, Ends z → z.seen = x.seen ∧ z.preparing = none) :
    x'.seen = x.seen := by
  by_cases f : nunatak.engine.Signer.finished s = ok true
  · exact (h.ends e f).1
  · unfold Goes at h; rw [if_neg f] at h; rw [h.2]
theorem _root_.Refine.Nunatak.Exchanging.onward {y r} (h : Exchanging x y r x') : Onward x x' := by
  have keep {x₂} (f : Forgets x₂ x') (o : Onward x x₂) : Onward x x' := by
    have e : past x' = past x₂ := by unfold past names; rw [f.kept.1, f.kept.2]
    exact ⟨f.kept.1 ▸ o.1, e ▸ o.2⟩
  unfold Exchanging at h
  split at h
  · obtain ⟨x₂, _, sid, f, -, -, h⟩ := h
    refine keep f ?_
    repeat' split at h
    all_goals first | exact (h.2 ▸ unmoved_idle x : Unmoved x x₂).onward | skip
    obtain ⟨_, o, -, -, h⟩ := h
    split at h
    · exact (h.2 ▸ unmoved_idle x : Unmoved x x₂).onward
    · obtain ⟨x₁, a, g⟩ := h
      exact a.onward (g.seen fun z e => e ▸ ⟨rfl, rfl⟩)
  · next plan s w =>
    obtain ⟨x₂, o, s', f, -, h⟩ := h
    refine keep f ?_
    split at h
    · exact (unmoved_none h.2.idles.1 h.2.idles.2).onward
    · by_cases d : nunatak.engine.Signer.finished s' = ok true
      · exact (unmoved_none (h.ends (fun _ => Drops.idles) d).1 (h.ends (fun _ => Drops.idles) d).2).onward
      · unfold Goes at h
        rw [if_neg d] at h
        refine ⟨by rw [h.2]; exact Nat.le_succ _, fun a ha => ?_⟩
        unfold past at ha ⊢
        rw [w] at ha
        rw [h.2]
        exact ha
  · exact h.2.calm.onward
end Batch

theorem tracks_noting {O K p x N st} (h : Tracks O K p x N st) (l) : Tracks O K p x { N with approvals := l } st := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩, s⟩ := h
  refine ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, ?_⟩, s⟩
  revert a₈
  dsimp only
  cases x.signing <;> cases (N.party p).session <;> try exact id
  exact fun h => ⟨h.notes, h.key, h.batches, h.steps⟩
theorem the_spec' {γ : Type} {P : γ → Prop} {a} (h : the P = some a) : P a := by
  unfold the at h; split at h
  · next x => exact Option.some.inj h ▸ x.choose_spec
  · cases h
variable (Y : Scene)
/-- The game on the code alone, after n calls of the parties. -/
structure Fine (n : ℕ) (s : Code.State) : Prop where
  whole : s.broke = false
  once : s.kept.Nodup
  party : ∀ p, Honest Y.c p → ∀ x ∈ s.party p, Reached Y.calling x ∧ x.seen.val.length ≤ n ∧ ∀ a, (a, p) ∈ s.kept → a ∈ past x
  approvals : ∀ p, ∀ y ∈ s.approvals p, y.formatted.val.length < 2 ^ 30
variable {Y} {n : ℕ} {s : Code.State} {p : Party}
theorem Fine.up (h : Fine Y n s) : Fine Y (n + 1) s :=
  ⟨h.whole, h.once, fun p hp x hx => ⟨(h.party p hp x hx).1, (h.party p hp x hx).2.1.trans n.le_succ, (h.party p hp x hx).2.2⟩,
    h.approvals⟩
theorem value_ok {α : Type} (a : α) : value (ok a) = some a := by
  unfold value; rw [dif_pos ⟨a, rfl⟩]; exact congrArg some (Result.ok_injective (Exists.choose_spec (p := fun b => ok a = ok b) _)).symm
theorem fine_act {α : Type} (h : Fine Y n s) {msg takes}
    {f : Rp → Result (Except Abort α × Rp × List nunatak.party.Approval)} {Q : Rp → Rp → Prop}
    (hf : ∀ x ∈ s.party p, Reached Y.calling x → x.seen.val.length ≤ n → ∃ r x' l, f x = ok (r, x', l) ∧ Reached Y.calling x' ∧
      Onward x x' ∧ (∀ y ∈ l, y.formatted.val.length < 2 ^ 30) ∧ Q x x') :
    let r := act Y.c p msg takes s f
    Fine Y (n + 1) r.2 ∧ r.2.kept = s.kept ∧
      (r.1.isSome → Honest Y.c p ∧ ∃ x ∈ s.party p, ∃ x' ∈ r.2.party p, Q x x') := by
  unfold act
  split
  · exact ⟨h.up, rfl, nofun⟩
  next x hx =>
  split
  · exact ⟨h.up, rfl, nofun⟩
  next hp =>
  obtain ⟨a, b, d⟩ := h.party p hp x hx
  obtain ⟨r, x', l, e, a', o, g, q⟩ := hf x hx a b
  rw [e, value_ok]
  dsimp only
  refine ⟨⟨h.whole, h.once, fun p' hp' y hy => ?_, fun p' y hy => ?_⟩, rfl, fun _ => ⟨hp, x, hx, x', update_self .., q⟩⟩
  · by_cases w : p' = p
    · subst w
      obtain rfl : x' = y := by simpa using hy
      exact ⟨a', o.1.trans (Nat.succ_le_succ b), fun z hz => o.2 z (d z hz)⟩
    · exact h.up.party p' hp' y (by simpa [update_of_ne w] using hy)
  · by_cases w : p' = p
    · subst w; exact g y (by simpa using hy)
    · exact h.approvals p' y (by simpa [update_of_ne w] using hy)
theorem fine_calls {α β : Type} (h : Fine Y n s) {len} {f : α → β} {g} {Q : Rp → Rp → Prop}
    (hf : len < 2 ^ 30 → ∀ x ∈ s.party p, Reached Y.calling x → x.seen.val.length ≤ n → ∃ r x', g x = ok (r, x') ∧
      Reached Y.calling x' ∧ Onward x x' ∧ Q x x') :
    let r := calls Y.c p len s f g
    Fine Y (n + 1) r.2 ∧ r.2.kept = s.kept ∧
      (r.1.isSome → Honest Y.c p ∧ ∃ x ∈ s.party p, ∃ x' ∈ r.2.party p, Q x x') := by
  unfold calls
  split
  · exact ⟨h.up, rfl, nofun⟩
  · refine fine_act h fun x hx a b => ?_
    obtain ⟨r, x', e, a', o, q⟩ := hf (by omega) x hx a b
    exact ⟨_, x', _, by rw [e, bind_tc_ok] <;> rfl, a', o, h.approvals p, q⟩
theorem signs_sign : Y.calling.Signs Y.C.sign := ⟨Y.C.returns.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem signs_batch (m k) : Y.calling.Signs (Y.C.batch Y.tr Y.T m k) := Y.C.returns.2 _ _ _ _
theorem allows_now {x} (hx : x ∈ s.party p) : Y.calling.Allows x (Y.C.batch Y.tr Y.T (inWork s p) []) := by
  refine ⟨signs_batch _ _, fun y hy => ?_⟩
  have : inWork s p = (the (IsPlan (planIn y))).getD noPlan := by
    unfold inWork; rw [hx, Option.bind_some, hy]; cases y <;> rfl
  rw [this]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
variable (P : Parts) (W : Words64) (hn : n < 2 ^ 20 - 1)
include P W hn
theorem total {x} (a : Reached Y.calling x) (b : x.seen.val.length ≤ n) {X} (h : Y.calling.Signs X) :
    @Total X (Y.calling.Allows x X) x := (P.totals W).2.2 _ x a (by unfold Room; omega) X h
theorem fine_step (h : Fine Y n s) (m : Code.Step) (hl : long m = none) : Fine Y (n + 1) (@Code.steps Y.C.sign Y.c m s).2 := by
  letI := Y.C.sign
  have calls {x} (a : Reached Y.calling x) (b : x.seen.val.length ≤ n) : ∃ O K p N st, Tracks O K p x N st ∧
      ∀ c x N st, Tracks O K p x N st → Calls O K p c x N st := by
    obtain ⟨O, K, p, N, st, r, t⟩ := (total P W hn a b signs_sign).tracks
    exact ⟨O, K, p, N, st, t, (P.parties W O K p r).2⟩
  cases m with
  | sign p roles ctx msg width =>
    simp only [Code.steps]
    split
    · exact h.up
    have := (fine_act (p := p) (msg := formatted (bytes ctx.val) (bytes msg.val)) (takes := Code.flying) (Q := fun _ _ => True)
      (f := fun x => do
        let (r, x) ← nunatak.party.Party.sign x roles ctx msg width
        ok (said (bytes ·.val) r, x, s.approvals p)) h fun x _ a b => by
      obtain ⟨O, K, q, N, st, t, k⟩ := calls a b
      obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((k Y.c x N st t).sign roles ctx msg width (by omega))
      exact ⟨_, x', _, by rw [e, bind_tc_ok] <;> rfl, .sign signs_sign a (by omega) e, Unmoved.onward ⟨u.1.2.2.2, .inl u.2.1⟩, h.approvals p, trivial⟩).1
    split
    · exact ⟨this.whole, this.once, this.party, this.approvals⟩
    · exact this
  | signing p reply =>
    have short : Short reply := by
      simp only [long] at hl
      unfold Short
      split at hl
      · cases hl
      · omega
    simp only [Code.steps]
    split
    · exact h.up
    refine (fine_act (Q := fun _ _ => True) h fun x _ a b => ?_).1
    obtain ⟨O, K, q, N, st, t, k⟩ := calls a b
    obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((k Y.c x N st t).signing reply (by omega))
    exact ⟨_, x', _, by rw [e, bind_tc_ok] <;> rfl, .signing signs_sign a short e, Unmoved.onward ⟨u.1.2.2.2, .inl u.2.1⟩, h.approvals p, trivial⟩
  | approve p roles ctx msg =>
    simp only [Code.steps]
    split
    · exact h.up
    refine (fine_act (Q := fun _ _ => True) h fun x _ a b => ?_).1
    obtain ⟨O, K, q, N, st, t, k⟩ := calls a b
    obtain ⟨r, e, u⟩ := WP.spec_imp_exists ((k Y.c x N st t).approve roles ctx msg (by omega))
    refine ⟨_, x, _, by rw [e, bind_tc_ok] <;> rfl, a, (unmoved_self x).onward, fun y hy => ?_, trivial⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h.approvals p y hy
    cases r with
    | Err => cases hy
    | Ok z =>
      obtain rfl := List.mem_singleton.1 hy
      split at u
      · next w =>
        have := congrArg List.length u.1
        simp only [formatted, bytes, List.length_map, List.length_cons, List.length_append] at this
        omega
      · exact u.elim
  | cosign p k incoming =>
    have short : Short incoming := by
      simp only [long] at hl
      unfold Short
      split at hl
      · cases hl
      · omega
    simp only [Code.steps]
    split
    · exact h.up
    next y hy =>
    split
    · exact h.up
    have ys := h.approvals p y (List.mem_of_getElem? hy)
    refine (fine_act (Q := fun _ _ => True) h fun x _ a b => ?_).1
    obtain ⟨O, K, q, N, st, t, kk⟩ := calls a b
    have k₁ := kk Y.c x _ st (tracks_noting t fun _ => [((bytes y.formatted.val, y.roles), y.released)])
    obtain ⟨⟨r, x₁, y'⟩, e, u₁, u₂, u₃, _, N', st', -, -, t', -⟩ := WP.spec_imp_exists (k₁.cosign 0 y incoming (by omega) ys rfl)
    obtain ⟨x', e', v₁, v₂, -⟩ := WP.spec_imp_exists (kk Y.c x₁ N' st' t').forget
    have all : nunatak.party.Party.cosign x y incoming = ok (r, x', y') := by rw [k₁.cosignForgets, e]; simp [e']
    refine ⟨_, x', _, by rw [all, bind_tc_ok] <;> rfl, .cosign signs_sign a short ys all,
      Unmoved.onward ⟨v₁.2.2.2.trans u₁.2.2.2, .inl (v₂.trans u₂)⟩, fun z hz => ?_, trivial⟩
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact h.approvals p z hz
    · rw [u₃]; exact ys
  | abandon p =>
    refine (fine_act (Q := fun _ _ => True) h fun x _ a b => ?_).1
    obtain ⟨O, K, q, N, st, t, k⟩ := calls a b
    obtain ⟨x', e, u⟩ := WP.spec_imp_exists (k Y.c x N st t).abandon
    exact ⟨_, x', _, by rw [e, bind_tc_ok] <;> rfl, .abandon a e, (unmoved_none u.1.2.2.2 u.2.1).onward, h.approvals p, trivial⟩
  | discard p roles =>
    refine (fine_act (Q := fun _ _ => True) h fun x _ a b => ?_).1
    obtain ⟨O, K, q, N, st, t, k⟩ := calls a b
    obtain ⟨x', e, u⟩ := WP.spec_imp_exists ((k Y.c x N st t).discard roles)
    exact ⟨_, x', _, by rw [e, bind_tc_ok] <;> rfl, .discard a e, Unmoved.onward (by
      have w := u.2.1
      split at w
      exacts [unmoved_none u.1.2.2.2 w, ⟨u.1.2.2.2, .inl w⟩]), h.approvals p, trivial⟩
theorem fine_exchange (h : Fine Y n s) (y : Slice U8) : Leaves (fun r => Fine Y (n + 1) r.2) (host Y.C Y.T Y.c Y.K (.exchange p y) s) := by
  letI X := Y.C.batch Y.tr Y.T (inWork s p) []
  obtain ⟨a, b, d⟩ := fine_calls (p := p) h (len := y.val.length) (f := fun o : Option (alloc.vec.Vec U8) => o.map (bytes ·.val))
    (g := fun x => nunatak.party.Party.exchange x y) (Q := fun x x' => ∃ r, Exchanging x y r x') fun short x hx a b => by
      obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((total P W hn a b (signs_batch _ _)).exchange (allows_now hx) y short)
      exact ⟨r, x', e, .exchange (allows_now hx) a (by unfold Room; omega) short e, u.onward, r, u⟩
  show Fine Y (n + 1) (hide (_, _)).2
  simp only [hide]
  split
  swap; exact a
  next _ z some' hz =>
  obtain ⟨hp, x, hx, x', hx', r, u⟩ := d (by rw [show calls _ _ _ _ _ _ = calls _ _ _ _ _ _ from rfl]; exact some' ▸ rfl)
  obtain ⟨x₀, h₀, e, e', out, w, nm, run, done⟩ := the_spec' hz
  obtain rfl : x = x₀ := Option.some.inj (hx.symm.trans h₀)
  obtain ⟨r₁, r₂, r₃⟩ := h.party p hp x hx
  obtain ⟨nodup, last⟩ := (total P W hn r₁ r₂ (signs_batch (inWork s p) [])).running
  have last := last _ _ w
  obtain ⟨l, hl⟩ : ∃ l, x.seen.val = l ++ [e.sid] := ⟨_, (List.dropLast_append_getLast? _ last).symm⟩
  have new : (z.2, p) ∉ s.kept := fun k => by
    have := r₃ _ k
    unfold past names at this
    rw [w, hl, List.map_append, List.map_singleton, List.dropLast_concat, ← nm] at this
    obtain ⟨t, ht, et⟩ := List.mem_map.1 this
    rw [hl] at nodup
    exact (List.nodup_append.1 nodup).2.2 t ht _ (List.mem_singleton_self _) (Std.Array.ext _ _ (bytes_injective et))
  have after : x'.seen = x.seen ∧ x'.preparing = none := by
    unfold Exchanging at u
    rw [w] at u
    obtain ⟨x₂, o, s', f, run', u⟩ := u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans run'))
    have := u.ends (fun _ => Drops.idles) done
    exact ⟨f.kept.1.trans this.1, f.kept.2.trans this.2⟩
  have same {t : Code.State} {ρ pl sid} : let t' := counted Y.C.O Y.K t ρ pl sid
      t'.broke = t.broke ∧ t'.party = t.party ∧ t'.approvals = t.approvals := by
    unfold counted; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨same.1.trans a.whole, List.nodup_cons.2 ⟨b ▸ new, a.once⟩, fun q hq v hv => ?_, fun q v hv => a.approvals q v ?_⟩
  swap
  · dsimp only at hv; rwa [same.2.2] at hv
  dsimp only at hv
  rw [same.2.1] at hv
  obtain ⟨v₁, v₂, v₃⟩ := a.party q hq v hv
  refine ⟨v₁, v₂, fun t ht => (List.mem_cons.1 ht).elim (fun k => ?_) (v₃ t)⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
  obtain rfl : x' = v := Option.some.inj (hx'.symm.trans hv)
  unfold past names
  rw [after.2, after.1, hl, ← nm]
  simp
section
variable [X : nunatak.Ext] (A : Y.calling.Signs X) {x : Rp} (a : Reached Y.calling x) (b : x.seen.val.length ≤ n)
include A a b
theorem begin_on (plan seed clock) : ∃ r x', nunatak.party.Party.begin x plan seed clock = ok (r, x') ∧ Reached Y.calling x' ∧
    Onward x x' ∧ True := by
  obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((total P W hn a b A).begin plan seed clock)
  exact ⟨r, x', e, .begin A a e, u.calm.onward, trivial⟩
theorem ask_on (y) : ∃ r x', nunatak.party.Party.ask x y = ok (r, x') ∧ Reached Y.calling x' ∧ Onward x x' ∧ True := by
  obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((total P W hn a b A).ask y)
  exact ⟨r, x', e, .ask A a e, u.calm.onward, trivial⟩
theorem deal_on (roles y) (short : Short y) : ∃ r x', (do let r ← nunatak.party.Party.deal x roles y; ok (r, x)) = ok (r, x') ∧
    Reached Y.calling x' ∧ Onward x x' ∧ True := by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists ((total P W hn a b A).deal roles y short)
  exact ⟨r, x, by rw [e, bind_tc_ok], a, (unmoved_self x).onward, trivial⟩
theorem dealt_on (B : Y.calling.Allows x X) (y) (short : Short y) : ∃ r x', nunatak.party.Party.dealt x y = ok (r, x') ∧
    Reached Y.calling x' ∧ Onward x x' ∧ True := by
  obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((total P W hn a b A).dealt B y short)
  exact ⟨r, x', e, .dealt B a (by unfold Room; omega) short e, u.onward, trivial⟩
theorem join_on (roles y seed clock) (short : Short y) : ∃ r x', nunatak.party.Party.join x roles y seed clock = ok (r, x') ∧
    Reached Y.calling x' ∧ Onward x x' ∧ True := by
  obtain ⟨⟨r, x'⟩, e, u⟩ := WP.spec_imp_exists ((total P W hn a b A).join roles y seed clock short)
  exact ⟨r, x', e, .join A a short e, u.calm.onward, trivial⟩
end
theorem fine_move (h : Fine Y n s) (m : Move) : Leaves (fun r => Fine Y (n + m.calls.toNat) r.2) (host Y.C Y.T Y.c Y.K m s) := by
  cases m with
  | begin p plan => exact fun k => (fine_calls h fun _ x _ a b => begin_on (X := _) P W hn (signs_batch _ _) a b _ _ _).1
  | ask p y => exact (fine_calls h fun _ x _ a b => ask_on (X := _) P W hn (signs_batch _ _) a b _).1
  | deal p roles y => exact (fine_calls h fun short x _ a b => deal_on (X := _) P W hn (signs_batch _ _) a b _ _ short).1
  | dealt p y => exact (fine_calls h fun short x hx a b => dealt_on (X := _) P W hn (signs_batch _ _) a b (allows_now hx) _ short).1
  | join p roles y => exact fun k => (fine_calls h fun short x _ a b => join_on (X := _) P W hn (signs_batch _ _) a b _ _ _ _ short).1
  | exchange p y => exact fine_exchange P W hn h y
  | step m =>
    show Fine Y (n + 1) ((long m).elim _ _ : _ × _).2
    cases e : long m
    exacts [fine_step P W hn h m e, h.up]
  | oracle z => exact h
  | hash y => exact h
omit hn in
theorem fine_run {β : Type} (A : Prog Move Move.Reply β) {k} (hA : A.Calls Move.calls k) (hk : n + k ≤ 2 ^ 20 - 1) (h : Fine Y n s) :
    Leaves (fun r => r.2.broke = false ∧ r.2.kept.Nodup) (A.serve (host Y.C Y.T Y.c Y.K) s) := by
  induction A generalizing n s k with
  | ret a => exact ⟨h.whole, h.once⟩
  | draw l f ih => exact fun b => ih b (hA b) hk h
  | ask m f ih =>
    have := hA.1
    by_cases e : m.calls = true
    · exact Code.leaves_bind (fine_move P W (by rw [e] at this; simp at this; omega) h m) fun r j => ih _ (hA.2 r.1) (by omega) j
    · cases m <;> first | exact absurd rfl e | exact ih _ (hA.2 _) (by omega) h

end Refine.Nunatak.Whole
