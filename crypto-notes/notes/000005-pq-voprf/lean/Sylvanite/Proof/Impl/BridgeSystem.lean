import Sylvanite.Proof.Impl.BridgeOps
/-! Sequences of calls. -/
open Aeneas Aeneas.Std sylvanite_bridge Result

namespace Sylvanite.Impl.Bridge

theorem bind_inv {α β} {x : Result α} {f : α → Result β} {b} (h : (x >>= f) = ok b) : ∃ a, x = ok a := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl⟩
  | vis i k => have := congrArg Result.match h; simp at this
  | div => have := congrArg Result.match h; simp at this

theorem of_ok {α} {x : Result α} {p : α → Prop} {a} (h : WP.spec x p) (e : x = ok a) : p a := by
  subst e; simpa using h

theorem pair_inj {α β} {a a' : α} {b b' : β} (h : (ok (a, b) : Result _) = ok (a', b')) : b = b' :=
  (Prod.mk.inj (Result.ok_injective h)).2

variable {S K St Sk E X R : Type} {I : sylvanite_core.scheme.Scheme S K St Sk E} {J : sylvanite_core.error.Rand R}

/-- A state that a call adds comes from the call's draw. -/
def Own (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R) (t : Tab K St Sk E X)
    (r r' : R) (x : ops.Object K St Sk E X) : Prop :=
  ∀ k st, x = .State k st → ∃ key, look t k = some (.Key key) ∧ Blinded I J key st r r'

/-- What a call does: nothing, a removal, or the addition of an object with its origin. -/
def Change (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R)
    (t t' : Tab K St Sk E X) (r r' : R) : Prop :=
  t' = t ∨ (∃ h, Took t h t') ∨ ∃ h x, Added t h x t' ∧ Made I J t x ∧ Own I J t r r' x

theorem Stored.change {t t' : Tab K St Sk E X} {x f o r r'} (s : Stored t x f o t') (m : Made I J t x)
    (w : Own I J t r r' x := by rintro _ _ ⟨⟩) : Change I J t t' r r' := by
  rcases s with ⟨h, a, -⟩ | ⟨e, -⟩
  · exact .inr (.inr ⟨h, x, a, m, w⟩)
  · exact .inl e

theorem drawn_inv {α} {m : Result Usize} {rng rng' : R} {f : Str → Result (core.result.Result α _)} {x}
    (e : Std.bind m (fun n => drawn J rng n f) = ok (x, rng')) : ∃ n o, m = ok n ∧ J.draw rng n = ok (o, rng') ∧
      ∀ a, x = .Ok a → ∃ c, o = some c ∧ f c.deref = ok (.Ok a) := by
  obtain ⟨n, rfl⟩ := bind_inv e
  rw [bind_ok, drawn] at e
  obtain ⟨⟨_ | c, r⟩, d⟩ := bind_inv e <;> rw [d, bind_ok] at e
  · cases Result.ok_injective e; exact ⟨n, _, rfl, d, nofun⟩
  · obtain ⟨y, ey⟩ := bind_inv e
    simp only [ey, bind_ok] at e
    cases Result.ok_injective e
    exact ⟨n, _, rfl, d, fun a h => ⟨c, rfl, h ▸ ey⟩⟩

theorem finalize_took {t t' : Tab K St Sk E X} (w : WF t) {input : Args} {h : U64} {resp o}
    (p : Are input [le 8 h.val, resp]) (e : ops.finalize I t input = ok (o, t')) : Took t h t' := by
  unfold ops.finalize at e
  rcases ex2 input with ⟨-, c⟩ | ⟨x, y, e', ha, q⟩
  · exact (c _ _ p).elim
  obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
  obtain ⟨⟨r, t1⟩, tk, -, tk'⟩ := WP.spec_imp_exists (take_spec t h w)
  simp only [e', Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), num_le e0, tk, uncurry_apply_pair,
    idx (a := input) (i := 1#usize) (by rw [ha]; rfl)] at e
  rcases r with _ | _ | ⟨k, st⟩ | _ | _ | _
  case some.State =>
    obtain ⟨r, er⟩ := bind_inv e
    simp only [er, bind_tc_ok] at e
    exact pair_inj e ▸ tk'
  all_goals exact pair_inj e ▸ tk'

theorem names_cases {β} {label : Str} {f : Option U8 → Result β} {b}
    (e : (do let o ← sylvanite_core.scheme.code_of label; f o) = ok b) :
    Unknown label ∨ ∃ c, Names label c := by
  obtain ⟨_ | c, hc⟩ := bind_inv e
  exacts [.inl hc, .inr ⟨c, hc⟩]

theorem blind_inv {t t' : Tab K St Sk E X} {rng rng' input o} (w : WF t)
    (e : ops.blind I J t rng input = ok (o, t', rng')) :
    Change I J t t' rng rng' ∧ (rng' = rng ∨ ∃ n o, J.draw rng n = ok (o, rng')) := by
  have C := clientOps I J X
  by_cases p : ∃ (k : U64) (info xs key : _), Are input (le 8 k.val :: info :: xs) ∧ look t k = some (.Key key)
  swap
  · rw [C.blindBad t rng input w fun k i xs key q l => p ⟨k, i, xs, key, q, l⟩] at e
    exact ⟨.inl (Prod.mk.inj (pair_inj e)).1.symm, .inl (Prod.mk.inj (pair_inj e)).2.symm⟩
  obtain ⟨k, info, xs, key, p, lk⟩ := p
  obtain ⟨x, l, ha, e0, u⟩ := List.map_eq_cons_iff.1 p
  obtain ⟨y, l, rfl, e1, u2⟩ := List.map_eq_cons_iff.1 u
  have h2 : ¬ input.len < 2#usize := by
    have : input.val.length = l.length + 2 := by rw [ha]; rfl
    scalar_tac
  obtain ⟨v, tl, ev⟩ := WP.spec_imp_exists (tail_spec input 2#usize)
  have ev : v.val = l := by rw [ev, ha]; rfl
  have e2 := e
  simp only [ops.blind, bind_tc_ok, if_neg h2, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), num_le e0,
    get_eq w, lk, tl, idx (a := input) (i := 1#usize) (by rw [ha]; rfl), sylvanite_ct.public_slice] at e2
  obtain ⟨⟨r, rng1⟩, hr⟩ := bind_inv e2
  obtain ⟨rfl, this⟩ := of_ok (C.blind t rng input y.deref k v key rng1 r w
    (by rw [val_deref, ev, e1, u2]; exact p) lk hr) e
  obtain ⟨n, d, hn, hd, hb⟩ := drawn_inv ((fresh I J).blind .. ▸ hr)
  refine ⟨?_, .inr ⟨n, d, hd⟩⟩
  cases r with
  | Err _ => exact .inl this.2
  | Ok z =>
    obtain ⟨c, rfl, hb'⟩ := hb z rfl
    have b : Blinded I J key z.2 rng rng' := ⟨_, _, _, _, z.1, hn, hd, hb'⟩
    refine Stored.change this ⟨look_old w lk, fun key' l' => ?_⟩ (by rintro _ _ ⟨⟩; exact ⟨key, lk, b⟩)
    rw [lk] at l'; cases l'
    exact ⟨_, _, b⟩

theorem Call.draws {t t' : Tab K St Sk E X} {r r'} (w : WF t) (c : Call I J (t, r) (t', r')) :
    r' = r ∨ ∃ n o, J.draw r n = ok (o, r') := by
  cases c with
  | blind _ _ _ _ input o e => exact (blind_inv w e).2
  | draw _ _ _ n o e => exact .inr ⟨n, o, e⟩
  | generate _ _ _ input o e =>
    rcases ex1 input with ⟨e', -⟩ | ⟨x, e', ha, q⟩
    · simp only [ops.generate, e', if_true] at e; exact .inl (pair_inj e).symm
    have e1 := e
    simp only [ops.generate, e', Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl)] at e1
    rcases names_cases e1 with n2 | ⟨c, n2⟩ <;> simp only [show sylvanite_core.scheme.code_of _ = _ from n2, bind_tc_ok] at e1
    · exact .inl (pair_inj e1).symm
    obtain ⟨⟨x, r1⟩, hr⟩ := bind_inv e1
    obtain ⟨m, d, -, hd, -⟩ := drawn_inv ((fresh I J).generate .. ▸ hr)
    simp only [hr, bind_tc_ok, uncurry_apply_pair] at e1
    rcases x with ⟨key, pk⟩ | _
    · simp only [uncurry_apply_pair] at e1
      obtain ⟨_, h1⟩ := bind_inv e1
      simp only [h1, bind_tc_ok] at e1
      obtain ⟨_, h2⟩ := bind_inv e1
      simp only [h2, bind_tc_ok] at e1
      exact .inr ⟨m, d, pair_inj e1 ▸ hd⟩
    · exact .inr ⟨m, d, pair_inj e1 ▸ hd⟩
  | _ => exact .inl rfl

theorem Call.change {t t' : Tab K St Sk E X} {r r'} (w : WF t) (c : Call I J (t, r) (t', r')) :
    Change I J t t' r r' := by
  have C := clientOps I J X
  have D := serverOps I J X
  cases c with
  | free _ _ _ input o e =>
    by_cases p : ∃ h : U64, Are input [le 8 h.val]
    · obtain ⟨h, p⟩ := p
      exact .inr (.inl ⟨h, (of_ok (C.free t input h w p) e).1⟩)
    · rw [C.freeBad t input (not_exists.1 p)] at e; exact .inl (pair_inj e).symm
  | finalize _ _ _ input o e =>
    by_cases p : ∃ (h : U64) (resp : _), Are input [le 8 h.val, resp]
    · obtain ⟨h, _, p⟩ := p
      exact .inr (.inl ⟨h, finalize_took w p e⟩)
    · rw [C.finalizeBad t input fun h r q => p ⟨h, r, q⟩] at e; exact .inl (pair_inj e).symm
  | generate => exact .inl rfl
  | draw => exact .inl rfl
  | other _ _ _ x o e =>
    have := of_ok (add_spec t _ w) e
    cases o with
    | none => exact .inl this.1
    | some h => exact .inr (.inr ⟨h, _, this, trivial, nofun⟩)
  | validate _ _ _ input o e =>
    rcases ex3 input with ⟨-, n⟩ | ⟨x, y, z, e', ha, q⟩
    · rw [(C.malformed t input).2 n] at e; exact .inl (pair_inj e).symm
    have q' : Are input [x.deref.val, y.deref.val, z.deref.val] := by simpa using q
    have e1 := e
    simp only [ops.validate, e', Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl),
      idx (a := input) (i := 1#usize) (by rw [ha]; rfl), idx (a := input) (i := 2#usize) (by rw [ha]; rfl)] at e1
    rcases names_cases e1 with u | ⟨c, n2⟩
    · rw [(C.unknown t input _ u).2 _ _ q'] at e; exact .inl (pair_inj e).symm
    simp only [show sylvanite_core.scheme.code_of _ = _ from n2, bind_tc_ok] at e1
    obtain ⟨r, hr⟩ := bind_inv e1
    have := of_ok (C.validate t input _ _ _ c r w q' n2 hr) e
    cases r with
    | Err _ => exact .inl this.2
    | Ok k => exact Stored.change this ⟨_, _, _, hr⟩
  | evaluator _ _ _ input o e =>
    rcases ex2 input with ⟨e', -⟩ | ⟨x, y, e', ha, q⟩
    · simp only [ops.evaluator, e', if_true] at e; exact .inl (pair_inj e).symm
    have q' : Are input [x.deref.val, y.deref.val] := by simpa using q
    have e1 := e
    simp only [ops.evaluator, e', Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl),
      idx (a := input) (i := 1#usize) (by rw [ha]; rfl)] at e1
    rcases names_cases e1 with n2 | ⟨c, n2⟩
    · simp only [show sylvanite_core.scheme.code_of _ = _ from n2, bind_tc_ok] at e1; exact .inl (pair_inj e1).symm
    simp only [show sylvanite_core.scheme.code_of _ = _ from n2, bind_tc_ok] at e1
    obtain ⟨r, hr⟩ := bind_inv e1
    have := of_ok (D.evaluator t input _ _ c r w q' n2 hr) e
    cases r with
    | Err _ => exact .inl this.2
    | Ok k => exact Stored.change this ⟨_, _, hr⟩
  | server _ _ _ input o e =>
    rcases ex2 input with ⟨e', -⟩ | ⟨x, y, e', ha, q⟩
    · simp only [ops.server, e', if_true] at e; exact .inl (pair_inj e).symm
    have q' : Are input [x.deref.val, y.deref.val] := by simpa using q
    have e1 := e
    simp only [ops.server, e', Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl),
      idx (a := input) (i := 1#usize) (by rw [ha]; rfl)] at e1
    rcases names_cases e1 with n2 | ⟨c, n2⟩
    · simp only [show sylvanite_core.scheme.code_of _ = _ from n2, bind_tc_ok] at e1; exact .inl (pair_inj e1).symm
    simp only [show sylvanite_core.scheme.code_of _ = _ from n2, bind_tc_ok] at e1
    obtain ⟨r, hr⟩ := bind_inv e1
    cases r with
    | Err _ => simp only [hr, bind_tc_ok] at e1; exact .inl (pair_inj e1).symm
    | Ok k =>
      simp only [hr, bind_tc_ok] at e1
      obtain ⟨u, hu⟩ := bind_inv e1
      simp only [hu, bind_tc_ok] at e1
      obtain ⟨v, hv⟩ := bind_inv e1
      obtain ⟨_, _, -, -, s⟩ := of_ok (D.server t input _ _ c _ w q' n2 hr
        (by rintro _ ⟨⟩; exact ⟨u, v, hu, hv⟩)) e
      exact Stored.change s ⟨_, _, hr⟩
  | blind _ _ _ _ input o e => exact (blind_inv w e).1

theorem Change.step {t t' : Tab K St Sk E X} {r r'} (c : Change I J t t' r r') : Step t t' := by
  rcases c with e | ⟨h, a⟩ | ⟨h, x, a, -⟩
  exacts [.inl e, .inr (.inr ⟨h, a⟩), .inr (.inl ⟨h, x, a⟩)]

theorem Change.wf {t t' : Tab K St Sk E X} {r r'} (c : Change I J t t' r r') (w : WF t) : WF t' := by
  rcases c with rfl | ⟨h, a⟩ | ⟨h, x, a, -⟩
  exacts [w, a.wf, a.wf]

theorem Made.step {t t' : Tab K St Sk E X} (s : Step t t') {x} (m : Made I J t x) : Made I J t' x := by
  cases x with
  | State k st =>
    obtain ⟨a, b⟩ := s.keep m.1
    refine ⟨a, fun key l => m.2 key ?_⟩
    rcases b with b | b <;> simp_all
  | _ => exact m

theorem calls {p p' : Tab K St Sk E X × R} (s : Calls I J p p') (w : WF p.1)
    (m : ∀ h x, look p.1 h = some x → Made I J p.1 x) :
    WF p'.1 ∧ (∀ h x, look p'.1 h = some x → Made I J p'.1 x) ∧ Relation.ReflTransGen Step p.1 p'.1 := by
  induction s with
  | refl => exact ⟨w, m, .refl⟩
  | tail _ c ih =>
    obtain ⟨w, m, s⟩ := ih
    have c := Call.change w c
    refine ⟨c.wf w, fun h x l => Made.step c.step ?_, s.tail c.step⟩
    rcases c with e | ⟨g, a⟩ | ⟨g, y, a, my, -⟩
    · exact m h x (e ▸ l)
    · rw [a.look] at l; split at l; · cases l
      exact m h x l
    · rw [a.look] at l; split at l
      · cases l; exact my
      · exact m h x l

theorem reached {t : Tab K St Sk E X} (r : Reached I J t) :
    WF t ∧ ∀ h x, look t h = some x → Made I J t x := by
  obtain ⟨t₀, _, _, e, s⟩ := r
  obtain ⟨w, n⟩ := of_ok (handles_ok _).new e
  have := calls s w fun h x l => by rw [n] at l; cases l
  exact ⟨this.1, this.2.1⟩

variable (I J) in
theorem system (X : Type) : System I J X where
  wf _ r := (reached r).1
  made _ h x r := (reached r).2 h x
  steps _ _ _ _ r s := (calls s (reached r).1 (reached r).2).2.2
  draws _ _ _ _ r c := c.draws (reached r).1
  born t t' _ _ h k st r c l := by
    rcases c.change (reached r).1 with rfl | ⟨g, a⟩ | ⟨g, y, a, -, o⟩
    · exact .inl l
    · rw [a.look] at l; split at l; · cases l
      exact .inl l
    · have l' := l
      rw [a.look] at l; split at l
      · cases l; subst g; exact .inr ⟨a, o _ _ rfl⟩
      · exact .inl l
  once t t' t'' r _ input h resp o x re l p e s := by
    obtain ⟨w, m⟩ := reached re
    have tk := finalize_took w p e
    have := calls (.single (.finalize t t' r input o e)) w m
    refine (handles_ok _).dead t' t'' h (calls s this.1 this.2.1).2.2 ?_ (by rw [tk.look, if_pos rfl])
    have := look_old w l
    unfold Old at *; rwa [tk.serial]

end Sylvanite.Impl.Bridge
