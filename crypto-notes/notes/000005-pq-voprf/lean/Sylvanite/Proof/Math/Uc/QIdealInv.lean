import Sylvanite.Proof.Math.Uc.QIdealWp
import Sylvanite.Proof.Math.Uc.QIdealJ
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! The invariant holds between the environment's calls until a flag is up. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {lim : ℕ∞} {β : Type}

structure Inv (o : Outer S) (b : Book) (fn : Final.Fn) : Prop where
  keys : o.core.keys.map (·.map Prod.snd) = o.f.keys
  held : o.core.clients.keys.map (·.map S.cref) = o.f.held
  j : J o.f.keys o.f.corrupt o.f.sessions o.f.answers o.core.sessions o.low.2 b fn

theorem served_iff (f : Fn) (i t p) : f.served S.reqId i t p = true ↔ Srvd S f.answers (i, t, p) := by
  simp only [Fn.served, Srvd, List.any_eq_true, decide_eq_true_eq]

theorem find_some {c : Core S} {i t req e} (h : c.find i t req = some e) :
    e ∈ c.sessions ∧ keyOf e = (i, t, S.reqId req) :=
  ⟨List.mem_of_find?_eq_some h, by simpa only [decide_eq_true_eq, keyOf] using List.find?_some h⟩

theorem find_none {c : Core S} {i t req} (h : c.find i t req = none) :
    ∀ e ∈ c.sessions, keyOf e ≠ (i, t, S.reqId req) := fun e he => by
  simpa only [decide_eq_true_eq, keyOf, ne_eq] using List.find?_eq_none.1 h e he

theorem started_iff (f : Fn) (r t p) : f.started S.reqId r t p = true ↔
    ∃ e, some e ∈ f.sessions ∧ (e.ref, e.tag, S.reqId e.req) = (r, t, p) := by
  simp only [Fn.started, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, a, e, b, c⟩ => ⟨e, b ▸ a, c⟩, fun ⟨e, a, c⟩ => ⟨_, a, e, rfl, c⟩⟩

theorem Inv.zero {o : Outer S} {b fn} (h : Inv o b fn) : Inv₀ o b fn where
  keys := h.keys
  nkeys := h.j.nkeys
  corrupt := h.j.corrupt
  sess j e he := by
    obtain ⟨w, a, c, d⟩ := h.j.sess j e he
    refine ⟨w, lookup_of_mem h.j.nodup a, c.own, c.tag, c.req, c.lens, c.len, fun op => ?_⟩
    rw [served_iff]
    refine ⟨d op, fun m => ?_⟩
    by_contra z
    exact (h.j.unseen _ a (by simpa using z)).2 m
  nodup := h.j.nodup
  lt e he := (h.j.back e he).elim fun _ => join_lt
  started i t req r hr := by
    rw [started_iff]
    constructor
    · intro c
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨m, k⟩ := find_some he
      obtain ⟨e', a, d⟩ := h.j.fits m
      simp only [keyOf, Prod.mk.injEq] at k
      have := idx_get d.own
      rw [k.1, hr] at this
      exact ⟨e', List.mem_of_getElem? (Option.join_eq_some_iff.1 a), by
        rw [← d.tag, ← d.req, k.2.1, k.2.2, Option.some.inj this]⟩
    · rintro ⟨e, m, k⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem m
      obtain ⟨w, a, d, -⟩ := h.j.sess j e (by simp [hj])
      simp only [Prod.mk.injEq] at k
      have := d.own
      rw [k.1, h.j.own i r hr] at this
      by_contra z
      exact find_none (by simpa using z) _ a (by
        simp only [keyOf, d.tag, d.req, k.2.1, k.2.2, ← Option.some.inj this])
  seen i t req c := (served_iff ..).trans (h.j.seen _ (find_none c))
  unseen i t req e c d := (find_some c).2 ▸ (h.j.unseen e (find_some c).1 d).1
  points e he x hx := (h.j.xs e he).2.2 (List.mem_map_of_mem hx)
  paid := h.j.paid
  spent i hi t := h.j.spent i hi t
  safe i hi t := h.j.safe i hi t

/-! ### Lists of calls -/

theorem quiet_of {q r a a'} (h : Move S M (.inr q) r a a') (e : S.note a.1 q r = a.1)
    (g : ¬ Guess (M := M) a.1 a'.2.1 (.inr q) r) : Quiet S a a' :=
  ⟨h.1.trans e, by have := h.2.1; rwa [h.1.trans e] at this, by simpa [g] using h.2.2⟩

/-- Keys, corruptions and requests seen are unchanged, points newly given or tested lie in `gs` and `ts`, purchases
grow and stay paid for, and the guess flag stays up. -/
structure After (S : Scheme Q R Leak) (gs ts : List Triple) (a a' : Abs) : Prop where
  keys : a'.1.keys = a.1.keys
  corrupt : a'.1.corrupt = a.1.corrupt
  seen : a'.1.seen = a.1.seen
  grow : Grow S a.1 a'.1 a.2.1 a'.2.1
  given : ∀ p ∈ a'.1.given, p ∈ a.1.given ∨ p ∈ gs
  tested : ∀ p ∈ a'.1.tested, p ∈ a.1.tested ∨ p ∈ ts
  flag : a.2.2 → a'.2.2

theorem Quiet.after {a a'} (h : Quiet S a a') (gs ts) : After S gs ts a a' :=
  ⟨by rw [h.1], by rw [h.1], by rw [h.1], h.1 ▸ h.2.1, fun _ m => .inl (h.1 ▸ m),
    fun _ m => .inl (h.1 ▸ m), h.2.2.2⟩

theorem After.refl (a gs ts) : After S gs ts a a := Quiet.after ⟨rfl, .refl .., Iff.rfl⟩ ..

theorem After.trans {gs ts a b c} (h : After S gs ts a b) (h' : After S gs ts b c) : After S gs ts a c :=
  ⟨h'.keys.trans h.keys, h'.corrupt.trans h.corrupt, h'.seen.trans h.seen, h.grow.trans h'.grow,
    fun p m => (h'.given p m).elim (h.given p) .inr, fun p m => (h'.tested p m).elim (h.tested p) .inr,
    h'.flag ∘ h.flag⟩

theorem After.mono {gs ts gs' ts' a b} (h : After S gs ts a b) (hg : gs ⊆ gs') (ht : ts ⊆ ts') :
    After S gs' ts' a b :=
  { h with
    given := fun p m => (h.given p m).imp_right (hg ·)
    tested := fun p m => (h.tested p m).imp_right (ht ·) }

theorem after_value {i t x r a a'} (h : Move S M (.inr (.value i t x)) r a a') :
    After S [(i, t, x)] [] a a' := by
  obtain ⟨b, f, g⟩ := a'
  obtain ⟨rfl, h2, h3⟩ := h
  exact ⟨rfl, rfl, rfl, h2, fun p m => by simpa [Scheme.note, or_comm] using m, fun _ => .inl,
    fun c => h3.2 (.inl c)⟩

theorem after_check {i t x y r a a'} (h : Move S M (.inr (.check i t x y)) r a a') :
    After S [] [(i, t, x)] a a' := by
  obtain ⟨b, f, g⟩ := a'
  obtain ⟨rfl, h2, h3⟩ := h
  exact ⟨rfl, rfl, rfl, h2, fun _ => .inl, fun p m => by simpa [Scheme.note, or_comm] using m,
    fun c => h3.2 (.inl c)⟩

theorem wp_values (i t) (xs : List Bytes) (a : Abs) :
    (xs.mapM fun x => Prod.snd <$> (srv (.value i t x) : M.Adv Srv (Srv.Ans Leak) _)).Wp (Move S M) a
      fun _ a' => After S (xs.map (i, t, ·)) [] a a' := by
  induction xs generalizing a with
  | nil => exact After.refl ..
  | cons x xs ih =>
    simp only [List.mapM_cons, Wp.bind_iff, Wp.map_iff, Wp.pure_iff']
    exact fun r a' h => (ih a').mono fun _ _ h' =>
      ((after_value h).mono (by simp) (List.Subset.refl _)).trans (h'.mono (by simp) (List.Subset.refl _))

theorem wp_testList (i t) (l : List (Bytes × Bytes)) (hl : (l.map Prod.fst).Nodup) (s) (a : Abs) :
    (wrap lowReal (l.mapM fun xy => (low (.test (i, t, xy.1) xy.2) : M.Adv Low (Low.Ans Leak) _)) s).Wp
      (Move S M) a fun r a' => r.2 = s ∧ After S [] (l.map fun xy => (i, t, xy.1)) a a' ∧
        (r.1.all id → i ∉ a.1.corrupt → (∀ xy ∈ l, (i, t, xy.1) ∉ a.1.given) →
          a'.2.2 ∨ ∀ xy ∈ l, (i, t, xy.1) ∈ a'.2.1.used) := by
  induction l generalizing a with
  | nil => exact ⟨rfl, After.refl .., fun _ _ _ => .inr (by simp)⟩
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    simp only [List.mapM_cons, wrap_bind, low, wrap_call, lowReal, Wp.bind_iff, Wp.map_iff]
    intro r a' h
    have h1 := after_check h
    refine (ih hl.2 a').mono fun r' a'' ⟨e, h2, h3⟩ => ⟨e,
      (h1.mono (List.Subset.refl _) (by simp)).trans (h2.mono (List.Subset.refl _) (by simp)), ?_⟩
    intro ok c fr
    simp only [List.all_cons, Bool.and_eq_true, id] at ok
    by_cases g : a''.2.2
    · exact .inl g
    have u : (i, t, x.1) ∈ a'.2.1.used := by
      by_contra u
      exact g (h2.flag (h.2.2.2 (.inr ⟨ok.1, c, fr x (by simp), u⟩)))
    refine (h3 ok.2 (h1.corrupt ▸ c) fun y hy m => ?_).imp_right fun z y hy => ?_
    · simpa [fr y (by simp [hy])] using h1.given _ m
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [h2.grow.1 u, z y hy]

theorem fst_zip {α β} (l : List α) (l' : List β) : ((l.zip l').map Prod.fst).Sublist l := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih => cases l' <;> simp [ih]

theorem wp_tests {j : ℕ} (e : Own S.St) (he : e.xs.Nodup) (hn : e.xs.length = S.nOut) (ys s) (a : Abs) :
    (wrap lowReal (tests (M := M) e ys) s).Wp (Move S M) a fun r a' => r.2 = s ∧
      After S [] (pts (j, e)) a a' ∧ (r.1 → e.i ∉ a.1.corrupt →
        (∀ p ∈ pts (j, e), p ∉ a.1.given) → a'.2.2 ∨ pts (j, e) ⊆ a'.2.1.used) := by
  have sub : ∀ xy ∈ e.xs.zip ys, (e.i, e.tag, xy.1) ∈ pts (j, e) := fun xy m =>
    List.mem_map_of_mem (List.of_mem_zip m).1
  rw [tests, List.take_of_length_le (by simp [hn]), wrap_map, Wp.map_iff]
  refine (wp_testList e.i e.tag _ (he.sublist (fst_zip ..)) s a).mono
    fun r a' ⟨h1, h2, h3⟩ => ⟨h1, h2.mono (List.Subset.refl _) fun p m => ?_, fun ok c fr => ?_⟩
  · obtain ⟨xy, n, rfl⟩ := List.mem_map.1 m; exact sub xy n
  · simp only [decide_eq_true_eq] at ok
    refine (h3 ok.2 c fun xy m => fr _ (sub xy m)).imp_right fun z p m => ?_
    obtain ⟨x, n, rfl⟩ := List.mem_map.1 m
    rw [← List.map_fst_zip (l₁ := e.xs) (l₂ := ys) ok.1.ge] at n
    obtain ⟨xy, n', rfl⟩ := List.mem_map.1 n
    exact z xy n'

theorem wrap_hideList (i t) (xs : List Bytes) (s : Bytes × List Triple) :
    wrap lowReal (xs.mapM fun x => (low (.hide (i, t, x)) : M.Adv Low (Low.Ans Leak) _)) s =
      .pure (xs.map fun _ => (), s.1, (xs.map (i, t, ·)).reverse ++ s.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, wrap_bind, low, wrap_call, lowReal] at ih ⊢
    simp [ih]

theorem length_nonces (n) : ∀ xs ∈ (nonces K n).support, xs.length = n := by
  induction n with
  | zero => simp [nonces]
  | succ n ih =>
    intro xs h
    simp only [nonces, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨y, -, l, hl, rfl⟩ := h
    simp [ih l hl]

theorem touches (i t) (xs : List Bytes) (s : Outer S) : xs.foldl (fun s x => s.touch (i, t, x)) s =
    { s with off := s.off || xs.any fun x => (i, t, x) ∈ s.low.2 } := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [Outer.touch, Bool.or_assoc]; rfl

theorem leaves_load (l : Load) (c : S.Clients) : (S.clients ⊤ (.load l) c).Leaves fun o =>
    o.2.keys.map (·.map S.cref) = c.keys.map (·.map S.cref) ++ [o.1.2] := by
  cases l with
  | full pk r => exact .bind _ fun _ => .pure (by simp)
  | short sh r =>
    simp only [Scheme.clients]
    split_ifs
    · exact .bind _ fun _ => .pure (by simp)
    · exact .pure (by simp)

theorem Inv.after {o : Outer S} {a a' : Abs} {gs} (h : Inv o a.1 a.2.1) (t : After S gs gs a a')
    (hg : ∀ p ∈ gs, p ∉ o.low.2) : Inv o a'.1 a'.2.1 :=
  { h with j := h.j.book t.keys t.corrupt t.seen t.grow.1 (t.grow.2 h.j.paid) fun p m =>
      ⟨fun c => (t.given p c).resolve_right (hg p · m), fun c => (t.tested p c).resolve_right (hg p · m)⟩ }

theorem Inv.quiet {o : Outer S} {a a' : Abs} (h : Inv o a.1 a.2.1) (t : Quiet S a a') :
    Inv o a'.1 a'.2.1 := h.after (t.after [] []) (by simp)

/-! ### One call -/

def Post (o : Outer S) (a : Abs) (o' : Outer S) (a' : Abs) : Prop :=
  o'.Bad = true ∨ a'.2.2 ∨ Meet a.1 a.2.1 o.low.2 o'.low.2 ∨ Inv o' a'.1 a'.2.1

theorem Post.ok {o o' : Outer S} {a a'} (h : Inv o' a'.1 a'.2.1) : Post o a o' a' := .inr (.inr (.inr h))
theorem Post.of_off {o o' : Outer S} {a a'} (h : o'.off = false → Inv o' a'.1 a'.2.1) : Post o a o' a' := by
  cases e : o'.off
  · exact .ok (h e)
  · exact .inl (by simp [Outer.Bad, e])

variable {o : Outer S} {a : Abs} (h : Inv o a.1 a.2.1)
include h

theorem wp_eval (i t req) : (outer (M := M) K lim (.eval i t req) o).Wp (Move S M) a
    fun r a' => Post o a r.2 a' := by
  simp only [outer]
  split_ifs with c
  · exact .ok h
  simp only [Outer.run, core, Wp.bind_iff, Wp.map_iff]
  split
  · rename_i x k hx hk
    simp only [wrap_map, wrap_alone, Wp.map_iff]
    refine wp_hon (.true _) fun r a' _ t => ?_
    have h' := h.quiet t
    obtain ⟨l, _ | r⟩ := r
    · exact .ok { h' with }
    · obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨m, k⟩ := find_some he
      exact .ok ⟨h'.keys, h'.held, h'.j.answer (.inr ⟨rfl, e, m, k⟩) (fun e' m' k' => by
        cases same_of_nodup h.j.nodup m' m (h.j.uniq _ m' _ m (k'.trans k.symm)); simp [hr])
        (List.Subset.refl _) h'.j.paid⟩
  · rename_i hx
    simp only [wrap_map, low, wrap_call, lowReal, Wp.map_iff]
    rintro ⟨l, _ | r⟩ a' u
    · exact .ok { h.quiet (quiet_of u rfl id) with }
    have hb : a'.1 = a.1.answer (i, t, S.reqId req) := u.1
    have sv : ∀ p, Srvd S (((i, t, req), r) :: o.f.answers) p ↔ (i, t, S.reqId req) = p ∨ Srvd S o.f.answers p := by
      simp [Srvd]
    show Wp _ (_ <$> _ <$> wrap lowReal (_ >>= _) _) _ _
    simp only [wrap_bind, wrap_call, lowReal, Wp.map_iff, Wp.bind_iff, Wp.pure_iff']
    split
    · rename_i j e he
      obtain ⟨m, k⟩ := find_some (c := o.core) he
      have hr : e.reply = none := by
        rcases z : e.reply with _ | x
        · rfl
        rcases y : o.core.keys[i]?.join with _ | y'
        · refine (c ?_).elim
          rw [← h.keys, List.getElem?_map]
          rcases y' : o.core.keys[i]? with _ | _ | _ <;> simp_all
        · exact (hx x y' (by rw [show o.core.find i t req = _ from he]; exact z) y).elim
      have e4 : a'.1.keys = a.1.keys ∧ a'.1.corrupt = a.1.corrupt ∧ a'.1.given = a.1.given ∧
          a'.1.tested = a.1.tested ∧ ∀ p, (i, t, S.reqId req) ≠ p → (p ∈ a'.1.seen ↔ p ∈ a.1.seen) := by
        rw [hb]; unfold Book.answer; split_ifs <;> simp +contextual [eq_comm]
      simp only [wrap_bind, wrap_alone, Wp.bind_iff, Wp.map_iff]
      refine wp_hon (.true _) fun f a₂ _ q => ?_
      obtain ⟨⟨l', _ | ys⟩, st⟩ := f
      · exact .inl (by simp [Outer.Bad])
      refine (wp_tests (j := j) e (h.j.xs _ m).1 (h.j.xs _ m).2.1 ys _ a₂).mono fun ⟨ok, s⟩ a₃ ⟨e1, e2, e3⟩ => ?_
      cases ok
      · exact .inl (by simp [Outer.Bad])
      cases e1
      by_cases g : a₃.2.2
      · exact .inr (.inl g)
      have gr := (u.2.1.trans (q.after [] []).grow).trans e2.grow
      refine .ok ⟨h.keys, h.held, h.j.update (w' := { e with reply := some r }) m rfl rfl rfl rfl rfl (fun k' x hx => ?_) (fun _ x hx => ⟨x, hx⟩)
        (by rw [e2.keys, q.1, e4.1]) (by rw [e2.corrupt, q.1, e4.2.1]) (fun p x => (sv p).2 (.inr x))
        (fun p x => ?_) gr.1 (gr.2 h.j.paid) (fun p x => by simpa [q.1, e4.2.2.1] using e2.given p x)
        (fun p x => by simpa [q.1, e4.2.2.2.1] using e2.tested p x) (fun _ => hr) fun _ x => ?_⟩
      · by_cases z : k' = j
        · exact .inr ⟨z, x, hx, rfl, fun _ _ => (sv _).2 (.inl k.symm)⟩
        · exact .inl ⟨z, hx⟩
      · have : (i, t, S.reqId req) ≠ p := fun z => by simpa using x (z ▸ k.symm)
        exact ⟨(sv p).trans (or_iff_right this), by rw [e2.seen, q.1]; exact e4.2.2.2.2 p this⟩
      · refine (e3 rfl (by rwa [q.1, e4.2.1]) ?_).resolve_left g
        rw [q.1, e4.2.2.1]
        exact fun p mp => (h.j.fresh _ m hr x p mp).1
    · rename_i hn
      have : o.core.find i t req = none := by
        rcases z : o.core.find i t req with _ | ⟨j, e⟩
        exacts [rfl, (hn j e z).elim]
      exact .ok ⟨h.keys, h.held, h.j.answer (.inl hb) (fun e m k => (find_none this e m k).elim)
        u.2.1.1 (u.2.1.2 h.j.paid)⟩

theorem wp_start (k t' xs) : (outer (M := M) K lim (.cli (.start k t' xs)) o).Wp (Move S M) a
    fun r a' => Post o a r.2 a' := by
  simp only [outer]
  split
  · exact .ok { h with j := h.j.skip }
  rename_i ref href
  simp only [Outer.run, core, Wp.map_iff]
  split
  · exact .ok { h with j := h.j.skip }
  rename_i ck hck
  split
  · exact .ok { h with j := h.j.skip }
  rename_i i hi
  split_ifs
  · simp only [wrap_map, wrap_alone, Wp.map_iff]
    exact wp_hon (.true _) fun r a' _ t => .ok { h.quiet t with j := (h.quiet t).j.skip }
  simp only [wrap_bind, wrap_coin, wrap_hideList, wrap_alone, Wp.bind_iff, Wp.map_iff, Wp.coin_iff, Wp.pure_iff]
  intro ys hys
  refine wp_hon (.true _) fun r a' _ t => ?_
  have h' := h.quiet t
  obtain ⟨l, _ | r⟩ := r
  · exact .ok ⟨h.keys, h.held, h'.j.skip.hide (List.subset_append_right ..)⟩
  by_cases mt : Meet a.1 a.2.1 o.low.2 ((ys.map (i, t', ·)).reverse ++ o.low.2)
  · exact .inr (.inr (.inl mt))
  refine .of_off fun c => ?_
  simp only [Meet, not_or, not_not, not_exists, not_and] at mt
  obtain ⟨n1, -, n3⟩ := List.nodup_append.1 mt.1
  have c : o.f.fresh S.reqId ref t' r.1 = true ∧ xs.length = S.nOut := by
    by_contra z
    simp only [Option.map_some, Option.any_some, z, not_false_eq_true, decide_true,
      Bool.or_true] at c
    cases c
  have er : S.cref ck = ref := by
    rw [← h.held, List.getElem?_map] at href
    rcases y : o.core.clients.keys[k]? with _ | _ | _ <;> simp_all
  rw [h.keys, er] at hi
  simp only [Fn.fresh, Fn.owner, hi, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, served_iff, started_iff] at c
  refine ⟨h.keys, h.held, h'.j.start (e := ⟨ref, t', r.1, xs, true⟩)
    (w := ⟨i, t', xs.map List.length, r.1, ys, r.2, r.2, none⟩) ⟨hi, rfl, rfl, rfl, c.2⟩ rfl (fun e m z => c.1.1 ⟨e, m, z⟩) c.1.2
    ⟨(List.nodup_reverse.1 n1).of_map _, length_nonces _ _ hys⟩ (List.subset_append_right ..)
    fun p m => ?_⟩
  have m' : p ∈ (ys.map (i, t', ·)).reverse := List.mem_reverse.2 m
  have no : p ∉ o.low.2 := fun z => n3 p m' p z rfl
  refine ⟨List.mem_append_left _ m', no, fun z => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
  rw [t.1] at z ⊢
  exact (mt.2 _ (List.mem_append_left _ m') no z).2

theorem wp_finish (j resp) : (outer (M := M) K lim (.cli (.finish j resp)) o).Wp (Move S M) a
    fun r a' => Post o a r.2 a' := by
  simp only [outer]
  split
  · exact .ok h
  rename_i e he
  split_ifs
  · exact .ok h
  obtain ⟨w, m, f, op⟩ := h.j.sess j e he
  simp only [Outer.run, core, lookup_of_mem h.j.nodup m, wrap_bind, wrap_alone, Wp.bind_iff, Wp.map_iff]
  refine wp_hon (.true _) fun r a' _ t => ?_
  have h' := h.quiet t
  have up : ∀ (w' : Own S.St) (a₃ : Abs) fl, w' = { w with st := w'.st, reply := w'.reply } →
      After S [] (if w'.reply.isSome then pts (j, w) else []) a' a₃ → (w'.reply = none → w.reply = none) →
      (w'.reply.isSome → w.i ∉ a'.1.corrupt → pts (j, w) ⊆ a₃.2.1.used) →
      Inv { o with f.sessions := o.f.sessions.set j (some { e with isOpen := false })
                   core := { o.core.put j w' with failed := fl } } a₃.1 a₃.2.1 := by
    intro w' a₃ fl e1 e2 e3 e4
    refine ⟨h.keys, h.held, h'.j.update m (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
      (fun k x hx => ?_) (fun k x hx => ?_) e2.keys e2.corrupt (fun _ => id)
      (fun _ _ => by rw [e2.seen]; simp) e2.grow.1 (e2.grow.2 h'.j.paid)
      (fun p x => by simpa using e2.given p x) (fun p x => (e2.tested p x).imp_right fun z => ?_) e3 e4⟩
    · by_cases z : k = j
      · subst z
        rw [List.getElem?_set_self (join_lt he)] at hx
        cases hx
        exact .inr ⟨rfl, e, he, rfl, nofun⟩
      · rw [List.getElem?_set_ne (Ne.symm z)] at hx
        exact .inl ⟨z, hx⟩
    · by_cases z : k = j
      · subst z; exact ⟨_, by rw [List.getElem?_set_self (join_lt he)]; rfl⟩
      · exact ⟨x, by rwa [List.getElem?_set_ne (Ne.symm z)]⟩
    · split_ifs at z with y
      exacts [⟨z, y⟩, nomatch z]
  refine Wp.mono (p := fun b a₃ => b.2 = o.low ∧ (b.1.2.failed = true ∨ a₃.2.2 ∨
    Inv { o with f.sessions := o.f.sessions.set j (some { e with isOpen := false }), core := b.1.2 }
      a₃.1 a₃.2.1)) ?_ ?_
  · split
    · rename_i ys _
      split
      · rename_i x hx
        exact ⟨rfl, .inr (.inr (up _ _ _ rfl (.refl ..) (by simp) fun _ => h'.j.used _ m (by simp [hx])))⟩
      · rename_i hx
        simp only [wrap_bind, Wp.bind_iff]
        refine (wp_tests (j := j) w (h.j.xs _ m).1 (h.j.xs _ m).2.1 ys _ a').mono fun ⟨ok, s⟩ a₃ ⟨e1, e2, e3⟩ => ⟨e1, ?_⟩
        cases ok
        · exact .inl (by simp)
        by_cases g : a₃.2.2
        · exact .inr (.inl g)
        exact .inr (.inr (up _ _ _ rfl e2 (by simp) fun _ x =>
          (e3 rfl x fun p mp => (h'.j.fresh _ m hx x p mp).1).resolve_left g))
    · exact ⟨rfl, .inr (.inr (up _ _ o.core.failed rfl (.refl ..) id (h'.j.used _ m)))⟩
  rintro ⟨⟨r', c'⟩, _⟩ a₃ ⟨rfl, hb⟩
  split
  · simp only [touches, Wp.bind_iff]
    refine (wp_values _ _ _ a₃).mono fun ys a₄ z => ?_
    rcases hb with hb | hb | hb
    · exact .inl (by simp [Outer.Bad, show c'.failed = true from hb])
    · exact .inr (.inl (z.flag hb))
    refine .of_off fun c => { hb.after (z.mono (List.Subset.refl _) (by simp)) fun p x y => ?_ with }
    obtain ⟨u, x', rfl⟩ := List.mem_map.1 x
    simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at c
    exact c.1.1.2 u (List.mem_of_mem_take x') y
  · rcases hb with hb | hb | hb
    · exact .inl (by simp [Outer.Bad, show c'.failed = true from hb])
    · exact .inr (.inl hb)
    · exact .ok { hb with }

theorem wp_outer (q) : (outer (M := M) K lim q o).Wp (Move S M) a fun r a' => Post o a r.2 a' := by
  rcases q with ⟨_, c⟩ | src | i | i | ⟨i, t, req⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact c.elim
  · simp only [outer, Outer.run, core, wrap_map, low, wrap_call, lowReal, Wp.map_iff]
    rintro r ⟨b, f, g⟩ ⟨rfl, t, -⟩
    refine .of_off fun c => ⟨by simp [h.keys], h.held, (h.j.key fun k e m => ?_).book rfl rfl rfl t.1
      (t.2 h.j.paid) fun _ _ => ⟨id, id⟩⟩
    obtain ⟨k, e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp [e', m] at c
  · simp only [outer]
    split_ifs with c
    · exact .ok h
    simp only [Outer.run, core, wrap_map, low, wrap_call, lowReal, Wp.map_iff]
    rintro r ⟨b, f, g⟩ ⟨rfl, t, -⟩
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 c
    have : S.note a.1 (.corrupt i) r = { a.1 with corrupt := i :: a.1.corrupt } :=
      if_pos (h.j.nkeys ▸ join_lt hk)
    exact .ok ⟨h.keys, h.held, (h.j.corrupt' i).book (by rw [this]) (by rw [this]) (by rw [this]) t.1
      (t.2 h.j.paid) fun _ _ => by rw [this]; exact ⟨id, id⟩⟩
  · simp only [outer]
    split_ifs with c
    · exact .ok h
    simp only [Outer.run, core, wrap_map, low, wrap_call, lowReal, Wp.map_iff]
    exact fun r a' t => .ok (h.quiet (quiet_of t rfl id))
  · exact wp_eval h ..
  · simp only [outer]
    split_ifs with c
    · exact .ok h
    simp only [Wp.map_iff]
    exact fun r a' t => .of_off fun c => { h.after ((after_value t).mono (List.Subset.refl _) (by simp))
      (by simp [Outer.touch] at c; simpa using c.2) with }
  · simp only [outer]
    split_ifs with c
    · exact .ok h
    simp only [Wp.map_iff]
    exact fun r a' t => .of_off fun c => { h.after ((after_check t).mono (by simp) (List.Subset.refl _))
      (by simp [Outer.touch] at c; simpa using c.2) with }
  · simp only [outer, Outer.run, core, wrap_map, wrap_alone, Wp.map_iff]
    exact wp_hon (leaves_load l _) fun r a' e t =>
      .ok { h.quiet t with held := e.trans (by rw [h.held]) }
  · exact wp_start h ..
  · exact wp_finish h ..

omit h

theorem failed_core (q) (c : Core S) (hc : c.failed = true) :
    (core (M := M) K q c).Leaves fun r => r.2.failed = true := by
  cases q <;> simp only [core] <;> repeat' first
    | exact .pure hc
    | (refine .pure ?_; simp [hc])
    | exact .map _ fun _ => hc
    | (refine .map _ fun _ => ?_; simp [hc]; done)
    | (refine .map _ fun x => ?_; obtain ⟨_, _ | _⟩ := x <;> exact hc)
    | split
    | refine .bind _ fun _ => ?_

theorem bad_run (q) (o : Outer S) (ho : o.Bad = true) :
    (o.run (M := M) K q).Leaves fun r => r.2.Bad = true := by
  rw [Outer.run, wrap_eq]
  cases e : o.off
  · exact ((failed_core q _ (by simpa [Outer.Bad, e] using ho)).under _ _).map' fun _ x =>
      by simp [Outer.Bad, x]
  · exact .map _ fun _ => by simp [Outer.Bad]

theorem bad_more {o o' : Outer S} (ho : o.Bad = true) (h1 : o.off = true → o'.off = true)
    (h2 : o'.core = o.core) : o'.Bad = true := by
  simp only [Outer.Bad, Bool.or_eq_true, h2] at ho ⊢; exact ho.imp_left h1

theorem bad_outer (q) (o : Outer S) (ho : o.Bad = true) :
    (outer (M := M) K lim q o).Leaves fun r => r.2.Bad = true := by
  rcases q with ⟨_, c⟩ | src | i | i | ⟨i, t, req⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact c.elim
  all_goals simp only [outer, touches]
  · exact (bad_run _ _ ho).map' fun _ x => bad_more x (by simp +contextual) rfl
  · split_ifs
    exacts [.pure ho, bad_run (K := K) (.corrupt i) _ (by exact ho)]
  · split_ifs
    exacts [.pure ho, bad_run (K := K) (.upkeep i) _ ho]
  · split_ifs
    · exact .pure ho
    refine (bad_run _ _ ho).then fun _ x => ?_
    split_ifs
    exacts [.pure x, (bad_run _ _ x).map' fun _ x => x]
  · split_ifs
    exacts [.pure ho, .map _ fun _ => bad_more ho (by simp +contextual [Outer.touch]) rfl]
  · split_ifs
    exacts [.pure ho, .map _ fun _ => bad_more ho (by simp +contextual [Outer.touch]) rfl]
  · exact (bad_run _ _ ho).map' fun _ x => bad_more x (by simp +contextual) rfl
  · split
    exacts [.pure ho, (bad_run _ _ ho).map' fun _ x => bad_more x (by simp +contextual) rfl]
  · split
    · exact .pure ho
    split_ifs
    · exact .pure ho
    refine (bad_run _ _ ho).then fun _ x => ?_
    split
    exacts [.bind _ fun _ => .pure (bad_more x (by simp +contextual) rfl),
      .pure (bad_more x (by simp +contextual) rfl)]

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak}

theorem mem_zP {T : Triple → O} {q} {s : ZP (S := S) X} {post}
    (w : (wrapH (outer K lim) q s.1).Wp (Move S M) (abs s.2.1) post) :
    ∀ o ∈ ((zP K X lim q s).eval T).support, post (o.1, o.2.1) (abs o.2.2.1) ∧
      (o.2.2.2 ↔ s.2.2 ∨ Meet s.2.1.1.1 s.2.1.1.2.2 s.1.low.2 o.2.1.low.2) := by
  intro o ho
  rw [zP, eval_map] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨wp_sound T w o ho', Iff.rfl⟩

theorem wp_leaves {c : M.Adv Srv (Srv.Ans Leak) β} {p} (hc : c.Leaves p) (a : Abs) :
    c.Wp (Move S M) a fun r _ => p r := by
  induction hc generalizing a with
  | pure x => exact x
  | query _ ih => exact fun r a' _ => ih r a'
  | sample _ ih => exact fun b _ => ih b a

theorem bad_step (T : Triple → O) (q) (s : ZP (S := S) X) (h : s.Bad) :
    ∀ o ∈ ((zP K X lim q s).eval T).support, o.2.Bad := by
  intro o ho
  rcases h with h | h | h
  · refine .inl (mem_zP (post := fun r _ => r.2.Bad = true) (wp_leaves ?_ _) o ho).1
    rcases q with q | q
    exacts [.map _ fun _ => h, bad_outer q _ h]
  · exact .inr (.inl (mem_zP (wp_guess _ h) o ho).1)
  · exact .inr (.inr ((mem_zP (wp_leaves (.true _) _) o ho).2.2 (.inl h)))

theorem exists_inv (T : Triple → O) : ∃ I : ZP (S := S) X → Prop,
    I ({}, (({}, X.init, {}), [], False), False) ∧ (∀ s, I s → s.Inv₀) ∧
    ∀ q s, I s → ∀ o ∈ ((zP K X lim q s).eval T).support, o.2.Bad ∨ I o.2 := by
  refine ⟨fun s => Inv s.1 s.2.1.1.1 s.2.1.1.2.2, ⟨rfl, rfl, ?_⟩, fun _ h => h.zero, fun q s h o ho => ?_⟩
  · constructor <;> simp [Srvd, Scheme.Paid]
  have := mem_zP (post := fun r a' => Post s.1 (abs s.2.1) r.2 a') (by
    rcases q with q | q
    · exact fun r a' t => .ok (Inv.quiet (a := abs s.2.1) h t)
    · exact wp_outer (a := abs s.2.1) h q) o ho
  rcases this.1 with c | c | c | c
  exacts [.inl (.inl c), .inl (.inr (.inl c)), .inl (.inr (.inr (this.2.2 (.inr c)))), .inr c]

end Sylvanite.Final.Uc.Wrap
