import Sylvanite.Proof.Math.Uc.RefuseT11Fin
/-! The bookkeeper asks only operations on which the ghost and the desk agree. -/
open ENNReal
namespace Sylvanite.Final.Uc.T11
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {α β : Type}
set_option linter.unusedSectionVars false
variable {g : Ghost C F} {b : Books F}

variable (U bytes H) in
def Ok (g : Ghost C F) (c : BProg Q A O F Leak α) (p : α → Ghost C F → Prop) : Prop :=
  ∀ tb t, Rel U H (g, tb) t → Agree U H p (c.run (hL U bytes H) (g, tb)) (c.run (hR U bytes H) t)

namespace Ok
variable {p : α → Ghost C F → Prop} {q : β → Ghost C F → Prop} {c : BProg Q A O F Leak α}

theorem pure {a} (h : p a g) : Ok U bytes H g (Pure.pure a) p := fun _ _ r =>
  Agree.pure fun _ => ⟨rfl, r, h⟩

theorem bind {k : α → BProg Q A O F Leak β} (h : Ok U bytes H g c p)
    (hk : ∀ a g', p a g' → Ok U bytes H g' (k a) q) : Ok U bytes H g (c >>= k) q := fun tb t r => by
  rw [run_bind, run_bind]
  refine (Lift.bind (h tb t r) ?_).mono (fun _ _ x => x) (add_zero _).le
  rintro ⟨a, g', tb'⟩ - ⟨a', t'⟩ - (e | ⟨e, r, e'⟩)
  · exact Lift.of_forall fun o ho _ _ => .inl
      (run_inv (hL U bytes H) (fun s => Bad P H s.1) hL_bad _ _ e o ho)
  · cases e; exact hk a g' e' tb' t' r

theorem map {k : α → β} (h : Ok U bytes H g c p) (hk : ∀ a g', p a g' → q (k a) g') :
    Ok U bytes H g (k <$> c) q := h.bind fun a g' e => pure (hk a g' e)

theorem pub (c : Comp Q (fun _ => A) α) : Ok U bytes H g (pub c) fun _ g' => g' = g := fun tb t r => by
  have : ∀ {σ} (h : ∀ q : BQ Q A F, σ → PMF (BR Q A O F Leak q × σ)),
      (∀ q s, h (.inl (.inr q)) s = PMF.pure (H q, s)) → ∀ s,
      (Uc.pub c : BProg Q A O F Leak α).run h s = (c.eval H).map (·, s) := fun h e s => by
    rw [Uc.pub, alone, hon, subst_subst, run_subst, ← eval_eq_run]; simp [e]
  rw [this _ hL_hash, this _ hR_hash]
  exact Agree.of_map fun _ _ _ => ⟨rfl, r, rfl⟩

theorem good (h : Good H g.servers → Ok U bytes H g c p) : Ok U bytes H g c p := fun tb t r =>
  h r.good tb t r
end Ok

/-- What the invariant reads of the books. -/
def view (b : Books F) := (b.f.keys, b.f.held, b.own, b.loads, b.number, b.starts,
  b.f.sessions.map (·.map (·.ref)))

variable (H) in
structure Inv (b : Books F) (g : Ghost C F) : Prop where
  keys : b.f.keys = g.servers.keys.map (·.map fun k => S.ref k.1)
  own : ∀ (i : ℕ) pk n, b.own[i]?.join = some (pk, n) → Pre H g (.start i pk n [] [] : Op Q F)
  ownLen : b.own.length = g.servers.keys.length
  ownSome : ∀ i : ℕ, (g.servers.keys[i]?.join).isSome → (b.own[i]?.join).isSome
  loads : b.loads = g.clients.keys.length
  starts : b.starts = (Ghost.skel g).2.2.length
  number : b.number.length = (view b).2.2.2.2.2.2.length
  sess : ∀ (j : ℕ) r n, (view b).2.2.2.2.2.2[j]?.join = some r → b.number[j]?.join = some n →
    some r ∈ b.f.held ∧ n < b.starts ∧
      Pre H g (if some r ∈ b.f.keys then .finish n [] else .cli (.finish n []) : Op Q F)

theorem Inv.congr {b' : Books F} {g' : Ghost C F} (h : Inv H b g) (e : view b' = view b)
    (e' : Ghost.skel g' = Ghost.skel g) : Inv H b' g' := by
  have a := e
  have a' := e'
  simp only [view, Ghost.skel, Prod.mk.injEq] at a a'
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := a
  obtain ⟨b1, b2, -⟩ := a'
  refine ⟨by rw [a1, b1, h.keys], ?_, by rw [a3, b1, h.ownLen], by rw [a3, b1]; exact h.ownSome,
    by rw [a4, b2, h.loads], by rw [a6, e', h.starts], by rw [a5, e, h.number], ?_⟩
  · simpa only [Pre, a3, b1, b2] using h.own
  · rw [e, a5, a2, a6, a1]
    intro j r n x y
    refine (h.sess j r n x y).imp_right (.imp_right ?_)
    split <;> simp only [Pre, e', imp_self]

theorem Inv.key (h : Inv H b g) {i : ℕ} {r} (e : b.f.keys[i]?.join = some r) :
    ∃ k, g.servers.keys[i]?.join = some k ∧ S.ref k.1 = r := by
  rw [h.keys, List.getElem?_map] at e
  rcases c : g.servers.keys[i]? with _ | _ | k <;> simp_all

theorem owner_key {f : Fn} {r i} (e : f.owner r = some i) : f.keys[i]?.join = some r := by
  obtain ⟨h, e, -⟩ := List.idxOf?_eq_some_iff.1 e
  simp [List.getElem?_eq_getElem h, e]

/-- The invariant's part of both states is unchanged. -/
abbrev Same (b : Books F) (g : Ghost C F) (o : α × Books F) (g' : Ghost C F) : Prop :=
  view o.2 = view b ∧ Ghost.skel g' = Ghost.skel g

/-- Key `i` has reference `r`. -/
def Has (g : Ghost C F) (i : ℕ) (r : Bytes) : Prop := ∃ k, g.servers.keys[i]?.join = some k ∧ S.ref k.1 = r

theorem Has.congr {g' : Ghost C F} {i r} (h : Has g i r) (e : Ghost.skel g' = Ghost.skel g) : Has g' i r := by
  rwa [Has, show g'.servers.keys = g.servers.keys from congrArg Prod.fst e]

theorem view_spend {f f' : Fn} {i t n} (e : f.spend i t n = some f') :
    f'.keys = f.keys ∧ f'.held = f.held ∧ f'.sessions = f.sessions := by
  unfold Fn.spend at e
  split_ifs at e <;> cases e <;> exact ⟨rfl, rfl, rfl⟩

variable {free : Q → Prop} (hs : Static U bytes free) (hl : Laws U bytes H)
include hs hl

theorem ok_op (q : Op Q F) (hp : Pre H g q) : Ok U bytes H g (op q) fun r g' => Eff H g g' q r := by
  rintro tb ⟨d, sv, cl⟩ r
  rw [op, call, run_ask, run_ask]
  rcases q with q | (_ | _ | _) | _ | _ | _ | _ | _
  · by_cases e : ∃ i t r, q = .eval i t r
    · obtain ⟨i, t, r', rfl⟩ := e; exact step_eval hl _ _ _ r
    · exact step_srv hl q (fun i t r c => e ⟨i, t, r, c⟩) r
  exacts [step_load hl _ r, step_cstart hl _ _ _ r, step_cfinish hl _ _ r hp, step_start hs hl _ _ _ _ _ r hp,
    step_finish hl hs _ _ r hp, step_test hs hl _ _ _ r hp, step_out hl _ _ _ r, step_last _ _ r]

theorem ok_search {p : Triple} {r} (f : F → F) (l : List F) (h : Has g p.1 r) :
    Ok U bytes H g (search p r f l) fun _ g' => Ghost.skel g' = Ghost.skel g := by
  induction l generalizing g with
  | nil => exact .pure rfl
  | cons a l ih =>
    refine (ok_op hs hl (.test p r (f a)) h).bind fun x g' e => ?_
    split
    · exact .pure e
    · simpa using (ih (h.congr e)).map (k := id) fun _ _ c => c.trans e

theorem ok_hash (q : Q) (h : Inv H b g) : Ok U bytes H g (bookHash P q b) (Same b g) := by
  unfold bookHash
  split
  swap; · exact (Ok.pub _).map fun _ _ e => ⟨rfl, e ▸ rfl⟩
  split
  swap; · exact (Ok.pub _).map fun _ _ e => ⟨rfl, e ▸ rfl⟩
  rename_i i e
  have k : Has g i _ := h.key (owner_key e)
  refine (ok_op hs hl (.test (i, _, _) _ _) k).bind fun x g' e => ?_
  split
  · refine (ok_op hs hl (.last ..) trivial).map fun _ _ c => ⟨?_, c.trans e⟩
    dsimp only
    split
    · rfl
    split
    · rename_i c; simp [view, view_spend c]
    · rfl
  · exact (ok_search hs hl _ _ (k.congr e)).bind fun _ _ c =>
      (ok_op hs hl (.last ..) trivial).map fun _ _ c' => ⟨rfl, c'.trans (c.trans e)⟩

theorem ok_out (n) {p : Triple} {r} (δ) (h : Has g p.1 r) :
    Ok U bytes H g (bookOut P bytes n p r δ b) (Same b g) := by
  have o := fun {g : Ghost C F} δ n => ok_op (g := g) hs hl (.out p δ n) trivial
  unfold bookOut
  dsimp only
  split_ifs
  · exact (o _ _).map fun _ _ e => ⟨rfl, e⟩
  · split <;> exact (o _ _).map fun _ _ e => ⟨rfl, e⟩
  · exact (o _ _).map fun _ _ e => ⟨rfl, e⟩
  · refine (ok_search hs hl _ _ h).bind fun _ _ c => ?_
    split <;> exact (o _ _).map fun _ _ e => ⟨rfl, e.trans c⟩

theorem ok_outs (n) {i r} (t l) (h : Has g i r) :
    Ok U bytes H g (bookOuts P bytes n i r t l b) (Same b g) := by
  induction l generalizing g b with
  | nil => exact .pure ⟨rfl, rfl⟩
  | cons a l ih =>
    exact (ok_out hs hl n _ h).bind fun _ _ e =>
      (ih (h.congr e.2)).map fun _ _ c => ⟨c.1.trans e.1, c.2.trans e.2⟩

theorem ok_value {i r} (t x) (h : Has g i r) : Ok U bytes H g (bookValue P bytes i r t x b) (Same b g) := by
  refine (Ok.pub _).bind fun ⟨l, ok⟩ _ e => ?_
  subst e
  dsimp only
  split
  exacts [(ok_out hs hl 0 _ h).map fun _ _ e => e, .pure ⟨rfl, rfl⟩]

theorem ok_call (lim n m) (q : Call free) (h : Inv H b g) :
    Ok U bytes H g (bookCall P bytes lim n m q b) fun o g' => o.2.dead ∨ Inv H o.2 g' := by
  have same : ∀ {γ} {o : γ × Books F} {g'}, Same b g o g' → o.2.dead ∨ Inv H o.2 g' :=
    fun e => .inr (h.congr e.1 e.2)
  rcases q with _ | src | i | i | _ | _ | _ | ld | ⟨k, t, xs⟩ | ⟨j, resp⟩ <;> simp only [bookCall]
  · exact (Ok.pub _).map fun _ _ e => same ⟨rfl, e ▸ rfl⟩
  · refine (ok_op hs hl (.srv (.key src)) trivial).bind fun r g₁ ⟨k, e, c⟩ => ?_
    simp only [Ghost.skel, Prod.mk.injEq] at e
    have pre : ∀ {g₂ : Ghost C F} {q : Op Q F}, g.servers.keys <+: g₂.servers.keys →
        g.clients.keys <+: g₂.clients.keys → (Ghost.skel g₂).2.2 = (Ghost.skel g).2.2 →
        (∀ p r v, q ≠ .test p r v) → Pre H g q → Pre H g₂ q := fun {g₂ q} a1 a2 a3 a4 a => by
      rcases q with q | (_ | _ | _) | _ | _ | _ | _ | _ <;> try trivial
      · rwa [Pre, a3]
      · obtain ⟨sk, l, ck, x, y, z⟩ := a
        exact ⟨sk, l, ck, join_prefix a1 x, join_prefix a2 y, z⟩
      · rwa [Pre, a3]
      · exact absurd rfl (a4 _ _ _)
    rcases k with _ | k <;> simp only [c, Option.map]
    · refine .pure (.inr ⟨by simp [e.1, h.keys], fun i pk n x => ?_, by simp [e.1, h.ownLen], fun i => ?_,
        by rw [e.2.1]; exact h.loads, by simpa [Ghost.skel, e.2.2] using h.starts, h.number,
        fun j r n x y => ?_⟩)
      · dsimp only at x
        rw [join_append] at x; split at x
        · cases x
        · exact pre (by simp [e.1]) (by simp [e.2.1]) e.2.2 nofun (h.own _ _ _ x)
      · dsimp only
        rw [e.1, join_append, join_append, h.ownLen]; split
        exacts [id, h.ownSome i]
      · refine (h.sess j r n x y).imp_right (.imp_right fun z => ?_)
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
        exact pre (by simp [e.1]) (by simp [e.2.1]) e.2.2 (by split <;> nofun) z
    refine Ok.good fun gd => (ok_op hs hl (.cli (.load _)) trivial).bind fun _ g₂ ⟨ck, e', c'⟩ => .pure ?_
    simp only [Ghost.skel, Prod.mk.injEq] at e'
    refine or_iff_not_imp_left.2 fun nd => ?_
    simp only [decide_eq_true_eq, not_or] at nd
    obtain ⟨s, hs', l, hm⟩ := gd.1 k (by simp [e.1])
    obtain ⟨l', ck', v, -⟩ := hl.honest.loads s hs' l k.1 k.2 hm
    obtain ⟨l'', v'⟩ := c' _ _ rfl
    cases Gives.eq v (Gives.may v')
    have p1 : g.servers.keys <+: g₂.servers.keys := by simp [e'.1, e.1]
    have p2 : g.clients.keys <+: g₂.clients.keys := by simp [e'.2.1, e.2.1]
    refine ⟨by simp [e'.1, e.1, h.keys], fun i pk n x => ?_, by simp [e'.1, e.1, h.ownLen], fun i => ?_,
      by simp [e'.2.1, e.2.1, h.loads], by simpa [Ghost.skel, e'.2.2, e.2.2] using h.starts, h.number,
      fun j r n x y => ?_⟩
    · dsimp only at x
      rw [join_append] at x; split at x
      · cases x
        exact ⟨k.1, _, ck', by simp [e'.1, e.1, ← h.ownLen, *], by simp [e'.2.1, e.2.1, h.loads], v⟩
      · exact pre p1 p2 (e'.2.2.trans e.2.2) nofun (h.own _ _ _ x)
    · dsimp only
      rw [e'.1, e.1, join_append, join_append, h.ownLen]; split
      exacts [id, h.ownSome i]
    · have := h.sess j r n x y
      refine ⟨this.1, this.2.1, ?_⟩
      have ne : r ≠ S.ref k.1 := fun c => nd.2 (c ▸ this.1)
      simp only [List.mem_append, List.mem_singleton, Option.some.injEq, ne, or_false]
      exact pre p1 p2 (e'.2.2.trans e.2.2) (by split <;> nofun) this.2.2
  · split
    exacts [.pure (.inr h), (ok_op hs hl (.srv (.corrupt i)) trivial).map fun _ _ e => same ⟨rfl, e⟩]
  · exact (ok_op hs hl (.srv (.upkeep i)) trivial).map fun _ _ e => same ⟨rfl, e⟩
  · refine (ok_op hs hl (.srv (.eval ..)) trivial).map fun r _ e => same ⟨?_, e⟩
    rcases r with ⟨_, _ | _⟩
    · rfl
    · simp only [Option.elim, Fn.grant]; split <;> rfl
  · split
    exacts [.pure (.inr h), (ok_value hs hl _ _ (h.key ‹_›)).map fun _ _ e => same e]
  · split
    · exact .pure (.inr h)
    exact (ok_value hs hl _ _ (h.key ‹_›)).bind fun _ _ e => (Ok.pub _).map fun _ _ c => same ⟨e.1, c ▸ e.2⟩
  · split_ifs
    · exact .pure (.inr { h with
        sess := fun j r n x y => (h.sess j r n x y).imp_left (List.mem_append_left _) })
    refine (ok_op hs hl (.cli (.load ld)) trivial).map fun r g' ⟨ck, e, _⟩ => .inr ?_
    have e' := e
    simp only [Ghost.skel, Prod.mk.injEq] at e
    refine ⟨by rw [e.1]; exact h.keys, fun i pk n x => ?_, by rw [e.1]; exact h.ownLen,
      by rw [e.1]; exact h.ownSome, by simp [e.2.1, h.loads], by rw [e']; exact h.starts, h.number,
      fun j r n x y => ?_⟩
    · obtain ⟨sk, l, ck, x, y, z⟩ := h.own _ _ _ x
      exact ⟨sk, l, ck, e.1 ▸ x, join_prefix (by simp [e.2.1]) y, z⟩
    · refine (h.sess j r n x y).imp (List.mem_append_left _) (.imp_right ?_)
      dsimp only
      split <;> simp only [Pre, e', imp_self]
  · split
    swap
    · refine .pure (.inr { h with number := by simpa [view] using h.number, sess := fun j r n x y => ?_ })
      simp only [view, List.map_append, List.map_cons, List.map_nil, Option.map_none] at x y
      rw [join_append] at x y
      split at x
      · cases x
      · exact h.sess j r n x (by rwa [if_neg (h.number ▸ ‹_›)] at y)
    rename_i ref k' hr _
    have fin : ∀ (r : List Leak × Option Bytes) dd (g' : Ghost C F) x, Ghost.skel g' =
        (g.servers.keys, g.clients.keys, (Ghost.skel g).2.2 ++ [x]) →
        (if some ref ∈ b.f.keys then x ≠ some none else x.join = none) → Inv H { b with
          f.sessions := b.f.sessions ++ [r.2.map (⟨ref, t, ·, xs, true⟩)]
          number := b.number ++ [some b.starts], starts := b.starts + 1, dead := dd } g' := by
      intro r dd g' x e c
      have e' := e
      simp only [Ghost.skel, Prod.mk.injEq] at e
      refine ⟨by rw [e.1]; exact h.keys, fun i pk n x => ?_, by rw [e.1]; exact h.ownLen,
        by rw [e.1]; exact h.ownSome, by rw [e.2.1]; exact h.loads, by simp [e', h.starts],
        by simpa [view] using h.number, fun j r' n x y => ?_⟩
      · simpa only [Pre, e.1, e.2.1] using h.own _ _ _ x
      simp only [view, List.map_append, List.map_cons, List.map_nil] at x y
      rw [join_append] at x y
      split at x
      · rw [if_pos (h.number ▸ ‹_›)] at y
        cases y
        obtain rfl : ref = r' := by rcases r with ⟨_, _ | _⟩ <;> simp_all
        refine ⟨List.mem_of_getElem? (keys_some hr), Nat.lt_succ_self _, ?_⟩
        dsimp only
        split <;> simp only [Pre, e', join_append, h.starts, if_true] <;> simpa [*] using c
      · have := h.sess j r' n x (by rwa [if_neg (h.number ▸ ‹_›)] at y)
        refine ⟨this.1, this.2.1.trans (Nat.lt_succ_self _), ?_⟩
        have c := this.2.2
        dsimp only
        split <;> simp only [*, Pre, join_append, if_true, if_false, if_neg (h.starts ▸ this.2.1.ne)] at c ⊢ <;>
          exact c
    split
    · rename_i i pk k e
      obtain ⟨i', o, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, e, c⟩ := Option.map_eq_some_iff.1 e
      cases c
      exact (ok_op hs hl (.start i pk k t _) (h.own _ _ _ e)).bind fun _ _ ⟨x, e, c⟩ => .pure (.inr
        (fin _ _ _ x e (by rwa [if_pos (List.mem_of_getElem? (keys_some (owner_key o)))])))
    · rename_i e
      have : some ref ∉ b.f.keys := fun c => by
        obtain ⟨i, o⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 c)
        obtain ⟨k, c, -⟩ := h.key (owner_key o)
        obtain ⟨a, c⟩ := Option.isSome_iff_exists.1 (h.ownSome i (by simp [c]))
        simp [show b.f.owner ref = some i from o, c] at e
      exact (ok_op hs hl (.cli (.start k' t xs)) trivial).bind fun _ _ ⟨x, e, c⟩ => .pure (.inr
        (fin _ _ _ x e (by rwa [if_neg this])))
  · split
    swap; · exact .pure (.inr h)
    rename_i e j' he hj
    split
    · exact .pure (.inr h)
    have v : view { b with f.sessions := b.f.sessions.set j (some { e with isOpen := false }) } = view b := by
      simp only [view, List.map_set, Prod.mk.injEq, true_and]
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_set]; split
      · subst i
        obtain ⟨hj, c⟩ := List.getElem?_eq_some_iff.1 (keys_some he)
        simp [hj, c]
      · rfl
    have pre := (h.sess j e.ref j' (by simp [view, keys_some he]) hj).2.2
    split
    · rename_i o
      rw [if_neg fun c => by simpa [show List.idxOf? _ _ = _ from o] using List.isSome_idxOf?.2 c] at pre
      refine (ok_op hs hl (.cli (.finish j' resp)) pre).map fun r _ c => same ⟨?_, c⟩
      dsimp only; split <;> exact v
    rename_i i o
    have k : Has g i e.ref := h.key (owner_key o)
    rw [if_pos (List.mem_of_getElem? (keys_some (owner_key o)))] at pre
    refine (ok_op hs hl (.finish j' resp) pre).bind fun ⟨l, δ⟩ g' c => ?_
    dsimp only
    split
    swap; · exact .pure (same ⟨v, c⟩)
    split
    · split
      · exact .pure (same ⟨v, c⟩)
      rename_i f hf
      refine (ok_outs hs hl _ _ _ (k.congr c)).map fun _ _ c' => same ⟨c'.1.trans (.trans ?_ v), c'.2.trans c⟩
      split at hf
      · cases hf; rfl
      · simp [view, view_spend hf]
    split
    · exact .pure (.inl rfl)
    · exact (ok_outs hs hl _ _ _ (k.congr c)).map fun _ _ c' => same ⟨c'.1.trans v, c'.2.trans c⟩

end Sylvanite.Final.Uc.T11
