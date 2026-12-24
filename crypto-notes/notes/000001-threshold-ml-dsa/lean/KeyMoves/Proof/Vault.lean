import KeyMoves.Proof.RealMid
import KeyMoves.Proof.Reads

/-! # Hidden streams of the signer may come from a private table -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k k₀ : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α : Type} {t : Pos T → Val T} {st s : State T} {tr : List (State T)}
  {nm : Named T} {p j : ℕ} {name su : T.Name} {key key' : Key T} {x : Setup T}

/-- A label of the signer with the hidden key under which places read it. -/
def Hid (D : Design T) (st : State T) (name : T.Name) (key : Key T) : Prop := ∃ su j x, Wrote st su j x ∧
  ((∃ U n, U ∈ (D.forest x.K x.kind x.L).family ∧ j ∉ U ∧ x.K.bad D ∩ x.L ⊆ U ∧ name = D.H (.seed su U (.other n)) ∧ key = x.node U) ∨
   ∃ l n, l ∈ (x.L \ x.K.bad D).erase j ∧ name = D.H (.link su (min j l) (max j l) (.other n)) ∧ key = x.pair l)
open Classical in
noncomputable def hidKey (D : Design T) (st : State T) (name : T.Name) : Option (Key T) := if h : ∃ key, Hid D st name key then some h.choose else none
/-- Under each such label the hidden key and the private table change places. -/
noncomputable def vault (D : Design T) (st : State T) : Equiv.Perm (Pos T) := Equiv.prodCongrLeft fun name => Equiv.swap (hidKey D st name) none
theorem vault_apply (o : Option (Key T)) : vault D st (o, name) = (Equiv.swap (hidKey D st name) none o, name) := rfl
theorem vault_none (h : ∀ key, ¬ Hid D st name key) (o : Option (Key T)) : vault D st (o, name) = (o, name) := by
  rw [vault_apply, hidKey, dif_neg (not_exists.2 h), Equiv.swap_self]; rfl

variable (hH : Injective D.H) (h : Trace D C k₀ (st :: tr))
include hH
theorem vault_inner {w : Word T} (hw : w.signer = false) (o : Option (Key T)) : vault D st (o, D.H w) = (o, D.H w) :=
  vault_none (by rintro _ ⟨_, _, _, -, ⟨_, _, -, -, -, e, -⟩ | ⟨_, _, -, e, -⟩⟩ <;> cases hH e <;> cases hw) o
include h
theorem Hid.hidden (a : Hid D st name key) : ¬ st.Knows D key := by
  obtain ⟨su, j, x, ⟨e, w⟩, a⟩ := a
  obtain ⟨K, kind, L, rid, list, who, c⟩ := h.accord hH e
  obtain ⟨hj, rfl⟩ := c.wrote w
  rcases a with ⟨U, n, hU, nj, hC, -, rfl⟩ | ⟨l, n, hl, -, rfl⟩
  exacts [c.seed_hidden hH h hj hU hC nj, c.pair_hidden hH h hj hl]
theorem Hid.unique (a : Hid D st name key) (b : Hid D st name key') : key = key' := by
  obtain ⟨su, j, x, ⟨e, w⟩, a⟩ := a
  obtain ⟨su', j', x', ⟨-, w'⟩, b⟩ := b
  obtain ⟨K, kind, L, rid, list, who, c⟩ := h.accord hH e
  obtain ⟨hj, rfl⟩ := c.wrote w
  rcases a with ⟨U, n, hU, nj, -, rfl, rfl⟩ | ⟨l, n, hl, rfl, rfl⟩ <;> rcases b with ⟨U', n', -, nj', -, f, rfl⟩ | ⟨l', n', hl', f, rfl⟩ <;>
    simp only [hH.eq_iff, reduceCtorEq, Word.seed.injEq, Word.link.injEq] at f
  · obtain ⟨rfl, rfl, -⟩ := f
    obtain ⟨hj', rfl⟩ := c.wrote w'
    exact c.node_eq hH hj hj' hU nj nj'
  · obtain ⟨rfl, f1, f2, -⟩ := f
    obtain ⟨hj', rfl⟩ := c.wrote w'
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (j = j' ∧ l = l') ∨ (j = l' ∧ l = j') := by omega
    exacts [rfl, c.pair_eq hH hj hj' (ne_of_mem_erase hl).symm]
theorem Hid.vault (a : Hid D st name key) : vault D st (none, name) = (some key, name) ∧ vault D st (some key, name) = (none, name) := by
  have : hidKey D st name = some key := by rw [hidKey, dif_pos ⟨key, a⟩, (Exists.choose_spec ⟨key, a⟩).unique hH h a]
  simp [vault_apply, this]
theorem vault_known (a : st.Knows D key) : vault D st (some key, name) = (some key, name) := by
  rw [vault_apply, Equiv.swap_apply_of_ne_of_ne _ (Option.some_ne_none key)]
  unfold hidKey; split
  · next e => exact fun f => e.choose_spec.hidden hH h (Option.some.inj f ▸ a)
  · nofun
theorem Trace.wrote (hs : s ∈ st :: tr) (a : s.Admits D p su x j) : Wrote st su j { x with admitted := false } := by
  obtain ⟨pre, -, h'⟩ := h.upTo hs
  obtain ⟨K, b⟩ := a.sits
  exact ⟨(h.earlier hH hs).admitted (h.admitted hs a.setup a.admitted), (h.earlier hH hs).accepted _ _ _ (h'.setup_ok hH a.setup b.seat).2⟩
theorem Trace.wrote_same {j' x'} (a : Wrote st su j x) (b : Wrote st su j' x') : x'.K = x.K ∧ x'.L = x.L ∧ j ∈ x.L \ x.K.bad D := by
  obtain ⟨K, kind, L, rid, list, who, c⟩ := h.accord hH a.1
  obtain ⟨hj, rfl⟩ := c.wrote a.2
  obtain ⟨-, rfl⟩ := c.wrote b.2
  exact ⟨rfl, rfl, hj⟩

theorem vault_step (hs : s ∈ st :: tr) (hn : nm.From D C t (st :: tr)) (own : Bool) (x : Act T) {t'} (ht : ∀ z, t' z = t (vault D st z)) :
    val t' (midStep D C k k₀ (!own) x (s, nm)) = val t (midStep D C k k₀ own x (s, nm)) := by
  have inner {β : Type} {c : Code T β} (hc : Inner D c) : val t' c = val t c := hc.val fun o w e => by rw [ht, vault_inner hH e o]
  by_cases out : x.outer = false
  · have := inner (inner_step C k₀ s out)
    cases x <;> simp only [Act.outer, reduceCtorEq] at out
    case point => simp only [midStep, idealStep, val_bind, inner (inner_member s _), val_some?, val_pure]
    all_goals simp only [midStep, val_map, this]
  cases x <;> simp only [Act.outer, not_true] at out
  case look key w =>
    simp only [midStep, step, val_map, val_bind, val_guard, val_read, val_pure, ht]
    by_cases e : s.Knows D key
    · rw [vault_known hH h ((h.earlier hH hs).knows e)]
    · simp only [e, false_and, if_false, Option.bind_none]
  case piece p kid U =>
    simp only [midStep, val_piece, inner (inner_member s _), inner (inner_seed s _ _ _)]
    refine Option.bind_congr fun ⟨K, j, G⟩ a => Option.bind_congr fun w b => Option.bind_congr fun y _ => ?_
    obtain ⟨_, -, _, -, -, Q, -, f⟩ := h.work_ok hH hs b (Can.of_val a).member.seat
    have use (X) : (Word.seed w.su X w.use).signer = false := by rcases f with ⟨_, _, -, f, -⟩ | ⟨_, -, f, -⟩ <;> rw [f] <;> rfl
    have : namedPieces D C t' w = namedPieces D C t w := by funext x y z X; simp only [namedPieces, ht, vault_inner hH (use _)]
    rw [this]
  case stream p su U use =>
    have other {x y n} (a : val t (s.seed D p su U) = some (x, y)) : let z := (nm.seeds su).getD (namedSeeds D s su x); let w := D.H (.seed su U (.other n))
        if x.K.bad D ∩ x.L ⊆ U then vault D st (none, w) = (some (z U), w) ∧ vault D st (some (z U), w) = (none, w) else ∀ o, vault D st (o, w) = (o, w) := by
      obtain ⟨j, a, f, hU, nj⟩ := (Can.of_val a).seed
      have wr := h.wrote hH hs a
      simp only at f hU a wr ⊢; rw [f] at hU
      split_ifs with e
      · obtain ⟨x₀, pair, g⟩ := h.agreed_at hH hs a
        obtain ⟨b1, b2, b3, -, node, -⟩ := g.at hs a
        have hU' := hU; rw [b1, b2, b3] at hU'
        rw [g.seeded h (hn.seeded hs a) U hU', ← node U hU' nj]
        exact Hid.vault hH h ⟨su, j, _, wr, .inl ⟨U, n, hU, nj, e, rfl, rfl⟩⟩
      · refine vault_none ?_
        rintro _ ⟨_, _, _, wr', ⟨_, _, -, -, f, g, -⟩ | ⟨_, _, -, g, -⟩⟩ <;> cases hH g
        obtain ⟨b1, b2, -⟩ := h.wrote_same hH wr wr'
        exact e (by rwa [b1, b2] at f)
    cases own <;> cases use <;> simp only [midStep, idealStep, val_bind, val_pure, val_ite, val_read, val_readOwn, val_guard, inner (inner_seed s _ _ _),
      Bool.false_eq_true, if_true, if_false, Option.bind_some, Bool.not_false, Bool.not_true, ht, Readable] <;>
      refine Option.bind_congr fun ⟨x, y⟩ a => ?_
    any_goals rw [vault_inner hH rfl]
    all_goals rename_i n _; have := other (n := n) a; simp only at this ⊢; split_ifs at this ⊢ <;> simp only [this]
  case link p su l n =>
    have other {x j y} (a : val t (s.admitted D p su) = some (x, j, y)) (hl : l ∈ x.L.erase j) : let w := D.H (.link su (min j l) (max j l) (.other n))
        if l ∈ x.K.bad D then ∀ o, vault D st (o, w) = (o, w) else vault D st (none, w) = (some (x.pair l), w) ∧ vault D st (some (x.pair l), w) = (none, w) := by
      have wr := h.wrote hH hs (Can.of_val a).admitted.1
      simp only at wr ⊢
      split_ifs with e
      · refine vault_none ?_
        rintro _ ⟨_, j', _, wr', ⟨_, _, -, -, -, g, -⟩ | ⟨l', _, f, g, -⟩⟩ <;> simp only [hH.eq_iff, reduceCtorEq, Word.link.injEq] at g
        obtain ⟨rfl, g1, g2, -⟩ := g
        obtain ⟨b1, b2, hj'⟩ := h.wrote_same hH wr' wr
        simp only at b1 b2; rw [← b1] at f hj'
        obtain rfl | rfl : l = l' ∨ l = j' := by omega
        exacts [(mem_sdiff.1 (mem_of_mem_erase f)).2 e, (mem_sdiff.1 hj').2 e]
      · exact Hid.vault hH h ⟨su, j, _, wr, .inr ⟨l, n, mem_erase.2 ⟨ne_of_mem_erase hl, mem_sdiff.2 ⟨mem_of_mem_erase hl, e⟩⟩, rfl, rfl⟩⟩
    cases own <;> simp only [midStep, idealStep, step, val_bind, val_map, val_pure, val_ite, val_read, val_readOwn, val_guard, inner (inner_admitted s _ _),
      Bool.false_eq_true, if_true, if_false, Option.bind_some, Bool.not_false, Bool.not_true, Function.comp_def, Option.map_bind, Option.map_some, ht] <;>
      refine Option.bind_congr fun ⟨x, j, y⟩ a => Option.bind_congr fun _ e => ?_
    all_goals have := other a (by simpa using e); simp only at this ⊢; split_ifs at this ⊢ <;> simp only [this]
omit h in
theorem vault_course {xs ys : List (Act T)} (hy : ys <:+ xs) (own : Bool) :
    stateAfter (mid D C k k₀ (!own)) ({}, {}) (t ∘ vault D (after D C k₀ t xs)) ys = stateAfter (mid D C k k₀ own) ({}, {}) t ys ∧
    replies (mid D C k k₀ (!own)) ({}, {}) (t ∘ vault D (after D C k₀ t xs)) ys = replies (mid D C k k₀ own) ({}, {}) t ys := by
  have h := (states_on D C k₀ t xs).trace
  obtain ⟨tr, e⟩ := states_head D C k₀ t xs
  induction ys with
  | nil => exact ⟨rfl, rfl⟩
  | cons x ys ih =>
    have hy' := (List.suffix_cons x ys).trans hy
    have sub := (states_suffix (D := D) (C := C) (k := k₀) (t := t) hy').subset
    have hn := (named_from (D := D) (C := C) (k := k) (k₀ := k₀) (own := own) (t := t) ys).mono sub
    have hs := stateAfter_mid D C k k₀ own t ys ▸ sub (after_mem D C k₀ t ys)
    rw [replies, replies, stateAfter, stateAfter, (ih hy').1, (ih hy').2]
    generalize stateAfter (mid D C k k₀ own) ({}, {}) t ys = z at hn hs
    rw [e] at h hn hs
    rw [mid, mid, tabVal_host _ _ (plain_midStep ..), tabVal_host t _ (plain_midStep ..), vault_step hH h hs hn own x (t' := t ∘ vault D _) fun _ => rfl]
    exact ⟨rfl, rfl⟩

omit hH h in
theorem mid_own (hD : D.Ok e₁ e₂ e₃) (_hC : C.Ok D) {A : Environment T α} (hA : NoDraw A) (b own : Bool) (W : α → Prop) :
    chance (play (keyed (midOn D C b own)) (({}, {}), 0) A) (fun r => W r.1) ≤ chance (play (keyed (midOn D C b (!own))) (({}, {}), 0) A) fun r => W r.1 := by
  have hosts (own) : Hosts (keyed (midOn D C b own)) := keyed_hosts fun k => mid_hosts D C k _ own
  obtain ⟨I, hI⟩ := exists_cover (serve_noDraw (hosts own) hA (({}, {}), 0) [])
  obtain ⟨J, hJ⟩ := exists_cover (serve_noDraw (hosts (!own)) hA (({}, {}), 0) [])
  rw [chance_eager (hosts own) hA _ (hI.mono subset_union_left (J := I ∪ J)), chance_eager (hosts (!own)) hA _ (hJ.mono subset_union_right (J := I ∪ J))]
  refine swap_le (serve_noDraw (hosts own) hA _ _) (hI.mono subset_union_left) (hJ.mono subset_union_right) (vault D) (·.2.1.1.1) (·.2.1.1.1) (W ·.1) (W ·.1) ?_
  rintro t ⟨a, s₁, l⟩ e w
  obtain ⟨e1, e2⟩ := noting_state (hosts own) e
  generalize l.map (·.1) = xs at e1 e2
  subst e2
  obtain ⟨-, f1, f2⟩ := keyed_mid (C := C) hD.names b own t t (List.suffix_refl xs)
  have st : s₁.1.1 = after D C (if b then keysAfter D C t xs else 0) t xs := by rw [e1, f1, midOn, stateAfter_mid]
  obtain ⟨-, g1, g2⟩ := keyed_mid (C := C) hD.names b (!own) (t ∘ vault D s₁.1.1) t (List.suffix_refl xs)
  obtain ⟨v1, v2⟩ := vault_course (C := C) (k := keysAfter D C t xs) (k₀ := if b then keysAfter D C t xs else 0) (t := t) hD.names (List.suffix_refl xs) own
  rw [← st] at v1 v2
  refine ⟨_, follow (hosts own) (hosts (!own)) e (g2.trans (v2.trans f2.symm)), w, ?_⟩
  simp only
  rw [g1, midOn, v1, st, stateAfter_mid]

end KeyMoves
