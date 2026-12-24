import Aggregate.Circuit.Proof.Fidelity.FoldCells
import Aggregate.Circuit.Proof.Fidelity.ShownPath
import Aggregate.Circuit.Statement.Fidelity.OneMessage
import Aggregate.Inner.Proof.OneMessageFold.Top
open Aggregate.Circuit.Rounds Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.OneMessageFold Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessage

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.Fidelity.Shown Aggregate.Iop.InnerGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : DB (Cell sorts) sorts.Val}

theorem word_zero' : (word 0 : K) = 0 := by
  have h := limb_words.2.2.2.1 0 0
  change word (0 ^^^ 0) = word 0 + word 0 at h
  rw [Nat.xor_self] at h
  exact left_eq_add.1 h

theorem word_level : word 65535 + 1 = (word 65534 : K) := by
  have := limb_words.2.2.2.1 65535 1
  change word (65535 ^^^ 1) = word 65535 + word 1 at this
  rw [show word 1 = (1 : K) from limbs.one] at this
  exact this.symm

variable {s : sorts.Salt} {tag : K}

section Rounds
open Aggregate.Iop.Fidelity.Fold Aggregate.Iop.ClaimFold
variable {X : Model K Q} {φ : Q →ₐ[K] E4}

noncomputable def played (X : Model K Q) (φ : Q →ₐ[K] E4) (f : Fold sorts E4) :
    List (List K × (Fin 224 → K)) → FoldGame.State (Fin (f.MU + f.M + 6)) E4
  | [] => ⟨0, [], 0, 0⟩
  | [c] => ⟨el X φ [c.2 0, c.2 1, c.2 2, c.2 3], order f.MU f.M f.Cz,
      ClaimFold.fill (zOf f.MU f.M f.Cz) ClaimFold.bit fun _ => 0, batch (el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) f.v⟩
  | c :: d :: older =>
    let s := played X φ f (d :: older)
    let e := el X φ [c.2 0, c.2 1, c.2 2, c.2 3]
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e,
        ClaimFold.nextClaim s.claim (el X φ (c.1.take 4)) (el X φ (c.1.drop 4)) e⟩

theorem runs_later (f : Fold sorts E4) (iv : List K) (γ : E4)
    (ks : List (Fin (f.MU + f.M + 6))) (Q' c) (m : Mach K) (out m') (hp : m.pend = [])
    (hd : m.drawn = true) (hc : m.cap = cv X iv m.log) (hn : m.log ≠ [])
    (hs : played X φ f (cells X iv m.log).reverse = ⟨γ, ks, Q', c⟩)
    (h : Runs X (ClaimFold.rounds f.S γ f.P ks Q' c) (later X φ ks.length) m out m') :
    ∃ rs, rs.length = ks.length ∧ (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧ m'.ended = rs ++ m.log ∧
      let s := played X φ f (cells X iv m'.ended).reverse
      s.todo = [] ∧ out.1 = s.Q ∧ out.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim := by
  induction ks generalizing Q' c m with
  | nil =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 4 := hl
      by_cases t : el X φ ws * ClaimFold.weight f.S γ f.P Q' = c
      · simp only [Prot.check, if_pos t] at h
        cases h
        have e : (absorbs X [.e 1, .boundary] m ws).ended = m.log := by
          have : 0 < ws.length := by omega
          simp [absorbs, Op.run, Op.len, List.take_of_length_le hl.le, element_small ws m hl (by simp [hp]),
            Mach.boundary, hp, this, Mach.call, hd, Mach.ended]
        exact ⟨[], rfl, by simp, e, by rw [e, hs]; exact ⟨rfl, rfl, t⟩⟩
      · simp only [Prot.check, if_neg t] at h
        cases h
  | cons k ks ih =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 8 := hl
      cases h with
      | @draw _ _ _ _ _ _ _ _ er m₁ _ _ hq h =>
        have e : absorbs X [.e 2] m ws = { m with pend := ws } := by
          simp [absorbs, Op.run, Op.len, List.range_succ, List.take_of_length_le hl.le,
            element_small (ws.take 4) m (by simp [hl]) (by simp [hp]), hp,
            List.take_of_length_le (show (ws.drop 4).length ≤ 4 by simp [hl])]
          rw [element_small _ _ (by simp [hl]) (by simp [hl])]; simp
        have p : 0 < ws.length := by omega
        simp only [e, squeezes, Mach.squeeze, p, true_or, if_true, Mach.call, hd] at hq
        simp only [show ¬¬(1 ≤ 4 ∧ 4 ≤ 7) by decide, if_false, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq, List.append_nil, List.drop_zero] at hq
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨d, older, eo⟩ : ∃ d older, (cells X iv m.log).reverse = d :: older := by
          obtain ⟨a, l, hm⟩ := List.exists_cons_of_ne_nil hn
          simp [hm, cells]
        obtain ⟨rs, a, b, c', d'⟩ := ih _ _ _ rfl rfl (by simp [cv, enter, hc]) (by simp) (by
          rw [eo] at hs
          simp [cells, eo, played, hs, ahead, squeezes, take_buf, stream, enter, hc]
          congr!) h
        exact ⟨rs ++ [[ws]], by simp [a], fun r hr => (List.mem_append.1 hr).elim (b r)
          fun hr => ⟨ws, by simpa using hr, hl⟩, by simpa using c', d'⟩

theorem fold_cells (f : Fold sorts E4) {salt lv kk out m}
    (h : Folds X φ f.MU f.M f.Cz f.S salt lv kk f.P f.v out m) :
    ∃ ls rs, Spelled X φ f.P f.v ls ∧ rs.length = (order f.MU f.M f.Cz).length ∧
      (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧
      m.ended = rs ++ [(chunks 16 (kk.length + 1) (X.wd (5 * f.k) :: kk) ++ pieces ls).reverse] ∧
      let s := played X φ f (cells X (ivFs X salt (lv + 1)) m.ended).reverse
      s.todo = [] ∧ out.1 = s.Q ∧ out.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim := by
  obtain ⟨-, ls, hs, h⟩ := h
  have e0 := early_block (X := X) (iv := ivFs X salt (lv + 1)) (X.wd (5 * f.k) :: kk)
    (.init X salt (lv + 1)) [] (kk.length + 1) (by simp [Early, Mach.init, enter]) (by simp [Mach.init])
    (by simp [Mach.init])
  obtain ⟨⟨a, -, -, d, e⟩, z⟩ := early_pieces _ (pieces_ok hs) _ _ e0.1 e0.2
  set cs := (chunks 16 (kk.length + 1) (X.wd (5 * f.k) :: kk) ++ pieces ls).reverse with hcs
  have ec : (pieces ls).reverse ++ ((chunks 16 (kk.length + 1)
      ((Mach.init X salt (lv + 1)).pend ++ X.wd (5 * f.k) :: kk)).reverse ++ []) = cs := by
    simp [hcs, Mach.init]
  rw [ec] at d e
  obtain ⟨e1, e2, e3, e4⟩ := e (by simp [hcs, chunks])
  change (opened X salt lv kk ls).drawn = _ at a
  change (opened X salt lv kk ls).cap = _ at d
  change (opened X salt lv kk ls).called = _ at e1
  change (opened X salt lv kk ls).sq = _ at e2
  change (opened X salt lv kk ls).log = _ at e3
  change (opened X salt lv kk ls).buf = _ at e4
  change (opened X salt lv kk ls).pend = _ at z
  generalize opened X salt lv kk ls = m0 at *
  cases h with
  | @draw _ _ _ _ _ _ _ _ g m₁ _ _ hq h =>
    simp only [squeezes, Mach.squeeze, z, e1, e2] at hq
    simp at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨rs, r1, r2, r3, r4⟩ := runs_later f (ivFs X salt (lv + 1)) _ _ _ _ _ _ _ rfl rfl
      (by simp [cv, d, e3]) (by simp [e3])
      (by simp [cells, e3, e4, played, ahead, squeezes, take_buf, stream, cv]) h
    exact ⟨ls, rs, hs, r1, r2, by simpa [e3, hcs] using r3, r4⟩

end Rounds

theorem el_unit (u) (a b : List K) (h : ∀ i < 4, a.getD i 0 = b.getD i 0) :
    Fold.el limbs embAlg a = Fold.el (Shown.unit u) embAlg b := by
  unfold Fold.el elem
  refine congrArg embAlg (sum_congr rfl fun i hi => ?_)
  rw [h i (mem_range.1 hi)]
  rfl

theorem pair_fill (u) {m : sorts.Msg} {ws : List K} (hm : m.1 = [ws].map Shown.fill) (hws : ws.length = 8) :
    (foldReader ys).pair m = (Fold.el (Shown.unit u) embAlg (ws.take 4),
      Fold.el (Shown.unit u) embAlg (ws.drop 4)) := by
  have e : m.1.reverse.flatten = ws ++ List.replicate 8 0 := by simp [hm, Shown.fill, hws]
  refine Prod.ext (el_unit u _ _ fun i hi => ?_) (el_unit u _ _ fun i hi => ?_)
  · rw [e, List.take_append_of_le_length (by omega)]
  · rw [e, List.drop_append_of_le_length (by omega), List.getD_append _ _ _ _ (by simp; omega)]

theorem draw_eq (u) (v : sorts.Val) :
    (foldReader ys).draw v = Fold.el (Shown.unit u) embAlg [v.2 0, v.2 1, v.2 2, v.2 3] :=
  el_unit u _ _ fun _ _ => rfl

theorem lists_state {u ch rs} (f : Fold sorts E4) (h : Shown.Lists (Shown.unit u) s tag ch rs)
    (ha : ∀ c ∈ ch.prefixes, Shown.Agrees (Shown.unit u) D c.last)
    (h8 : ∀ r ∈ rs.dropLast, ∃ ws, r = [ws] ∧ ws.length = 8) :
    (game ys d).Linked D ch ∧ ch.round + 1 = rs.length ∧ ch.start.tag = tag ∧
      (∃ r, rs.getLast? = some r ∧ ch.start.msg.1 = r.map Shown.fill) ∧
      ∃ v, D ch.last = some v ∧
        List.ofFn v.1 = cv (Shown.unit u) (ivFs (Shown.unit u) (wide s) tag) rs ∧
        state (foldReader ys) f ch (ch.vals D) ((foldReader ys).draw v) = played (Shown.unit u)
          embAlg f (cells (Shown.unit u) (ivFs (Shown.unit u) (wide s) tag) rs).reverse := by
  have filled := (rounds_chain K Q (Shown.unit u) (wide s) tag).2
  induction h with
  | first m r hm =>
    obtain ⟨v, hv, h1, h2⟩ := ha _ (List.mem_singleton.2 rfl)
    rw [hm] at h1 h2
    refine ⟨trivial, rfl, rfl, ⟨r, rfl, hm⟩, v, hv, h1.trans (filled _ r).1, ?_⟩
    have e : ∀ p, v.2 p = stream (Shown.unit u) (ivFs (Shown.unit u) (wide s) tag) r p := fun p =>
      (h2 p).trans (congrFun (filled _ r).2 p)
    simp only [draw_eq u, e, state, cells, List.nil_append, List.reverse_singleton, played, cv]
  | @next ch older k m r h hk hm ih =>
    have ne : older ≠ [] := by cases h <;> simp
    obtain ⟨o, os, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨i1, i2, i3, i4, w, hw, i5, i6⟩ := ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      fun x hx => h8 x (List.mem_cons_of_mem _ hx)
    obtain ⟨ws, rfl, hws⟩ := h8 r List.mem_cons_self
    obtain ⟨v, hv, h1, h2⟩ := ha _ List.mem_cons_self
    rw [hm, hk] at h1 h2
    refine ⟨⟨i1, w, hw, List.ofFn_injective (i5.trans hk.symm)⟩, congrArg (· + 1) i2, i3, i4, v, hv,
      h1.trans (filled _ _).1, ?_⟩
    have e : ∀ p, v.2 p = stream (Shown.unit u) (cv (Shown.unit u) (ivFs (Shown.unit u) (wide s) tag)
        (o :: os)) [ws] p := fun p => (h2 p).trans (congrFun (filled _ _).2 p)
    have pr := pair_fill (ys := ys) u hm hws
    have dr := draw_eq (ys := ys) u v
    obtain ⟨c, cs, eo⟩ : ∃ c cs, (cells (Shown.unit u) (ivFs (Shown.unit u) (wide s) tag)
        (o :: os)).reverse = c :: cs := by simp [cells]
    rw [cells, List.reverse_append, List.reverse_singleton, List.singleton_append, eo]
    rw [eo] at i6
    simp only [state, Chain.vals, played, List.tail_cons, List.headD_cons, hw, Option.elim_some,
      i6, pr, dr, e, List.reverse_singleton, List.flatten_singleton]
    cases (played (Shown.unit u) embAlg f (c :: cs)).todo <;> rfl

theorem chunk_lengths : ∀ (n : ℕ) (l l' : List (List K)), l.map List.length = l'.map List.length →
    ((chunks 4 n l).map List.flatten).map List.length =
      ((chunks 4 n l').map List.flatten).map List.length
  | 0, _, _, _ => rfl
  | n + 1, l, l', h => by
    have e : l.isEmpty = l'.isEmpty := by cases l <;> cases l' <;> simp at h ⊢
    unfold chunks
    rw [e]
    split_ifs
    · rfl
    · simp only [List.map_cons, List.length_flatten]
      rw [chunk_lengths n (l.drop 4) (l'.drop 4) (by rw [List.map_drop, List.map_drop, h]),
        List.map_take, List.map_take, h]

theorem fill_inj : ∀ (a b : List (List K)), a.map List.length = b.map List.length →
    a.map Shown.fill = b.map Shown.fill → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, e => by
    simp only [List.map_cons, List.cons.injEq] at h e
    rw [fill_inj a b h.2 e.2, (List.append_inj e.1 h.1).1]

theorem pieces_inj {J n : ℕ} {P P' : Fin J → Fin n → E4} {v v' ls ls'}
    (h : Fold.Spelled limbs embAlg P v ls) (h' : Fold.Spelled limbs embAlg P' v' ls')
    (e : (Fold.pieces ls).map Shown.fill = (Fold.pieces ls').map Shown.fill) : P = P' ∧ v = v' := by
  have len : ∀ j, (ls j).map List.length = (ls' j).map List.length := fun j => by
    obtain ⟨a1, a2, -⟩ := Fold.spelled_len h j
    obtain ⟨b1, b2, -⟩ := Fold.spelled_len h' j
    refine List.ext_getElem (by simp [a1, b1]) fun i c1 c2 => ?_
    simp only [List.getElem_map]
    rw [a2 _ (List.getElem_mem _), b2 _ (List.getElem_mem _)]
  have pl : (Fold.pieces ls).map List.length = (Fold.pieces ls').map List.length := by
    simp only [Fold.pieces, List.flatMap, List.map_flatten, List.map_ofFn]
    congr 2
    funext j
    have e₀ : (ls' j).length = (ls j).length := by simpa using (congrArg List.length (len j)).symm
    simp only [Function.comp_apply, e₀]
    exact chunk_lengths _ _ _ (len j)
  exact ((Fold.fold_parse K Q E4 limbs embAlg J n P P' v v' ls ls' [] [] h h' rfl).1
    (by rw [fill_inj _ _ pl e])).2

theorem parsed_fold (hok : Ok ys d) {st : Start sorts} (ht : st.tag = word 65534)
    {pin : OneMessageFold.Pinned sorts E4} {lv : ℕ → MessageClaim.InnerClaims E4} (h : Opens ys st.msg ⟨pin, lv⟩) :
    ∃ lv', (foldReader ys).Admits st ⟨pin, lv'⟩ ∧ Fold.P ⟨pin, lv'⟩ = Fold.P ⟨pin, lv⟩ ∧
      Fold.v ⟨pin, lv'⟩ = Fold.v ⟨pin, lv⟩ := by
  have ex : ∃ f, Opens ys st.msg f := ⟨_, h⟩
  have op : (foldReader ys).opening st.msg =
      some ⟨5 * ex.choose.k, ex.choose.name, ex.choose.leaves⟩ := dif_pos ex
  have sp := ex.choose_spec
  generalize ex.choose = f at op sp
  obtain ⟨pin', lv'⟩ := f
  obtain ⟨m', ls', s', e'⟩ := sp
  obtain ⟨m, ls, s₁, e⟩ := h
  have one : ∀ (a : K) (g : sorts.Dig), chunks 16 8 (a :: List.ofFn g) = [a :: List.ofFn g] := by
    intro a g
    rw [chunks, if_neg (by simp), List.take_of_length_le (by simp), List.drop_of_length_le (by simp),
      Fold.chunks_nil]
  have q := e'.symm.trans e
  simp only [one, List.singleton_append, List.map_cons, List.cons.injEq] at q
  have nm : pin'.name = pin.name := List.ofFn_injective
    (List.cons.inj (List.append_inj q.1 (by simp)).1).2
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 m'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  have same := hok.keys y' hy' y hy nm
  dsimp only at same s' s₁ q op
  generalize y'.pinned = a at *
  subst same
  exact ⟨lv', ⟨ht, m, op⟩, pieces_inj s' s₁ q.2⟩

theorem not_inner (hok : Ok ys d) {st : Start sorts} (ht : st.tag = word 65534) :
    ¬ (game ys d).inner st := by
  intro h
  have h' : (kindOf ys st).map (fun y => head y st) ≠ none := h
  cases hk : kindOf ys st with
  | none => exact h' (by rw [hk]; rfl)
  | some y =>
    unfold kindOf at hk
    have ad : Admits y st := by simpa using List.find?_some hk
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
    obtain ⟨-, -, lt, ne, -⟩ := (hok.systems z hz).2.2.2.1.1
    exact ne (limb_words.2.2.2.2.1 (show z.kind.cls.tag < 2 ^ 64 by omega)
      (show 65534 < 2 ^ 64 by norm_num) (ad.1.symm.trans ht))

theorem folds_cast {X : Model K Q} {MU M Cz S salt lv kk} {J J' : ℕ} (h : J = J')
    {P : Fin J → Fin (MU + M + 6) → E4} {v} {P' : Fin J' → Fin (MU + M + 6) → E4} {v' out m}
    (hP : ∀ j, P j = P' (j.cast h) ∧ v j = v' (j.cast h))
    (hf : Fold.Folds X embAlg MU M Cz S salt lv kk P v out m) :
    Fold.Folds X embAlg MU M Cz S salt lv kk P' v' out m := by
  subst h
  rwa [← show P = P' from funext fun j => (hP j).1, ← show v = v' from funext fun j => (hP j).2]

structure FoldShown (ys : List (System β)) (d : Doms) (D : DB (Cell sorts) sorts.Val) (f : Fold sorts E4)
    (out : (Fin (f.MU + f.M + 6) → E4) × E4) (ch : Chain sorts) : Prop where
  admits : (foldReader ys).Admits ch.start f
  other : ¬ (game ys d).inner ch.start
  tied : ∀ w, (foldGame (foldReader ys) (game ys d)).Tied D ⟨ch, [], w, fun _ => none⟩
  last : ∃ u ∈ D ch.last, let t := state (foldReader ys) f ch (ch.vals D) ((foldReader ys).draw u)
    t.todo = [] ∧ out.1 = t.Q ∧ out.2 * ClaimFold.weight f.S t.γ f.P t.Q = t.claim

theorem fold_shown (hok : Ok ys d) {y : System β} (hy : y ∈ ys) {u a Ls out m} {ch : Chain sorts}
    (hs : ∀ i < 7, a i = wide s i)
    (hf : Fold.Folds (Shown.unit u) embAlg y.pinned.MU y.pinned.M y.pinned.Cz y.pinned.S a (word 65535)
      (List.ofFn y.pinned.name) (Fold.P ⟨y.pinned, Ls⟩) (Fold.v ⟨y.pinned, Ls⟩) out m)
    (r5 : Shown.Lists (Shown.unit u) s (word 65534) ch m.ended)
    (ha : ∀ c ∈ ch.prefixes, Shown.Agrees (Shown.unit u) D c.last) :
    ∃ lv, FoldShown ys d D ⟨y.pinned, lv⟩ out ch ∧ Fold.P ⟨y.pinned, lv⟩ = Fold.P ⟨y.pinned, Ls⟩ ∧
      Fold.v ⟨y.pinned, lv⟩ = Fold.v ⟨y.pinned, Ls⟩ := by
  obtain ⟨ls, rs, s1, -, t8, s4, -⟩ := fold_cells ⟨y.pinned, Ls⟩ hf
  have iv : ivFs (Shown.unit u) a (word 65535 + 1) = ivFs (Shown.unit u) (wide s) (word 65534) := by
    rw [word_level]; exact iv_congr hs
  have st := fun f (h8 : ∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) =>
    lists_state (ys := ys) (d := d) f r5 ha (by erw [s4, List.dropLast_concat]; exact h8)
  obtain ⟨-, -, tg, ⟨r, g1, g2⟩, -⟩ := st ⟨y.pinned, Ls⟩ t8
  erw [s4, List.getLast?_concat] at g1
  obtain ⟨lv', ad, eP, ev'⟩ := parsed_fold hok tg (pin := y.pinned) (lv := Ls)
    ⟨List.mem_map_of_mem hy, ls, s1, by
      rw [g2, ← Option.some.inj g1, ← List.map_reverse, List.reverse_reverse, List.length_ofFn]; rfl⟩
  have nl := not_inner hok tg
  refine ⟨lv', ?_, eP, ev'⟩
  rw [← eP, ← ev'] at hf
  obtain ⟨_, rs₁, -, u2, u8, u4, u5, u6, u7⟩ := fold_cells ⟨y.pinned, lv'⟩ hf
  obtain rfl : rs = rs₁ := (List.append_inj' (s4.symm.trans u4) rfl).1
  obtain ⟨lk, rd, -, -, v, hv, -, hst⟩ := st ⟨y.pinned, lv'⟩ u8
  rw [iv] at u5 u6 u7
  erw [← hst] at u5 u6 u7
  erw [s4, List.length_append, u2] at rd
  have keys : ∀ s ∈ (foldReader ys).systems, ∀ s' ∈ (foldReader ys).systems, s.name = s'.name →
      s = s' := fun s hs s' hs' e => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs'
    exact hok.keys y hy y' hy' e
  exact ⟨ad, nl, fun w => ⟨linked_iff.2 lk, (if_neg nl).mpr ⟨_, fold_of_admits keys ad,
      (Nat.succ_injective rd).le⟩, ⟨by simp [foldGame, nl], fun _ _ h => by simp at h⟩,
    fun h => absurd h nl, fun _ _ h => by cases h⟩, v, hv, u5, u6, u7⟩

end Aggregate.Iop.Fidelity.OneMessage
