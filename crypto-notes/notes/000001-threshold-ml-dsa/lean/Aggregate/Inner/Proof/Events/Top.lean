import Aggregate.Inner.Proof.FoldGame.Top
import Aggregate.Inner.Statement.Events

open Classical Aggregate.Iop.Oracle Aggregate.Iop.FoldGame Aggregate.Iop.MessageClaim Aggregate.Iop.ClaimFold

namespace Aggregate.Iop.Events

variable {T : Sorts} {E : Type} [Field E] {G : Game T} {D : Compressed.DB (Cell T) T.Val} {X : Index T}

theorem digOf_unique (hst : ¬ G.system.ST D) {s s' : T.Salt} {l : T.Lab} {w w' : T.Ws} {d : T.Dig}
    (h : digOf G D s l w = some d) (h' : digOf G D s' l w' = some d) : w = w' := by
  obtain ⟨u, hu, hd⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨u', hu', hd'⟩ := Option.map_eq_some_iff.1 h'
  exact (Cell.hash.inj (Game.hash_eq hst hu hu' (hd.trans hd'.symm))).2.2

theorem path_aux (hst : ¬ G.system.ST D) (hX : X.Ok) (R : Call X) (com : X.Com) (t : ℕ)
    (hindex : R.com t ≠ none) : ∀ (free : List T.Dig) (root : T.Dig),
    regDig G D R free.length (t / 2 ^ free.length) = some root →
    climb G D R.salt com t free = some root → R.com t = some com
  | [], root, hr, hc => by
    obtain ⟨c, hc0⟩ := Option.ne_none_iff_exists'.1 hindex
    simp only [List.length_nil, pow_zero, Nat.div_one, regDig, hc0, Option.elim] at hr
    rw [hc0, hX.1 (digOf_unique hst hr hc)]
  | s :: ss, root, hr, hc => by
    simp only [List.length_cons, regDig, Option.bind_eq_some_iff] at hr
    simp only [climb, Option.bind_eq_some_iff] at hc
    obtain ⟨a, ha, b, hb, hr⟩ := hr
    obtain ⟨cur, hcur, hc⟩ := hc
    have hn := digOf_unique hst hr hc
    have hdiv : t / 2 ^ (ss.length + 1) = t / 2 ^ ss.length / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := t) (i := ss.length)
    refine path_aux hst hX R com t hindex ss cur ?_ hcur
    by_cases h : t.testBit ss.length
    · rw [if_pos h] at hn
      have : t / 2 ^ ss.length % 2 = 1 := by simpa [h] using hbit
      rw [show t / 2 ^ ss.length = 2 * (t / 2 ^ (ss.length + 1)) + 1 by omega, hb, (hX.2 _ _ _ _ hn).2]
    · rw [if_neg h] at hn
      have : ¬ t / 2 ^ ss.length % 2 = 1 := by simpa [h] using hbit
      rw [show t / 2 ^ ss.length = 2 * (t / 2 ^ (ss.length + 1)) by omega, ha, (hX.2 _ _ _ _ hn).1]

theorem inner_path : PathStmt := by
  intro T G D X R com t free root hX hlen ht hindex hr hc
  by_cases hst : G.system.ST D
  · exact Or.inr hst
  refine Or.inl (path_aux hst hX R com t hindex free root ?_ hc)
  rw [hlen, Nat.div_eq_of_lt ht, hr]

theorem Hashed.mem_words {ch : Chain T} {rows : Pos → Option T.Ws} (h : Hashed G D ch rows)
    (p : Pos) : ∀ ws, rows p = some ws → ws ∈ G.words D ch p := by
  induction p with
  | cap i e =>
    intro ws hws
    obtain ⟨dg, hres, pre, hpre, rfl, hcap⟩ := h _ _ hws
    exact ⟨dg, .cap hpre hcap, hres⟩
  | kid p k ih =>
    intro ws hws
    obtain ⟨dg, hres, ws', hws', hkid⟩ := h _ _ hws
    obtain ⟨dg', hpts, hres'⟩ := ih ws' hws'
    exact ⟨dg, .kid hpts hres' hkid, hres⟩

theorem todo_length {F : Reader T E} (f : Fold T E) :
    ∀ (ch : Chain T) (vals : List (Option T.Val)) (e : E),
    (state F f ch vals e).todo.length = (order f.MU f.M f.Cz).length - ch.round
  | .first _, _, _ => rfl
  | .next ch _ m, vals, e => by
    have ih := todo_length (F := F) f ch vals.tail ((vals.headD none).elim 0 F.draw)
    simp only [state, Chain.round]
    generalize state F f ch vals.tail ((vals.headD none).elim 0 F.draw) = s at ih ⊢
    obtain ⟨γ, todo, Q, c⟩ := s
    cases todo with
    | nil => simp only [List.length_nil] at ih ⊢; omega
    | cons x xs => simp only [List.length_cons] at ih ⊢; omega

variable [Fintype E] {A : Type} {F : Reader T E} {S : Snd E X A} {b : Bundle E X A}

omit [Fintype E] in
theorem path_of (hst : ¬ G.system.ST D) (hX : X.Ok) (hp : Played G D F S b) (hs : Shown G D F S b) :
    b.call.com (b.shard b.c) = some b.com := by
  obtain ⟨ht, hindex, -⟩ := hp.named b.c hp.words.2.2.2
  exact (inner_path T G D X b.call b.com _ b.free b.root hX (hs.path.1.trans hp.sameClass) ht hindex
    hp.words.2.2.1 (hp.words.2.1 ▸ hs.path.2)).resolve_right hst

theorem inner_accepted (hst : ¬ G.system.ST D) (hX : X.Ok) (hP : Premises G F S)
    (hp : Played G D F S b) (hr : S.rows D b) (h5 : Five b (b.f.inners b.c))
    (hM : (b.f.inners b.c).Mv = MM b.f.ln (word ((b.msgList b.c).map F.bytes)) (b.f.inners b.c).zo
      (b.f.inners b.c).zc) :
    ∃ opened, (foldGame F G).Accepted D
      ⟨b.inner, [b.msgList b.c], b.call.word (b.shard b.c), opened⟩ := by
  have hs := hP.fidelity D b hp hr
  obtain ⟨hl, hcom, hw, hptr, hroom⟩ := hs.inner
  obtain ⟨hruns, hrows, hend⟩ := hs.native
  obtain ⟨-, -, -, hlink, hsome, -⟩ := hp.runs
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hL, hpass⟩ := hend u hu
  obtain ⟨ht, hindex, h1, h2, hlen, hd⟩ := hp.named b.c hp.words.2.2.2
  have hsalt : b.inner.start.salt = b.call.salt := hs.salts.1.trans hp.words.2.1
  have hpath : b.call.com (b.shard b.c) = some b.com := path_of hst hX hp hs
  obtain ⟨hder, hreg⟩ := hp.reg hsalt (hcom ▸ hpath)
  set C0 := b.call.word (b.shard b.c)
  let opened : Pos → Option T.Ws := fun p => if G.isCom b.inner.start p then some (C0 p) else b.rows p
  have hext : ∀ p ws, b.rows p = some ws → opened p = some ws := fun p ws h => by
    by_cases hc : G.isCom b.inner.start p
    · have a := hrows.mem_words p ws h
      have c := Game.words_of_mem_prefixes (Chain.first_mem_prefixes b.inner) p
        (hreg.mem_words p (C0 p) (if_pos hc))
      simp only [opened, if_pos hc, Game.words_unique hst _ _ a c]
    · simp only [opened, if_neg hc, h]
  have hzo : (S.left b (b.inner.vals D) u).zo = (b.f.inners b.c).zo := by rw [hL]
  have hzc : (S.left b (b.inner.vals D) u).zc = (b.f.inners b.c).zc := by rw [hL]
  have hpass' := hpass _ hlen (hsalt ▸ hd) (by rw [hzo, hzc, hM])
  have h5' : Five b (S.left b (b.inner.vals D) u) := fun i hi => by
    have := h5 i hi
    rw [hL] at this
    simpa only [claim, hi, if_true] using this
  have caps : ∀ pre ∈ b.inner.prefixes, (foldGame F G).caps pre = G.caps pre := fun pre h => by
    simp [foldGame, Chain.start_of_mem_prefixes h, hl]
  refine ⟨opened, ⟨linked_iff.2 hlink, (if_pos hl).mpr hruns, (named_inner hl).2 ⟨by simp [hptr], ?_⟩,
    fun _ => ⟨hder, fun p hc => if_pos hc⟩, ?_⟩, u, hu,
    (if_pos hl).mpr (hP.accept D b hp hr _ u _ hpass' h5' C0 opened hder
      (fun p hc => by simp only [opened, if_pos hc]) hext)⟩
  · intro i ρ hi
    obtain ⟨v, hv, hdv⟩ := Option.map_eq_some_iff.1 hd
    cases i with
    | succ i => simp at hi
    | zero =>
      cases hi
      exact ⟨⟨hlen ▸ h1, by rw [hroom, hlen]; exact h2, fun _ => hlen.trans hw.symm⟩, v,
        hsalt ▸ hv, by rw [hptr, hdv]; rfl⟩
  · intro p ws h
    by_cases hc : G.isCom b.inner.start p
    · obtain ⟨dg, hres, hm⟩ := hreg p ws (by simpa only [opened, if_pos hc] using h)
      refine ⟨dg, (resolves_inner hl).2 hres, ?_⟩
      cases p with
      | cap i e =>
        obtain ⟨pre, hpre, hi, he⟩ := hm
        have hpre' := Chain.mem_prefixes_trans hpre (Chain.first_mem_prefixes b.inner)
        exact ⟨pre, hpre', hi, caps pre hpre' ▸ he⟩
      | kid p' k =>
        obtain ⟨ws', hw', hk⟩ := hm
        by_cases hc' : G.isCom b.inner.start p'
        · exact ⟨ws', by simpa only [opened, if_pos hc'] using hw', hk⟩
        · simp only [if_neg hc'] at hw'; cases hw'
    · obtain ⟨dg, hres, hm⟩ := hrows p ws (by simpa only [opened, if_neg hc] using h)
      refine ⟨dg, (resolves_inner hl).2 hres, ?_⟩
      cases p with
      | cap i e =>
        obtain ⟨pre, hpre, hi, he⟩ := hm
        exact ⟨pre, hpre, hi, caps pre hpre ▸ he⟩
      | kid p' k =>
        obtain ⟨ws', hw', hk⟩ := hm
        exact ⟨ws', hext _ _ hw', hk⟩

omit [Fintype E] in
theorem all_true_iff [CharP E 2] {f : Fold T E} (ok : f.toPinned.Ok) (R : ℕ → MsgList) :
    (∀ j, Holds (f.g R) (f.P j, f.v j)) ↔ ∀ c < f.k,
      (f.inners c).Mv = MM f.ln (word (R c)) (f.inners c).zo (f.inners c).zc ∧
      ∀ i < 5, Holds (entrySum f.MU f.M f.key) (claim f.MU f.M f.Cz f.ln c (f.inners c) i) := by
  obtain ⟨hk, hln, hCz, hM, hkey, -⟩ := ok
  have hk4 : f.k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have six := fun c hc => message_claim E f.MU f.M f.Cz f.ln f.k f.mu f.sl f.cut f.key
    (fun c => word (R c)) c (f.inners c) hk4 hc hln hCz hM hkey
  constructor
  · intro h c hc
    refine ⟨(six c hc).1.1 ?_, fun i hi => ((six c hc).2.1 i hi).1 ?_⟩
    · simpa only [Fold.g, Fold.P, Fold.v, show (6 * c + 5) / 6 = c by omega,
        show (6 * c + 5) % 6 = 5 by omega] using h ⟨6 * c + 5, by omega⟩
    · simpa only [Fold.g, Fold.P, Fold.v, show (6 * c + i) / 6 = c by omega,
        show (6 * c + i) % 6 = i by omega] using h ⟨6 * c + i, by omega⟩
  · intro h j
    have hj := j.isLt
    have hc : j.val / 6 < f.k := by omega
    by_cases h5 : j.val % 6 = 5
    · simpa only [Fold.g, Fold.P, Fold.v, h5] using (six _ hc).1.2 (h _ hc).1
    · exact ((six _ hc).2.1 _ (by omega)).2 ((h _ hc).2 _ (by omega))

end Aggregate.Iop.Events
