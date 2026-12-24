import Model.TR.SlB
set_option linter.unusedSimpArgs false
namespace E2E.TR.Se
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.TR
variable {K : Kem1} [Tb K] {s b d : ISt K} {α β : Type} {R : α → β → Prop}
attribute [local irreducible] unifT ISt.reveal ISt.exposeAll

structure Un (s b : ISt K) (L : List (KN K)) : Prop where
  fr : Fr s b
  eq : b = { s with ro := b.ro, opened := b.opened }
  wk : Wk b
  vk : ∀ th i w ids l, (look b.opened (.vk th i w ids l)).isSome ↔ (look s.opened (.vk th i w ids l)).isSome ∨ .vk th i w ids l ∈ L
  new : ∀ u, (look b.opened u).isSome → u.opens = some .seed ∨ u.opens = some .run → (look s.opened u).isSome ∨
    ∃ e ∈ s.pend, e.sk ∈ L ∧ ∃ a ∈ e.hs, Cls s a u
theorem Wk.addVk (W : Wk s) {th i w ids l} (v : Bytes) (h : look s.opened (.vk th i w ids l) = none) (L : List (KN K))
    (hn : .vk th i w ids l ∈ s.names ++ L) (hk : ∀ u ∈ ids.zip l, s.Known th i w u)
    (hL : ∀ k c, .der k c ∉ L := by simp) : Wk { s with names := s.names ++ L, opened := (.vk th i w ids l, v) :: s.opened } := by
  have ne : ∀ u : KN K, u.opens ≠ none → look ((KN.vk th i w ids l, v) :: s.opened) u = look s.opened u := fun u q =>
    bx_ne fun e => q (by rw [← e]; rfl)
  refine ⟨fun n u q => ?_, W.own.addOp (x := (_, v)) h fun q => absurd rfl q, ⟨W.cls.1, fun e he => ?_⟩, fun k i' j th' w' q => ?_, W.hsec,
    W.sent.push rfl rfl (fun _ _ q => bx_keep h q) fun _ _ _ _ _ m => absurd m (hL _ _)⟩
  · rcases bx_new q with q | ⟨q, _⟩
    · exact (W.opened n u q).imp_right fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, List.mem_append_left _ a7, a8⟩
    · exact .inr ⟨th, i, w, ids, l, q, q ▸ hn, hk⟩
  · obtain ⟨c1, c2, c3, c4⟩ := W.cls.2 e he
    exact ⟨c1, c2, c3, by dsimp only; rw [ne _ (by simp [c1]), ne _ (by simp [c2])]; exact c4⟩
  · dsimp only at q; rw [ne _ (by simp [KN.opens])] at q; exact W.tagop _ _ _ _ _ q
theorem pc_unlock (cd : Codec) (t pd) (W : Wk s) {n : KN K} (hd : Due' s n) (hp : s.pend.filter (·.sk = n) = pd.filter (·.sk = n))
    {f : ISt K → KP K α} {f' : ISt K → KP K β} (h : ∀ b, Un s b [n] → PC R (f b) (f' (re b t pd))) :
    PC R (s.unlock cd n f) ((re s t pd).unlock cd n f') := by
  obtain ⟨hn, th, i, w, ids, l, rfl, ho, hk⟩ := hd
  simp only [ISt.unlock]
  rw [re_tagOf, show (re s t pd).pend = pd from rfl, ← hp]
  refine pc_exposeAll t pd _ s W (fun a ha => ?_) fun b E => ?_
  · obtain ⟨e, he, ha⟩ := List.mem_flatMap.1 ha; exact W.hsec e (List.mem_filter.1 he).1 a ha
  rw [re_ro b t pd rfl]
  refine .ite id fun hc => ?_
  have hc : look b.ro (.key (sumOf ((ids.zip l).map (s.tagOf th i w))) (.stream th i w)) = none := by simpa using hc
  generalize sumOf ((ids.zip l).map (s.tagOf th i w)) = v at hc ⊢
  have ep : b.pend = s.pend := by rw [E.eq]
  have ob : look b.opened (.vk th i w ids l) = none := (E.vk ..).trans ho
  have W1 := E.wk.addVk v ob [] (by rw [List.append_nil, E.eq]; exact hn) fun u hu => E.fr.known (hk u hu)
  rw [List.append_nil] at W1
  have F1 : Fr b { b with opened := (.vk th i w ids l, v) :: b.opened } := .addOp (x := (_, v)) ob fun q => absurd rfl q
  have old : (re b t pd).oldest (.vk th i w ids l) = b.oldest (.vk th i w ids l) := by
    unfold ISt.oldest; rw [ep, hp]; rfl
  have fin : ∀ r, Fr { b with opened := (.vk th i w ids l, v) :: b.opened } { b with opened := (.vk th i w ids l, v) :: b.opened, ro := r } →
      Own { b with opened := (.vk th i w ids l, v) :: b.opened, ro := r } →
      Un s { b with opened := (.vk th i w ids l, v) :: b.opened, ro := r } [.vk th i w ids l] := fun r F2 o =>
    ⟨(E.fr.trans F1).trans F2, by rw [E.eq], ⟨W1.opened, o, W1.cls, W1.tagop, W1.hsec, W1.sent⟩,
      fun _ _ _ _ _ => by dsimp only; rw [some_cons, E.vk, List.mem_singleton], fun u q k => by
        dsimp only at q; rw [bx_ne fun e => by rw [← e] at k; rcases k with k | k <;> cases k] at q
        refine (E.new u q).imp_right fun ⟨⟨a, ha, c⟩, _⟩ => ?_
        obtain ⟨e, he, ha⟩ := List.mem_flatMap.1 ha
        have he := List.mem_filter.1 he
        exact ⟨e, he.1, List.mem_singleton.2 (by simpa using he.2), a, ha, c⟩⟩
  rw [old]
  cases b.oldest (.vk th i w ids l) with
  | none => exact h _ (fin b.ro (.refl _) W1.own)
  | some e =>
    have := h _ (fin ((.key v (.stream th i w), ISt.streamOf (cd.plain e.m (b.vals e.hs)) e.z) :: b.ro) (.addRo _ hc rfl rfl)
      (W1.own.addRo _ rfl))
    refine cast (congrArg (fun u => PC R _ (f' u)) ?_) this
    simp [re, hidC, hid, re_vals, ISt.vals, ISt.bytes]
theorem pc_unlockAll (cd : Codec) (t pd) : ∀ (L : List (KN K)) (s : ISt K), Wk s → L.Nodup → (∀ n ∈ L, Due' s n) →
    (∀ n ∈ L, s.pend.filter (·.sk = n) = pd.filter (·.sk = n)) → ∀ {f : ISt K → KP K α} {f' : ISt K → KP K β},
    (∀ b, Un s b L → PC R (f b) (f' (re b t pd))) → PC R (ISt.unlockAll cd L s f) (ISt.unlockAll cd L (re s t pd) f')
  | [], s, W, _, _, _, _, _, h => h s ⟨.refl s, rfl, W, fun _ _ _ _ _ => by simp, fun _ q _ => .inl q⟩
  | n :: L, s, W, nd, hd, hp, _, _, h => by
    rw [List.nodup_cons] at nd
    refine pc_unlock cd t pd W (hd n List.mem_cons_self) (hp n List.mem_cons_self) fun b U => ?_
    have ep : b.pend = s.pend := by rw [U.eq]
    have ec : Cls b = Cls s := by funext a u; simp only [Cls, ISt.root]; rw [U.eq]
    refine pc_unlockAll cd t pd L b U.wk nd.2 (fun m hm => ?_) (fun m hm => ep ▸ hp m (List.mem_cons_of_mem _ hm)) fun d U' =>
      h d ⟨U.fr.trans U'.fr, by rw [U'.eq, U.eq], U'.wk, fun _ _ _ _ _ => by rw [U'.vk, U.vk, List.mem_singleton, List.mem_cons, _root_.or_assoc],
        fun u q k => ?_⟩
    · obtain ⟨a, th, i, w, ids, l, rfl, o, k⟩ := hd m (List.mem_cons_of_mem _ hm)
      refine ⟨by rw [U.eq]; exact a, th, i, w, ids, l, rfl, ?_, fun u hu => U.fr.known (k u hu)⟩
      have := U.vk th i w ids l
      rw [o, List.mem_singleton] at this
      exact Option.not_isSome_iff_eq_none.1 fun q => (this.1 q).elim nofun fun q => nd.1 (q ▸ hm)
    · rcases U'.new u q k with q | ⟨e, he, a, q⟩
      · exact (U.new u q k).imp_right fun ⟨e, he, a, q⟩ => ⟨e, he, List.mem_singleton.1 a ▸ List.mem_cons_self, q⟩
      · exact .inr ⟨e, ep ▸ he, List.mem_cons_of_mem _ a, ec ▸ q⟩

theorem nodup_erase {γ : Type} [_root_.BEq γ] [LawfulBEq γ] : ∀ (n : Nat) (l : List γ), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun q => ?_, nodup_erase n _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using h))⟩
    simpa using (List.mem_filter.1 (List.mem_eraseDups.1 q)).2
theorem due_congr (h1 : b.names = s.names) (h2 : ∀ th i w ids l, look b.opened (.vk th i w ids l) = look s.opened (.vk th i w ids l))
    (h3 : ∀ k, (look b.priv k).isSome = (look s.priv k).isSome) : b.due = s.due := by
  unfold ISt.due; rw [h1]; congr 1; refine List.filter_congr fun n _ => ?_
  cases n with
  | vk => exact decide_eq_decide.2 (by simp only [ISt.Known, ISt.bytes, h2, h3])
  | _ => rfl
theorem vk_tag {th i w ids l} : (KN.vk th i w ids l : KN K).opens ≠ some .tag := by simp [KN.opens]
theorem tag_ne {n : KN K} {i j th w} : (KN.der n (.vtag i j th w)).opens ≠ none := by simp [KN.opens]
structure Sn (s b : ISt K) (k : GK K) : Prop where
  fr : Fr s b
  eq : b = { s with ro := b.ro, opened := b.opened, priv := b.priv }
  wk : Wk b
  due : s.due = [] → b.due = []
  priv : ∀ k' u, look b.priv k' = some u → look s.priv k' = some u ∨ k' = k
  sent : (look b.priv k).isSome
  vk : ∀ th i w ids l, (look b.opened (.vk th i w ids l)).isSome ↔ (look s.opened (.vk th i w ids l)).isSome ∨ .vk th i w ids l ∈ dueAt s k
  new : ∀ u, (look b.opened u).isSome → u.opens = some .seed ∨ u.opens = some .run → (look s.opened u).isSome ∨
    ∃ e ∈ s.pend, e.sk ∈ dueAt s k ∧ ∃ a ∈ e.hs, Cls s a u
theorem pc_send (cd : Codec) (t pd) (W : Wk s) {n : KN K} (nv : isVal n = false) {i j th w}
    (hp : ∀ m ∈ dueAt s (n, .vtag i j th w), s.pend.filter (·.sk = m) = pd.filter (·.sk = m))
    {f : ISt K → Big → KP K α} {f' : ISt K → Big → KP K β} (h : ∀ b a, Sn s b (n, .vtag i j th w) → PC R (f b a) (f' (re b t pd) a)) :
    PC R (s.send cd n (.vtag i j th w) f) ((re s t pd).send cd n (.vtag i j th w) f') := by
  unfold ISt.send
  rw [re_priv s t pd (k := (n, .vtag i j th w)) rfl]
  split
  · rename_i a e
    have : dueAt s (n, .vtag i j th w) = [] := if_neg fun q => by rw [e] at q; cases q.2
    exact h s a ⟨.refl s, rfl, W, id, fun _ _ q => .inl q, by rw [e]; rfl, fun _ _ _ _ _ => by simp [this], fun _ q _ => .inl q⟩
  rename_i e
  refine .same fun a => ?_
  have e1 : ({ re s t pd with priv := ((n, .vtag i j th w), a) :: (re s t pd).priv } : ISt K) =
    re { s with priv := ((n, .vtag i j th w), a) :: s.priv } t pd := by simp [re, List.filter_cons, hid]
  rw [e1, show (re s t pd).names = s.names from rfl]
  have F1 := Fr.addTag a e
  have no : look s.opened (.der n (.vtag i j th w)) = none :=
    Option.not_isSome_iff_eq_none.1 fun q => by have := W.tagop _ _ _ _ _ q; rw [e] at this; cases this
  generalize htg : a.take 64 = tg
  generalize hl : (if KN.der n (.vtag i j th w) ∈ s.names then [(KN.der n (.vtag i j th w), tg)] else []) = L
  have hL : L = [(KN.der n (.vtag i j th w), tg)] ∨ L = [] := by rw [← hl]; split <;> simp
  have o1 : Own { s with priv := ((n, .vtag i j th w), a) :: s.priv } := W.own
  refine pc_reveal t pd L _ (by rcases hL with q | q <;> simp [q]) (fun x hx => ?_) o1 fun b F eb ob ib vb => ?_
  · rcases hL with q | q <;> rw [q] at hx
    · rw [List.mem_singleton.1 hx]; exact ⟨no, tag_ne⟩
    · cases hx
  have ib : ∀ u, (look b.opened u).isSome → (look s.opened u).isSome ∨ u = .der n (.vtag i j th w) := fun u q =>
    ((ib u).1 q).imp_right fun q => by rcases hL with z | z <;> simp [z] at q; exact q
  have same : ∀ u : KN K, u.opens ≠ some .tag → look b.opened u = look s.opened u := fun u k => by
    cases q : look s.opened u with
    | some v => exact F.opened _ _ q
    | none => exact Option.not_isSome_iff_eq_none.1 fun z => (ib u z).elim (by simp [q]) fun z => k (by rw [z]; rfl)
  have ep : b.priv = ((n, .vtag i j th w), a) :: s.priv := by rw [eb]
  have W2 : Wk b := by
    refine ⟨fun u v q => ?_, ob, ⟨by rw [eb]; exact W.cls.1, fun x hx => ?_⟩, fun k i' j' th' w' q => ?_, by rw [eb]; exact W.hsec,
      fun k i' j' th' w' u m q => ?_⟩
    · rcases ib u (by rw [q]; rfl) with z | z
      · obtain ⟨v', z⟩ := Option.isSome_iff_exists.1 z
        exact (W.opened u v' z).imp_right fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
          ⟨a1, a2, a3, a4, a5, a6, by rw [eb]; exact a7, fun x hx => (F1.trans F).known (a8 x hx)⟩
      · exact .inl (z ▸ tag_ne)
    · rw [eb] at hx
      obtain ⟨c1, c2, c3, c4⟩ := W.cls.2 x hx
      exact ⟨c1, c2, by rw [eb]; exact c3, by rw [same _ (by simp [c1]), same _ (by simp [c2])]; exact c4⟩
    · rcases ib _ q with z | z
      · exact bx_isSome (F1.trans F).priv (W.tagop _ _ _ _ _ z)
      · cases z; rw [ep, bx_self]; rfl
    · have m : KN.der k (.vtag i' j' th' w') ∈ s.names := by rw [eb] at m; exact m
      rw [ep] at q
      rcases bx_new q with q | ⟨q, r⟩
      · exact F.opened _ _ (W.sent _ _ _ _ _ u m q)
      · cases q; rw [r, htg]; exact vb (_, tg) (by rw [← hl, if_pos m]; exact List.mem_singleton.2 rfl)
  have ed : b.due = dueAt s (n, .vtag i j th w) := by
    unfold dueAt; rw [if_pos ⟨nv, e⟩]
    exact due_congr (by rw [eb]) (fun _ _ _ _ _ => same _ vk_tag) fun k => by rw [ep]; simp only [look]; split <;> rfl
  rw [re_due]
  have epd : b.pend = s.pend := by rw [eb]
  have ec : Cls b = Cls s := by funext a u; simp only [Cls, ISt.root]; rw [eb]
  refine pc_unlockAll cd t pd b.due b W2 (nodup_erase _ _ (Nat.le_refl _)) (fun m hm => mem_due.1 hm) (fun m hm => epd ▸ hp m (ed ▸ hm))
    fun d U => h d a ⟨(F1.trans F).trans U.fr, by rw [U.eq, eb], U.wk, fun _ => due_nil.2 fun m dm => ?_, fun k' u q => ?_,
      by rw [U.eq]; dsimp only; rw [ep, bx_self]; rfl, fun _ _ _ _ _ => by rw [U.vk, same _ vk_tag, ed], fun u q k => ?_⟩
  · obtain ⟨a1, th', i', w', ids, l, rfl, o, k⟩ := dm
    have := (U.vk th' i' w' ids l).2 (.inr (mem_due.2 ⟨by rw [U.eq] at a1; exact a1, th', i', w', ids, l, rfl, ?_,
      fun u hu => by have := k u hu; rw [U.eq] at this; exact this⟩))
    · rw [o] at this; cases this
    · exact Option.not_isSome_iff_eq_none.1 fun q => by have := bx_isSome U.fr.opened q; rw [o] at this; cases this
  · rw [U.eq] at q; dsimp only at q; rw [ep] at q; exact (bx_new q).imp_right (·.1)
  · rcases U.new u q k with q | ⟨e, he, a, q⟩
    · rw [same u (by rcases k with k | k <;> simp [k])] at q; exact .inl q
    · exact .inr ⟨e, epd ▸ he, ed ▸ a, ec ▸ q⟩

end E2E.TR.Se
