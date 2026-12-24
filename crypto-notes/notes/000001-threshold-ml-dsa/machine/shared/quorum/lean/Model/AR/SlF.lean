import Model.AR.SlE
set_option linter.unusedSimpArgs false
namespace E2E.AR.Se
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.AR
variable {K : Kem1} {s b d : ISt K} {α β : Type} {c : Cx} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT ISt.call ISt.exposeAll ISt.tieAll

theorem blank_mem {l l' : List (Pend K)} (h : l.map blankP = l'.map blankP) {d} (hd : d ∈ l') :
    ∃ e ∈ l, e.sk = d.sk ∧ e.hs = d.hs ∧ e.c = d.c := by
  obtain ⟨e, he, q⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := blankP) hd)
  exact ⟨e, he, congrArg (·.1.sk) q, congrArg (·.1.hs) q, congrArg (·.1.c) q⟩
theorem nodup_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | d :: l, nd, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact ea.trans eb.symm
    · exact absurd (by rw [← ea, e]; exact List.mem_map_of_mem hb') nd.1
    · exact absurd (by rw [← eb, ← e]; exact List.mem_map_of_mem ha') nd.1
    · exact nodup_inj nd.2 ha' hb' e
theorem due_same (h1 : b.names = s.names) (h2 : ∀ th i w ids l, look b.opened (.vk th i w ids l) = look s.opened (.vk th i w ids l))
    (h3 : b.priv = s.priv) : b.due = s.due := due_congr h1 h2 fun _ => by rw [h3]
theorem pc_open (hs : Same x z) (so : Sound x) (cd : Codec) (v : Bytes) (th i w m) (l : List (KN K)) (sec : ∀ a ∈ l, Secret a)
    {Q : BA K → ISt K → List (Pend K) → Prop} (hQ : ∀ a b, b = { x.1 with ro := b.ro, opened := b.opened } →
      (∀ th i w ids u, look b.opened (.vk th i w ids u) = look x.1.opened (.vk th i w ids u)) →
      (∀ u, (look b.opened u).isSome → (look x.1.opened u).isSome ∨ ∃ a ∈ l, Cls x.1 a u) → Q a b z.x.1.pend) :
    PC (Res x z Q) (ISt.exposeAll l x.1 fun s => s.call (.key v (.stream th i w)) fun s u =>
        .ret (.bytes (xorB (cd.plain m (s.vals l)) (u.take (cd.plain m (s.vals l)).length)), s))
      (ISt.exposeAll l (re x.1 z.x.1.τ z.x.1.pend) fun s => s.call (.key v (.stream th i w)) fun s u =>
        .ret (.bytes (xorB (cd.plain m (s.vals l)) (u.take (cd.plain m (s.vals l)).length)), s)) :=
  pc_exposeAll _ _ l x.1 (wk_of so) sec fun b E => PC.call _ _ rfl rfl rfl E.wk fun d u F W e _ => by
    have eo : d.opened = b.opened := by rw [e]
    rw [re_vals]
    exact .ret (res_of hs (E.fr.trans F) W (((due_ro e).trans (due_same (by rw [E.eq]) E.vk (by rw [E.eq]))).trans so.due) (by rw [e, E.eq])
      (hQ _ d (by rw [e, E.eq]) (eo ▸ E.vk) fun u q => (E.new u (eo ▸ q)).imp_right (·.1)))
theorem wk_pend (W : Wk s) (e : Pend K) (h : ∀ a ∈ e.hs, Secret a) : Wk { s with pend := e :: s.pend } :=
  ⟨W.opened, W.own, W.cls, W.tagop, fun d hd => (List.mem_cons.1 hd).elim (fun q => q ▸ h) (W.hsec d), W.sent⟩
theorem fr_pend (s : ISt K) (e : Pend K) : Fr s { s with pend := e :: s.pend } := Fr.pl s (fun _ q => List.mem_cons_of_mem _ q) _

theorem seal_names {h th i w m l} (hn : ∃ ids u, x.1.name h = .vk th i w ids u) (o : SealOut x (x.1.name h) m l (b, x.2)) :
    b.names = x.1.names ∧ ∀ e ∈ b.pend, e ∈ x.1.pend ∨ e.sk ∈ x.1.names := by
  refine ⟨o.names, fun e he => ?_⟩
  rcases o.pend with ⟨q, _⟩ | ⟨_, _, _, _, q⟩
  · exact .inl (q ▸ he)
  · rcases List.mem_cons.1 (q ▸ he) with rfl | he
    · obtain ⟨ids, u, hn⟩ := hn
      simp only [ISt.name, List.getD_eq_getElem?_getD] at hn ⊢
      cases e : x.1.names[h]? with
      | none => rw [e] at hn; cases hn
      | some n => exact .inr (List.mem_of_getElem? e)
    · exact .inl he
theorem tri_sealV (hs : Same x z) (so : Sound x) (h : Nat) (th : Y) (i : Id) (w : Wt) (hw : w = some false ∨ w = none)
    (m m' ph : Inner) (hs' : List Nat) (hn : ∃ ids u, x.1.name h = .vk th i w ids u) (sec : ∀ a ∈ hs', Secret (x.1.name a))
    (nd : ((x.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup)
    (h1 : ∀ d ∈ x.1.pend, d.sk = x.1.name h → d.m = m ∧ d.hs = hs'.map x.1.name) (sh : m.shape = ph.shape)
    (hm : m' = if x.1.bytes (x.1.name h) = none then ((z.x.1.pend.find? (·.sk = x.1.name h)).map (·.m)).getD ph else m) :
    Tri c No (getBytes (.seal h th i w m hs')) (loc c.cd c.nk c.cm σ (getBytes (.seal h th i w m' hs'))) x z fun a y a' v =>
      a' = a ∧ SealStep x z y v ∧ SealV x (x.1.name h) m (hs'.map x.1.name) y := fun f g H D H3 H4 => by
  refine tri_call (Q := fun _ b _ => SealV x (x.1.name h) m (hs'.map x.1.name) (b, x.2)) hs so
    (fun a => by cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩) (by exact ⟨⟨trivial, nofun⟩, trivial, nofun⟩) rfl
    (fun _ _ _ o => seal_names hn o.toSealOut) ?_ f g (fun r r' ⟨a1, a2, a3, _, _, o⟩ => H r r'
      ⟨a1, a2, by rw [← a3] at o; exact o⟩) D H3 H4
  simp only [boxI]
  rw [show (re x.1 z.x.1.τ z.x.1.pend).name = x.1.name from rfl, re_bytes, show (re x.1 z.x.1.τ z.x.1.pend).pend = z.x.1.pend from rfl]
  have sec' : ∀ a ∈ hs'.map x.1.name, Secret a := fun a ha => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha; exact sec u hu
  generalize hs'.map x.1.name = l at *
  generalize x.1.name h = n at *
  obtain ⟨ids, u, hn⟩ := hn
  have nf : isFail n = false := by rw [hn]; rcases hw with rfl | rfl <;> rfl
  have bn : x.1.bytes n = look x.1.opened n := by rw [hn]; rfl
  cases hb : x.1.bytes n with
  | some v =>
    rw [hb, if_neg nofun] at hm; subst hm
    have ho : (look x.1.opened n).isSome := by rw [← bn, hb]; rfl
    exact pc_open hs so _ v th i w m' l sec' fun a b e k o =>
      ⟨⟨by rw [e], by rw [e], k, .inl ⟨by rw [e], fun q => by rw [q] at ho; cases ho⟩⟩, .inl (by rw [e]), by rw [e],
        fun u q => (o u q).imp_right fun q => ⟨ho, q⟩⟩
  | none =>
    rw [hb, if_pos rfl] at hm
    cases hf : z.x.1.pend.find? (·.sk = n) with
    | none =>
      have no' : ∀ d ∈ z.x.1.pend, d.sk ≠ n := fun d hd => by simpa using List.find?_eq_none.1 hf d hd
      have no : ∀ d ∈ x.1.pend, d.sk ≠ n := fun d hd q => let ⟨e, he, g, _⟩ := blank_mem hs.pend.symm hd; no' e he (g.trans q)
      rw [hf] at hm; dsimp only [Option.map, Option.getD] at hm; subst hm
      have o1 : x.1.oldest n = none := by unfold ISt.oldest; rw [List.filter_eq_nil_iff.2 fun d hd => by simp [no d hd]]; rfl
      have o2 : (re x.1 z.x.1.τ z.x.1.pend).oldest n = none := by
        unfold ISt.oldest; rw [List.filter_eq_nil_iff.2 fun d hd => by simp [no' d hd]]; rfl
      rw [o1, o2, List.find?_eq_none.2 fun d hd => by simp [no d hd], List.find?_eq_none.2 fun d hd => by simp [no' d hd]]
      refine .same fun a => ?_
      rw [c.cd.len_eq m', ← sh, ← c.cd.len_eq m]
      exact .ret ⟨rfl, rfl, fr_pend _ _, wk_pend (wk_of so) _ sec', so.due, by simp only [List.map_cons, hs.pend, blankP, sh],
        by simp only [List.filter_cons, nf]; exact hs.fail,
        ⟨rfl, rfl, fun _ _ _ _ _ => rfl, .inr ⟨bn ▸ hb, fun d hd q => absurd q (no d hd), _, _, rfl⟩⟩, .inr no, rfl, fun _ q => .inl q⟩
    | some d' =>
      rw [hf] at hm; dsimp only [Option.map, Option.getD] at hm; subst hm
      have hd' := List.mem_of_find?_eq_some hf
      have sk' : d'.sk = n := by simpa using List.find?_some hf
      obtain ⟨d, hd, g1, g2, _⟩ := blank_mem hs.pend hd'
      obtain ⟨k1, k2⟩ := h1 d hd (g1.trans sk')
      have un : ∀ e ∈ x.1.pend, e.sk = n → e = d := fun e he q => nodup_inj nd (List.mem_filter.2 ⟨he, by simp [q, nf]⟩)
        (List.mem_filter.2 ⟨hd, by simp [g1, sk', nf]⟩) (q.trans (g1.trans sk').symm)
      cases f1 : x.1.pend.find? fun e => e.sk = n ∧ e.m = m ∧ e.hs = l with
      | none => exact absurd (List.find?_eq_none.1 f1 d hd) (by simp [g1, sk', k1, k2])
      | some e =>
        cases f2 : z.x.1.pend.find? fun e => e.sk = n ∧ e.m = d'.m ∧ e.hs = l with
        | none => exact absurd (List.find?_eq_none.1 f2 d' hd') (by simp [sk', ← g2, k2])
        | some e' =>
          have q1 := un e (List.mem_of_find?_eq_some f1) (by have := List.find?_some f1; simp only [decide_eq_true_eq] at this; exact this.1)
          obtain ⟨u, hu, j1, _, j4⟩ := blank_mem hs.pend (List.mem_of_find?_eq_some f2)
          have q2 := un u hu (j1.trans (by have := List.find?_some f2; simp only [decide_eq_true_eq] at this; exact this.1))
          dsimp only; rw [← j4, q1, q2]
          exact .ret (res_of hs (.refl _) (wk_of so) so.due rfl
            ⟨⟨rfl, rfl, fun _ _ _ _ _ => rfl, .inl ⟨rfl, fun _ => ⟨d, hd, g1.trans sk', k2⟩⟩⟩, .inl rfl, rfl, fun _ q => .inl q⟩)

theorem fail_filter (hs : Same x z) {n : KN K} (hn : isFail n = true) : x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n) := by
  have : ∀ l : List (Pend K), l.filter (·.sk = n) = (l.filter (isFail ·.sk)).filter (·.sk = n) := fun l => by
    rw [List.filter_filter]; exact List.filter_congr fun e _ => by by_cases q : e.sk = n <;> simp [q, hn]
  rw [this, this z.x.1.pend, hs.fail]
theorem find_filter {γ : Type} (p q : γ → Bool) (h : ∀ a, p a = true → q a = true) (l : List γ) : (l.filter q).find? p = l.find? p := by
  rw [List.find?_filter]; congr 1; funext a; cases e : p a <;> simp [e, h a]
theorem tri_sealF (hs : Same x z) (so : Sound x) (h : Nat) (th : Y) (i : Id) (m : Inner) (hs' : List Nat)
    (hn : ∃ ids u, x.1.name h = .vk th i true ids u) (sec : ∀ a ∈ hs', Secret (x.1.name a))
    (h1 : ∀ d ∈ x.1.pend, d.sk = x.1.name h → d.m = m ∧ d.hs.length = hs'.length ∧ ∀ (k : Nat) a b, d.hs[k]? = some a →
      (hs'.map x.1.name)[k]? = some b → a = b ∨ (seedPos a = some k ∧ seedPos b = some k))
    (pos : ∀ e ∈ x.1.link, seedPos e.1 = seedPos e.2.1) :
    Tri c No (getBytes (.seal h th i true m hs')) (loc c.cd c.nk c.cm σ (getBytes (.seal h th i true m hs'))) x z fun a y a' v =>
      a' = a ∧ SealStep x z y v ∧ SealF x (x.1.name h) m (hs'.map x.1.name) y := fun f g H D H3 H4 => by
  refine tri_call (Q := fun _ b _ => SealF x (x.1.name h) m (hs'.map x.1.name) (b, x.2)) hs so
    (fun a => by cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩) (by exact ⟨⟨trivial, nofun⟩, trivial, nofun⟩) rfl
    (fun _ _ _ o => seal_names hn o.toSealOut) ?_ f g (fun r r' ⟨a1, a2, a3, _, _, o⟩ => H r r'
      ⟨a1, a2, by rw [← a3] at o; exact o⟩) D H3 H4
  simp only [boxI]
  rw [show (re x.1 z.x.1.τ z.x.1.pend).name = x.1.name from rfl, re_bytes, show (re x.1 z.x.1.τ z.x.1.pend).pend = z.x.1.pend from rfl]
  have sec' : ∀ a ∈ hs'.map x.1.name, Secret a := fun a ha => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha; exact sec u hu
  rw [← List.length_map x.1.name] at h1
  generalize hs'.map x.1.name = l at *
  generalize x.1.name h = n at *
  obtain ⟨ids, u, hn⟩ := hn
  have nf : isFail n = true := by rw [hn]; rfl
  have bn : x.1.bytes n = look x.1.opened n := by rw [hn]; rfl
  have ff := fail_filter hs nf
  rw [show (re x.1 z.x.1.τ z.x.1.pend).oldest n = x.1.oldest n by unfold ISt.oldest; rw [ff]; rfl,
    ← find_filter _ (·.sk = n) (fun a q => by simp at q; simp [q.1]) z.x.1.pend, ← ff, find_filter _ _ fun a q => by simp at q; simp [q.1]]
  cases hb : x.1.bytes n with
  | some v =>
    have ho : (look x.1.opened n).isSome := by rw [← bn, hb]; rfl
    exact pc_open hs so _ v th i true m l sec' fun a b e k o =>
      ⟨⟨by rw [e], by rw [e], k, .inl ⟨by rw [e], fun q => by rw [q] at ho; cases ho⟩⟩, fun _ q => .inl (by rw [e] at q; exact q),
        fun _ q => by rw [e]; exact q, fun u q => (o u q).imp_right fun q => .inl ⟨ho, q⟩⟩
  | none =>
    cases f1 : x.1.pend.find? fun e => e.sk = n ∧ e.m = m ∧ e.hs = l with
    | some e =>
      have q := List.find?_some f1; simp only [decide_eq_true_eq] at q
      exact .ret (res_of hs (.refl _) (wk_of so) so.due rfl ⟨⟨rfl, rfl, fun _ _ _ _ _ => rfl,
        .inl ⟨rfl, fun _ => ⟨e, List.mem_of_find?_eq_some f1, q.1, q.2.2⟩⟩⟩, fun _ q => .inl q, fun _ q => q, fun _ q => .inl q⟩)
    | none =>
      have no : ∀ d ∈ x.1.pend, d.sk = n → d.m = m → d.hs ≠ l := fun d hd a1 a2 a3 => by simpa [a1, a2, a3] using List.find?_eq_none.1 f1 d hd
      have fin : ∀ (b : ISt K) (a cc) (Q : BA K → ISt K → List (Pend K) → Prop), Fr x.1 b → Wk b → b.due = [] → b.pend = x.1.pend →
          Q (.bytes cc) { b with pend := ⟨n, m, l, a, cc⟩ :: b.pend } (⟨n, m, l, a, cc⟩ :: z.x.1.pend) →
          Res x z Q (.bytes cc, { b with pend := ⟨n, m, l, a, cc⟩ :: b.pend })
            (.bytes cc, { re b z.x.1.τ z.x.1.pend with pend := ⟨n, m, l, a, cc⟩ :: (re b z.x.1.τ z.x.1.pend).pend }) :=
        fun b a cc Q F W hd ep q => ⟨rfl, rfl, F.trans (fr_pend _ _), wk_pend W _ sec', hd,
          by simp only [List.map_cons, ep, hs.pend]; rfl, by simp only [List.filter_cons, nf, ep, hs.fail]; rfl, q⟩
      cases o1 : x.1.oldest n with
      | none => exact .same fun a => .ret (fin x.1 a _ _ (.refl _) (wk_of so) so.due rfl ⟨⟨rfl, rfl, fun _ _ _ _ _ => rfl,
          .inr ⟨bn ▸ hb, no, _, _, rfl⟩⟩, fun _ q => .inl q, fun _ q => q, fun _ q => .inl q⟩)
      | some o =>
        have ho := List.mem_filter.1 (List.mem_of_getLast? o1)
        obtain ⟨k1, k2, k3⟩ := h1 o ho.1 (by simpa using ho.2)
        dsimp only; rw [if_pos ⟨k1, k2⟩, if_pos ⟨k1, k2⟩]
        have at' : ∀ p ∈ o.hs.zip l, ∃ k : Nat, o.hs[k]? = some p.1 ∧ l[k]? = some p.2 := fun p hp => by
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp; exact ⟨k, List.getElem?_zip_eq_some.1 hk⟩
        refine pc_tieAll _ _ _ x.1 (wk_of so) pos (fun p hp => ?_) (List.pairwise_iff_getElem.2 fun a b ha hb lt n1 n2 => ?_) fun b ds T => ?_
        · obtain ⟨k, a1, a2⟩ := at' p hp
          exact (k3 k _ _ a1 a2).imp_right fun q => ⟨q.1.trans q.2.symm, by simp [q.1]⟩
        · have ga := List.getElem?_zip_eq_some.1 (List.getElem?_eq_getElem ha)
          have gb := List.getElem?_zip_eq_some.1 (List.getElem?_eq_getElem hb)
          rw [((k3 a _ _ ga.1 ga.2).resolve_left n1).1, ((k3 b _ _ gb.1 gb.2).resolve_left n2).1]
          exact fun q => Nat.ne_of_gt lt (Option.some.inj q)
        · have ep : b.pend = x.1.pend := by rw [T.eq]
          have ne : ∀ e : Pend K, e :: b.pend ≠ x.1.pend := fun e q => by have := congrArg List.length q; simp [ep] at this
          refine .ret (fin b _ _ _ T.fr T.wk ((due_same (by rw [T.eq]) T.vk (by rw [T.eq])).trans so.due) ep
            ⟨⟨by rw [T.eq], by rw [T.eq], T.vk, .inr ⟨bn ▸ hb, no, _, _, by rw [ep]⟩⟩, fun e he => ?_, T.keep, fun v q => ?_⟩)
          · refine (T.link e he).imp_right fun ⟨p, hp, a1, a2, a3⟩ => ?_
            obtain ⟨k, b1, b2⟩ := at' p hp
            exact ⟨o, k, p.1, o1, b1, a2 ▸ b2, a2 ▸ a1, a3, ne _⟩
          · refine (T.opened v q).imp_right fun ⟨_, p, hp, a1, a2, a3⟩ => .inr ?_
            obtain ⟨k, b1, b2⟩ := at' p hp
            exact ⟨o, k, p.1, p.2, o1, b1, b2, a1, ne _, a2, a3⟩

end E2E.AR.Se
