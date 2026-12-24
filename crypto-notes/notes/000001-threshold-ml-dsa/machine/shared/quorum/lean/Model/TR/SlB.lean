import Model.TR.SlA
set_option linter.unusedSimpArgs false
namespace E2E.TR.Se
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.TR
variable {K : Kem1} [Tb K] {s b d : ISt K} {α β : Type} {R : α → β → Prop}
attribute [local irreducible] unifT

theorem pc_reveal (t pd) : ∀ (l : List (KN K × Bytes)) (s : ISt K), (l.map (·.1)).Nodup →
    (∀ e ∈ l, look s.opened e.1 = none ∧ e.1.opens ≠ none) → Own s → ∀ {f : ISt K → KP K α} {f' : ISt K → KP K β},
    (∀ b, Fr s b → b = { s with opened := b.opened } → Own b →
      (∀ n, (look b.opened n).isSome ↔ (look s.opened n).isSome ∨ n ∈ l.map (·.1)) → (∀ e ∈ l, look b.opened e.1 = some e.2) →
      PC R (f b) (f' (re b t pd))) →
    PC R (ISt.reveal l s f) (ISt.reveal l (re s t pd) f')
  | [], s, _, _, o, _, _, h => h s (.refl s) rfl o (fun _ => by simp) fun _ => nofun
  | x :: l, s, nd, hn, o, f, f', h => by
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨h1, h2⟩ := hn x List.mem_cons_self
    simp only [ISt.reveal]
    refine .ite (fun q => q.imp (fun ⟨c, u, a, m⟩ => ⟨c, u, a, (List.mem_filter.1 m).1⟩) id) fun hc => ?_
    refine pc_reveal t pd l { s with opened := x :: s.opened } nd.2 (fun e he => ⟨?_, (hn e (List.mem_cons_of_mem _ he)).2⟩)
      (o.addOp h1 fun _ => hc) fun b F e ob i v => h b ((Fr.addOp h1 fun _ => hc).trans F) (by rw [e]) ob (fun n => ?_)
        fun a ha => (List.mem_cons.1 ha).elim (fun q => q ▸ F.opened _ _ bx_self) (v a)
    · obtain ⟨x1, x2⟩ := x
      exact (bx_ne fun q => nd.1 (List.mem_map.2 ⟨e, he, q.symm⟩)).trans (hn e (List.mem_cons_of_mem _ he)).1
    · rw [i, List.map_cons, List.mem_cons]; exact (or_congr_left some_cons).trans or_assoc

structure Ex (s b : ISt K) (A : KN K → Prop) : Prop where
  fr : Fr s b
  eq : b = { s with opened := b.opened }
  wk : Wk b
  new : ∀ u, (look b.opened u).isSome → (look s.opened u).isSome ∨ (A u ∧ (u.opens = some .seed ∨ u.opens = some .run))
theorem Ex.refl (W : Wk s) (A) : Ex s s A := ⟨.refl s, rfl, W, fun _ h => .inl h⟩
theorem Ex.link {A} (h : Ex s b A) : b.link = s.link := by rw [h.eq]
theorem Ex.cls {A} (h : Ex s b A) : Cls b = Cls s := by funext a u; simp only [Cls, ISt.root, h.link]
theorem Ex.trans {A B C : KN K → Prop} (h : Ex s b A) (h' : Ex b d B) (h1 : ∀ u, A u → C u) (h2 : ∀ u, B u → C u) : Ex s d C :=
  ⟨h.fr.trans h'.fr, by rw [h'.eq, h.eq], h'.wk, fun u q => (h'.new u q).elim (fun q => (h.new u q).imp_right fun a => ⟨h1 u a.1, a.2⟩)
    fun a => .inr ⟨h2 u a.1, a.2⟩⟩
theorem Ex.vk {A} (h : Ex s b A) (th i w ids u) : look b.opened (.vk th i w ids u) = look s.opened (.vk th i w ids u) := by
  cases e : look s.opened (.vk th i w ids u) with
  | some v => exact h.fr.opened _ _ e
  | none =>
    cases e' : look b.opened (.vk th i w ids u) with
    | none => rfl
    | some v => rcases h.new _ (by rw [e']; rfl) with q | ⟨_, q | q⟩
                · rw [e] at q; cases q
                · cases q
                · cases q
theorem root_none {n : KN K} (h : look s.link n = none) : (s.root n).1 = n := by simp only [ISt.root, h, Option.getD_none]
theorem root_mem (W : Wk s) {e} (h : e ∈ s.link) : s.root e.1 = e.2 := by simp only [ISt.root, look_of_mem W.cls.1 h, Option.getD_some]
theorem root_cases (s : ISt K) (n : KN K) : (look s.link n = none ∧ (s.root n).1 = n) ∨ ∃ e ∈ s.link, e.1 = n ∧ s.root n = e.2 := by
  cases e : look s.link n with
  | none => exact .inl ⟨rfl, root_none e⟩
  | some v => exact .inr ⟨(n, v), bx_mem e, rfl, by simp only [ISt.root, e, Option.getD_some]⟩
theorem root_free (W : Wk s) (n : KN K) : look s.link (s.root n).1 = none := by
  rcases root_cases s n with ⟨a, e⟩ | ⟨e, he, _, q⟩
  · rw [e]; exact a
  · rw [q]; exact (W.cls.2 e he).2.2.1

theorem pc_expose (t pd) (W : Wk s) {n : KN K} (hs : Secret n) {f : ISt K → KP K α} {f' : ISt K → KP K β}
    (h : ∀ b, Ex s b (Cls s n) → PC R (f b) (f' (re b t pd))) : PC R (s.expose n f) ((re s t pd).expose n f') := by
  unfold ISt.expose
  rw [re_bytes]
  split
  · exact h s (.refl W _)
  rename_i hb
  have nv : isVal n = false := by cases n <;> first | rfl | exact absurd rfl hb
  have ho : look s.opened n = none := by rw [← bytes_sec nv]; simpa using hb
  have hk : n.opens = some .seed ∨ n.opens = some .run := hs.resolve_left (by simp [nv])
  have rf := root_free W n
  have r0 : look s.opened (s.root n).1 = none ∧ ((s.root n).1.opens = some .seed ∨ (s.root n).1.opens = some .run) := by
    rcases root_cases s n with ⟨_, e⟩ | ⟨e, he, a, q⟩
    · rw [e]; exact ⟨ho, hk⟩
    · obtain ⟨_, c2, _, c4⟩ := W.cls.2 e he
      rw [q]; refine ⟨?_, .inl c2⟩
      rw [a, ho] at c4; simpa using c4
  have mem : ∀ u, u ∈ ((s.link.filter (·.2.1 = (s.root n).1)).map (·.1)) ↔ ∃ e ∈ s.link, e.2.1 = (s.root n).1 ∧ e.1 = u := fun u => by
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine .same fun y => ?_
  have keys : ((((s.root n).1, bytesOf y) :: (s.link.filter (·.2.1 = (s.root n).1)).map fun e => (e.1, xorB (bytesOf y) e.2.2)).map (·.1)) =
      (s.root n).1 :: (s.link.filter (·.2.1 = (s.root n).1)).map (·.1) := by simp [List.map_map, Function.comp_def]
  refine pc_reveal t pd _ s ?_ (fun e he => ?_) W.own fun b F e ob i _ => h b ?_
  · rw [keys]
    exact List.nodup_cons.2 ⟨fun q => look_none.1 rf ((List.filter_sublist.map _).subset q), W.cls.1.sublist (List.filter_sublist.map _)⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨r0.1, by rcases r0.2 with q | q <;> simp [q]⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      have ha := List.mem_filter.1 ha
      obtain ⟨c1, _, _, c4⟩ := W.cls.2 a ha.1
      rw [show a.2.1 = (s.root n).1 by simpa using ha.2, r0.1] at c4
      exact ⟨by simpa using c4, by simp [c1]⟩
  rw [keys] at i
  have el : b.link = s.link := by rw [e]
  have kind : ∀ u ∈ (s.root n).1 :: (s.link.filter (·.2.1 = (s.root n).1)).map (·.1),
      Cls s n u ∧ (u.opens = some .seed ∨ u.opens = some .run) := fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨root_none rf, r0.2⟩
    · obtain ⟨a, ha, q, rfl⟩ := (mem u).1 hu
      exact ⟨by unfold Cls; rw [root_mem W ha, q], .inl (W.cls.2 a ha).1⟩
  refine ⟨F, e, ⟨fun u v q => ?_, ob, ?_, fun k i' j th w q => ?_, by rw [e]; exact W.hsec,
    W.sent.push (l := []) (by rw [e]; simp) (by rw [e]) F.opened fun _ _ _ _ _ => nofun⟩, fun u q => ((i u).1 q).imp_right (kind u)⟩
  · rcases (i u).1 (by rw [q]; rfl) with a | a
    · obtain ⟨v', a⟩ := Option.isSome_iff_exists.1 a
      exact (W.opened u v' a).imp_right fun ⟨th, i', w, ids, l, a1, a2, a3⟩ =>
        ⟨th, i', w, ids, l, a1, by rw [e]; exact a2, fun x hx => F.known (a3 x hx)⟩
    · rcases (kind u a).2 with a | a <;> exact .inl (by simp [a])
  · rw [el]
    refine ⟨W.cls.1, fun a ha => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := W.cls.2 a ha
    refine ⟨c1, c2, c3, ?_⟩
    rw [i, i]
    by_cases q : a.2.1 = (s.root n).1
    · exact ⟨fun _ => .inr (q ▸ List.mem_cons_self), fun _ => .inr (List.mem_cons_of_mem _ ((mem _).2 ⟨a, ha, q, rfl⟩))⟩
    · have n1 : a.1 ∉ (s.root n).1 :: (s.link.filter (·.2.1 = (s.root n).1)).map (·.1) := fun z => by
        rcases List.mem_cons.1 z with z | z
        · exact look_none.1 rf (z ▸ List.mem_map_of_mem ha)
        · obtain ⟨a', ha', q', z⟩ := (mem _).1 z
          have := (look_of_mem W.cls.1 ha').symm.trans (z ▸ look_of_mem W.cls.1 ha)
          exact q (by rw [← Option.some.inj this]; exact q')
      have n2 : a.2.1 ∉ (s.root n).1 :: (s.link.filter (·.2.1 = (s.root n).1)).map (·.1) := fun z => by
        rcases List.mem_cons.1 z with z | z
        · exact q z
        · exact look_none.1 c3 ((List.filter_sublist.map _).subset z)
      simp only [n1, n2, or_false]; exact c4
  · rcases (i _).1 q with a | a
    · rw [e]; exact W.tagop _ _ _ _ _ a
    · rcases (kind _ a).2 with a | a <;> cases a
theorem pc_exposeAll (t pd) : ∀ (l : List (KN K)) (s : ISt K), Wk s → (∀ a ∈ l, Secret a) → ∀ {f : ISt K → KP K α} {f' : ISt K → KP K β},
    (∀ b, Ex s b (fun u => ∃ a ∈ l, Cls s a u) → PC R (f b) (f' (re b t pd))) →
    PC R (ISt.exposeAll l s f) (ISt.exposeAll l (re s t pd) f')
  | [], s, W, _, _, _, h => h s (.refl W _)
  | n :: l, s, W, hs, _, _, h => pc_expose t pd W (hs n List.mem_cons_self) fun b E =>
      pc_exposeAll t pd l b E.wk (fun a ha => hs a (List.mem_cons_of_mem _ ha)) fun d E' =>
        h d (E.trans E' (fun _ q => ⟨n, List.mem_cons_self, q⟩) fun _ ⟨a, ha, q⟩ => ⟨a, List.mem_cons_of_mem _ ha, E.cls ▸ q⟩)

end E2E.TR.Se
