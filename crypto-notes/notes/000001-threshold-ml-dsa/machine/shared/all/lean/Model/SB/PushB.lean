import Model.SB.PushA
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g g' : Gh K} {k : KS K} {G G' : Gv K}

structure More (s : ISt K) (g : Gh K) (s' : ISt K) (g' : Gh K) (n : KN K) : Prop where
  names : s'.names = s.names ++ [n]
  cd : g'.cd = g.cd
  hid : g'.hid = g.hid
  priv : s'.priv = s.priv
  pend : s'.pend = s.pend
  link : s'.link = s.link
  opened : s'.opened = s.opened ∨ (isVk n ∧ n ∉ s.names ∧ ∃ v, s'.opened = (n, v) :: s.opened ∧ Opened s v n)
namespace More
variable {n : KN K} (M : More s g s' g' n)
include M
theorem old {a : KN K} (h : a ∈ s.names ∨ ¬ isVk a) : look s'.opened a = look s.opened a := by
  rcases M.opened with e | ⟨v, hn, _, e, _⟩ <;> rw [e]
  exact look_ne (fun z : n = a => h.elim (fun y => hn (z ▸ y)) fun y => y (z ▸ v)) _ _
theorem sub {a : KN K} (h : a ∈ s.names) : a ∈ s'.names := by rw [M.names]; exact List.mem_append_left _ h
theorem new : n ∈ s'.names := by rw [M.names]; exact List.mem_append_right _ List.mem_cons_self
theorem cas {a : KN K} (h : a ∈ s'.names) : a ∈ s.names ∨ (a = n ∧ n ∉ s.names) := by
  rw [M.names] at h
  by_cases c : a ∈ s.names
  · exact .inl c
  · have : a = n := by simpa [c] using h
    exact .inr ⟨this, this ▸ c⟩
theorem sec {a : KN K} (h : a ∈ s.names) : Sec s' a ↔ Sec s a := by unfold Sec; rw [M.old (.inl h)]
theorem hidden {a : KN K} (h : a ∈ s.names) : Hid s' a ↔ Hid s a := by unfold Hid; rw [M.sec h, M.old (.inl h)]
theorem wait {a : KN K} (h : a ∈ s.names) : Wait s' a ↔ Wait s a := by
  unfold Wait; rw [bytes_of (M.old (.inl h))]; exact and_congr_left fun _ => ⟨fun _ => h, fun _ => M.sub h⟩
theorem sval (H : Inv s g) (hs : ∀ x c, G' (x, some c) = G (x, some c)) {a : KN K} (h : K64 a) : sval s' G' a = sval s G a := by
  rw [← sval_slot (fun x c _ => hs x c) H h]
  rcases h with v | v
  · obtain ⟨_, rfl⟩ := val_cases v; rfl
  · rw [sval_key (key_not_val v), sval_key (key_not_val v), M.old (.inr (key_not_vk v)), M.link]
theorem ent (H : Inv s g) (hs : ∀ x c, G' (x, some c) = G (x, some c)) (x : Ent K) : ent s' g' G' x = ent s g G x := by
  have e1 : strm s' g' G' x.1 x.2 = strm s g G x.1 x.2 := by
    obtain ⟨a, c⟩ := x
    cases a <;> try rfl
    simp only [strm, oldest_congr M.pend]
    split
    · cases e : s.oldest _ with
      | none => rfl
      | some y =>
        simp only [Option.map_some, M.cd]
        rw [List.map_congr_left fun a ha => M.sval H hs ((H.pend y (oldest_mem e).1).2.2.1 a ha).k64]
    · rfl
  have e2 : hidB s' G' x = hidB s G x := by
    unfold hidB; rw [hs]; split
    · rename_i c; rw [M.sval H hs (a := .der x.1 x.2) (.inr c)]
    · rfl
  unfold SB.ent; rw [M.priv, M.hid, e1, e2]
theorem agree (H : Inv s g) (hs : ∀ x c, G' (x, some c) = G (x, some c)) (hb : ∀ x ∈ s.names, G' (x, none) = G (x, none)) :
    Agree s g G s' g' G' :=
  ⟨M.cd, fun x h _ => hb x h, fun _ _ h => M.sval H hs (.inr h), fun x _ _ => M.ent H hs x, fun x _ _ _ => M.ent H hs x⟩
theorem inv (H : Inv s g) (hsl : ∀ τ ∈ g.sl, τ ∈ g'.sl) (hw : WF s' g' n) (hsub : ∀ e ∈ s.made, e ∈ s'.made)
    (hmade : ∀ e ∈ s'.made, e.2.2 ∈ s'.names ∧ isBase e.2.2)
    (hu : ∀ e ∈ s'.made, ∀ e' ∈ s'.made, e.2.1 = e'.2.1 → e.2.2 = e'.2.2)
    (henc : ∀ y c, look s'.encs y = some c → isVal c.2 ∨ ∃ e ∈ s'.made, e.2 = c)
    (hb : n ∉ s.names → ∀ m, n = .base m → m < s'.names.length ∧ ∃ e ∈ s'.made, e.2.2 = .base m)
    (ht : n ∉ s.names → ∀ a c, n = .der a c → vtagCall c → look s.priv (a, c) = none)
    (ho : n ∉ s.names → ∀ th i w ids l, n = .vk th i w ids l → Wait s' n → ∀ ids' l', ¬ Wait s (.vk th i w ids' l')) : Inv s' g' := by
  have hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b := fun _ _ h => M.priv ▸ h
  refine ⟨fun x hx => ?_, fun m hm => ?_, hmade, hu, henc, fun x hx => ?_, fun x hx => ?_, fun x v hx => ?_, ?_, fun a c h t z => ?_,
    fun e he => ?_, M.link ▸ H.lnodup, fun e he => ?_, fun th i w a b c d p q => ?_⟩
  · rcases M.cas hx with h | ⟨rfl, _⟩
    · exact (H.wf x h).mono (fun _ h => M.hid ▸ h) hsl hp
    · exact hw
  · rcases M.cas hm with h | ⟨h, h'⟩
    · obtain ⟨a, e, he, b⟩ := H.base m h
      exact ⟨by rw [M.names, List.length_append]; omega, e, hsub e he, b⟩
    · exact hb h' m h.symm
  · obtain ⟨a, b, c⟩ := H.hid x (M.hid ▸ hx); exact ⟨M.sub a, hsl _ b, c⟩
  · have := H.priv x (M.priv ▸ hx); exact ⟨M.sub this.1, this.2⟩
  · rcases M.opened with e | ⟨_, _, u, e, o⟩ <;> rw [e] at hx
    · exact ⟨M.sub (H.opened x v hx).1, (H.opened x v hx).2.mono hp⟩
    · by_cases q : n = x
      · subst q; rw [look_self] at hx; cases hx; exact ⟨M.new, o.mono hp⟩
      · rw [look_ne q] at hx; exact ⟨M.sub (H.opened x v hx).1, (H.opened x v hx).2.mono hp⟩
  · rcases M.opened with e | ⟨_, hn, u, e, _⟩ <;> rw [e]
    · exact H.onodup
    · refine List.nodup_cons.2 ⟨not_mem_keys ?_, H.onodup⟩
      cases q : look s.opened n with
      | none => rfl
      | some y => exact absurd (H.opened n y q).1 hn
  · rw [M.priv] at z; rw [M.old (.inr id)]
    rcases M.cas h with h | ⟨e, h⟩
    · exact H.sent a c h t z
    · exact absurd (ht h a c e.symm t) z
  · have := H.link e (M.link ▸ he)
    rw [M.link, M.old (.inl this.1), M.old (.inl this.2.1)]
    exact ⟨M.sub this.1, M.sub this.2.1, this.2.2⟩
  · have := H.pend e (M.pend ▸ he)
    exact ⟨M.sub this.1, this.2.1, fun a ha => (this.2.2.1 a ha).imp id fun z => ⟨M.sub z.1, z.2⟩, M.cd ▸ this.2.2.2⟩
  · rcases M.cas p.1 with h | ⟨e, h⟩ <;> rcases M.cas q.1 with h' | ⟨e', h'⟩
    · exact H.one _ _ _ _ _ _ _ ((M.wait h).1 p) ((M.wait h').1 q)
    · exact absurd ((M.wait h).1 p) (ho h' _ _ _ _ _ e'.symm (e' ▸ q) _ _)
    · exact absurd ((M.wait h').1 q) (ho h _ _ _ _ _ e.symm (e ▸ p) _ _)
    · exact e.trans e'.symm
theorem calm (hc : Calm s) (hn : n ∉ s.names → ∀ th i w ids l, n = .vk th i w ids l → Wait s' n →
    ∃ x ∈ ids.zip l, ¬ s.Known th i w x) : Calm s' := fun th i w ids l hw => by
  have kn : ∀ x, s'.Known th i w x ↔ s.Known th i w x := fun x => by unfold ISt.Known; rw [M.priv]
  rcases M.cas hw.1 with h | ⟨e, h⟩
  · obtain ⟨x, a, b⟩ := hc th i w ids l ((M.wait h).1 hw); exact ⟨x, a, fun z => b ((kn x).1 z)⟩
  · obtain ⟨x, a, b⟩ := hn h th i w ids l e.symm (e ▸ hw); exact ⟨x, a, fun z => b ((kn x).1 z)⟩
end More
theorem ent_new (H : Inv s g) {n : KN K} (hn : n ∉ s.names) (c : KCall K) : ent s g G (n, c) = none := by
  have e : strm s g G n c = none := by
    cases n <;> try rfl
    simp only [strm]; split
    · cases q : s.oldest _ with
      | none => rfl
      | some y => exact absurd ((oldest_mem q).2 ▸ (H.pend y (oldest_mem q).1).1) hn
    · rfl
  unfold ent
  rw [Classical.byContradiction fun z : ¬ look s.priv (n, c) = none => hn (H.priv _ z).1, e, if_neg fun z => hn (H.hid _ z).1]; rfl

theorem step_push {n : KN K} (M : More s g s' g' n) (H : Inv s g) (H' : Inv s' g') {r r' : RS K} (hg : Good s g G) (hr : Rel s g k G r)
    (hτ : s'.τ = s.τ) (hro : s'.ro = s.ro) (hb : ∀ x ∈ s.names, G' (x, none) = G (x, none)) (hs : ∀ x c, G' (x, some c) = G (x, some c))
    (hsub : ∀ e ∈ s.made, e ∈ s'.made) (hback : ∀ e ∈ s'.made, e ∈ s.made ∨ e.2.2 ∉ s.names)
    (hnew : n ∉ s.names → Sec s' n →
      (∀ x ∈ s.names, ¬ isTree x → kls n ≠ none → kls x = kls n → val s' g' G' x ≠ val s' g' G' n) ∧
      ∀ c, Owns s' n c → look s.ro (.key (val s' g' G' n) c) = none)
    (r1 : r'.1.τ = r.1.τ) (r2 : r'.1.ro = r.1.ro) (r3 : r'.1.names = r.1.names ++ [rn s' g' G' n]) (r4 : r'.1.priv = r.1.priv)
    (r5 : ∀ y, look r'.1.encs y = (look s'.encs y).map fun c => (c.1, rn s' g' G' c.2))
    (r6 : r'.1.made.map (·.2.1) = s'.made.map (·.2.1)) (r7 : r'.1.decd = s'.decd) (r8 : r'.2 = kemOf s' k G') :
    Good s' g' G' ∧ Rel s' g' k G' r' := by
  have hent := M.ent H hs
  have A := M.agree H hs hb
  have own : ∀ x ∈ s.names, ∀ c, Owns s' x c ↔ Owns s x c := fun x hx c => by
    cases x <;> try exact Iff.rfl
    exact ⟨fun ⟨y, hy, a, b⟩ => ⟨y, (hback y hy).resolve_right fun z => z (a ▸ hx), a, b⟩, fun ⟨y, hy, a, b⟩ => ⟨y, hsub y hy, a, b⟩⟩
  have ns : ¬ isTree n → kls n ≠ none → Sec s' n := fun t q =>
    ⟨fun v => by obtain ⟨_, rfl⟩ := val_cases v; exact q rfl, t, fun v => by obtain ⟨_, _, _, _, _, rfl⟩ := vk_cases v.1; exact q rfl⟩
  have hg' : Good s' g' G' := by
    refine ⟨fun a ha b hb ta tb ka kb e => ?_, fun a ha sa c o => ?_, A.pend_same H hg M.pend⟩
    · rcases M.cas ha with h | ⟨rfl, h⟩ <;> rcases M.cas hb with h' | ⟨rfl, h'⟩
      · exact hg.inj a h b h' ta tb ka kb (by rwa [A.val H h ta, A.val H h' tb] at e)
      · exact absurd e ((hnew h' (ns tb (kb ▸ ka))).1 a h ta (kb ▸ ka) kb)
      · exact absurd e.symm ((hnew h (ns ta ka)).1 b h' tb ka kb.symm)
      · rfl
    · rw [hro]
      rcases M.cas ha with h | ⟨rfl, h⟩
      · rw [A.val H h sa.1.2.1]; exact hg.ks a h ((M.hidden h).1 sa) c ((own a h c).1 o)
      · exact (hnew h sa.1).2 c o
  refine ⟨hg', by rw [r1, hτ]; exact hr.τ, fun c => by rw [r2, hro]; exact hr.pub c, fun a ha sa c o => ?_, fun v c hv => ?_, ?_,
    fun x => by rw [r4, hent]; exact hr.priv x, r5, r6, r7, r8⟩
  · rw [r2, hent]
    rcases M.cas ha with h | ⟨rfl, h⟩
    · rw [A.val H h sa.2.1]; exact hr.sec a h ((M.sec h).1 sa) c ((own a h c).1 o)
    · rw [hr.out _ c fun x hx sx ox e => h (hg'.inj' H' (M.sub hx) ha ((M.sec hx).2 sx) sa ((own x hx c).2 ox) o
        ((A.val H hx sx.2.1).trans e) ▸ hx), (hnew h sa).2 c o, ent_new H h]
  · rw [r2, hro]
    exact hr.out v c fun x hx sx ox => by rw [← A.val H hx sx.2.1]; exact hv x (M.sub hx) ((M.sec hx).2 sx) ((own x hx c).2 ox)
  · rw [r3, M.names, List.map_append, hr.names, List.map_congr_left fun x hx => (A.rn H hx).symm]; rfl

end E2E.SB
