import Model.TR.Face
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K]
attribute [local irreducible] unifT

section look
variable {X Z : Type} [DecidableEq X] {τ : Table X Z} {x z : X} {y y' : Z}
theorem bx_self : look ((x, y) :: τ) x = some y := by simp [look]
theorem bx_keep (h : look τ x = none) (h' : look τ z = some y) : look ((x, y') :: τ) z = some y := by
  have : x ≠ z := fun e => by rw [e, h'] at h; cases h
  simp [look, this, h']
theorem bx_ne (h : x ≠ z) : look ((x, y') :: τ) z = look τ z := by simp [look, h]
theorem bx_new (h : look ((x, y') :: τ) z = some y) : look τ z = some y ∨ (z = x ∧ y = y') := by
  simp only [look] at h; split at h
  · rename_i e; cases h; exact .inr ⟨e.symm, rfl⟩
  · exact .inl h
theorem bx_mem (h : look τ x = some y) : (x, y) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    rcases bx_new h with h | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self
theorem bx_lazy {u : List Z} {r : Z × Table X Z} (h : (lazy u τ x).Supp r) :
    (look τ x = some r.1 ∧ r.2 = τ) ∨ (look τ x = none ∧ r.2 = (x, r.1) :: τ) := by
  unfold lazy at h; split at h
  · rename_i y hy; rw [supp_pure h]; exact .inl ⟨hy, rfl⟩
  · rename_i hy; obtain ⟨y, _, e⟩ := supp_map h; rw [e]; exact .inr ⟨hy, rfl⟩
theorem bx_filter (p : X → Bool) (hp : p x = true) : look (τ.filter fun e => p e.1) x = look τ x := by
  induction τ with
  | nil => rfl
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    by_cases c : a = x
    · subst c; simp [List.filter, hp, look]
    · cases h : p a <;> simp [List.filter, h, look, c, ih]
theorem bx_drop (p : X × Z → Bool) (hp : ∀ e, p e = true ↔ e.1 ≠ x) : look (τ.filter p) x = none ∧ ∀ a, a ≠ x → look (τ.filter p) a = look τ a := by
  induction τ with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    by_cases c : a = x
    · rw [List.filter_cons_of_neg fun q => (hp _).1 q c]
      exact ⟨ih.1, fun d hd => (ih.2 d hd).trans (bx_ne fun q => hd (q.symm.trans c)).symm⟩
    · rw [List.filter_cons_of_pos ((hp _).2 c)]
      exact ⟨(bx_ne c).trans ih.1, fun d hd => by simp only [look, ih.2 d hd]⟩
theorem bx_isSome {τ' : Table X Z} (g : ∀ k v, look τ k = some v → look τ' k = some v) (h : (look τ x).isSome = true) :
    (look τ' x).isSome = true := by
  cases e : look τ x with
  | none => rw [e] at h; cases h
  | some v => rw [g _ _ e]; rfl
end look

abbrev KS (K : Kem1) := RO.KSt K.toKem
def AllK (st : Step (KS K) (KemQ K.toKem) (KemA K.toKem)) {α : Type} (p : α → KS K → Prop) : KP K α → KS K → Prop
  | .ret x, k => p x k
  | .ask q f, k => ∀ r, (st k q).Supp r → AllK st p (f r.1) r.2
  | .coin d f, k => ∀ b, d.Supp b → AllK st p (f b) k
theorem AllK.supp {st} {α : Type} {p : α → KS K → Prop} {T : KP K α} {k : KS K} (h : AllK st p T k) {r : α × KS K}
    (hr : (T.run st k).Supp r) : p r.1 r.2 := by
  induction T generalizing k with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, hu, hr⟩ := supp_bind hr; exact ih u.1 (h u hu) hr
  | coin d f ih => obtain ⟨b, hb, hr⟩ := supp_bind hr; exact ih b (h b hb) hr
theorem AllK.fail {st} {α : Type} (p : α → KS K → Prop) (k : KS K) : AllK st p (Prog.fail : KP K α) k := fun b => b.elim

variable {x y w : SB K}
theorem twIte {p a b : Prop} {d : Decidable p} : (@ite _ p d a b) ↔ (p → a) ∧ (¬ p → b) := by
  by_cases h : p <;> simp [h]
theorem twSome {α : Type} {a b : Option α} (h : ∀ v, a = some v → b = some v) (ha : a.isSome) : b.isSome := by
  cases a with
  | none => cases ha
  | some v => rw [h v rfl]; rfl
theorem gkey_eq {a b : ISt K} (ho : b.opened = a.opened) (n : KN K) (c : KCall K) : gkey b n c = gkey a n c := by
  cases n <;> simp only [gkey, ISt.owner, ho]
theorem gkey_snd (b : ISt K) (n : KN K) (c : KCall K) : (gkey b n c).2 = c := by cases n <;> rfl
theorem valAt_mono {a b : ISt K} (hr : ∀ c z, look a.ro c = some z → look b.ro c = some z)
    (hp : ∀ k z, look a.priv k = some z → look b.priv k = some z) {n : KN K} {c : KCall K} {z : Big} (h : valAt a n c = some z) :
    valAt b n c = some z := by cases n <;> first | exact hr _ _ h | exact hp _ _ h
theorem seen_sec (s : ISt K) {n : KN K} (h : isVal n = false) (c : KCall K) :
    seenAt s n c = (look s.priv (n, c)).or (look s.early (n, c)) := by cases n <;> first | rfl | cases h
theorem seen_same {a b : ISt K} (hp : b.priv = a.priv) (he : b.early = a.early) (n : KN K) (c : KCall K) (z : Big) (_ : c.isEcho = true)
    (hv : isVal n = false) (h : seenAt a n c = some z) : seenAt b n c = some z := by rw [seen_sec _ hv] at h ⊢; rw [hp, he]; exact h
theorem echo_hid {c : KCall K} (h : c.isEcho = true) : hid c = true := by cases c <;> first | rfl | cases h
theorem Same.step {z z' : RW K} (hs : Same x z) (tau : y.1.τ = z'.w.2.2.1)
    (rest : z'.x = ({ y.1 with τ := z'.x.1.τ, ro := y.1.ro.filter fun e => !hidC e.1
                               priv := y.1.priv.filter fun e => !hid e.1.2, pend := z'.x.1.pend, early := [] }, y.2))
    (pend : y.1.pend.map blankP = z'.x.1.pend.map blankP) (fail : y.1.pend.filter (isFail ·.sk) = z'.x.1.pend.filter (isFail ·.sk))
    (eΓ : z'.Γ = z.Γ) (hh : ∀ n c, hid c = true → valAt y.1 n c = valAt x.1 n c) (ee : y.1.early = x.1.early) : Same y z' :=
  ⟨tau, rest, pend, fail, fun n c h => by rw [eΓ, hs.gamE n c h, seenAt, seenAt, hh n c h, ee], fun n c h => by
    obtain ⟨a, b, d⟩ := hs.early n c (ee ▸ h)
    refine ⟨a, b, ?_⟩
    have := hh n c (echo_hid a)
    cases n <;> first | exact this.trans d | cases b⟩
theorem early_eval {bx} {s : ISt K} {h : Nat} {c : KCall K} (m : ¬ s.Unmade h c) : RO.early bx s (.eval h c) = bx s (.eval h c) := if_neg m
theorem early_check {bx} {s : ISt K} {h n : Nat} {c : KCall K} {t : Bytes} (m : ¬ (s.Unmade h c ∧ n = 32)) :
    RO.early bx s (.check h c n t) = bx s (.check h c n t) := if_neg m
def echoQ : BQ K → Bool | .check _ c _ _ => c.isEcho | .eval _ c => c.isEcho | _ => false
theorem early_eq {bx} {s : ISt K} {q : BQ K} (h : echoQ q = false) : RO.early bx s q = bx s q := by
  cases q with
  | eval => exact early_eval fun m => by rw [echoQ, m.1] at h; cases h
  | check => exact early_check fun m => by rw [echoQ, m.1.1] at h; cases h
  | _ => rfl
theorem kse_eq {cd nk cm} {q : BQ K} (h : echoQ q = false) (x : SB K) : kse K cd nk cm x q = kst K cd nk cm x q := by
  show Prog.wrap (RO.early (boxG cd true)) (kemSys K.toKem nk cm false).step x q = Prog.wrap (boxG cd true) (kemSys K.toKem nk cm false).step x q
  unfold Prog.wrap; rw [early_eq h]
theorem unmade_sec {s : ISt K} {h : Nat} {c : KCall K} (m : s.Unmade h c) : isVal (s.name h) = false := by
  have := m.2.1; revert this; cases s.name h <;> intro a <;> first | rfl | exact absurd rfl (a _)
theorem made_side {s : ISt K} {h : Nat} {c : KCall K} (m : ¬ s.Unmade h c) :
    c.isEcho = false ∨ isVal (s.name h) = true ∨ (valAt s (s.name h) c).isSome := by
  unfold ISt.Unmade at m
  generalize s.name h = n at m
  cases e : c.isEcho
  · exact .inl rfl
  · cases n with
    | val => exact .inr (.inl rfl)
    | _ => exact .inr (.inr (Option.isSome_iff_ne_none.2 fun q => m ⟨e, fun _ => nofun, q⟩))
def SentOk (b : ISt K) : Prop := ∀ k i j th w z, .der k (.vtag i j th w) ∈ b.names → look b.priv (k, .vtag i j th w) = some z →
  look b.opened (.der k (.vtag i j th w)) = some (z.take 64)
theorem SentOk.push {a b : ISt K} (h : SentOk a) {l} (hn : b.names = a.names ++ l) (hp : b.priv = a.priv)
    (ho : ∀ n v, look a.opened n = some v → look b.opened n = some v)
    (hl : ∀ k i j th w, .der k (.vtag i j th w) ∈ l → look a.priv (k, .vtag i j th w) = none) : SentOk b := fun k i j th w z m q => by
  rw [hn] at m; rw [hp] at q
  exact ho _ _ (h k i j th w z ((List.mem_append.1 m).resolve_right fun u => by rw [hl _ _ _ _ _ u] at q; cases q) q)
theorem grow_of (e : y.1 = { x.1 with
      τ := y.1.τ, ro := y.1.ro, names := y.1.names, priv := y.1.priv, pend := y.1.pend, seen := y.1.seen, link := y.1.link, early := y.1.early })
    (k : y.2 = x.2) (tau : ∀ a v, look x.1.τ a = some v → look y.1.τ a = some v)
    (ro : ∀ c z, look x.1.ro c = some z → look y.1.ro c = some z) (names : ∃ l, y.1.names = x.1.names ++ l)
    (priv : ∀ k z, look x.1.priv k = some z → look y.1.priv k = some z) (pend : ∀ e ∈ x.1.pend, e ∈ y.1.pend)
    (seen : ∀ a ∈ x.1.seen, a ∈ y.1.seen)
    (old : ∀ n e per z, look y.1.priv (n, .nonce e per) = some z → z.y ∈ x.1.seen → look x.1.priv (n, .nonce e per) = some z)
    (early : ∀ n c z, c.isEcho = true → isVal n = false → seenAt x.1 n c = some z → seenAt y.1 n c = some z) : Grow x y := by
  have ho : y.1.opened = x.1.opened := by rw [e]
  have he : y.1.encs = x.1.encs := by rw [e]
  have hm : y.1.made = x.1.made := by rw [e]
  have hd : y.1.decd = x.1.decd := by rw [e]
  exact { tau, ro, names, priv, pend, seen, early, old_nonce := old
          encs := fun _ _ h => he ▸ h, made := fun _ h => hm ▸ h, opened := fun _ _ h => ho ▸ h
          dec := fun p ct n d => ⟨hd ▸ d.1, by have := d.2; unfold decN at this ⊢; rw [hm, k]; exact this⟩
          keys := fun _ _ h => k ▸ h
          ans := fun n c z h => ⟨by unfold ans at h ⊢; rw [gkey_eq ho]; exact valAt_mono ro priv h, gkey_eq ho n c⟩
          old_ct := fun _ _ h _ _ => he ▸ h, decd := fun _ h => hd ▸ h }
theorem Grow.refl (x : SB K) : Grow x x :=
  grow_of rfl rfl (fun _ _ h => h) (fun _ _ h => h) ⟨[], by simp⟩ (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ _ _ h _ => h)
    fun _ _ _ _ _ h => h
theorem Grow.trans (g : Grow x y) (g' : Grow y w) : Grow x w :=
  { tau := fun a v h => g'.tau a v (g.tau a v h), ro := fun c z h => g'.ro c z (g.ro c z h)
    names := by obtain ⟨l, e⟩ := g.names; obtain ⟨l', e'⟩ := g'.names; exact ⟨l ++ l', by rw [e', e, List.append_assoc]⟩
    encs := fun k v h => g'.encs k v (g.encs k v h), made := fun e h => g'.made e (g.made e h)
    priv := fun k z h => g'.priv k z (g.priv k z h), pend := fun e h => g'.pend e (g.pend e h)
    opened := fun n v h => g'.opened n v (g.opened n v h), seen := fun a h => g'.seen a (g.seen a h)
    dec := fun p ct n h => g'.dec p ct n (g.dec p ct n h), keys := fun p k h => g'.keys p k (g.keys p k h)
    ans := fun n c z h => let a := g.ans n c z h; let b := g'.ans n c z a.1; ⟨b.1, b.2.trans a.2⟩
    old_ct := fun k v h a b => g.old_ct k v (g'.old_ct k v h (g.decd _ a) b) a b
    old_nonce := fun n e per z h a => g.old_nonce n e per z (g'.old_nonce n e per z h (g.seen _ a)) a
    decd := fun ct h => g'.decd ct (g.decd ct h), early := fun n c z a b h => g'.early n c z a b (g.early n c z a b h) }
theorem Grow.mem (g : Grow x y) {n : KN K} (h : n ∈ x.1.names) : n ∈ y.1.names := by
  obtain ⟨l, e⟩ := g.names; rw [e]; exact List.mem_append_left _ h
theorem Grow.hs (g : Grow x y) {c : PCall} {a : Y} (h : Hs x c a) : Hs y c a := let ⟨z, h1, h2⟩ := h; ⟨z, g.ro _ _ h1, h2⟩
theorem Grow.known (g : Grow x y) {th i w u} (h : x.1.Known th i w u) : y.1.Known th i w u :=
  h.imp_right (bx_isSome g.priv)
theorem Grow.len (g : Grow x y) : x.1.names.length ≤ y.1.names.length := by
  obtain ⟨l, e⟩ := g.names; rw [e, List.length_append]; omega
theorem Grow.name (g : Grow x y) {h : Nat} (hl : h < x.1.names.length) : y.1.name h = x.1.name h := by
  obtain ⟨l, e⟩ := g.names
  unfold ISt.name; rw [e]; simp [List.getD, List.getElem?_append_left hl]
theorem Grow.lt (g : Grow x y) {h : Nat} (hl : h < x.1.names.length) : h < y.1.names.length := Nat.lt_of_lt_of_le hl g.len
theorem Grow.val (g : Grow x y) {n : KN K} {q : KCall K} {v : Big} (h : valAt x.1 n q = some v) : valAt y.1 n q = some v :=
  valAt_mono g.ro g.priv h
theorem Grow.ansv (g : Grow x y) {n : KN K} {q : KCall K} {v : Big} (h : TR.ans x.1 n q = some v) : TR.ans y.1 n q = some v :=
  (g.ans n q v h).1
theorem HalfN.grow (g : Grow x y) {n u : KN K} {q : KCall K} (h : HalfN x n q u) : HalfN y n q u := by
  cases n <;> first | exact h | exact let ⟨z, a, b⟩ := h; ⟨z, g.ro _ _ a, b⟩
theorem DerN.grow (g : Grow x y) {n u : KN K} {q : KCall K} (h : DerN x n q u) : DerN y n q u := by
  cases n <;> first | exact h | exact let ⟨z, a, b⟩ := h; ⟨z, g.ro _ _ a, b⟩
theorem CompN.grow (g : Grow x y) {th : Y} {i : Id} {t : Wt} {a r : Id × KN K} (h : CompN x th i t a r) : CompN y th i t a r := by
  obtain ⟨j, n⟩ := a
  cases n <;> first | exact h | exact let ⟨z, a, b⟩ := h; ⟨z, g.ro _ _ a, b⟩
theorem PairN.grow (g : Grow x y) {a b n : KN K} {i j : Id} {cx l r} (h : PairN x a b i j cx l r n) : PairN y a b i j cx l r n :=
  let ⟨u, v, h1, h2, h3⟩ := h; ⟨u, v, h1.grow g, h2.grow g, h3⟩
theorem HalfN.fn {n u u' : KN K} {q : KCall K} (h : HalfN x n q u) (h' : HalfN x n q u') : u = u' := by
  cases n <;> first
    | exact Eq.trans h (Eq.symm h')
    | (obtain ⟨z, a, rfl⟩ := h; obtain ⟨z', a', rfl⟩ := h'; rw [Option.some.inj (a.symm.trans a')])
theorem DerN.fn {n u u' : KN K} {q : KCall K} (h : DerN x n q u) (h' : DerN x n q u') : u = u' := by
  cases n <;> first
    | exact Eq.trans h (Eq.symm h')
    | (obtain ⟨z, a, rfl⟩ := h; obtain ⟨z', a', rfl⟩ := h'; rw [Option.some.inj (a.symm.trans a')])
theorem CompN.fn {th : Y} {i : Id} {t : Wt} {a r r' : Id × KN K} (h : CompN x th i t a r) (h' : CompN x th i t a r') : r = r' := by
  obtain ⟨j, n⟩ := a
  cases n <;> first
    | exact Eq.trans h (Eq.symm h')
    | (obtain ⟨z, a, rfl⟩ := h; obtain ⟨z', a', rfl⟩ := h'; rw [Option.some.inj (a.symm.trans a')])
theorem PairN.fn {a b n n' : KN K} {i j : Id} {cx l r} (h : PairN x a b i j cx l r n) (h' : PairN x a b i j cx l r n') : n = n' := by
  obtain ⟨u, v, h1, h2, rfl⟩ := h; obtain ⟨u', v', g1, g2, rfl⟩ := h'
  rw [h1.fn g1, h2.fn g2]

def Due' (b : ISt K) (n : KN K) : Prop :=
  n ∈ b.names ∧ ∃ th i w ids l, n = .vk th i w ids l ∧ look b.opened n = none ∧ ∀ u ∈ ids.zip l, b.Known th i w u
theorem mem_due {b : ISt K} {n : KN K} : n ∈ b.due ↔ Due' b n := by
  unfold ISt.due Due'
  rw [List.mem_eraseDups, List.mem_filter]
  refine and_congr_right fun _ => ?_
  cases n with
  | vk th i w ids l =>
    exact ⟨fun h => ⟨_, _, _, _, _, rfl, of_decide_eq_true h⟩, fun ⟨_, _, _, _, _, e, h⟩ => by cases e; exact decide_eq_true h⟩
  | _ => simp
theorem due_nil {b : ISt K} : b.due = [] ↔ ∀ n, ¬ Due' b n := by
  rw [List.eq_nil_iff_forall_not_mem]; exact forall_congr' fun _ => not_congr mem_due

def Ev (x y : SB K) : Prop := Grow x y ∧ (Sound x → Sound y)
theorem Ev.refl (x : SB K) : Ev x x := ⟨.refl x, id⟩
theorem Ev.trans (g : Ev x y) (g' : Ev y w) : Ev x w := ⟨g.1.trans g'.1, fun h => g'.2 (g.2 h)⟩

def noOwn (c : KCall K) : Bool := match c.kind with | some .seed => false | some .run => false | some .tag => false | _ => true
noncomputable def ownC (s : ISt K) : Call K → Option (KN K) | .key v c => s.owner v c | _ => none
theorem owner_some {s : ISt K} {v : Bytes} {c : KCall K} {n : KN K} (h : s.owner v c = some n) :
    (n, v) ∈ s.opened ∧ n.opens ≠ none ∧ n.opens = c.kind := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have a := List.find?_some he
  simp only [decide_eq_true_eq] at a
  exact ⟨a.1 ▸ List.mem_of_find?_eq_some he, a.2⟩
theorem owner_none {s : ISt K} {v : Bytes} {c : KCall K} (h : s.owner v c = none) :
    ∀ e ∈ s.opened, e.2 = v → e.1.opens ≠ none → e.1.opens ≠ c.kind := fun e he a b d => by
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) e he
  simp only [decide_eq_true_eq] at this; exact this ⟨a, b, d⟩
theorem opens_cases {n : KN K} (h : n.opens ≠ none) : (∃ k c, n = .der k c) ∧ (n.opens = some .seed ∨ n.opens = some .run ∨ n.opens = some .tag) := by
  cases n with
  | der k c => exact ⟨⟨k, c, rfl⟩, by cases c <;> first | exact absurd rfl h | simp [KN.opens]⟩
  | _ => exact absurd rfl h
theorem owner_no {s : ISt K} {c : KCall K} (h : noOwn c = true) (v : Bytes) : s.owner v c = none := by
  cases e : s.owner v c with
  | none => rfl
  | some n =>
    obtain ⟨_, a, b⟩ := owner_some e
    rcases (opens_cases a).2 with q | q | q <;> (rw [q] at b; simp [noOwn, ← b] at h)
theorem gkey_no (s : ISt K) (n : KN K) {c : KCall K} (h : noOwn c = true) : gkey s n c = (n, c) := by
  cases n <;> simp only [gkey, owner_no h, Option.getD_none]
theorem ans_no (s : ISt K) (n : KN K) {c : KCall K} (h : noOwn c = true) : ans s n c = valAt s n c := by unfold ans; rw [gkey_no s n h]
theorem gkey_sec (s : ISt K) {n : KN K} (h : isVal n = false) (c : KCall K) : gkey s n c = (n, c) := by
  cases n <;> first | rfl | cases h
theorem valAt_sec (s : ISt K) {n : KN K} (h : isVal n = false) (c : KCall K) : valAt s n c = look s.priv (n, c) := by
  cases n <;> first | rfl | cases h
theorem ans_sec (s : ISt K) {n : KN K} (h : isVal n = false) (c : KCall K) : ans s n c = look s.priv (n, c) := by
  unfold ans; rw [gkey_sec s h, valAt_sec s h]

def Ro (x : SB K) (b : ISt K) : Prop := b = { x.1 with ro := b.ro, seen := b.seen } ∧
  (∀ c z, look x.1.ro c = some z → look b.ro c = some z) ∧ (∀ a ∈ x.1.seen, a ∈ b.seen) ∧
  (((∀ c c' z z', apart c = true → apart c' = true → look x.1.ro c = some z → look x.1.ro c' = some z' → z.y = z'.y → c = c') ∧
    ∀ c z, apart c = true → look x.1.ro c = some z → z.y ∈ x.1.seen) →
   (∀ c c' z z', apart c = true → apart c' = true → look b.ro c = some z → look b.ro c' = some z' → z.y = z'.y → c = c') ∧
    ∀ c z, apart c = true → look b.ro c = some z → z.y ∈ b.seen) ∧
  ∀ c z, (c, z) ∈ b.ro → (c, z) ∈ x.1.ro ∨ ownC x.1 c = none
theorem Ro.refl (x : SB K) : Ro x x.1 := ⟨rfl, fun _ _ h => h, fun _ h => h, id, fun _ _ h => .inl h⟩
theorem Ro.ownC {b : ISt K} (g : Ro x b) : ownC b = ownC x.1 := by
  funext c; cases c <;> simp only [TR.ownC, ISt.owner]; rw [g.1]
theorem Ro.trans {b b' : ISt K} (g : Ro x b) (g' : Ro (b, x.2) b') : Ro x b' :=
  ⟨by rw [g'.1, g.1], fun c z h => g'.2.1 c z (g.2.1 c z h), fun a h => g'.2.2.1 a (g.2.2.1 a h), fun h => g'.2.2.2.1 (g.2.2.2.1 h),
    fun c z h => (g'.2.2.2.2 c z h).elim (g.2.2.2.2 c z) fun q => .inr (g.ownC ▸ q)⟩
theorem Ro.grow {b : ISt K} (g : Ro x b) : Grow x (b, x.2) := by
  obtain ⟨e, h1, h2, _⟩ := g
  refine grow_of (by rw [e]) rfl ?_ h1 ⟨[], ?_⟩ ?_ ?_ h2 ?_ (seen_same (by rw [e]) (by rw [e])) <;> rw [e] <;>
    first | exact fun _ _ h => h | exact fun _ h => h | exact fun _ _ _ _ h _ => h | simp
theorem Ro.ev {b : ISt K} (g : Ro x b) : Ev x (b, x.2) := ⟨g.grow, fun s => by
  obtain ⟨i1, i2⟩ := g.2.2.2.1 ⟨s.inj, s.seen⟩
  obtain ⟨e, _, h2, _, h5⟩ := g
  obtain ⟨r, l, rfl⟩ : ∃ r l, b = { x.1 with ro := r, seen := l } := ⟨_, _, e⟩
  exact { s with
    inj := i1, seen := i2, nonce := fun n e l z h => ⟨h2 _ (s.nonce n e l z h).1, (s.nonce n e l z h).2⟩
    own := fun e he => ⟨(s.own e he).1, fun o => ⟨fun c u k m => (h5 _ _ m).elim (((s.own e he).2 o).1 c u k)
      fun q => owner_none q e he rfl o k.symm, ((s.own e he).2 o).2⟩⟩ }⟩
theorem ro_key {c : Call K} (z : Big) (h : look x.1.ro c = none) (ha : apart c = false) (ho : ownC x.1 c = none) :
    Ro x { x.1 with ro := (c, z) :: x.1.ro } := by
  have e : ∀ c', apart c' = true → look ((c, z) :: x.1.ro) c' = look x.1.ro c' := fun c' h' => bx_ne fun e => by rw [e, h'] at ha; cases ha
  refine ⟨rfl, fun _ _ h' => bx_keep h h', fun _ h => h, fun s => ⟨?_, ?_⟩,
    fun _ _ m => (List.mem_cons.1 m).elim (fun q => by cases q; exact .inr ho) .inl⟩
  · intro c₁ c₂ u u' a1 a2 h1 h2; exact s.1 _ _ u u' a1 a2 (e _ a1 ▸ h1) (e _ a2 ▸ h2)
  · intro c₁ u a1 h1; exact s.2 _ u a1 (e _ a1 ▸ h1)
theorem apart_iff (c : Call K) : S2.isApart c ↔ apart c = true := by
  cases c with
  | pub c => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | key v u => cases u <;> first | exact ⟨fun _ => rfl, fun _ => trivial⟩ | exact ⟨fun h => h.elim, fun h => by cases h⟩
theorem own_none {s : ISt K} {c : Call K} (o : ownC s c = none) : S2.own s c = none := by
  cases c with
  | pub c => rfl
  | key v u => simp only [ownC] at o; simp only [S2.own, o, Option.map_none]
theorem rec_apart {s : ISt K} {c : Call K} {b : Big} (ha : apart c = true) :
    S2.record s c b = { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } := if_pos ((apart_iff c).2 ha)
theorem rec_key {s : ISt K} {c : Call K} {b : Big} (ha : apart c = false) : S2.record s c b = { s with ro := (c, b) :: s.ro } :=
  if_neg fun h => by rw [(apart_iff c).1 h] at ha; cases ha
theorem ro_pubG {c : Call K} (z : Big) (h : look x.1.ro c = none) (ha : apart c = true) (hz : ¬ S2.clash x.1 c z)
    (ho : ownC x.1 c = none) : Ro x { x.1 with ro := (c, z) :: x.1.ro, seen := z.y :: x.1.seen } := by
  refine ⟨rfl, fun _ _ h' => bx_keep h h', fun _ h => List.mem_cons_of_mem _ h, fun s => ⟨?_, ?_⟩,
    fun _ _ m => (List.mem_cons.1 m).elim (fun q => by cases q; exact .inr ho) .inl⟩
  · intro c₁ c₂ u u' a1 a2 h1 h2 e
    rcases bx_new h1 with g1 | ⟨e1, f1⟩ <;> rcases bx_new h2 with g2 | ⟨e2, f2⟩
    · exact s.1 _ _ _ _ a1 a2 g1 g2 e
    · exact absurd ⟨(apart_iff c).2 ha, c₁, u, (apart_iff _).2 a1, g1, by rw [← f2, ← e]⟩ hz
    · exact absurd ⟨(apart_iff c).2 ha, c₂, u', (apart_iff _).2 a2, g2, by rw [← f1, e]⟩ hz
    · rw [e1, e2]
  · intro c₁ u a1 h1
    rcases bx_new h1 with h1 | ⟨_, rfl⟩
    · exact List.mem_cons_of_mem _ (s.2 _ _ a1 h1)
    · exact List.mem_cons_self
theorem call_own {α : Type} {s : ISt K} {v : Bytes} {c : KCall K} {n : KN K} (e : s.owner v c = some n) (f : ISt K → Big → KP K α) :
    s.callG (.key v c) f = s.under n c f := by unfold ISt.callG; simp only [S2.own, e, Option.map_some]
theorem call_some {α : Type} {s : ISt K} {c : Call K} {z : Big} (o : ownC s c = none) (e : look s.ro c = some z)
    (f : ISt K → Big → KP K α) : s.callG c f = f s z := by unfold ISt.callG; simp only [own_none o, e]
theorem call_new {α : Type} {s : ISt K} {c : Call K} (o : ownC s c = none) (e : look s.ro c = none) (f : ISt K → Big → KP K α) :
    s.callG c f = .coin (.pure (Tb.g c)) fun b => if S2.clash s c b then Prog.fail else f (S2.record s c b) b := by
  unfold ISt.callG; simp only [own_none o, e]
theorem call_apart {α : Type} {s : ISt K} {c : Call K} (o : ownC s c = none) (e : look s.ro c = none) (ha : apart c = true)
    (f : ISt K → Big → KP K α) : s.callG c f = .coin (.pure (Tb.g c)) fun b =>
      if S2.clash s c b then Prog.fail else f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b := by
  rw [call_new o e]; simp only [rec_apart ha]
theorem call_key {α : Type} {s : ISt K} {c : Call K} (o : ownC s c = none) (e : look s.ro c = none) (ha : apart c = false)
    (f : ISt K → Big → KP K α) : s.callG c f = .coin (.pure (Tb.g c)) fun b => f { s with ro := (c, b) :: s.ro } b := by
  have no : ∀ b, ¬ S2.clash s c b := fun b q => by rw [(apart_iff c).1 q.1] at ha; cases ha
  rw [call_new o e]; simp only [rec_key ha, if_neg (no _)]
theorem all_call {st} {α : Type} {p : α → KS K → Prop} (s : ISt K) (k : KS K) (c : Call K) (o : ownC s c = none)
    {f : ISt K → Big → KP K α}
    (h : ∀ s' z, Ro (s, k) s' → look s'.ro c = some z → (∀ c' z', look s'.ro c' = some z' → look s.ro c' = some z' ∨ c' = c) →
      AllK st p (f s' z) k) : AllK st p (s.callG c f) k := by
  cases e : look s.ro c with
  | some z => rw [call_some o e]; exact h s _ (.refl (s, k)) e fun _ _ h => .inl h
  | none => cases ha : apart c with
    | true =>
      rw [call_apart o e ha]; intro z _
      by_cases hz : S2.clash s c z
      · simp only [hz, if_true]; exact AllK.fail p k
      · simp only [hz, if_false]; exact h _ z (ro_pubG (x := (s, k)) z e ha hz o) bx_self fun _ _ h => (bx_new h).imp_right (·.1)
    | false => rw [call_key o e ha]; intro z _; exact h _ z (ro_key (x := (s, k)) z e ha o) bx_self fun _ _ h => (bx_new h).imp_right (·.1)

end E2E.TR
