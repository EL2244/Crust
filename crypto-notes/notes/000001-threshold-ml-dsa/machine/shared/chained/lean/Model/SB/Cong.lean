import Model.SB.Basic
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT

noncomputable abbrev sA {J : Type} (G : J → Big) (j : J) (b : Big) : J → Big := setAt G j b
theorem sA_self {J : Type} (G : J → Big) (j : J) (b : Big) : sA G j b j = b := setAt_self G j b
theorem sA_ne {J : Type} (G : J → Big) {j j' : J} (b : Big) (h : j' ≠ j) : sA G j b j' = G j' := setAt_ne G b h
theorem slots_res {J : Type} {j : J} {u : List J} (hj : j ∈ u) (F : (J → Big) → Rat) :
    (slots u).E F = (unifT Big).E fun b => (slots u).E fun G => F (sA G j b) := slots_resample hj F
theorem slots_hit' {J : Type} {j : J} {u : List J} (hj : j ∈ u) (m : Nat) (hm : m ≤ 2 ^ 25) (p : (J → Big) → Prop)
    (h : ∀ G₁ G₂ : J → Big, (∀ τ, τ ≠ j → G₁ τ = G₂ τ) → p G₁ → p G₂ → (G₁ j).take m = (G₂ j).take m) :
    P (slots u) p ≤ 1 / 2 ^ (8 * m) := by
  refine slots_hit hj m hm p fun G => ?_
  by_cases e : ∃ b, p (setAt G j b)
  · obtain ⟨b₀, h₀⟩ := e
    refine ⟨b₀.take m, fun b hb => ?_⟩
    have := h _ _ (fun τ hτ => by rw [setAt_ne _ _ hτ, setAt_ne _ _ hτ]) hb h₀
    rwa [setAt_self, setAt_self] at this
  · exact ⟨[], fun b hb => absurd ⟨b, hb⟩ e⟩
theorem slots_new {J : Type} (j : J) (u : List J) (Z W : (J → Big) → Rat)
    (h : ∀ G (ext : Big → J → Big), (∀ b τ, τ ≠ j → ext b τ = G τ) → (∀ b, ext b j = b) →
      W G ≤ (unifT Big).E fun b => Z (ext b)) : (slots u).E W ≤ (slots (j :: u)).E Z := by
  rw [slots_cons, E_comm]
  exact E_mono _ fun G => h G (setAt G j) (fun b τ hτ => setAt_ne _ _ hτ) fun b => setAt_self _ _ _
theorem w48 : (1 : Rat) / 2 ^ (8 * 48) = w384 := congrArg (fun k => (1 : Rat) / 2 ^ k) (by decide)
theorem w64 : (1 : Rat) / 2 ^ (8 * 64) = w512 := congrArg (fun k => (1 : Rat) / 2 ^ k) (by decide)
theorem w32 : (1 : Rat) / 2 ^ (8 * 32) = w256 := congrArg (fun k => (1 : Rat) / 2 ^ k) (by decide)
theorem look_self {X Z : Type} [DecidableEq X] (x : X) (z : Z) (τ : Table X Z) : look ((x, z) :: τ) x = some z := by
  simp only [look, if_true]
theorem look_ne {X Z : Type} [DecidableEq X] {x x' : X} (h : x' ≠ x) (z : Z) (τ : Table X Z) : look ((x', z) :: τ) x = look τ x := by
  simp only [look, if_neg h]
theorem look_mem {X Z : Type} [DecidableEq X] {τ : Table X Z} {x : X} {z : Z} (h : look τ x = some z) : (x, z) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons y τ ih =>
    obtain ⟨y1, y2⟩ := y
    by_cases c : y1 = x
    · subst c; rw [look_self] at h; cases h; exact List.mem_cons_self
    · rw [look_ne c] at h; exact List.mem_cons_of_mem _ (ih h)
theorem look_of_mem {X Z : Type} [DecidableEq X] {l : Table X Z} {e : X × Z} (h : e ∈ l) : look l e.1 ≠ none := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    by_cases c : x1 = e.1
    · rw [c, look_self]; exact Option.some_ne_none _
    · rw [look_ne c]; exact ih ((List.mem_cons.1 h).resolve_left fun z => c (by rw [z]))
theorem look_none {X Z : Type} [DecidableEq X] {τ : Table X Z} {x : X} (h : ∀ z, (x, z) ∉ τ) : look τ x = none := by
  cases e : look τ x with
  | none => rfl
  | some z => exact absurd (look_mem e) (h z)
theorem not_mem_keys {X Z : Type} [DecidableEq X] {τ : Table X Z} {x : X} (h : look τ x = none) : x ∉ τ.map (·.1) := fun m => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 m; exact look_of_mem he h
theorem look_nodup {X Z : Type} [DecidableEq X] {τ : Table X Z} (h : (τ.map (·.1)).Nodup) {e : X × Z} (he : e ∈ τ) :
    look τ e.1 = some e.2 := by
  induction τ with
  | nil => cases he
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact look_self ..
    · rw [look_ne fun c : x1 = e.1 => h.1 (List.mem_map.2 ⟨e, he, c.symm⟩)]; exact ih h.2 he
theorem look_grow {X Z : Type} [DecidableEq X] {τ : Table X Z} {x : X} (h : look τ x = none) (z : Z) (y : X) (b : Z)
    (e : look τ y = some b) : look ((x, z) :: τ) y = some b := by
  rw [look_ne (fun c => by rw [c, e] at h; cases h), e]
theorem take_take (b : Big) {m n : Nat} (h : m ≤ n) : (b.take n).take m = b.take m := by
  simp only [Big.take, tab, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem set64_take (z : Big) {v : Bytes} (h : IsB 64 v) : (set64 z v).take 64 = v := by
  apply List.ext_getElem
  · rw [take_length, h.1]
  · intro i h1 h2
    have hi : i < 64 := by rwa [take_length] at h1
    simp only [Big.take, tab, List.getElem_map, List.getElem_range, Big.byte, set64]
    rw [dif_pos (show i < 2 ^ 25 by omega), if_pos hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some, Fin.ofNat]
    exact Nat.mod_eq_of_lt (h.2 _ (List.getElem_mem h2))
theorem set64_self (z : Big) : set64 z (z.take 64) = z := by
  refine Prod.ext (funext fun n => ?_) rfl
  simp only [set64]; split
  · rename_i c
    apply Fin.ext
    simp only [Big.take, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some,
      Big.byte, Fin.ofNat]
    rw [dif_pos n.isLt]; exact Nat.mod_eq_of_lt (Fin.isLt _)
  · rfl
theorem set64_set64 (z : Big) (u v : Bytes) : set64 (set64 z u) v = set64 z v := by
  refine Prod.ext (funext fun n => ?_) rfl
  simp only [set64]; split <;> rfl

variable {K : Kem1} {s s' : ISt K} {g g' : Gh K} {k : KS K} {G G' : Gv K}
theorem slot_ne {x y : Ent K} (h : x ≠ y) : ((x.1, some x.2) : Sl K) ≠ (y.1, some y.2) := fun e =>
  h (Prod.ext (Prod.mk.inj e).1 (Option.some.inj (Prod.mk.inj e).2))
theorem none_ne (n : KN K) (y : Ent K) : ((n, none) : Sl K) ≠ (y.1, some y.2) := fun e => by cases congrArg Prod.snd e
theorem priv_none (H : Inv s g) (n : KN K) {c : KCall K} (hk : c.kind = none) : look s.priv (n, c) = none :=
  Classical.byContradiction fun e => (H.priv _ e).2.1 hk
theorem priv_vk (H : Inv s g) {n : KN K} (h : isVk n) (c : KCall K) : look s.priv (n, c) = none :=
  Classical.byContradiction fun z => (H.priv _ z).2.2 h
theorem hid_not_vk (H : Inv s g) {x : Ent K} (h : x ∈ g.hid) : ¬ isVk x.1 := by
  rcases (H.hid x h).2.2 with q | q | q
  · exact base_not_vk q.1
  · exact pair_not_vk q.1
  · exact tree_not_vk q.1
theorem ent_vk (H : Inv s g) {n : KN K} (h : isVk n) (c : KCall K) : ent s g G (n, c) = strm s g G n c := by
  unfold ent; rw [priv_vk H h, if_neg fun z => hid_not_vk H z h]; simp
theorem raw_isB {n : KN K} (h : isKey n) : IsB 64 (raw G n) := by cases n <;> first | exact h.elim | exact take_isB _ _
theorem sval_key {n : KN K} (h : ¬ isVal n) : sval s G n =
    (look s.opened n).getD (match look s.link n with | some x => xorB (raw G x.1) x.2 | none => raw G n) := by
  cases n <;> first | rfl | exact (h trivial).elim
theorem Inv.sval_isB (H : Inv s g) {n : KN K} (h : isKey n) : IsB 64 (sval s G n) := by
  rw [sval_key (key_not_val h)]
  cases e : look s.opened n with
  | some v =>
    have o := (H.opened n v e).2
    cases n <;> first | exact h.elim | skip
    simp only [Opened, if_neg (key_not_vtag h)] at o; exact o.2
  | none =>
    cases q : look s.link n with
    | none => exact raw_isB h
    | some x => have := H.link _ (look_mem q); exact (raw_isB this.2.2.2.1).xor this.2.2.2.2.1
theorem Inv.carried_isB (H : Inv s g) {n : KN K} (h : Carried s n) : IsB 64 (sval s G n) :=
  h.elim (fun ⟨_, e, b⟩ => e ▸ b) fun z => H.sval_isB z.2
theorem oldest_mem {n : KN K} {e : Pend K} (h : s.oldest n = some e) : e ∈ s.pend ∧ e.sk = n := by
  have := List.mem_filter.1 (List.mem_of_getLast? h); exact ⟨this.1, of_decide_eq_true this.2⟩
theorem oldest_congr (h : s'.pend = s.pend) (n : KN K) : s'.oldest n = s.oldest n := by unfold ISt.oldest; rw [h]
theorem bytes_of {n : KN K} (h : look s'.opened n = look s.opened n) : s'.bytes n = s.bytes n := by
  cases n <;> first | rfl | exact h
theorem owns_congr (hm : s'.made = s.made) (n : KN K) (c : KCall K) : Owns s' n c ↔ Owns s n c := by
  unfold Owns; rw [hm]
theorem sval_slot (h : ∀ n c, runCall c ∨ seedCall c → G' (n, some c) = G (n, some c)) (H : Inv s g) {n : KN K} (hn : K64 n) :
    sval s G' n = sval s G n := by
  have r : ∀ {a : KN K}, isKey a → raw G' a = raw G a := fun {a} z => by
    cases a <;> first | exact z.elim | exact congrArg (·.take 64) (h _ _ z)
  rcases hn with v | v
  · obtain ⟨_, rfl⟩ := val_cases v; rfl
  · rw [sval_key (key_not_val v), sval_key (key_not_val v), r v]
    cases q : look s.link n with
    | none => rfl
    | some x => simp only [r (H.link _ (look_mem q)).2.2.2.1]

structure Keep (s : ISt K) (g : Gh K) (s' : ISt K) (g' : Gh K) : Prop where
  cd : g'.cd = g.cd
  hid : g'.hid = g.hid
  priv : s'.priv = s.priv
  pend : s'.pend = s.pend
  opened : s'.opened = s.opened
  link : s'.link = s.link
theorem Keep.sval (h : Keep s g s' g') (G : Gv K) : sval s' G = sval s G := by
  funext n; cases n <;> simp only [SB.sval, h.opened, h.link]
theorem Keep.ent (h : Keep s g s' g') (G : Gv K) : ent s' g' G = ent s g G := by
  have e : ∀ n c, strm s' g' G n c = strm s g G n c := fun n c => by
    cases n <;> simp only [strm, h.sval, h.cd, oldest_congr h.pend]
  funext x; unfold SB.ent hidB; rw [h.hid, h.priv, e, h.sval]
theorem Keep.ctag (h : Keep s g s' g') (G : Gv K) : ctag s' g' G = ctag s g G := by
  funext th i w ⟨j, n⟩; cases n <;> simp only [SB.ctag, h.ent]
theorem Keep.val (h : Keep s g s' g') (G : Gv K) : val s' g' G = val s g G := by
  have e : hv s' g' G = hv s g G := by funext u c; cases u <;> simp only [hv, h.ent]
  funext n; cases n <;> simp only [SB.val, h.ent, e, h.sval, h.ctag]
theorem Keep.rn (h : Keep s g s' g') (G : Gv K) : rn s' g' G = rn s g G := by funext n; unfold SB.rn; rw [h.val]
theorem Keep.cipher (h : Keep s g s' g') (G : Gv K) : cipher s' g' G = cipher s g G := by
  funext e m hs; unfold SB.cipher; rw [h.cd, h.sval]

structure Agree (s : ISt K) (g : Gh K) (G : Gv K) (s' : ISt K) (g' : Gh K) (G' : Gv K) : Prop where
  cd : g'.cd = g.cd
  base : ∀ n ∈ s.names, isBase n → G' (n, none) = G (n, none)
  key : ∀ n ∈ s.names, isKey n → sval s' G' n = sval s G n
  half : ∀ x ∈ g.hid, pairCall x.2 → ent s' g' G' x = ent s g G x
  tag : ∀ x : Ent K, isPair x.1 → vtagCall x.2 → Read s g x → ent s' g' G' x = ent s g G x
theorem Keep.agree (h : Keep s g s' g') (G : Gv K) : Agree s g G s' g' G :=
  ⟨h.cd, fun _ _ _ => rfl, fun _ _ _ => by rw [h.sval], fun _ _ _ => by rw [h.ent], fun _ _ _ _ => by rw [h.ent]⟩
namespace Agree
variable (A : Agree s g G s' g' G')
include A
theorem hv' {u : KN K} {c : KCall K} (hc : pairCall c) (h : Half g u c) : hv s' g' G' u c = hv s g G u c := by
  cases u <;> first | exact h.elim | rfl | exact congrArg (tk 64) (A.half (_, c) h hc)
theorem ctag {th i w} {x : Id × KN K} (h : Comp s g th i w x) : ctag s' g' G' th i w x = ctag s g G th i w x := by
  rcases h with ⟨t, rfl, _⟩ | ⟨p, h⟩
  · rfl
  · rw [ctag_pair p, ctag_pair p, A.tag (x.2, .vtag x.1 i th w) p trivial h]
theorem val' {n : KN K} (hw : WF s g n) (ht : ¬ isTree n) (hb : isBase n → G' (n, none) = G (n, none))
    (hk : isKey n → sval s' G' n = sval s G n) : val s' g' G' n = val s g G n := by
  cases n with
  | val x => rfl
  | hedge p => rfl
  | base m => simp only [SB.val, hb trivial]
  | der n c =>
    rcases hw with w | w | w | w
    · exact (ht w).elim
    · have q : isKey (KN.der n c) := Or.inr w.2.1
      rw [val_key (.inr q), val_key (.inr q)]; exact hk q
    · have q : isKey (KN.der n c) := Or.inl w.2.1
      rw [val_key (.inr q), val_key (.inr q)]; exact hk q
    · rw [val_tag w.2.1, val_tag w.2.1, A.tag (n, c) w.1 w.2.1 w.2.2]
  | pair u v i j cx lo hi =>
    simp only [SB.val]; rw [A.hv' (c := .pair i j cx lo hi) trivial hw.2.1, A.hv' (c := .pair j i cx lo hi) trivial hw.2.2.1]
  | vk th i w ids l => exact congrArg sumOf (List.map_congr_left fun x hx => A.ctag (hw.2.1 x hx))
theorem val (H : Inv s g) {n : KN K} (hn : n ∈ s.names) (ht : ¬ isTree n) : val s' g' G' n = val s g G n :=
  A.val' (H.wf n hn) ht (A.base n hn) (A.key n hn)
theorem rn (H : Inv s g) {n : KN K} (hn : n ∈ s.names) : rn s' g' G' n = rn s g G n := by
  unfold SB.rn
  by_cases t : isTree n
  · rw [if_pos t, if_pos t]
  · rw [if_neg t, if_neg t, A.val H hn t]
theorem svals {l : List (KN K)} (h : ∀ a ∈ l, Carried s a) : l.map (sval s' G') = l.map (sval s G) :=
  List.map_congr_left fun a ha => (h a ha).elim (fun ⟨_, e, _⟩ => e ▸ rfl) fun z => A.key a z.1 z.2
theorem cipher {e : Pend K} {m : Inner} {hs : List (KN K)} (h : ∀ a ∈ e.hs, Carried s a) (h' : ∀ a ∈ hs, Carried s a) :
    cipher s' g' G' e m hs = cipher s g G e m hs := by unfold SB.cipher; rw [A.cd, A.svals h, A.svals h']
theorem strm (H : Inv s g) (hp : s'.pend = s.pend) (n : KN K) (c : KCall K) : strm s' g' G' n c = strm s g G n c := by
  cases n <;> try rfl
  simp only [SB.strm, oldest_congr hp]
  split
  · cases e : s.oldest _ with
    | none => rfl
    | some x => simp only [Option.map_some, A.cd, A.svals (H.pend x (oldest_mem e).1).2.2.1]
  · rfl
theorem pend_same (H : Inv s g) (hg : Good s g G) (hp : s'.pend = s.pend) :
    ∀ e ∈ s'.pend, ∀ e₀, s'.oldest e.sk = some e₀ → e.c = SB.cipher s' g' G' e₀ e.m e.hs := fun e he e₀ h => by
  rw [hp] at he; rw [oldest_congr hp] at h
  rw [A.cipher (H.pend e₀ (oldest_mem h).1).2.2.1 (H.pend e he).2.2.1]; exact hg.pend e he e₀ h
theorem mades (H : Inv s g) : (s.made.map fun e => (e.1, e.2.1, pre 32 (by decide) (G' (e.2.2, none)))) =
    s.made.map fun e => (e.1, e.2.1, pre 32 (by decide) (G (e.2.2, none))) :=
  List.map_congr_left fun e he => by rw [A.base _ (H.made e he).1 (H.made e he).2]
theorem encs (H : Inv s g) (y) : ((look s.encs y).map fun c => (c.1, SB.rn s' g' G' c.2)) =
    (look s.encs y).map fun c => (c.1, SB.rn s g G c.2) := by
  cases e : look s.encs y with
  | none => rfl
  | some c =>
    refine congrArg (fun n => some (c.1, n)) ?_
    rcases H.encs y c e with v | ⟨x, hx, rfl⟩
    · obtain ⟨ct, n⟩ := c; cases n <;> first | exact v.elim | simp only [SB.rn, isTree, SB.val]
    · exact A.rn H (H.made x hx).1
theorem good (H : Inv s g) (hn : s'.names = s.names) (hm : s'.made = s.made) (hg : Good s g G)
    (ks : ∀ n ∈ s.names, Hid s' n → ∀ c, Owns s n c → look s'.ro (.key (SB.val s g G n) c) = none)
    (pend : ∀ e ∈ s'.pend, ∀ e₀, s'.oldest e.sk = some e₀ → e.c = SB.cipher s' g' G' e₀ e.m e.hs) : Good s' g' G' := by
  refine ⟨fun n h n' h' a b c d e => ?_, fun n h a c o => ?_, pend⟩
  · rw [hn] at h h'; rw [A.val H h a, A.val H h' b] at e; exact hg.inj n h n' h' a b c d e
  · rw [hn] at h; rw [A.val H h a.1.2.1]; exact ks n h a c ((owns_congr hm n c).1 o)
theorem good0 (H : Inv s g) (hn : s'.names = s.names) (hm : s'.made = s.made) (hg : Good s g G) (hr : s'.ro = s.ro)
    (hp : s'.pend = s.pend) (ho : ∀ n, look s'.opened n = none → look s.opened n = none) : Good s' g' G' :=
  A.good H hn hm hg (fun n h a c o => hr ▸ hg.ks n h ⟨⟨a.1.1, a.1.2.1, fun z => z.2 (ho n a.2)⟩, ho n a.2⟩ c o) (A.pend_same H hg hp)
theorem rel (H : Inv s g) (hn : s'.names = s.names) (hm : s'.made = s.made) (he : s'.encs = s.encs) {r r' : RS K} (hr : Rel s g k G r)
    (τ : r'.1.τ = s'.τ) (pub : ∀ c, look r'.1.ro (.pub c) = look s'.ro (.pub c))
    (sec : ∀ n ∈ s.names, Sec s' n → ∀ c, Owns s n c → look r'.1.ro (.key (SB.val s g G n) c) = ent s' g' G' (n, c))
    (out : ∀ v c, (∀ n ∈ s.names, Sec s' n → Owns s n c → SB.val s g G n ≠ v) → look r'.1.ro (.key v c) = look s'.ro (.key v c))
    (names : r'.1.names = r.1.names) (priv : ∀ x, look r'.1.priv x = if isTree x.1 then ent s' g' G' x else none)
    (encs : r'.1.encs = r.1.encs) (made : r'.1.made = r.1.made) (decd : r'.1.decd = s'.decd) (kem : r'.2 = r.2) :
    Rel s' g' k G' r' := by
  refine ⟨τ, pub, fun n h a c o => ?_, fun v c h => out v c fun n hx a o => ?_, ?_, priv,
    fun y => ?_, by rw [made, hm]; exact hr.made, decd, ?_⟩
  · rw [hn] at h; rw [A.val H h a.2.1]; exact sec n h a c ((owns_congr hm n c).1 o)
  · rw [← A.val H hx a.2.1]; exact h n (hn ▸ hx) a ((owns_congr hm n c).2 o)
  · rw [names, hr.names, hn]; exact List.map_congr_left fun n h => (A.rn H h).symm
  · rw [encs, hr.encs, he, A.encs H]
  · rw [kem, hr.kem]; unfold kemOf; rw [hm, A.mades H]
theorem quiet (H : Inv s g) (hn : s'.names = s.names) (hm : s'.made = s.made) (he : s'.encs = s.encs) (hτ : s'.τ = s.τ)
    (hro : s'.ro = s.ro) (hd : s'.decd = s.decd) (hp : s'.pend = s.pend) (ho : ∀ n, look s'.opened n = none → look s.opened n = none)
    (hv : ∀ n, isVk n → look s'.opened n = look s.opened n) (hent : ∀ x, ent s' g' G' x = ent s g G x) (hg : Good s g G) {r : RS K}
    (hr : Rel s g k G r) : Good s' g' G' ∧ Rel s' g' k G' r := by
  have sec : ∀ n, Sec s' n ↔ Sec s n := fun n => by
    unfold Sec
    by_cases v : isVk n
    · rw [hv n v]
    · simp only [v, false_and]
  exact ⟨A.good0 H hn hm hg hro hp ho, A.rel H hn hm he hr (hτ ▸ hr.τ) (hro ▸ hr.pub)
    (fun n h a c o => by rw [hent]; exact hr.sec n h ((sec n).1 a) c o)
    (fun v c h => hro ▸ hr.out v c fun n hx a o => h n hx ((sec n).2 a) o) rfl (fun x => by rw [hent]; exact hr.priv x) rfl rfl
    (hd ▸ hr.decd) rfl⟩
end Agree

theorem Read.mono {x : Ent K} (h : Read s g x) (hh : ∀ x ∈ g.hid, x ∈ g'.hid)
    (hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b) : Read s' g' x :=
  h.imp (hh x) fun z => by obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 z; rw [hp x b e]; exact Option.some_ne_none _
theorem Comp.mono {th i w} {x : Id × KN K} (h : Comp s g th i w x) (hh : ∀ x ∈ g.hid, x ∈ g'.hid)
    (hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b) : Comp s' g' th i w x := h.imp id fun ⟨a, b⟩ => ⟨a, b.mono hh hp⟩
theorem Half.mono {u : KN K} {c : KCall K} (h : Half g u c) (hh : ∀ x ∈ g.hid, x ∈ g'.hid) : Half g' u c := by
  cases u <;> first | exact h | exact hh _ h
theorem known_mono {th i w} {x : Id × KN K} (hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b) (h : s.Known th i w x) :
    s'.Known th i w x ∧ s'.tagOf th i w x = s.tagOf th i w x := by
  obtain ⟨j, n⟩ := x
  rcases h with ⟨v, e⟩ | h
  · cases e; exact ⟨.inl ⟨v, rfl⟩, rfl⟩
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h
    have e' := hp _ _ e
    refine ⟨.inr (by rw [e']; rfl), ?_⟩
    cases n <;> first | rfl | (simp only [ISt.tagOf]; rw [e, e'])
theorem WF.mono {n : KN K} (h : WF s g n) (hh : ∀ x ∈ g.hid, x ∈ g'.hid) (hl : ∀ x ∈ g.sl, x ∈ g'.sl)
    (hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b) : WF s' g' n := by
  cases n with
  | val x => trivial
  | hedge p => trivial
  | base m => exact hl _ h
  | der n c => exact h.imp id (.imp (fun w => ⟨w.1, w.2.1, hh _ w.2.2⟩) (.imp (fun w => ⟨w.1, w.2.1, hh _ w.2.2⟩)
      fun w => ⟨w.1, w.2.1, w.2.2.mono hh hp⟩))
  | pair u v i j cx lo hi => exact ⟨h.1, h.2.1.mono hh, h.2.2.1.mono hh, h.2.2.2⟩
  | vk th i w ids l => exact ⟨h.1, fun x hx => (h.2.1 x hx).mono hh hp, h.2.2⟩
theorem Opened.mono {n : KN K} {v : Bytes} (h : Opened s v n) (hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b) :
    Opened s' v n := by
  cases n <;> first | exact h.elim | skip
  · simp only [Opened] at h ⊢; split
    · rename_i t; rw [if_pos t] at h; obtain ⟨b, e, q⟩ := h; exact ⟨b, hp _ _ e, q⟩
    · rename_i t; rwa [if_neg t] at h
  · exact ⟨fun x hx => (known_mono hp (h.1 x hx)).1, by rw [List.map_congr_left fun x hx => (known_mono hp (h.1 x hx)).2]; exact h.2⟩
theorem wait_congr (hn : s'.names = s.names) (ho : ∀ n, isVk n → look s'.opened n = look s.opened n) {n : KN K} : Wait s' n ↔ Wait s n := by
  unfold Wait; rw [hn]; exact and_congr_right fun _ => and_congr_right fun v => by rw [bytes_of (ho n v)]
theorem Inv.grow (H : Inv s g) (hc : g'.cd = g.cd) (hn : s'.names = s.names) (hm : s'.made = s.made) (he : s'.encs = s.encs)
    (ho : s'.opened = s.opened) (hlk : s'.link = s.link) (hpe : s'.pend = s.pend) (hh : ∀ x ∈ g.hid, x ∈ g'.hid)
    (hl : ∀ x ∈ g.sl, x ∈ g'.sl) (hp : ∀ x b, look s.priv x = some b → look s'.priv x = some b)
    (hid : ∀ x ∈ g'.hid, x ∈ g.hid ∨ (x.1 ∈ s.names ∧ (x.1, some x.2) ∈ g'.sl ∧
      ((isBase x.1 ∧ pairCall x.2) ∨ (isPair x.1 ∧ ckls x.2 = some .pair) ∨ (isTree x.1 ∧ seedCall x.2))))
    (priv : ∀ x, look s'.priv x ≠ none → look s.priv x ≠ none ∨
      (x.1 ∈ s.names ∧ x.2.kind ≠ none ∧ ¬ isVk x.1 ∧ (vtagCall x.2 → .der x.1 x.2 ∉ s.names))) : Inv s' g' := by
  refine ⟨fun n h => (H.wf n (hn ▸ h)).mono hh hl hp, by rw [hn, hm]; exact H.base, by rw [hn, hm]; exact H.made,
    by rw [hm]; exact H.uniq, by rw [he, hm]; exact H.encs, fun x hx => ?_, fun x hx => ?_, fun n v h => ?_,
    by rw [ho]; exact H.onodup, fun n c a b d => ?_, by rw [hn, ho, hlk]; exact H.link, by rw [hlk]; exact H.lnodup, fun e h => ?_,
    fun th i w a b c d p q => ?_⟩
  · rw [hn]
    rcases hid x hx with c | c
    · exact ⟨(H.hid x c).1, hl _ (H.hid x c).2.1, (H.hid x c).2.2⟩
    · exact c
  · rw [hn]; exact (priv x hx).elim (H.priv x) fun z => ⟨z.1, z.2.1, z.2.2.1⟩
  · rw [ho] at h; rw [hn]; exact ⟨(H.opened n v h).1, (H.opened n v h).2.mono hp⟩
  · rw [hn] at a; rw [ho]; exact (priv _ d).elim (H.sent n c a b) fun z => absurd a (z.2.2.2 b)
  · rw [hpe] at h; have := H.pend e h; unfold Carried; rw [hn, hc]; exact this
  · exact H.one _ _ _ _ _ _ _ ((wait_congr hn fun _ _ => by rw [ho]).1 p) ((wait_congr hn fun _ _ => by rw [ho]).1 q)
theorem Calm.still (hc : Calm s) (hn : s'.names = s.names) (st : Still s s') : Calm s' := fun th i w ids l hw => by
  obtain ⟨x, hx, e⟩ := hc th i w ids l ((wait_congr hn st.sums).1 hw)
  exact ⟨x, hx, fun z => e (z.imp id fun y => by rwa [st.tags _ (.vtag x.1 i th w) trivial] at y)⟩
theorem U_new (σ : Sl K) (hsl : g'.sl = σ :: g.sl) {k' : KS K} {F₀ : Big → RS K → Rat} (h₀ : ∀ b r, F₀ b r ≤ 1) {F : RS K → Rat}
    (hF : Fn F) {W : RS K → Rat} (bad : Gv K → Prop)
    (hW : ∀ G, Good s g G → ∀ r, Rel s g k G r → W r ≤ (unifT Big).E fun b => F₀ b r)
    (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → ∀ G' : Gv K, (∀ τ, τ ≠ σ → G' τ = G τ) →
      ¬ bad G' → Good s' g' G' ∧ ∃ r', Rel s' g' k' G' r' ∧ F₀ (G' σ) r ≤ F r') :
    U s g k W ≤ U s' g' k' F + P (slots g'.sl) bad := by
  unfold U P; rw [← E_add, hsl]
  refine slots_new σ g.sl _ _ fun G ext e1 e2 => ?_
  refine Vg_le (E_nonneg _ fun b => Rat.add_nonneg (Vg_nonneg hF.nn) (I_nonneg _)) fun hg r hr =>
    Rat.le_trans (hW G hg r hr) (E_mono _ fun b => ?_)
  have h0 : 0 ≤ Vg s' g' k' (ext b) F := Vg_nonneg hF.nn
  by_cases c : bad (ext b)
  · rw [I_pos c]; have := h₀ b r; grind
  · obtain ⟨h1, r', h2, h3⟩ := h G hg r hr (ext b) (e1 b) c
    have := Vg_ge hF h1 h2; rw [e2] at h3; rw [I_neg c]; grind
theorem U_resample {σ : Sl K} (hσ : σ ∈ g.sl) (s' : Big → ISt K) (g' : Big → Gh K) (hsl : ∀ b, (g' b).sl = g.sl) {W : RS K → Rat}
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b))
    (h : ∀ b G G' : _, G' σ = b → (∀ τ, τ ≠ σ → G' τ = G τ) → Good s g G' → ∀ r, Rel s g k G' r →
      Good (s' b) (g' b) G ∧ ∃ r', Rel (s' b) (g' b) k G r' ∧ W r ≤ F b r') :
    U s g k W ≤ (unifT Big).E fun b => U (s' b) (g' b) k (F b) := by
  unfold U
  rw [slots_res hσ]
  refine E_mono _ fun b => ?_
  rw [hsl]
  refine E_mono _ fun G => Vg_le (Vg_nonneg (hF b).nn) fun hg r hr => ?_
  obtain ⟨h1, r', h2, h3⟩ := h b G _ (sA_self G σ b) (fun τ hτ => sA_ne G b hτ) hg r hr
  exact Rat.le_trans h3 (Vg_ge (hF b) h1 h2)
variable {nk cm : Nat}
theorem IV_ret {α : Type} (x : α) (k : KS K) (Ψ) : IV nk cm (.ret x) k Ψ = Ψ (x, k) := by simp only [IV, Prog.run, E_pure]
theorem IV_give (s : ISt K) (n : KN K) (k : KS K) (Ψ) : IV nk cm (s.give n) k Ψ = Ψ ((.h s.names.length, s.push n), k) := IV_ret ..
theorem IV_coin {α β : Type} (d : Dist β) (f : β → KP K α) (k : KS K) (Ψ) :
    IV nk cm (.coin d f) k Ψ = d.E fun b => IV nk cm (f b) k Ψ := by simp only [IV, Prog.run, E_bind]
theorem IV_fail {α : Type} (k : KS K) (Ψ : α × KS K → Rat) : IV nk cm Prog.fail k Ψ = 0 := E_fail ..
theorem IV_nn {α : Type} (T : KP K α) (k : KS K) {Ψ : α × KS K → Rat} (h : ∀ x, 0 ≤ Ψ x) : 0 ≤ IV nk cm T k Ψ := E_nonneg _ h
inductive All₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All₂ R [] []
  | cons {a b l l'} : R a b → All₂ R l l' → All₂ R (a :: l) (b :: l')
structure Mild (s s' : ISt K) : Prop where
  still : Still s s'
  priv : s'.priv = s.priv
  ro : s'.ro = s.ro
theorem Mild.rfl' (s : ISt K) : Mild s s := ⟨.rfl' s, rfl, rfl⟩
theorem Mild.trans {s1 s2 : ISt K} (a : Mild s s1) (b : Mild s1 s2) : Mild s s2 :=
  ⟨a.still.trans b.still, b.priv.trans a.priv, b.ro.trans a.ro⟩

end E2E.SB
