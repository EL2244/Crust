import Model.SB.Defs
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {G : Gv K} {F : RS K → Rat}

theorem look_cons {X A : Type} [DecidableEq X] (x' x : X) (y : A) (τ : Table X A) :
    look ((x', y) :: τ) x = if x' = x then some y else look τ x := rfl
theorem unifT_eq : unifT Big = unif (univ Big) := by unfold unifT; rfl
theorem w256_nn : 0 ≤ w256 := w_nonneg _
theorem w384_nn : 0 ≤ w384 := w_nonneg _
theorem w512_nn : 0 ≤ w512 := w_nonneg _
theorem w512_le : w512 ≤ w384 := by unfold w512 w384; decide +kernel
theorem cast_le {a b : Nat} (h : a ≤ b) {w : Rat} (hw : 0 ≤ w) : (a : Rat) * w ≤ b * w :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hw
theorem cast_nn (a : Nat) {w : Rat} (hw : 0 ≤ w) : 0 ≤ (a : Rat) * w := Rat.mul_nonneg Rat.natCast_nonneg hw

theorem Rel.same {r r' : RS K} (h : Rel s g k G r) (h' : Rel s g k G r') : Same r r' := by
  refine ⟨h.τ.trans h'.τ.symm, fun c => ?_, h.names.trans h'.names.symm, fun x => (h.priv x).trans (h'.priv x).symm,
    fun y => (h.encs y).trans (h'.encs y).symm, h.made.trans h'.made.symm, h.decd.trans h'.decd.symm, h.kem.trans h'.kem.symm⟩
  cases c with
  | pub c => rw [h.pub, h'.pub]
  | key v c =>
    by_cases e : ∃ n ∈ s.names, Sec s n ∧ Owns s n c ∧ val s g G n = v
    · obtain ⟨n, hn, hs, ho, rfl⟩ := e; rw [h.sec n hn hs c ho, h'.sec n hn hs c ho]
    · have : ∀ n ∈ s.names, Sec s n → Owns s n c → val s g G n ≠ v := fun n hn hs ho e' => e ⟨n, hn, hs, ho, e'⟩
      rw [h.out v c this, h'.out v c this]
theorem Vg_ge (hF : Fn F) {r : RS K} (hg : Good s g G) (h : Rel s g k G r) : F r ≤ Vg s g k G F := by
  unfold Vg; rw [dif_pos ⟨hg, r, h⟩]
  exact le_of_eq' (hF.resp _ _ (h.same (choose_spec (⟨r, h⟩ : ∃ r, Rel s g k G r))))
theorem Vg_le {x : Rat} (hx : 0 ≤ x) (h : Good s g G → ∀ r, Rel s g k G r → F r ≤ x) : Vg s g k G F ≤ x := by
  unfold Vg; split
  · rename_i c; exact h c.1 _ (choose_spec c.2)
  · exact hx
theorem Vg_nonneg (hF : ∀ r, 0 ≤ F r) : 0 ≤ Vg s g k G F := by
  unfold Vg; split
  · exact hF _
  · exact Rat.le_refl
theorem U_le {X : Gv K → Rat} (hx : ∀ G, 0 ≤ X G) (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → F r ≤ X G) :
    U s g k F ≤ (slots g.sl).E X := E_mono _ fun G => Vg_le (hx G) (h G)
theorem U_le_const {x : Rat} (hx : 0 ≤ x) (h : ∀ r, F r ≤ x) : U s g k F ≤ x :=
  Rat.le_trans (U_le (X := fun _ => x) (fun _ => hx) fun _ _ r _ => h r) (le_of_eq' (PF.E_one (slots_mass _) _))
theorem U_le_one (hF : Fn F) : U s g k F ≤ 1 := U_le_const (by decide) hF.le
theorem U_step {s' : ISt K} {g' : Gh K} {k' : KS K} {F' : RS K → Rat} (hF' : Fn F') (hF : ∀ r, F r ≤ 1) (hsl : g'.sl = g.sl)
    (bad : Gv K → Prop) (h : ∀ G, Good s g G → ¬ bad G → ∀ r, Rel s g k G r →
      Good s' g' G ∧ ∃ r', Rel s' g' k' G r' ∧ F r ≤ F' r') : U s g k F ≤ U s' g' k' F' + P (slots g.sl) bad := by
  unfold U P; rw [hsl, ← E_add]
  refine U_le (fun G => Rat.add_nonneg (Vg_nonneg hF'.nn) (I_nonneg _)) fun G hg r hr => ?_
  have h0 : 0 ≤ Vg s' g' k' G F' := Vg_nonneg hF'.nn
  by_cases b : bad G
  · rw [I_pos b]; have := hF r; grind
  · obtain ⟨h1, r', h2, h3⟩ := h G hg b r hr
    have := Vg_ge hF' h1 h2; rw [I_neg b]; grind
theorem U_mono {F' : RS K → Rat} (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → F r ≤ F' r) : U s g k F ≤ U s g k F' :=
  E_mono _ fun G => by
    unfold Vg; split
    · rename_i c; exact h G c.1 _ (choose_spec c.2)
    · exact Rat.le_refl
theorem U_bind {β : Type} (d : Dist β) (s' : β → ISt K) (g' : β → Gh K) (hsl : ∀ b, (g' b).sl = g.sl) (k' : β → KS K)
    (F' : β → RS K → Rat) (hF' : ∀ b, Fn (F' b))
    (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → ∃ ρ : β → RS K, F r ≤ d.E (fun b => F' b (ρ b)) ∧
      ∀ b, d.Supp b → Good (s' b) (g' b) G ∧ Rel (s' b) (g' b) (k' b) G (ρ b)) :
    U s g k F ≤ d.E fun b => U (s' b) (g' b) (k' b) (F' b) := by
  unfold U; simp only [hsl]; rw [E_comm]
  refine U_le (fun G => E_nonneg _ fun b => Vg_nonneg (hF' b).nn) fun G hg r hr => ?_
  obtain ⟨ρ, h1, h2⟩ := h G hg r hr
  exact Rat.le_trans h1 (E_mono_supp fun b hb => Vg_ge (hF' b) (h2 b hb).1 (h2 b hb).2)
theorem U_coin {β : Type} (d : Dist β) {F : β → RS K → Rat} (hF : ∀ b, Fn (F b)) :
    U s g k (fun r => d.E fun b => F b r) ≤ d.E fun b => U s g k (F b) :=
  U_bind d (fun _ => s) (fun _ => g) (fun _ => rfl) (fun _ => k) F hF fun _ hg r hr => ⟨fun _ => r, Rat.le_refl, fun _ _ => ⟨hg, hr⟩⟩
theorem E_fail {Q A α σ : Type} (st : Step σ Q A) (s : σ) (Ψ : α × σ → Rat) : ((Prog.fail : Prog Q A α).run st s).E Ψ = 0 := by
  simp [Prog.fail, Prog.run]
theorem E_add_le {α : Type} (d : Dist α) (X : α → Rat) {B : Rat} (hB : 0 ≤ B) : d.E (fun a => X a + B) ≤ d.E X + B := by
  rw [E_add]; have := E_le_const d (f := fun _ => B) hB (fun _ _ => Rat.le_refl); grind
theorem E_le_add {β : Type} (d : Dist β) {A Z : β → Rat} {B : Rat} (hB : 0 ≤ B) (h : ∀ b, d.Supp b → A b ≤ Z b + B) :
    d.E A ≤ d.E Z + B := Rat.le_trans (E_mono_supp h) (E_add_le d Z hB)
theorem abort_le {β : Type} (d : Dist β) (bad : β → Prop) [dec : ∀ b, Decidable (bad b)] {A Z : β → Rat} {B : Rat} (hB : 0 ≤ B)
    (h1 : ∀ b, A b ≤ 1) (h : ∀ b, ¬ bad b → A b ≤ Z b + B) :
    d.E A ≤ d.E (fun b => if bad b then 0 else Z b) + B + P d bad := by
  have := E_le_add d (A := A) (Z := fun b => (if bad b then 0 else Z b) + I (bad b)) hB fun b _ => by
    by_cases c : bad b
    · rw [if_pos c, I_pos c]; have := h1 b; grind
    · rw [if_neg c, I_neg c]; have := h b c; grind
  rw [E_add] at this; unfold P; grind

theorem name_mem {a : Nat} (h : a < s.names.length) : s.name a ∈ s.names := by
  unfold ISt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
theorem Rel.name_at {r : RS K} (h : Rel s g k G r) (a : Nat) : r.1.name a = rn s g G (s.name a) := by
  unfold ISt.name; rw [h.names, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.names[a]? with
  | none => simp [rn, isTree, val]
  | some n => rfl
theorem Rel.val_at {r : RS K} (h : Rel s g k G r) {a : Nat} (ht : ¬ isTree (s.name a)) : jval r.1 a = val s g G (s.name a) := by
  unfold jval; rw [h.name_at, rn, if_neg ht]
theorem Rel.len {r : RS K} (h : Rel s g k G r) : r.1.names.length = s.names.length := by rw [h.names, List.length_map]
theorem take_isB (b : Big) (m : Nat) : IsB m (b.take m) :=
  ⟨take_length b m, fun x hx => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
    unfold Big.byte; split
    · exact Fin.isLt _
    · decide⟩
theorem bytesOf_isB {m : Nat} (x : Fin m → Fin 256) : IsB m (bytesOf x) :=
  ⟨bytesOf_length x, fun y hy => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact Fin.isLt _⟩
theorem IsB.xor {m : Nat} {a b : Bytes} (ha : IsB m a) (hb : IsB m b) : IsB m (xorB a b) :=
  ⟨by rw [xorB_length, ha.1, hb.1, Nat.min_self], fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [xorB, List.getElem_zipWith]
    exact Nat.xor_lt_two_pow (n := 8) (ha.2 _ (List.getElem_mem _)) (hb.2 _ (List.getElem_mem _))⟩
theorem zeros_isB : IsB 64 zeros64 := ⟨by simp [zeros64], fun b hb => by rw [List.eq_of_mem_replicate hb]; decide⟩
theorem pair_not_tree {n : KN K} (h : isPair n) : ¬ isTree n := by cases n <;> first | exact h.elim | exact id
theorem pair_not_vk {n : KN K} (h : isPair n) : ¬ isVk n := by cases n <;> first | exact h.elim | exact id
theorem pair_not_base {n : KN K} (h : isPair n) : ¬ isBase n := by cases n <;> first | exact h.elim | exact id
theorem pair_not_val {n : KN K} (h : isPair n) : ¬ isVal n := by cases n <;> first | exact h.elim | exact id
theorem base_not_vk {n : KN K} (h : isBase n) : ¬ isVk n := by cases n <;> first | exact h.elim | exact id
theorem base_not_tree {n : KN K} (h : isBase n) : ¬ isTree n := by cases n <;> first | exact h.elim | exact id
theorem base_not_val {n : KN K} (h : isBase n) : ¬ isVal n := by cases n <;> first | exact h.elim | exact id
theorem vk_not_base {n : KN K} (h : isVk n) : ¬ isBase n := fun b => base_not_vk b h
theorem vk_not_tree {n : KN K} (h : isVk n) : ¬ isTree n := by cases n <;> first | exact h.elim | exact id
theorem vk_not_val {n : KN K} (h : isVk n) : ¬ isVal n := by cases n <;> first | exact h.elim | exact id
theorem tree_not_vk {n : KN K} (h : isTree n) : ¬ isVk n := fun v => vk_not_tree v h
theorem tree_not_val {n : KN K} (h : isTree n) : ¬ isVal n := by cases n <;> first | exact h.elim | exact id
theorem key_not_vk {n : KN K} (h : isKey n) : ¬ isVk n := by cases n <;> first | exact h.elim | exact id
theorem key_not_val {n : KN K} (h : isKey n) : ¬ isVal n := by cases n <;> first | exact h.elim | exact id
theorem key_not_tree {n : KN K} (h : isKey n) : ¬ isTree n := by
  cases n <;> first | exact h.elim | skip
  rename_i a c; intro t; have := t.2; cases c <;> first | exact this | (rcases h with h | h <;> exact h)
theorem key_not_vtag {n : KN K} {c : KCall K} (h : isKey (.der n c)) : ¬ vtagCall c := fun v => by
  cases c <;> first | exact v | (rcases h with h | h <;> exact h)
theorem vtag_not_tree {n : KN K} {c : KCall K} (h : vtagCall c) : ¬ isTree (.der n c) := fun t => by
  have := t.2; cases c <;> first | exact this | exact h
theorem vk_cases {n : KN K} (h : isVk n) : ∃ th i w ids l, n = .vk th i w ids l := by
  cases n <;> first | exact h.elim | exact ⟨_, _, _, _, _, rfl⟩
theorem val_cases {n : KN K} (h : isVal n) : ∃ v, n = .val v := by cases n <;> first | exact h.elim | exact ⟨_, rfl⟩
theorem bytes_of_not_val {n : KN K} (h : ¬ isVal n) : s.bytes n = look s.opened n := by
  cases n <;> first | rfl | exact (h trivial).elim
theorem strm_none {n : KN K} (h : ¬ isVk n) (c : KCall K) : strm s g G n c = none := by
  cases n <;> first | rfl | exact (h trivial).elim
theorem ent_priv {x : Ent K} {b : Big} (h : look s.priv x = some b) : ent s g G x = some b := by simp only [ent, h, Option.some_or]
theorem ent_live {x : Ent K} (h1 : look s.priv x = none) (h2 : ¬ isVk x.1) (h3 : x ∈ g.hid) : ent s g G x = some (hidB s G x) := by
  simp only [ent, h1, strm_none h2, h3, if_true, Option.none_or]
theorem ent_none {x : Ent K} (h1 : look s.priv x = none) (h2 : ¬ isVk x.1) (h3 : x ∉ g.hid) : ent s g G x = none := by
  simp only [ent, h1, strm_none h2, h3, if_false, Option.none_or]
theorem hidB_plain {x : Ent K} (h1 : ¬ runCall x.2) (h2 : ¬ seedCall x.2) : hidB s G x = G (x.1, some x.2) :=
  if_neg fun z => z.elim h1 h2
theorem hidB_vtag {x : Ent K} (h : vtagCall x.2) : hidB s G x = G (x.1, some x.2) :=
  hidB_plain (fun z => by obtain ⟨_, c⟩ := x; cases c <;> first | exact z | exact h) fun z => by
    obtain ⟨_, c⟩ := x; cases c <;> first | exact z | exact h
theorem ent_some {x : Ent K} (h : x ∈ g.hid) : ∃ b, ent s g G x = some b := by
  unfold ent; rw [if_pos h]
  cases look s.priv x <;> cases strm s g G x.1 x.2 <;> exact ⟨_, rfl⟩
theorem Read.has {x : Ent K} (h : Read s g x) : ∃ b, ent s g G x = some b :=
  h.elim ent_some fun c => by obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 c; exact ⟨b, ent_priv e⟩
theorem ent_len {x : Ent K} (h : x ∈ g.hid) (m : Nat) : (tk m (ent s g G x)).length = m := by
  obtain ⟨b, e⟩ := ent_some (s := s) (G := G) h; rw [e]; exact take_length _ _
theorem half_len {u : KN K} {c : KCall K} (h : Half g u c) : (hv s g G u c).length = 64 := by
  cases u <;> first | exact h.elim | exact h | exact ent_len h 64
theorem ctag_pair {th i w} {x : Id × KN K} (h : isPair x.2) : ctag s g G th i w x = tk 48 (ent s g G (x.2, .vtag x.1 i th w)) := by
  obtain ⟨j, n⟩ := x; cases n <;> first | exact h.elim | rfl
theorem ctag_len {th i w} {x : Id × KN K} (h : Comp s g th i w x) : (ctag s g G th i w x).length = 48 := by
  rcases h with ⟨t, rfl, e⟩ | ⟨p, r⟩
  · exact e
  · obtain ⟨b, e⟩ := r.has (G := G); rw [ctag_pair p, e]; exact take_length _ _
theorem tagOf_pair {th i w} {x : Id × KN K} (h : isPair x.2) :
    s.tagOf th i w x = ((look s.priv (x.2, .vtag x.1 i th w)).map (·.take 48)).getD [] := by
  obtain ⟨j, n⟩ := x; cases n <;> first | exact h.elim | rfl
theorem ctag_known {th i w} {x : Id × KN K} (hc : Comp s g th i w x) (h : s.Known th i w x) : ctag s g G th i w x = s.tagOf th i w x := by
  rcases hc with ⟨t, rfl, _⟩ | ⟨hp, _⟩
  · rfl
  · rcases h with ⟨v, e⟩ | h
    · rw [e] at hp; exact hp.elim
    · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h
      rw [ctag_pair hp, tagOf_pair hp, ent_priv e, e]; rfl
theorem val_key {n : KN K} (h : K64 n) : val s g G n = sval s G n := by
  cases n <;> first | rfl | (rcases h with h | h <;> first | exact h.elim | exact if_neg (key_not_vtag h))
theorem val_tag {n : KN K} {c : KCall K} (h : vtagCall c) : val s g G (.der n c) = tk 48 (ent s g G (n, c)) := if_pos h
theorem sval_opened {n : KN K} {v : Bytes} (h : s.bytes n = some v) : sval s G n = v := by
  cases n <;> first | exact Option.some.inj h | (simp only [sval]; rw [show look s.opened _ = some v from h]; rfl)
theorem Inv.val_bytes (H : Inv s g) {n : KN K} {v : Bytes} (h : s.bytes n = some v) : val s g G n = v := by
  cases n with
  | val x => exact Option.some.inj h
  | vk th i w ids l =>
    obtain ⟨a, b, c⟩ := H.opened _ v h
    rw [c]; exact congrArg sumOf (List.map_congr_left fun x hx => ctag_known ((H.wf _ a).2.1 x hx) (b x hx))
  | der n c =>
    have o := (H.opened _ v h).2
    by_cases t : vtagCall c
    · simp only [Opened, if_pos t] at o; obtain ⟨b, e, rfl⟩ := o; rw [val_tag t, ent_priv e]; rfl
    · simp only [val, if_neg t]; exact sval_opened h
  | base m => exact (H.opened _ v h).2.elim
  | hedge p => exact (H.opened _ v h).2.elim
  | pair => exact (H.opened _ v h).2.elim
theorem Inv.closed (H : Inv s g) {n : KN K} (h : isBase n ∨ isPair n ∨ isTree n) : look s.opened n = none := by
  cases e : look s.opened n with
  | none => rfl
  | some v =>
    have o := (H.opened n v e).2
    cases n <;> first | exact o.elim | (rcases h with h | h | h <;> first | exact h.elim | skip)
    rename_i a c
    by_cases t : vtagCall c
    · exact (vtag_not_tree t h).elim
    · simp only [Opened, if_neg t] at o; exact (key_not_tree o.1 h).elim
theorem sec_base {n : KN K} (h : isBase n) : Sec s n := ⟨base_not_val h, base_not_tree h, fun z => base_not_vk h z.1⟩
theorem sec_pair {n : KN K} (h : isPair n) : Sec s n := ⟨pair_not_val h, pair_not_tree h, fun z => pair_not_vk h z.1⟩
theorem sec_key {n : KN K} (h : isKey n) : Sec s n := ⟨key_not_val h, key_not_tree h, fun z => key_not_vk h z.1⟩
theorem sec_tag {n : KN K} {c : KCall K} (h : vtagCall c) : Sec s (.der n c) := ⟨id, vtag_not_tree h, fun z => z.1⟩
theorem Wait.hid {n : KN K} (h : Wait s n) : Hid s n :=
  have e : look s.opened n = none := (bytes_of_not_val (vk_not_val h.2.1)).symm.trans h.2.2
  ⟨⟨vk_not_val h.2.1, vk_not_tree h.2.1, fun z => z.2 e⟩, e⟩
theorem Wait.sec {n : KN K} (h : Wait s n) : Sec s n := h.hid.1
theorem Sec.wait {n : KN K} (h : Sec s n) (hn : n ∈ s.names) (hv : isVk n) : Wait s n :=
  ⟨hn, hv, (bytes_of_not_val h.1).trans (Classical.byContradiction fun z => h.2.2 ⟨hv, z⟩)⟩
theorem owns_kls {n : KN K} {c : KCall K} (hb : ¬ isBase n) (hv : ¬ isVk n) : Owns s n c ↔ kls n ≠ none ∧ kls n = ckls c := by
  cases n <;> first | exact Iff.rfl | exact (hb trivial).elim | exact (hv trivial).elim
theorem owns_pair {n : KN K} {c : KCall K} (h : isPair n) : Owns s n c ↔ ckls c = some .pair := by
  cases n <;> first | exact h.elim | exact ⟨fun z => z.2.symm, fun z => ⟨nofun, z.symm⟩⟩
theorem ctOf_kls {c : KCall K} {ct} (h : ctOf c = some ct) : ckls c = none ∧ pairCall c := by
  cases c <;> first | exact ⟨rfl, trivial⟩ | cases h
theorem Good.inj' (H : Inv s g) (hg : Good s g G) {n n' : KN K} {c : KCall K} (hn : n ∈ s.names) (hn' : n' ∈ s.names)
    (hs : Sec s n) (hs' : Sec s n') (o : Owns s n c) (o' : Owns s n' c) (e : val s g G n = val s g G n') : n = n' := by
  have base : ∀ {a : KN K}, isBase a → Owns s a c → ∃ x ∈ s.made, x.2.2 = a ∧ ctOf c = some x.2.1 := fun {a} h o => by
    cases a <;> first | exact h.elim | exact o
  have vk : ∀ {a : KN K}, isVk a → Owns s a c → ∃ th i w ids l, a = .vk th i w ids l ∧ c = .stream th i w := fun {a} h o => by
    cases a <;> first | exact h.elim | exact ⟨_, _, _, _, _, rfl, o⟩
  have oth : ∀ {a : KN K}, ¬ isBase a → ¬ isVk a → Owns s a c → ckls c ≠ none := fun h1 h2 o => by
    have := (owns_kls h1 h2).1 o; exact this.2 ▸ this.1
  by_cases a : isBase n <;> by_cases b : isBase n' <;> by_cases a' : isVk n <;> by_cases b' : isVk n' <;>
    first | exact (base_not_vk a a').elim | exact (base_not_vk b b').elim | skip
  · obtain ⟨x, hx, e1, c1⟩ := base a o; obtain ⟨y, hy, e2, c2⟩ := base b o'
    rw [← e1, ← e2, H.uniq x hx y hy (Option.some.inj (c1.symm.trans c2))]
  · obtain ⟨x, _, _, c1⟩ := base a o; obtain ⟨_, _, _, _, _, _, rfl⟩ := vk b' o'; cases c1
  · obtain ⟨x, _, _, c1⟩ := base a o; exact absurd (ctOf_kls c1).1 (oth b b' o')
  · obtain ⟨x, _, _, c1⟩ := base b o'; obtain ⟨_, _, _, _, _, _, rfl⟩ := vk a' o; cases c1
  · obtain ⟨x, _, _, c1⟩ := base b o'; exact absurd (ctOf_kls c1).1 (oth a a' o)
  · obtain ⟨_, _, _, _, _, rfl, rfl⟩ := vk a' o; obtain ⟨_, _, _, _, _, rfl, e'⟩ := vk b' o'; cases e'
    exact H.one _ _ _ _ _ _ _ (hs.wait hn trivial) (hs'.wait hn' trivial)
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := vk a' o; exact absurd rfl (oth b b' o')
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := vk b' o'; exact absurd rfl (oth a a' o)
  · have p := (owns_kls a a').1 o; have q := (owns_kls b b').1 o'
    exact hg.inj n hn n' hn' hs.2.1 hs'.2.1 p.1 (p.2.trans q.2.symm) e
theorem Good.miss (hg : Good s g G) {n : KN K} {v : Bytes} {c : KCall K} (hn : n ∈ s.names) (hs : Hid s n) (o : Owns s n c)
    (hk : look s.ro (.key v c) ≠ none) : val s g G n ≠ v := fun e => hk (e ▸ hg.ks n hn hs c o)

theorem acc_some {c : RS K → Call K} {F : Big → RS K → Rat} {r : RS K} {b : Big} (h : look r.1.ro (c r) = some b) :
    acc c F r = F b r := by unfold acc; rw [E_lazy_some h]; rfl
theorem acc_none {c : RS K → Call K} {F : Big → RS K → Rat} {r : RS K} (h : look r.1.ro (c r) = none) :
    acc c F r = (unifT Big).E fun b => F b (setRo r ((c r, b) :: r.1.ro)) := by unfold acc; rw [E_lazy_none h, unifT_eq]
theorem Same.ro' {r r' : RS K} (h : Same r r') (c : Call K) (b : Big) :
    Same (setRo r ((c, b) :: r.1.ro)) (setRo r' ((c, b) :: r'.1.ro)) :=
  ⟨h.τ, fun x => by
    show look ((c, b) :: r.1.ro) x = look ((c, b) :: r'.1.ro) x
    rw [look_cons, look_cons, h.ro], h.names, h.priv, h.encs, h.made, h.decd, h.kem⟩
theorem Fn.acc {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) {c : RS K → Call K} (hc : ∀ r r', Same r r' → c r = c r') :
    Fn (acc c F) := by
  refine ⟨fun r r' h => ?_, fun r => E_nonneg _ fun x => (hF _).nn _, fun r => E_test_le_one _ fun x => ⟨(hF _).nn _, (hF _).le _⟩⟩
  have e := hc r r' h
  cases hl : look r.1.ro (c r) with
  | some b => rw [acc_some hl, acc_some (by rw [← e, ← h.ro]; exact hl)]; exact (hF b).resp _ _ h
  | none =>
    rw [acc_none hl, acc_none (by rw [← e, ← h.ro]; exact hl), ← e]
    exact E_congr _ fun b => (hF b).resp _ _ (h.ro' _ b)
theorem Same.name {r r' : RS K} (h : Same r r') (a : Nat) : r.1.name a = r'.1.name a := by unfold ISt.name; rw [h.names]
theorem Same.jval {r r' : RS K} (h : Same r r') (a : Nat) : jval r.1 a = jval r'.1 a := by unfold SB.jval; rw [h.name]
theorem Same.key {r r' : RS K} (h : Same r r') (a : Nat) (c : KCall K) : Call.key (SB.jval r.1 a) c = Call.key (SB.jval r'.1 a) c := by
  rw [h.jval]
theorem Fn.rd {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) (a : Nat) (c : KCall K) : Fn fun r => F (rd r a c) r := by
  refine ⟨fun r r' h => ?_, fun r => (hF _).nn _, fun r => (hF _).le _⟩
  have e : SB.rd r a c = SB.rd r' a c := by unfold SB.rd; rw [h.jval, h.ro]
  show F (SB.rd r a c) r = F (SB.rd r' a c) r'
  rw [e]; exact (hF _).resp _ _ h
theorem Same.pushN {r r' : RS K} (h : Same r r') (n : KN K) : Same (pushN r n) (pushN r' n) :=
  ⟨h.τ, h.ro, congrArg (· ++ [n]) h.names, h.priv, h.encs, h.made, h.decd, h.kem⟩
theorem Ext.rfl' (H : Inv s g) (d : Nat) : Ext s g s g d :=
  ⟨H, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun G => ⟨G, fun _ _ => rfl⟩,
    by omega, by omega⟩
theorem Ext.trans {s1 s2 : ISt K} {g1 g2 : Gh K} {d e : Nat} (a : Ext s g s1 g1 d) (b : Ext s1 g1 s2 g2 e) : Ext s g s2 g2 (d + e) := by
  have := a.rol; have := a.seen; have := b.rol; have := b.seen
  exact ⟨b.inv, b.cd.trans a.cd, b.τ.trans a.τ, b.names.trans a.names, b.encs.trans a.encs, b.made.trans a.made, b.decd.trans a.decd,
    fun x h => b.hid x (a.hid x h), fun x y h => b.priv x y (a.priv x y h), fun c x h => b.ro c x (a.ro c x h),
    fun n v h => b.opened n v (a.opened n v h),
    fun G => let ⟨G1, p⟩ := b.pull G; let ⟨G2, q⟩ := a.pull G1; ⟨G2, fun n h => (p n h).trans (q n h)⟩, by omega, by omega⟩
theorem Ext.weak {s1 : ISt K} {g1 : Gh K} {d e : Nat} (a : Ext s g s1 g1 d) (h : d ≤ e) : Ext s g s1 g1 e :=
  { a with rol := by have := a.rol; omega, seen := by have := a.seen; omega }
theorem Ext.name {s1 : ISt K} {g1 : Gh K} {d : Nat} (a : Ext s g s1 g1 d) (x : Nat) : s1.name x = s.name x := by
  unfold ISt.name; rw [a.names]
theorem Ext.bytes {s1 : ISt K} {g1 : Gh K} {d : Nat} (a : Ext s g s1 g1 d) {n : KN K} {v : Bytes} (h : s.bytes n = some v) :
    s1.bytes n = some v := by cases n <;> first | exact h | exact a.opened _ _ h
theorem Tied.ext {s1 : ISt K} {g1 : Gh K} {d : Nat} {a b : KN K} {v : Bytes} (h : Tied s a b v) (e : Ext s g s1 g1 d) (ha : K64 a)
    (hb : K64 b) : Tied s1 a b v :=
  ⟨h.1, fun G => by obtain ⟨G', p⟩ := e.pull G; rw [p a ha, p b hb]; exact h.2 G'⟩
theorem Still.rfl' (s : ISt K) : Still s s := ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
theorem Still.trans {s1 s2 : ISt K} (a : Still s s1) (b : Still s1 s2) : Still s s2 :=
  ⟨fun n c h => (b.tags n c h).trans (a.tags n c h), fun n h => (b.sums n h).trans (a.sums n h), b.pend.trans a.pend⟩
theorem Carried.k64 {n : KN K} (h : Carried s n) : K64 n := h.elim (fun ⟨_, e, _⟩ => .inl (e ▸ trivial)) fun z => .inr z.2

end E2E.SB
