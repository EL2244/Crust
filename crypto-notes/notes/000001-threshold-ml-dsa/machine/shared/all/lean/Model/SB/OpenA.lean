import Model.SB.Cong
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g : Gh K} {k : KS K}

theorem xorB_assoc_o (a b c : Bytes) : xorB (xorB a b) c = xorB a (xorB b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      cases c with
      | nil => rfl
      | cons z c =>
        show ((x ^^^ y) ^^^ z) :: xorB (xorB a b) c = (x ^^^ (y ^^^ z)) :: xorB a (xorB b c)
        rw [Nat.xor_assoc, ih]
theorem xorB_zero_o (a : Bytes) : xorB a (List.replicate a.length 0) = a := by
  induction a with
  | nil => rfl
  | cons x a ih => show (x ^^^ 0) :: xorB a (List.replicate a.length 0) = _; rw [Nat.xor_zero, ih]
theorem xorB_zeros_o {a : Bytes} (h : a.length = 64) : xorB a zeros64 = a := by unfold zeros64; rw [← h]; exact xorB_zero_o a
theorem xorB_back_o {a b : Bytes} (h : a.length = b.length) : xorB a (xorB a b) = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b =>
      show (x ^^^ (x ^^^ y)) :: xorB a (xorB a b) = _
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ih (Nat.succ.inj h)]

theorem big_twist (t : Y → Bytes) (ht : ∀ d, IsB 64 (t d)) (hi : ∀ d d', t d = t d' → d = d') (F : Big → Rat) :
    (unifT Big).E F = (unifT Y).E fun d => (unifT Big).E fun z => F (set64 z (t d)) := by
  let σ : Y → Big → Big := fun d b => (fun i => if h : i.val < 64 then b.1 i + d ⟨i.val, h⟩ else b.1 i, b.2)
  have hσ : ∀ d a b, σ d a = σ d b → a = b := fun d a b h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) h2
    have := congrFun h1 i
    by_cases c : i.val < 64
    · simp only [σ, c, dif_pos] at this; exact fin_add_inj this
    · simpa [σ, c] using this
  let φ : Big → Y → Y := fun z d i => Fin.ofNat 256 ((t d).getD i.val 0) - z.1 ⟨i.val, by omega⟩
  have e : ∀ z d, σ (φ z d) z = set64 z (t d) := fun z d => by
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases c : i.val < 64
    · simp only [σ, φ, set64, c, dif_pos, if_true]
      generalize Fin.ofNat 256 ((t d).getD i.val 0) = u
      apply Fin.ext
      show (z.1 i + (u - z.1 i)).val = u.val
      generalize z.1 i = a
      have := u.isLt; have := a.isLt
      simp only [Fin.val_add, Fin.val_sub]; omega
    · simp only [σ, set64, c, dif_neg, if_false, not_false_eq_true]
  have hφ : ∀ z d d', φ z d = φ z d' → d = d' := fun z d d' h => hi d d' (by
    rw [← set64_take z (ht d), ← set64_take z (ht d'), ← e, ← e, h])
  calc (unifT Big).E F = (unifT Y).E (fun _ => (unifT Big).E F) := (PF.E_one PF.unifT_mass _).symm
    _ = (unifT Y).E (fun d => (unifT Big).E fun z => F (σ d z)) := E_congr _ fun d => (PF.unifT_inj (σ d) (hσ d) F).symm
    _ = (unifT Big).E (fun z => (unifT Y).E fun d => F (σ d z)) := E_comm _ _ _
    _ = (unifT Big).E (fun z => (unifT Y).E fun d => F (set64 z (t d))) := E_congr _ fun z => by
        rw [← PF.unifT_inj (φ z) (hφ z) fun d => F (σ d z)]; exact E_congr _ fun d => by rw [e]
    _ = _ := E_comm _ _ _
noncomputable def tw (G : Gv K) (σ : Sl K) (u : Bytes) : Gv K := sA G σ (set64 (G σ) u)
theorem tw_self (G : Gv K) (σ : Sl K) (u : Bytes) : tw G σ u σ = set64 (G σ) u := sA_self _ _ _
theorem tw_ne (G : Gv K) {σ τ : Sl K} (u : Bytes) (h : τ ≠ σ) : tw G σ u τ = G τ := sA_ne _ _ h
theorem sA_sA_o {J : Type} (G : J → Big) (j : J) (x y : Big) : sA (sA G j x) j y = sA G j y := setAt_setAt G j x y
theorem U_twist {σ : Sl K} (hσ : σ ∈ g.sl) (t : Gv K → Y → Bytes) (ht : ∀ G d, IsB 64 (t G d)) (hi : ∀ G d d', t G d = t G d' → d = d')
    (hr : ∀ G b, t (sA G σ b) = t G) (F : RS K → Rat) :
    U s g k F = (unifT Y).E fun d => (slots g.sl).E fun G => Vg s g k (tw G σ (t G d)) F := by
  unfold U
  rw [slots_res hσ, E_comm, E_congr _ fun G => big_twist (t G) (ht G) (hi G) fun b => Vg s g k (sA G σ b) F, E_comm]
  refine E_congr _ fun d => ?_
  rw [slots_res hσ (fun G => Vg s g k (tw G σ (t G d)) F), E_comm (unifT Big)]
  refine E_congr _ fun G => E_congr _ fun b => ?_
  unfold tw; rw [hr, sA_self]
  exact congrArg (fun x => Vg s g k x F) (sA_sA_o _ _ _ _).symm

theorem raw_tw_self {a : KN K} {c : KCall K} (G : Gv K) {u : Bytes} (h : IsB 64 u) : raw (tw G (a, some c) u) (.der a c) = u := by
  show (tw G (a, some c) u (a, some c)).take 64 = u; rw [tw_self, set64_take _ h]
theorem raw_sA_o {a m : KN K} {c : KCall K} (G : Gv K) (b : Big) (h : m ≠ .der a c) : raw (sA G (a, some c) b) m = raw G m := by
  cases m <;> try rfl
  rename_i a' c'
  show (sA G (a, some c) b (a', some c')).take 64 = _
  rw [sA_ne _ _ fun e => h (by cases e; rfl)]; rfl
theorem raw_tw {a m : KN K} {c : KCall K} (G : Gv K) (u : Bytes) (h : m ≠ .der a c) : raw (tw G (a, some c) u) m = raw G m :=
  raw_sA_o G _ h
theorem twist_agree (H : Inv s g) {a : KN K} {c : KCall K} (hc : isKey (.der a c)) (G : Gv K) (u : Bytes) (hp : s'.priv = s.priv)
    (hq : s'.pend = s.pend) (hs : ∀ m, K64 m → sval s' G m = sval s (tw G (a, some c) u) m) :
    Agree s g (tw G (a, some c) u) s' g G ∧ ∀ x, ent s' g G x = ent s g (tw G (a, some c) u) x := by
  have hb : ∀ x : Ent K, hidB s' G x = hidB s (tw G (a, some c) u) x := fun x => by
    unfold hidB
    by_cases q : runCall x.2 ∨ seedCall x.2
    · rw [if_pos q, if_pos q, hs _ (.inr (show isKey (KN.der x.1 x.2) from q))]
      by_cases e : ((x.1, some x.2) : Sl K) = (a, some c)
      · rw [e, tw_self, set64_set64]
      · rw [tw_ne _ _ e]
    · rw [if_neg q, if_neg q, tw_ne _ _ fun e => q (by rw [Option.some.inj (Prod.mk.inj e).2]; exact hc)]
  have h0 : ∀ x : Ent K, strm s' g G x.1 x.2 = strm s g (tw G (a, some c) u) x.1 x.2 →
      ent s' g G x = ent s g (tw G (a, some c) u) x := fun x e => by unfold ent; rw [hp, e, hb]
  have h1 : ∀ x : Ent K, ¬ isVk x.1 → ent s' g G x = ent s g (tw G (a, some c) u) x := fun x v =>
    h0 x (by rw [strm_none v, strm_none v])
  have A : Agree s g (tw G (a, some c) u) s' g G :=
    ⟨rfl, fun n _ _ => (tw_ne _ _ (none_ne n (a, c))).symm, fun n _ h => hs n (.inr h), fun x h _ => h1 x (hid_not_vk H h),
      fun x p _ _ => h1 x (pair_not_vk p)⟩
  exact ⟨A, fun x => h0 x (A.strm H hq _ _)⟩
theorem key_cases_o {n : KN K} (h : isKey n) : ∃ a c, n = .der a c := by cases n <;> first | exact h.elim | exact ⟨_, _, rfl⟩
theorem key_slot_o (H : Inv s g) {a : KN K} {c : KCall K} (hn : .der a c ∈ s.names) (h : isKey (.der a c)) : (a, some c) ∈ g.sl := by
  rcases H.wf _ hn with w | w | w | w
  · exact (key_not_tree h w).elim
  · exact (H.hid _ w.2.2).2.1
  · exact (H.hid _ w.2.2).2.1
  · exact (key_not_vtag h w.2.1).elim
theorem key_opens_o {n : KN K} (h : isKey n) : n.opens = some .seed ∨ n.opens = some .run := by
  obtain ⟨a, c, rfl⟩ := key_cases_o h
  cases c <;> first | exact .inl rfl | exact .inr rfl | (rcases h with h | h <;> exact h.elim)
theorem kls_opens_o {n : KN K} (h : n.opens ≠ none) : kls n = n.opens ∧ ¬ isVal n ∧ ¬ isTree n := by
  cases n <;> first | exact (h rfl).elim | skip
  rename_i a c
  refine ⟨rfl, id, fun t => ?_⟩
  have := t.2; cases c <;> first | exact this | exact h rfl
theorem key_owns_o {n : KN K} (h : isKey n) {c : KCall K} (e : c.kind = n.opens) : Owns s n c := by
  have o := key_opens_o h
  have ne : n.opens ≠ none := by rcases o with o | o <;> rw [o] <;> nofun
  refine (owns_kls (fun b => by cases n <;> first | exact b | exact h) (key_not_vk h)).2 ⟨(kls_opens_o ne).1 ▸ ne, ?_⟩
  rw [(kls_opens_o ne).1, ← e]
  cases c <;> first | rfl | exact absurd e.symm ne
theorem Carried.hidden_o {n : KN K} (h : Carried s n) (e : s.bytes n = none) : n ∈ s.names ∧ isKey n ∧ look s.opened n = none := by
  rcases h with ⟨v, rfl, _⟩ | h
  · cases e
  · exact ⟨h.1, h.2, (bytes_of_not_val (key_not_val h.2)).symm.trans e⟩
theorem Inv.root_o (H : Inv s g) {n : KN K} (hn : n ∈ s.names) (hk : isKey n) (ho : look s.opened n = none) :
    (s.root n).1 ∈ s.names ∧ isKey (s.root n).1 ∧ look s.link (s.root n).1 = none ∧ look s.opened (s.root n).1 = none ∧
      IsB 64 (s.root n).2 ∧ (∀ G, sval s G n = xorB (raw G (s.root n).1) (s.root n).2) ∧
      (n = (s.root n).1 ∨ (n, s.root n) ∈ s.link) := by
  unfold ISt.root
  cases e : look s.link n with
  | none =>
    refine ⟨hn, hk, e, ho, zeros_isB, fun G => ?_, .inl rfl⟩
    rw [sval_key (key_not_val hk), ho, e]; exact (xorB_zeros_o (raw_isB hk).1).symm
  | some x =>
    have l := H.link _ (look_mem e)
    refine ⟨l.2.1, l.2.2.2.1, l.2.2.2.2.2.1, l.2.2.2.2.2.2.1 ho, l.2.2.2.2.1, fun G => ?_, .inr (look_mem e)⟩
    rw [sval_key (key_not_val hk), ho, e]; rfl
theorem Carried.more_o {s1 : ISt K} {g1 : Gh K} {d : Nat} {n : KN K} (h : Carried s n) (e : Ext s g s1 g1 d) : Carried s1 n :=
  h.imp id fun z => ⟨e.names ▸ z.1, z.2⟩
theorem reveal_ok' {α : Type} (l : List (KN K × Bytes)) (s : ISt K) (f : ISt K → KP K α)
    (h1 : ∀ x ∈ l, ∀ c b, c.kind = x.1.opens → (.key x.2 c, b) ∉ s.ro) (h2 : ∀ x ∈ l, ∀ e ∈ s.opened, ¬ (e.2 = x.2 ∧ e.1.opens = x.1.opens))
    (h3 : l.Pairwise fun x y => ¬ (x.2 = y.2 ∧ x.1.opens = y.1.opens)) :
    ISt.reveal l s f = f { s with opened := l.reverse ++ s.opened } := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h3
    rw [ISt.reveal, if_neg fun z => z.elim (fun ⟨c, b, p, q⟩ => h1 x List.mem_cons_self c b p q)
      fun ⟨e, he, q⟩ => h2 x List.mem_cons_self e he q,
      ih { s with opened := x :: s.opened } (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        (fun y hy e he => (List.mem_cons.1 he).elim (fun q => by rw [q]; exact h3.1 y hy)
        (h2 y (List.mem_cons_of_mem _ hy) e)) h3.2]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

end E2E.SB
