import Model.SB.DDefs
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g g' : Gh K} {k : KS K} {G : GV K} {F : RS K → Rat}

def Gh.addK (g : Gh K) : Call K → Gh K | .key v _ => { g with ks := v :: g.ks } | _ => g
theorem addK_rev (c : Call K) : (g.addK c).rev = g.rev := by cases c <;> rfl
theorem addK_sl (c : Call K) : (g.addK c).sl = g.sl := by cases c <;> rfl
theorem addK_len (c : Call K) : (g.addK c).ks.length ≤ g.ks.length + 1 := by cases c <;> simp [Gh.addK]
theorem addK_sub (c : Call K) {v : Bytes} (h : v ∈ g.ks) : v ∈ (g.addK c).ks := by
  cases c
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem ent_rev (h : g'.rev = g.rev) (x : En K) : ent s g' G x = ent s g G x := by unfold ent; rw [h]
theorem Rel.ghost {r : RS K} (h : Rel s g k G r) (e : g'.rev = g.rev) : Rel s g' k G r :=
  ⟨h.τ, h.pub, fun n hn ht c => (h.sec n hn ht c).trans (ent_rev e _).symm, h.out, h.vals, h.hedges, h.cnt, h.kem⟩
theorem U_probe (H : Inv s g) (hF : Fn F) (c : Call K) : U s g k F ≤ U s (g.addK c) k F + s.names.length * ww := by
  have z := cast_nn s.names.length ww_nn
  cases c with
  | pub c => show _ ≤ U s g k F + _; grind
  | key v c =>
    have h2 := P_exists (slots g.sl) s.names (fun n G => isTree n ∧ val G n = v) (w := ww) fun n hn => by
      by_cases a : isTree n
      · exact Rat.le_trans (P_mono _ fun _ h => h.2) (hit (H.sl n hn a) a (fun _ => v) fun _ _ => rfl)
      · rw [P_false _ fun _ h => a h.1]; exact ww_nn
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 h2)
    unfold U P; rw [addK_sl, ← E_add]
    refine U_le (fun G => Rat.add_nonneg (Vg_nonneg hF.nn) (I_nonneg _)) fun G hg r hr => ?_
    have h0 : 0 ≤ Vg s (g.addK (.key v c)) k G F := Vg_nonneg hF.nn
    by_cases b : ∃ n ∈ s.names, isTree n ∧ val G n = v
    · rw [I_pos b]; have := hF.le r; grind
    · have := Vg_ge (g := g.addK (.key v c)) hF ⟨hg.1, fun n hn a e => (List.mem_cons.1 e).elim (fun e => b ⟨n, hn, a, e⟩) (hg.2 n hn a)⟩
        (hr.ghost rfl)
      rw [I_neg b]; grind
theorem Inv.addK (H : Inv s g) (c : Call K) : Inv s (g.addK c) :=
  ⟨fun n hn a => by rw [addK_sl]; exact H.sl n hn a, H.der, H.priv, fun x h => H.rev x (by rwa [addK_rev] at h), fun v c' b h => addK_sub c (H.ks v c' b h)⟩

section call
variable {α β : Type} {st sj : Step (KS K) (KemQ K.toKem) (KemA K.toKem)} {Φ : α × KS K → Rat} {Ψ : β × KS K → Rat} {B : Rat}
theorem U_call (H : Inv s g) (c : Call K) {c' : BSt K → Call K} (hr : ∀ r r', Same r r' → c' r = c' r')
    (hc : ∀ G r, Rel s g k G r → c' r.1 = c) {f : BSt K → Big → KP K α} (hf : ∀ x, Fn (RV st (fun b => f b x) Φ))
    (h0 : ∀ y, 0 ≤ Φ y) (h1 : ∀ y, Φ y ≤ 1) (fJ : ISt K → Big → KP K β) (hB : 0 ≤ B) {n : Nat} (hn : s.names.length ≤ n)
    (IH : ∀ t x, Inv { s with ro := t } (g.addK c) →
      U { s with ro := t } (g.addK c) k (RV st (fun b => f b x) Φ) ≤ V sj (fJ { s with ro := t } x) k Ψ + B) :
    U s g k (RV st (fun b => roAt b (c' b) f) Φ) ≤ V sj (callJ s c fJ) k Ψ + (B + n * ww) := by
  have a1 := U_probe (k := k) H (Fn.roAt hr hf h0 h1) c
  have a2 := cast_le hn ww_nn
  have H' := H.addK c
  have hl : ∀ G, Good s (g.addK c) G → ∀ r, Rel s (g.addK c) k G r → c' r.1 = c ∧ look r.1.ro c = look s.ro c := fun G hg r hr => by
    refine ⟨hc G r (hr.ghost (addK_rev c).symm), ?_⟩
    cases c with
    | pub c => exact hr.pub c
    | key v c => exact hr.out v c fun n hn a e => hg.2 n hn a (e ▸ List.mem_cons_self)
  have a3 : U s (g.addK c) k (RV st (fun b => roAt b (c' b) f) Φ) ≤ V sj (callJ s c fJ) k Ψ + B := by
    unfold callJ; rw [V_coin]
    cases e : look s.ro c with
    | some x =>
      rw [E_lazy_some e]
      refine Rat.le_trans (U_mono' fun G hg r hr => le_of_eq' ?_) (IH s.ro x H')
      obtain ⟨e1, e2⟩ := hl G hg r hr
      show V st (roAt r.1 (c' r.1) f) r.2 Φ = _
      rw [e1, roAt_some (e2.trans e)]; rfl
    | none =>
      rw [E_lazy_none e, ← unifT_big]
      refine Rat.le_trans (U_bind (unifT Big) (fun x => { s with ro := (c, x) :: s.ro }) (fun _ => g.addK c) (fun _ => k) _ hf
        (fun _ => rfl) fun G hg r hr => ⟨fun x => ({ r.1 with ro := (c, x) :: r.1.ro }, r.2), le_of_eq' ?_, fun x _ => ⟨hg, ?_⟩⟩)
        (E_le_add _ hB fun x _ => IH _ x ⟨H'.sl, H'.der, H'.priv, H'.rev, fun v c0 b hm => ?_⟩)
      · obtain ⟨e1, e2⟩ := hl G hg r hr
        show V st (roAt r.1 (c' r.1) f) r.2 Φ = _
        rw [e1, roAt_none (e2.trans e)]; rfl
      · refine ⟨hr.τ, fun c0 => ?_, fun n hn a c0 => ?_, fun v c0 h => ?_, hr.vals, hr.hedges, hr.cnt, hr.kem⟩
        · show look (_ :: r.1.ro) _ = look (_ :: s.ro) _
          rw [look_cons, look_cons, hr.pub]
        · show look (_ :: r.1.ro) _ = ent s _ G _
          rw [look_cons, if_neg fun e => hg.2 n hn a (by subst e; exact List.mem_cons_self), hr.sec n hn a]
        · show look (_ :: r.1.ro) _ = look (_ :: s.ro) _
          rw [look_cons, look_cons, hr.out v c0 h]
      · rcases List.mem_cons.1 hm with e | e
        · cases e; exact List.mem_cons_self
        · exact H'.ks v c0 b e
  grind
end call

def push (s : ISt K) (n : KN K) : ISt K := { s with names := s.names ++ [n] }
def pushV (b : BSt K) (v : Bytes) : BSt K := { b with vals := b.vals ++ [v] }
theorem mem_push {n m : KN K} : m ∈ (push s n).names ↔ m ∈ s.names ∨ m = n := by simp [push]
theorem old_push {n : KN K} (h : (∃ v, n = .val v) ∨ n ∈ s.names) {m : KN K} (hm : m ∈ (push s n).names) (hv : ∀ v, m ≠ .val v) :
    m ∈ s.names := (mem_push.1 hm).elim id fun e => h.elim (fun ⟨v, z⟩ => absurd (e.trans z) (hv v)) (e ▸ ·)
theorem Inv.old (H : Inv s g) {n : KN K} (h : (∃ v, n = .val v) ∨ n ∈ s.names) : Inv (push s n) g :=
  ⟨fun m hm a => H.sl m (old_push h hm (tree_not_val a)) a,
   fun m c hm => let x := H.der m c (old_push h hm fun _ e => by cases e); ⟨mem_push.2 (.inl x.1), x.2⟩,
   fun x hx => ⟨mem_push.2 (.inl (H.priv x hx).1), (H.priv x hx).2⟩, fun x hx => ⟨mem_push.2 (.inl (H.rev x hx).1), (H.rev x hx).2⟩, H.ks⟩
theorem U_old {n : KN K} (h : (∃ v, n = .val v) ∨ n ∈ s.names) (hF : Fn F) {F₀ : RS K → Rat}
    (h0 : ∀ G, Good s g G → ∀ r, Rel s g k G r → F₀ r ≤ F (pushV r.1 (val G n), r.2)) : U s g k F₀ ≤ U (push s n) g k F := by
  have o : ∀ m ∈ (push s n).names, isTree m → m ∈ s.names := fun m hm a => old_push h hm (tree_not_val a)
  have iff : ∀ m : KN K, (∀ v, m ≠ .val v) → (m ∈ (push s n).names ↔ m ∈ s.names) := fun m hv =>
    ⟨fun x => old_push h x hv, fun x => mem_push.2 (.inl x)⟩
  refine U_move hF rfl fun G hg r hr => ⟨⟨fun a ha b hb x y => hg.1 a (o a ha x) b (o b hb y) x y, fun a ha x => hg.2 a (o a ha x) x⟩,
    (pushV r.1 (val G n), r.2), ⟨hr.τ, hr.pub, fun a ha x c => ?_, fun v c hv => hr.out v c fun a ha => hv a (mem_push.2 (.inl ha)), ?_,
      fun p => ?_, hr.cnt, hr.kem⟩, h0 G hg r hr⟩
  · have := hr.sec a (o a ha x) x c
    unfold ent at this ⊢
    simp only [iff (.der a c) fun _ e => by cases e]; exact this
  · show r.1.vals ++ _ = List.map _ (s.names ++ [n])
    rw [hr.vals, List.map_append]; rfl
  · simp only [iff (.hedge p) fun _ e => by cases e]; exact hr.hedges p

def Gh.addS (g : Gh K) (n : KN K) : Gh K := { g with sl := n :: g.sl }
theorem Inv.new (H : Inv s g) {n : KN K} (h : ∀ m c, n = .der m c → m ∈ s.names ∧ treeCall c) : Inv (push s n) (g.addS n) :=
  ⟨fun m hm a => (mem_push.1 hm).elim (fun x => List.mem_cons_of_mem _ (H.sl m x a)) fun e => e ▸ List.mem_cons_self,
   fun m c hm => (mem_push.1 hm).elim (fun x => ⟨mem_push.2 (.inl (H.der m c x).1), (H.der m c x).2⟩)
     fun e => ⟨mem_push.2 (.inl (h m c e.symm).1), (h m c e.symm).2⟩,
   fun x hx => ⟨mem_push.2 (.inl (H.priv x hx).1), (H.priv x hx).2⟩, fun x hx => ⟨mem_push.2 (.inl (H.rev x hx).1), (H.rev x hx).2⟩, H.ks⟩
theorem U_new (H : Inv s g) {n : KN K} (ht : isTree n) (hn : n ∉ s.names) (hF : Fn F) {F₀ : RS K → Rat} (ρ : BSt K → Big → BSt K)
    (h0 : ∀ G, Good s g G → ∀ r, Rel s g k G r → F₀ r ≤ (unifT Big).E fun x => F (pushV (ρ r.1 x) (x.take 64), r.2))
    (e1 : ∀ b x, (ρ b x).τ = b.τ ∧ (ρ b x).vals = b.vals ∧ (ρ b x).cnt = b.cnt)
    (e2 : ∀ G r x, Rel s g k G r → (∀ m c, n = .der m c → look (ρ r.1 x).ro (.key (val G m) c) = some x) ∧
      (∀ y, (∀ m c, n = .der m c → y ≠ .key (val G m) c) → look (ρ r.1 x).ro y = look r.1.ro y) ∧
      ∀ p, look (ρ r.1 x).hedges p = if n = .hedge p then some x.y else look r.1.hedges p)
    (hd : ∀ m c, n = .der m c → m ∈ s.names ∧ treeCall c) :
    U s g k F₀ ≤ U (push s n) (g.addS n) k F + (s.names.length + g.ks.length) * ww := by
  let bad : GV K → Prop := fun G => (∃ a ∈ s.names, val G n = val G a) ∨ ∃ v ∈ g.ks, val G n = v
  have ne : ∀ a ∈ s.names, a ≠ n := fun a ha e => hn (e ▸ ha)
  have hb : P (slots (n :: g.sl)) bad ≤ (s.names.length + g.ks.length) * ww := by
    have h1 := P_exists (slots (n :: g.sl)) s.names (fun a G => val G n = val G a) (w := ww) fun a ha =>
      hit List.mem_cons_self ht _ fun _ b => val_set (ne a ha) b
    have h2 := P_exists (slots (n :: g.sl)) g.ks (fun v G => val G n = v) (w := ww) fun v _ =>
      hit List.mem_cons_self ht _ fun _ _ => rfl
    have h3 := P_or (slots (n :: g.sl)) (fun G => ∃ a ∈ s.names, val G n = val G a) (fun G => ∃ v ∈ g.ks, val G n = v)
    rw [Rat.add_mul]
    exact Rat.le_trans h3 (Rat.le_trans (Rat.add_le_add_right.2 h1) (Rat.add_le_add_left.2 h2))
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 hb)
  unfold U P; show _ ≤ (slots (n :: g.sl)).E _ + _
  rw [← E_add, slots_cons, E_comm]
  refine U_le (fun G => E_nonneg _ fun b => Rat.add_nonneg (Vg_nonneg hF.nn) (I_nonneg _)) fun G hg r hr =>
    Rat.le_trans (h0 G hg r hr) (E_mono _ fun x => ?_)
  generalize hG : setAt G n x = G'
  have g1 : G' n = x := hG ▸ setAt_self _ _ _
  have g2 : ∀ a, a ≠ n → G' a = G a := fun a h => hG ▸ setAt_ne _ _ h
  have g3 : ∀ a ∈ s.names, val G' a = val G a := fun a ha => hG ▸ val_set (ne a ha) x
  have z0 : 0 ≤ Vg (push s n) (g.addS n) k G' F := Vg_nonneg hF.nn
  by_cases c : bad G'
  · rw [I_pos c]; have := hF.le (pushV (ρ r.1 x) (x.take 64), r.2); grind
  rw [I_neg c, Rat.add_zero]
  obtain ⟨d1, d2, d3⟩ := e2 G r x hr
  obtain ⟨t1, t2, t3⟩ := e1 r.1 x
  have tr : ∀ m c, n = .der m c → isTree m := fun m c e => by subst e; exact ht.1
  refine Vg_ge hF ⟨fun a ha b hb x y e => ?_, fun a ha x => ?_⟩ ⟨t1.trans hr.τ, fun c0 => ?_, fun a ha y c0 => ?_, fun v c0 hv => ?_, ?_,
    fun p => ?_, t3.trans hr.cnt, hr.kem⟩
  · rcases mem_push.1 ha with h | rfl <;> rcases mem_push.1 hb with h' | rfl
    · exact hg.1 a h b h' x y (by rwa [g3 a h, g3 b h'] at e)
    · exact absurd (.inl ⟨a, h, e.symm⟩) c
    · exact absurd (.inl ⟨b, h', e⟩) c
    · rfl
  · rcases mem_push.1 ha with h | rfl
    · rw [g3 a h]; exact hg.2 a h x
    · exact fun z => c (.inr ⟨_, z, rfl⟩)
  · exact (d2 _ fun _ _ _ e => by cases e).trans (hr.pub c0)
  · show look (ρ r.1 x).ro _ = _
    rcases mem_push.1 ha with h | rfl
    · rw [g3 a h]
      by_cases e : n = .der a c0
      · have p1 : look s.priv (a, c0) = none := Classical.byContradiction fun z =>
          priv_tree (H.priv _ z).2 (hd a c0 e).2
        have p2 : look g.rev (a, c0) = none := Classical.byContradiction fun z =>
          coins_tree (H.rev _ z).2 (hd a c0 e).2
        rw [d1 a c0 e]
        show _ = (look s.priv _).or ((look g.rev _).or _)
        rw [p1, p2, if_pos (mem_push.2 (.inr e.symm)), ← e, g1]; rfl
      · rw [d2 _ fun m c e' z => e (by
          obtain ⟨z1, z2⟩ := Call.key.inj z
          rw [e', z2, hg.1 a h m (hd m c e').1 y (tr m c e') z1]), hr.sec a h y]
        unfold ent
        show _ = (look s.priv _).or ((look g.rev _).or _)
        by_cases m : KN.der a c0 ∈ s.names
        · rw [if_pos m, if_pos (mem_push.2 (.inl m)), g2 _ (ne _ m)]
        · rw [if_neg m, if_neg fun z => (mem_push.1 z).elim m fun z => e z.symm]
    · have nv : ∀ m ∈ s.names, val G m ≠ val G' a := fun m hm e => c (.inl ⟨m, hm, (e.symm.trans (g3 m hm).symm)⟩)
      rw [d2 _ fun m c e z => nv m (hd m c e).1 (Call.key.inj z).1.symm, hr.out _ c0 fun m hm _ => nv m hm]
      have p0 : look s.ro (.key (val G' a) c0) = none := Classical.byContradiction fun z => by
        obtain ⟨⟨y, b⟩, hy, rfl⟩ := look_ne_none z
        exact c (.inr ⟨_, H.ks _ _ _ hy, rfl⟩)
      have p1 : look s.priv (a, c0) = none := Classical.byContradiction fun z => hn (H.priv _ z).1
      have p2 : look g.rev (a, c0) = none := Classical.byContradiction fun z => hn (H.rev _ z).1
      rw [p0]
      show _ = (look s.priv _).or ((look g.rev _).or _)
      rw [p1, p2, if_neg fun z => (mem_push.1 z).elim (fun z => hn (H.der _ _ z).1) fun z => hn (hd _ _ z.symm).1]; rfl
  · show look (ρ r.1 x).ro _ = _
    have hv' : ∀ m ∈ s.names, isTree m → val G m ≠ v := fun m hm a => g3 m hm ▸ hv m (mem_push.2 (.inl hm)) a
    rw [d2 _ fun m c e z => hv' m (hd m c e).1 (tr m c e) (Call.key.inj z).1.symm]; exact hr.out v c0 hv'
  · show (ρ r.1 x).vals ++ _ = List.map _ (s.names ++ [n])
    rw [t2, hr.vals, List.map_append, List.map_congr_left g3, List.map_cons, val_tree ht, g1]; rfl
  · show look (ρ r.1 x).hedges p = _
    rw [d3 p]
    by_cases e : n = .hedge p
    · rw [if_pos e, if_pos (mem_push.2 (.inr e.symm)), ← e, g1]
    · rw [if_neg e, hr.hedges p]
      by_cases m : KN.hedge p ∈ s.names
      · rw [if_pos m, if_pos (mem_push.2 (.inl m)), g2 _ (ne _ m)]
      · rw [if_neg m, if_neg fun z => (mem_push.1 z).elim m fun z => e z.symm]

theorem Rel.entry {r : RS K} (hg : Good s g G) (hr : Rel s g k G r) {n : KN K} (hn : n ∈ s.names) (ht : isTree n) (c : KCall K) (x : Big)
    (e1 : s'.names = s.names) (e2 : s'.τ = s.τ) (e3 : s'.ro = s.ro) (h1 : ent s' g' G (n, c) = some x)
    (h2 : ∀ y, y ≠ (n, c) → ent s' g' G y = ent s g G y) {k' : KS K} {ct : Party → Nat} (e4 : ct = k'.cnt) :
    Rel s' g' k' G ({ r.1 with ro := (.key (val G n) c, x) :: r.1.ro, cnt := ct }, kOf k') := by
  refine ⟨hr.τ.trans e2.symm, fun c0 => ?_, fun a ha y c0 => ?_, fun v c0 hv => ?_, e1 ▸ hr.vals, e1 ▸ hr.hedges, e4, rfl⟩
  · show look (_ :: r.1.ro) _ = _
    rw [look_cons, if_neg (fun e => by cases e), e3, hr.pub]
  · show look (_ :: r.1.ro) _ = _
    rw [e1] at ha
    by_cases e : (a, c0) = (n, c)
    · cases e; rw [look_cons, if_pos rfl, h1]
    · rw [look_cons, if_neg fun z => e (by
        obtain ⟨z1, z2⟩ := Call.key.inj z
        rw [hg.1 n hn a ha ht y z1, z2]), h2 _ e, hr.sec a ha y]
  · show look (_ :: r.1.ro) _ = _
    rw [e1] at hv
    rw [look_cons, if_neg fun z => hv n hn ht (Call.key.inj z).1, e3, hr.out v c0 hv]
theorem ent_eval (H : Inv s g) {n : KN K} {c : KCall K} (hk : privCall c) : ent s g G (n, c) = look s.priv (n, c) := by
  have p2 : look g.rev (n, c) = none := Classical.byContradiction fun z => priv_coins hk (H.rev _ z).2
  unfold ent; rw [p2, if_neg fun z => priv_tree hk (H.der _ _ z).2]; simp
theorem ent_coins (H : Inv s g) (n : KN K) (tk : Tk) (i j : Id) (e : K.EK) :
    ent s g G (n, .coins tk i j e) = look g.rev (n, .coins tk i j e) := by
  have p1 : look s.priv (n, .coins tk i j e) = none := Classical.byContradiction fun z => (H.priv _ z).2 rfl
  unfold ent; rw [p1, if_neg fun z => coins_tree (c := .coins tk i j e) trivial (H.der _ _ z).2]; simp

end E2E.SB.D
