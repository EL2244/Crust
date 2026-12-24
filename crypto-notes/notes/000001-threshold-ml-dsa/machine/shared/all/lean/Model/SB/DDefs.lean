import Model.SB.DHist
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1}

abbrev En (K : Kem1) := KN K × KCall K
abbrev GV (K : Kem1) := KN K → Big
abbrev KS (K : Kem1) := RO.KSt K.toKem
abbrev RS (K : Kem1) := BSt K × KS K
structure Gh (K : Kem1) where
  rev : Table (En K) Big := []
  ks : List Bytes := []
  sl : List (KN K) := []

section
variable (s : ISt K) (g : Gh K) (k : KS K) (G : GV K)
noncomputable def ent (x : En K) : Option Big :=
  (look s.priv x).or ((look g.rev x).or (if .der x.1 x.2 ∈ s.names then some (G (.der x.1 x.2)) else none))
def val : KN K → Bytes | .val v => v | n => (G n).take 64
def Good : Prop :=
  (∀ n ∈ s.names, ∀ n' ∈ s.names, isTree n → isTree n' → val G n = val G n' → n = n') ∧ ∀ n ∈ s.names, isTree n → val G n ∉ g.ks
def kOf : KS K := { k with cnt := fun _ => 0 }
structure Rel (r : RS K) : Prop where
  τ : r.1.τ = s.τ
  pub : ∀ c, look r.1.ro (.pub c) = look s.ro (.pub c)
  sec : ∀ n ∈ s.names, isTree n → ∀ c, look r.1.ro (.key (val G n) c) = ent s g G (n, c)
  out : ∀ v c, (∀ n ∈ s.names, isTree n → val G n ≠ v) → look r.1.ro (.key v c) = look s.ro (.key v c)
  vals : r.1.vals = s.names.map (val G)
  hedges : ∀ p, look r.1.hedges p = if .hedge p ∈ s.names then some (G (.hedge p)).y else none
  cnt : r.1.cnt = k.cnt
  kem : r.2 = kOf k
noncomputable def Vg (F : RS K → Rat) : Rat := if h : Good s g G ∧ ∃ r, Rel s g k G r then F (choose h.2) else 0
end
noncomputable def U (s : ISt K) (g : Gh K) (k : KS K) (F : RS K → Rat) : Rat := (slots g.sl).E fun G => Vg s g k G F

structure Same (r r' : BSt K) : Prop where
  τ : r.τ = r'.τ
  ro : ∀ c, look r.ro c = look r'.ro c
  vals : r.vals = r'.vals
  hedges : ∀ p, look r.hedges p = look r'.hedges p
  cnt : r.cnt = r'.cnt
structure Fn (F : RS K → Rat) : Prop where
  resp : ∀ r r' k, Same r r' → F (r, k) = F (r', k)
  nn : ∀ r, 0 ≤ F r
  le : ∀ r, F r ≤ 1

def isCoins : KCall K → Prop | .coins .. => True | _ => False
def privCall : KCall K → Prop | .seed .. => True | c => c.kind ≠ none
theorem privCall_kind {c : KCall K} (h : c.kind ≠ none) : privCall c := by cases c <;> first | exact h | trivial
theorem priv_tree {c : KCall K} (h : privCall c) (h' : treeCall c) : False := by cases c <;> first | exact h' | exact h rfl
theorem priv_coins {c : KCall K} (h : privCall c) (h' : isCoins c) : False := by cases c <;> first | exact h' | exact h rfl
theorem coins_tree {c : KCall K} (h : isCoins c) (h' : treeCall c) : False := by cases c <;> first | exact h' | exact h
structure Inv (s : ISt K) (g : Gh K) : Prop where
  sl : ∀ n ∈ s.names, isTree n → n ∈ g.sl
  der : ∀ n c, .der n c ∈ s.names → n ∈ s.names ∧ treeCall c
  priv : ∀ x, look s.priv x ≠ none → x.1 ∈ s.names ∧ privCall x.2
  rev : ∀ x, look g.rev x ≠ none → x.1 ∈ s.names ∧ isCoins x.2
  ks : ∀ v c b, (Call.key v c, b) ∈ s.ro → v ∈ g.ks

variable {s s' : ISt K} {g g' : Gh K} {k k' : KS K} {G : GV K} {F F' : RS K → Rat}
theorem Rel.same {r r' : RS K} (h : Rel s g k G r) (h' : Rel s g k G r') : Same r.1 r'.1 ∧ r.2 = r'.2 := by
  refine ⟨⟨h.τ.trans h'.τ.symm, fun c => ?_, h.vals.trans h'.vals.symm, fun p => (h.hedges p).trans (h'.hedges p).symm,
    h.cnt.trans h'.cnt.symm⟩, h.kem.trans h'.kem.symm⟩
  cases c with
  | pub c => rw [h.pub, h'.pub]
  | key v c =>
    by_cases e : ∃ n ∈ s.names, isTree n ∧ val G n = v
    · obtain ⟨n, hn, hs, rfl⟩ := e; rw [h.sec n hn hs c, h'.sec n hn hs c]
    · have : ∀ n ∈ s.names, isTree n → val G n ≠ v := fun n hn hs e' => e ⟨n, hn, hs, e'⟩
      rw [h.out v c this, h'.out v c this]
theorem Vg_ge (hF : Fn F) {r : RS K} (hg : Good s g G) (h : Rel s g k G r) : F r ≤ Vg s g k G F := by
  unfold Vg; rw [dif_pos ⟨hg, r, h⟩]
  obtain ⟨a, b⟩ := h.same (choose_spec (⟨r, h⟩ : ∃ r, Rel s g k G r))
  have := hF.resp _ _ r.2 a
  rw [b] at this
  exact le_of_eq' (by rw [← this, ← b])
theorem Vg_le {x : Rat} (hx : 0 ≤ x) (h : Good s g G → ∀ r, Rel s g k G r → F r ≤ x) : Vg s g k G F ≤ x := by
  unfold Vg; split
  · rename_i c; exact h c.1 _ (choose_spec c.2)
  · exact hx
theorem Vg_nonneg (hF : ∀ r, 0 ≤ F r) : 0 ≤ Vg s g k G F := by
  unfold Vg; split
  · exact hF _
  · exact Rat.le_refl
theorem U_le {X : GV K → Rat} (hx : ∀ G, 0 ≤ X G) (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → F r ≤ X G) :
    U s g k F ≤ (slots g.sl).E X := E_mono _ fun G => Vg_le (hx G) (h G)
theorem U_le_const {x : Rat} (hx : 0 ≤ x) (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → F r ≤ x) : U s g k F ≤ x :=
  Rat.le_trans (U_le (X := fun _ => x) (fun _ => hx) h) (le_of_eq' (PF.E_one (slots_mass _) _))
theorem U_le_one (hF : Fn F) : U s g k F ≤ 1 := U_le_const (by decide) fun _ _ r _ => hF.le r
theorem U_mono' (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → F r ≤ F' r) : U s g k F ≤ U s g k F' :=
  E_mono _ fun G => by
    unfold Vg; split
    · rename_i c; exact h G c.1 _ (choose_spec c.2)
    · exact Rat.le_refl
theorem U_move (hF' : Fn F') (hsl : g'.sl = g.sl) (h : ∀ G, Good s g G → ∀ r, Rel s g k G r →
    Good s' g' G ∧ ∃ r', Rel s' g' k' G r' ∧ F r ≤ F' r') : U s g k F ≤ U s' g' k' F' := by
  unfold U; rw [hsl]
  exact U_le (fun _ => Vg_nonneg hF'.nn) fun G hg r hr =>
    let ⟨a, _, b, c⟩ := h G hg r hr; Rat.le_trans c (Vg_ge hF' a b)
theorem U_bind {β : Type} (d : Dist β) (s' : β → ISt K) (g' : β → Gh K) (k' : β → KS K) (F' : β → RS K → Rat) (hF' : ∀ b, Fn (F' b))
    (hsl : ∀ b, (g' b).sl = g.sl)
    (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → ∃ ρ : β → RS K, F r ≤ d.E (fun b => F' b (ρ b)) ∧
      ∀ b, d.Supp b → Good (s' b) (g' b) G ∧ Rel (s' b) (g' b) (k' b) G (ρ b)) :
    U s g k F ≤ d.E fun b => U (s' b) (g' b) (k' b) (F' b) := by
  unfold U; simp only [hsl]; rw [E_comm]
  refine U_le (fun G => E_nonneg _ fun b => Vg_nonneg (hF' b).nn) fun G hg r hr => ?_
  obtain ⟨ρ, h1, h2⟩ := h G hg r hr
  exact Rat.le_trans h1 (E_mono_supp fun b hb => Vg_ge (hF' b) (h2 b hb).1 (h2 b hb).2)
theorem Rel.val_at {r : RS K} (h : Rel s g k G r) (a : Nat) : r.1.val a = val G (s.name a) := by
  unfold BSt.val ISt.name; rw [h.vals, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.names[a]? <;> rfl
theorem Rel.len {r : RS K} (h : Rel s g k G r) : r.1.vals.length = s.names.length := by rw [h.vals, List.length_map]
theorem val_tree {n : KN K} (h : isTree n) : val G n = (G n).take 64 := by cases n <;> first | rfl | exact h.elim
theorem w64 : (1 : Rat) / 2 ^ (8 * 64) = ww := by rw [ww_eq]
theorem hit {n : KN K} {u : List (KN K)} (hn : n ∈ u) (ht : isTree n) (y : GV K → Bytes)
    (hy : ∀ G b, y (setAt G n b) = y G) : P (slots u) (fun G => val G n = y G) ≤ ww := by
  rw [← w64]
  exact slots_hit hn 64 (by decide) _ fun G => ⟨y G, fun b e => by rwa [val_tree ht, setAt_self, hy] at e⟩
theorem val_set {n m : KN K} (h : m ≠ n) (b : Big) : val (setAt G n b) m = val G m := by
  cases m <;> first | rfl | (simp only [val]; rw [setAt_ne _ _ h])

section rv
variable {α : Type} {st : Step (KS K) (KemQ K.toKem) (KemA K.toKem)} {Φ : α × KS K → Rat}
noncomputable def RV (st : Step (KS K) (KemQ K.toKem) (KemA K.toKem)) (T : BSt K → KP K α) (Φ : α × KS K → Rat) : RS K → Rat :=
  fun r => V st (T r.1) r.2 Φ
theorem V_roAt (b : BSt K) (c : Call K) (f : BSt K → Big → KP K α) (k : KS K) :
    V st (roAt b c f) k Φ = (lazy (univ Big) b.ro c).E fun x => V st (f { b with ro := x.2 } x.1) k Φ := V_coin ..
theorem roAt_some {b : BSt K} {c : Call K} {x : Big} (h : look b.ro c = some x) (f : BSt K → Big → KP K α) (k : KS K) :
    V st (roAt b c f) k Φ = V st (f b x) k Φ := by rw [V_roAt, E_lazy_some h]
theorem roAt_none {b : BSt K} {c : Call K} (h : look b.ro c = none) (f : BSt K → Big → KP K α) (k : KS K) :
    V st (roAt b c f) k Φ = (unifT Big).E fun x => V st (f { b with ro := (c, x) :: b.ro } x) k Φ := by
  rw [V_roAt, E_lazy_none h, unifT_big]
theorem Fn.mk' {T : BSt K → KP K α} (h0 : ∀ y, 0 ≤ Φ y) (h1 : ∀ y, Φ y ≤ 1)
    (h : ∀ r r' k, Same r r' → V st (T r) k Φ = V st (T r') k Φ) : Fn (RV st T Φ) :=
  ⟨h, fun _ => V_nn _ _ h0, fun _ => V_le _ _ h1⟩
theorem roAt_same {r r' : BSt K} (h : Same r r') (c : Call K) {f : BSt K → Big → KP K α} (k : KS K)
    (hf : ∀ x r r', Same r r' → V st (f r x) k Φ = V st (f r' x) k Φ) : V st (roAt r c f) k Φ = V st (roAt r' c f) k Φ := by
  cases e : look r.ro c with
  | some x => rw [roAt_some e, roAt_some (h.ro c ▸ e)]; exact hf x _ _ h
  | none =>
    rw [roAt_none e, roAt_none (h.ro c ▸ e)]
    exact E_congr _ fun x => hf x _ _ ⟨h.τ, fun y => by
      show look (_ :: r.ro) y = look (_ :: r'.ro) y
      rw [look_cons, look_cons, h.ro], h.vals, h.hedges, h.cnt⟩
theorem Same.val {r r' : BSt K} (h : Same r r') (a : Nat) : r.val a = r'.val a := by unfold BSt.val; rw [h.vals]
theorem Fn.roAt {c : BSt K → Call K} {f : BSt K → Big → KP K α} (hc : ∀ r r', Same r r' → c r = c r')
    (hf : ∀ x, Fn (RV st (fun b => f b x) Φ)) (h0 : ∀ y, 0 ≤ Φ y) (h1 : ∀ y, Φ y ≤ 1) : Fn (RV st (fun b => roAt b (c b) f) Φ) :=
  Fn.mk' h0 h1 fun r r' k h => by rw [hc r r' h]; exact roAt_same h _ k fun x a b z => (hf x).resp a b k z
end rv

end E2E.SB.D
