import Selection.Proof.Seeds.Mean
/-! The calls of the reductions. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {α β Q Q' A A' : Type} {p : O.Q → Bool}

theorem calls_remap {fits : Q → A → Prop} {fits' : Q' → A' → Prop} {B : Adv O Q A} {n q c : Nat} {ok : Q → Prop}
    (h : List Q × (List A → Prog O Bool) → List Q' × (List A' → Prog O Bool))
    (hB : B.Calls p fits n) (hN : B.Names q ok)
    (step : ∀ qs k n, qs.length ≤ q → (∀ x ∈ qs, ok x) → Adv.Calls p fits (.pure (qs, k)) n →
      Adv.Calls p fits' (.pure (h (qs, k))) (c + n)) :
    Adv.Calls p fits' (B.bind fun r => .pure (h r)) (n + c) := by
  have mono : ∀ (B : Adv O Q' A') (n n' : Nat), B.Calls p fits' n → n ≤ n' → B.Calls p fits' n' := by
    intro B
    induction B with
    | pure r => exact fun n n' h hn as h1 h2 => (h as h1 h2).mono hn
    | unif j k ih => exact fun n n' h hn i => ih i n n' (h i) hn
    | query x k ih =>
      intro n n' h hn
      simp only [Adv.Calls] at h ⊢
      split at h
      · rw [ite_eq_left ‹_›]; exact ⟨by omega, fun r => ih r _ _ (h.2 r) (by omega)⟩
      · rw [ite_eq_right ‹_›]; exact fun r => ih r _ _ (h r) hn
  induction B generalizing n with
  | pure r => exact Nat.add_comm c n ▸ step r.1 r.2 n hN.1 hN.2 hB
  | unif j k ih => exact fun i => ih i (hB i) (hN i)
  | query x k ih =>
    simp only [query_bind, Adv.Calls] at hB ⊢
    split at hB
    · rw [ite_eq_left ‹_›]; exact ⟨by omega, fun r => mono _ _ _ (ih r (hB.2 r) (hN r)) (by omega)⟩
    · rw [ite_eq_right ‹_›]; exact fun r => ih r (hB r) (hN r)

theorem all_mapList_zip {fits : α → β → Prop} {w : α → Prog O β} {l : List α} (h : ∀ a ∈ l, All (fits a) (w a)) :
    All (fun bs => bs.length = l.length ∧ ∀ x ∈ l.zip bs, fits x.1 x.2) (mapList w l) := by
  induction l with
  | nil => simp [mapList]
  | cons a l ih =>
    refine (h a (by simp)).bind fun b hb => (ih fun x hx => h x (by simp [hx])).bind fun bs hbs => ?_
    simp only [all_pure, List.length_cons, List.zip_cons_cons, List.mem_cons]
    exact ⟨by omega, fun x hx => hx.elim (fun e => e ▸ hb) (hbs.2 x)⟩

theorem calls_via {fits : Q → A → Prop} {fits' : Q' → A' → Prop} {B : Adv O Q A} {n q c : Nat} {ok : Q → Prop}
    (ask : Q → Q') (ans : Q → A' → Prog O A) (hB : B.Calls p fits n) (hN : B.Names q ok)
    (h : ∀ x a, ok x → fits' (ask x) a → (ans x a).AtMost p c ∧ All (fits x) (ans x a)) :
    (B.via ask ans).Calls p fits' (n + q * c) := by
  refine calls_remap (fun r => (r.1.map ask, fun as => (mapList (fun x => ans x.1 x.2) (r.1.zip as)).bind r.2))
    hB hN fun qs k n hq hok hk as hl hf => ?_
  simp only [List.length_map] at hl
  have hx : ∀ x ∈ qs.zip as, (ans x.1 x.2).AtMost p c ∧ All (fits x.1) (ans x.1 x.2) := fun x hx =>
    h _ _ (hok _ (List.of_mem_zip hx).1) (hf (ask x.1, x.2) (by
      rw [List.zip_map_left]; exact List.mem_map.2 ⟨x, hx, rfl⟩))
  refine ((atMost_mapList fun x h => (hx x h).1).bind_on
    (all_mapList_zip (fits := fun x => fits x.1) fun x h => (hx x h).2) fun os ho => hk os ?_ ?_).mono ?_
  · simp [ho.1, hl]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip] at hi
    have := ho.2 (((qs.zip as).zip os)[i]'(by simp; omega)) (List.getElem_mem _)
    simpa using this
  · have : (qs.zip as).length * c ≤ q * c := Nat.mul_le_mul_right _ (by simp; omega)
    omega

variable {T : Keyed O lam s 2} {Λ : Keyed O lam s m} {a b : Nat}

def Format (t : Paths) (o : Opening lam m) : Prop := o.z.map (·.1) = t.cover ∧ o.outs.map (·.1) = t.leaves

theorem Format.append {l r : Paths} {x y : Opening lam m} (hx : Format l x) (hy : Format r y) :
    (x ++ y).z.map (·.1) = l.cover ++ r.cover ∧ (x ++ y).outs.map (·.1) = l.leaves ++ r.leaves :=
  ⟨by rw [← hx.1, ← hy.1]; exact List.map_append, by rw [← hx.2, ← hy.2]; exact List.map_append⟩

theorem all_any {P : β → Prop} {x : Prog O α} {g : α → Prog O β} (h : ∀ a, All P (g a)) : All P (x.bind g) :=
  all_bind.2 (all_of_forall h _)

theorem walk_format (salt) (t : Paths) (k) : All (Format t) (walk T Λ salt t k) := by
  induction t generalizing k with
  | opened v => exact ⟨rfl, rfl⟩
  | leaf v => exact all_any fun _ => ⟨rfl, rfl⟩
  | node v l r il ir => exact all_any fun _ => (il _).bind fun _ hx => (ir _).bind fun _ hy => hx.append hy
  | free l r il ir =>
    exact all_any fun _ => (il _).bind fun _ hx => all_any fun _ => (ir _).bind fun _ hy => hx.append hy

theorem resume_format (salt j) (t : Paths) (cs) : All (Format t) (resume T Λ salt j t cs) := by
  fun_induction resume T Λ salt j t cs with
  | case1 => exact (walk_format _ _ _).bind fun _ hx => (walk_format _ _ _).bind fun _ hy => hx.append hy
  | case2 j v l r cs n il ir => exact il.bind fun _ hx => ir.bind fun _ hy => hx.append hy
  | case3 j l r cs n il ir => exact il.bind fun _ hx => ir.bind fun _ hy => hx.append hy
  | case4 => exact all_any fun _ => walk_format _ _ _

def cost (a b : Nat) (t : Paths) : Nat := t.inner.length * a + t.leaves.length * b

section
variable (hT : ∀ k salt v, (T k salt v).AtMost p a) (hΛ : ∀ k salt v, (Λ k salt v).AtMost p b)
include hT hΛ

theorem walk_calls (salt) (t : Paths) (k) : (walk T Λ salt t k).AtMost p (cost a b t) := by
  induction t generalizing k with
  | opened v => trivial
  | leaf v => exact ((hΛ _ _ _).map _).mono (by simp [cost, Paths.leaves])
  | node v l r il ir =>
    refine ((hT _ _ _).bind fun _ => (il _).bind fun _ => (ir _).map _).mono ?_
    simp only [cost, Paths.leaves, Paths.inner, List.length_cons, List.length_append]; grind
  | free l r il ir =>
    refine ((atMost_bits _ 0).bind fun _ => (il _).bind fun _ => (atMost_bits _ 0).bind fun _ => (ir _).map _).mono ?_
    simp only [cost, Paths.leaves, Paths.inner, List.length_append]; grind

theorem resume_calls (salt j) (t : Paths) (cs) : (resume T Λ salt j t cs).AtMost p (cost a b t) := by
  fun_induction resume T Λ salt j t cs with
  | case1 =>
    refine ((walk_calls hT hΛ _ _ _).bind fun _ => (walk_calls hT hΛ _ _ _).map _).mono ?_
    simp only [cost, Paths.leaves, Paths.inner, List.length_cons, List.length_append]; grind
  | case2 j v l r cs n il ir =>
    refine (il.bind fun _ => ir.map _).mono ?_
    simp only [cost, Paths.leaves, Paths.inner, List.length_cons, List.length_append]; grind
  | case3 j l r cs n il ir =>
    refine (il.bind fun _ => ir.map _).mono ?_
    simp only [cost, Paths.leaves, Paths.inner, List.length_append]; grind
  | case4 => exact ((atMost_bits _ 0).bind fun _ => walk_calls hT hΛ _ _ _).mono (by omega)

end

theorem all_tags (l : List Nat) :
    All (fun z => z.map (·.1) = l) (mapList (S := O) (fun v => (bits lam).bind fun k => .pure (v, k)) l) := by
  induction l with
  | nil => exact rfl
  | cons v l ih => exact all_bind.2 (all_any fun _ => ih.bind fun z hz => by simp [hz])

theorem atMost_blocks (n : Nat) : (vec (bits lam) n : Prog O _).AtMost p 0 := by
  simpa using atMost_vec (p := p) (atMost_bits lam 0) n

theorem prfWorld_calls {F : Keyed O lam s m} (hF : ∀ k salt v, (F k salt v).AtMost p b) {x : Nat} {l : List Nat}
    (hl : l.length ≤ x) : (prfWorld F l).AtMost p (x * b) :=
  ((atMost_bits _ 0).bind fun _ => (atMost_mapList (n := b) fun _ _ =>
    ((atMost_bits _ 0).bind fun _ => hF _ _ _).mono (by omega)).map _).mono
    (by have := Nat.mul_le_mul_right b hl; omega)

theorem prfWorld_fits (F : Keyed O lam s m) (l : List Nat) : All (PrfFits l) (prfWorld F l) :=
  all_any fun _ => (all_mapList_length _ _).bind fun _ h => h

/-- The answers that `placeAdv` passes on. -/
def around (F : Keyed O lam s m) (qs : List (List Nat)) (i j : Nat) (a : BitVec s × List (Blocks lam m)) :
    Prog O (List (BitVec s × List (Blocks lam m))) :=
  (mapList (prfWorld .uniform) (qs.take i)).bind fun before =>
  (mapList (fun _ => vec (bits lam) m) ((qs.getD i []).take j)).bind fun left =>
  (mapList (fun v => (bits lam).bind fun k => F k a.1 v) ((qs.getD i []).drop (j + 1))).bind fun right =>
  (mapList (prfWorld F) (qs.drop (i + 1))).bind fun after =>
  .pure (before ++ (if i < qs.length then [(a.1, left ++ a.2 ++ right)] else []) ++ after)

theorem placeAdv_eq (B : PrfAdv O lam s m) (i j : Nat) : placeAdv Λ B i j = B.bind fun r =>
    .pure ([((r.1.getD i []).drop j).take 1], fun as => (around Λ r.1 i j (as.headD (0, []))).bind r.2) := by
  simp only [placeAdv, around, bind_eq, bind_assoc', pure_bind']

theorem around_fits {qs : List (List Nat)} {i j : Nat} {a} (hy : PrfFits (((qs.getD i []).drop j).take 1) a) :
    All (fun os => os.length = qs.length ∧ ∀ z ∈ qs.zip os, PrfFits z.1 z.2) (around Λ qs i j a) := by
  refine (all_mapList_zip fun l _ => prfWorld_fits _ l).bind fun before hb => (all_mapList_length _ _).bind fun left hleft =>
    (all_mapList_length _ _).bind fun right hright => (all_mapList_zip fun l _ => prfWorld_fits _ l).bind fun after ha => ?_
  by_cases hi : i < qs.length
  · have e : qs = qs.take i ++ [qs[i]] ++ qs.drop (i + 1) := by simp
    have g : qs.getD i [] = qs[i] := by simp [hi]
    rw [ite_eq_left hi]
    refine ⟨by simp [hb.1, ha.1]; omega, fun z hz => ?_⟩
    rw [e, List.zip_append (by simp only [List.length_append, hb.1]; rfl), List.zip_append hb.1.symm] at hz
    simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hz
    rcases hz with (hz | rfl) | hz
    · exact hb.2 z hz
    · rw [g] at hy hleft hright
      simp only [PrfFits, List.length_take, List.length_drop] at hy
      simp only [PrfFits, List.length_append, hy, hleft, hright, List.length_take, List.length_drop]; omega
    · exact ha.2 z hz
  · have hi := Nat.le_of_not_lt hi
    rw [List.take_of_length_le hi] at hb
    have : after = [] := List.eq_nil_of_length_eq_zero (by simp [ha.1]; omega)
    rw [ite_eq_right (by omega), this]
    simpa using hb

theorem around_calls (hΛ : ∀ k salt v, (Λ k salt v).AtMost p b) {qs : List (List Nat)} {x : Nat}
    (hok : ∀ l ∈ qs, l.length ≤ x) (i j : Nat) (a) : (around Λ qs i j a).AtMost p (qs.length * x * b) := by
  refine ((atMost_mapList (n := 0) fun l hl => by
      simpa using prfWorld_calls (b := 0) (F := .uniform) (fun _ _ _ => atMost_blocks m) (Nat.le_refl _)).bind fun _ =>
    (atMost_mapList (n := 0) fun _ _ => atMost_blocks m).bind fun _ =>
    (atMost_mapList (n := b) fun _ _ => ((atMost_bits _ 0).bind fun _ => hΛ _ _ _).mono (by omega)).bind fun _ =>
    (atMost_mapList (n := x * b) fun l hl => prfWorld_calls hΛ (hok l (List.mem_of_mem_drop hl))).map _).mono ?_
  by_cases hi : i < qs.length
  · have h1 : ((qs.getD i []).drop (j + 1)).length ≤ x := by
      have := hok qs[i] (List.getElem_mem _)
      simp [hi]; omega
    have h2 : (qs.drop (i + 1)).length + 1 ≤ qs.length := by simp; omega
    have h3 := Nat.mul_le_mul_right b h1
    have h4 := Nat.mul_le_mul_right (x * b) h2
    rw [Nat.mul_assoc]; rw [Nat.succ_mul] at h4; omega
  · have hi := Nat.le_of_not_lt hi
    simp [hi, List.drop_of_length_le (Nat.le_succ_of_le hi)]

theorem place_calls (hΛ : ∀ k salt v, (Λ k salt v).AtMost p b) {B : PrfAdv O lam s m} {n q x : Nat}
    (hN : B.Names q (·.length ≤ x)) (hB : B.Calls p PrfFits n) (i j : Nat) :
    (placeAdv Λ B i j).Calls p PrfFits (n + q * x * b) := by
  rw [placeAdv_eq]
  refine calls_remap _ hB hN fun qs k n hq hok hk as hl hf => ?_
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
  exact ((around_calls hΛ hok i j a).bind_on (around_fits (hf (_, a) (List.mem_singleton.2 rfl))) fun os ho =>
    hk os ho.1 ho.2).mono (Nat.add_le_add_right (Nat.mul_le_mul_right b (Nat.mul_le_mul_right x hq)) n)

theorem reductionCalls : ReductionCalls := by
  intro O lam s m T Λ p a b n q hT hΛ
  refine ⟨fun B x y hN hB => ⟨fun j => calls_via _ _ hB hN fun t (salt, cs) ht _ => ⟨?_, ?_⟩, ?_⟩,
    fun B x hN hB => place_calls hΛ hN hB⟩
  · refine ((resume_calls hT hΛ salt j t cs).map _).mono ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ht.1) (Nat.mul_le_mul_right _ ht.2)
  · exact (resume_format salt j t cs).bind fun _ h => h
  · refine calls_via (c := 0) _ _ hB hN fun t (salt, outs) _ hf => ⟨?_, ?_⟩
    · simpa using (atMost_mapList (n := 0) (l := t.cover) fun v _ => (atMost_bits (p := p) lam 0).map (v, ·)).map _
    · exact (all_tags t.cover).bind fun z hz => ⟨hz, List.map_fst_zip (Nat.le_of_eq (Eq.symm hf))⟩

end Selection.Seeds
