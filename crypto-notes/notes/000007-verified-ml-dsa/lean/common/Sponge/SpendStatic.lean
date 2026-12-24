import Sponge.Spend
import Sponge.Depth
import Lang.CostSound
/-! A static bound on the calls of the permutation that the hash events of a run need. -/
namespace MlDsa.Sponge
open Skel Lang

/-- The calls for the hash events of t. -/
def price (t : List Ev) : Nat := (t.map fun | .hash d l n => hashCost d l.sum n | _ => 0).sum
/-- Each call of SHAKE128 has less than one block of input, and no call of a function is longer than the paths of the simulator. -/
def Brief (L : Nat) (t : List Ev) : Prop :=
  ∀ d l n, Ev.hash d l n ∈ t → (d = .shake128 → l.sum < 168) ∧ hashCost d l.sum n ≤ depth L
/-- (x, y): at most x + y ⌊L / 136⌋ calls, if arrays without a bound in Γ have at most L entries. -/
def spent : Sizes → Stmt → Option (Nat × Nat)
  | Γ, .seq a b => (spent Γ a).bind fun x => (spent Γ b).map fun y => (x.1 + y.1, x.2 + y.2)
  | Γ, .ite _ a b => (spent Γ a).bind fun x => (spent Γ b).map fun y => (max x.1 y.1, max x.2 y.2)
  | Γ, .for _ lo hi body => (spent Γ body).bind fun x => (times lo hi x.1).bind fun u => (times lo hi x.2).map (u, ·)
  | Γ, .call h body _ _ _ arrs => spent (h.sizes (arrs.map (·.bound Γ))) body
  | Γ, .xof d dst parts => (dst.bound Γ).bind fun n =>
    let o := parts.countP (·.bound Γ == none)
    let k := (parts.map fun y => (y.bound Γ).getD 0).sum
    if (d = .shake128 → o = 0 ∧ k < 168) ∧ o ≤ 1 ∧ hashCost d k n < 2 ^ 9 then some (hashCost d k n + o, o) else none
  | _, _ => some (0, 0)
theorem price_append (t u : List Ev) : price (t ++ u) = price t + price u := by simp [price]
theorem Brief.append {L} {t u : List Ev} (h : Brief L t) (h' : Brief L u) : Brief L (t ++ u) := fun d l n m =>
  (List.mem_append.1 m).elim (h d l n) (h' d l n)
theorem Brief.sub {L} {t u : List Ev} (h : Brief L t) (hu : ∀ d l n, Ev.hash d l n ∈ u → Ev.hash d l n ∈ t) : Brief L u :=
  fun d l n m => h d l n (hu d l n m)
theorem hashCost_open (d : Dom) (a b L : Nat) : ∀ o, hashCost d (a + o * L) b ≤ hashCost d a b + o + o * (L / 136)
  | 0 => by simp
  | o + 1 => by
    have h1 := hashCost_add d (a + o * L) L b
    have h2 := hashCost_open d a b L o
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc]; omega
theorem times_le {lo hi : Expr} {x u l h : Nat} {s : Lang.St} (e : times lo hi x = some u) (hl : lo.eval s = some l) (hh : hi.eval s = some h) :
    (h - l) * x ≤ u := by
  unfold times at e
  split at e
  · cases e; exact Nat.le_refl _
  · split at e
    · cases e; cases hl; cases hh; exact Nat.le_refl _
    · cases e; cases hh; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    · cases e

variable {L : Nat}
/-- The arrays keep to their bounds, or to L. -/
def Sz (L : Nat) (Γ : Sizes) (s : Lang.St) : Prop := ∀ a, (s.arr a).size ≤ (Γ.getD a none).getD L
theorem Sz.change {Γ s} (h : Sz L Γ s) (a : Nat) (f : Array Nat → Array Nat) (hf : ∀ x, (f x).size = x.size) : Sz L Γ (s.change a f) :=
  fun b => by rw [size_arr_change s a b f hf]; exact h b
theorem Sz.write {Γ s} (h : Sz L Γ s) (r : Region) (b : Array Nat) : Sz L Γ (s.write r b) := h.change _ _ fun _ => size_splice' ..
theorem Sz.back {Γ} (t : Lang.St) (j : Nat) (ps : List Arr) (rs : List Region) {s} (h : Sz L Γ s) : Sz L Γ (back t j ps rs s) := by
  induction ps generalizing j rs s with
  | nil => exact h
  | cons p ps ih =>
    cases rs with
    | nil => exact h
    | cons r rs => refine ih _ _ ?_; split; exact h.write _ _; exact h
inductive Und (L : Nat) : Sizes → List (Array Nat) → Prop
  | nil : Und L [] []
  | cons {b Γ x l} : x.size ≤ b.getD L → Und L Γ l → Und L (b :: Γ) (x :: l)
theorem Und.append {Γ Δ l k} (h : Und L Γ l) (h' : Und L Δ k) : Und L (Γ ++ Δ) (l ++ k) := by
  induction h with
  | nil => exact h'
  | cons hb _ ih => exact .cons hb ih
theorem Und.get {Γ l} (h : Und L Γ l) (a : Nat) : (l.getD a #[]).size ≤ (Γ.getD a none).getD L := by
  induction h generalizing a with
  | nil => exact Nat.zero_le _
  | cons hb _ ih =>
    cases a with
    | zero => exact hb
    | succ a => exact ih a
theorem Sz.frame {ps as} (hu : Und L ps as) (h : Head) (vs : List Nat) : Sz L (h.sizes ps) (h.frame vs as) := fun a => by
  have hl : ∀ l : List Arr, Und L (l.map fun l => some (l.size.getD 0)) (l.map fun l => zeros (l.size.getD 0)) := fun l => by
    induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons (by simp [zeros]) ih
  have := (hu.append (hl h.locals)).get a
  simpa [Head.frame, Head.sizes, Lang.St.arr, List.getD_eq_getElem?_getD] using this

def priced (L : Nat) : Graded (StateM Events) where
  G n x P := ∀ tr, (price (x.run tr).2 ≤ price tr + n ∧ (Brief L tr → Brief L (x.run tr).2)) ∧ P (x.run tr).1
  pure h _ := ⟨⟨Nat.le_refl _, id⟩, h⟩
  bind := fun {_ _ _ _ x f _ _} hx hf tr => by
    have a := hx tr
    have b := hf _ a.2 (x.run tr).2
    exact ⟨⟨Nat.le_trans b.1.1 (by have := a.1.1; omega), fun k => b.1.2 (a.1.2 k)⟩, b.2⟩
  mono h hn hP tr := ⟨⟨Nat.le_trans (h tr).1.1 (by omega), (h tr).1.2⟩, hP _ (h tr).2⟩
theorem emit_price (e : Ev) (h : Brief L [e]) : (priced L).G (price [e]) (keepAll e) fun _ => True := fun tr =>
  ⟨⟨Nat.le_of_eq (price_append tr [e]), fun k => k.append h⟩, trivial⟩
theorem lifted (e : Ev) (h : price [e] = 0) : (priced L).opt.G 0 (OptionT.lift (keepAll e)) fun _ => True :=
  (priced L).lift (h ▸ emit_price e fun d l n m => by
    cases List.mem_singleton.1 m
    simp [price, hashCost] at h)
theorem p_check (b : Bool) : (priced L).opt.G 0 (check keepAll b) fun _ => b = true := by
  cases b
  · exact (priced L).opt.bind0 (lifted _ rfl) fun _ _ => (priced L).fail
  · exact (priced L).opt.pure rfl
theorem p_value (s : Lang.St) (e : Expr) : (priced L).opt.G 0 (value keepAll s e) fun v => e.eval s = some v := by
  refine (priced L).opt.bind0 (lifted _ rfl) fun _ _ => ?_
  cases e.eval s
  · exact (priced L).opt.bind0 (lifted _ rfl) fun _ _ => (priced L).fail
  · exact (priced L).opt.pure rfl
theorem p_shown (s : Lang.St) (e : Expr) : (priced L).opt.G 0 (shown keepAll s e) fun v => e.eval s = some v :=
  (priced L).opt.bind0 (p_value s e) fun _ h => (priced L).opt.bind0 (lifted _ rfl) fun _ _ => (priced L).opt.pure h
theorem p_region {Γ s} (hs : Sz L Γ s) (x : Slice) : (priced L).opt.G 0 (region keepAll s x) fun r => r.len ≤ (x.bound Γ).getD L :=
  (priced L).opt.bind0 (p_shown _ _) fun off _ => (priced L).opt.bind0 (p_shown _ _) fun len hl => (priced L).opt.bind0 (p_check _) fun _ hc =>
    (priced L).opt.pure (by
      show len ≤ _
      unfold Slice.bound
      split
      · rename_i k hk; rw [hk] at hl; cases hl; exact Nat.le_refl _
      · have := hs x.a; have := of_decide_eq_true hc; omega)
theorem p_xof (O : Oracle) (d : Dom) (x : Bytes) (k : Nat) : (priced L).G 0 (xof (askO O) d x k) fun _ => True := fun tr => by
  rw [xof_askO]; exact ⟨⟨Nat.le_refl _, id⟩, trivial⟩

theorem p_exec (O : Oracle) (c : Stmt) {Γ s} (hs : Sz L Γ s) {x : Nat × Nat} (hn : spent Γ c = some x) :
    (priced L).opt.G (x.1 + x.2 * (L / 136)) (exec (askO O) keepAll c s) (Sz L Γ) := by
  have zero : ∀ {y : OptionT (StateM Events) Lang.St}, (priced L).opt.G 0 y (Sz L Γ) → (priced L).opt.G (0 + 0 * (L / 136)) y (Sz L Γ) :=
    fun h => (priced L).opt.mono h (Nat.zero_le _) fun _ h => h
  induction c generalizing Γ s x with
  | skip => cases hn; exact zero ((priced L).opt.pure hs)
  | seq a b iha ihb =>
    simp only [spent, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    exact (priced L).opt.mono ((priced L).opt.bind (iha hs hx zero) fun t ht => ihb ht hy zero) (by simp only [Nat.add_mul]; omega) fun _ h => h
  | set x e => cases hn; exact zero ((priced L).opt.bind0 (p_value _ _) fun _ _ => (priced L).opt.pure hs)
  | put a i e =>
    cases hn
    exact zero ((priced L).opt.bind0 (p_shown _ _) fun _ _ => (priced L).opt.bind0 (p_value _ _) fun _ _ =>
      (priced L).opt.bind0 (p_check _) fun _ _ => (priced L).opt.pure (hs.change _ _ fun _ => by simp [wr]))
  | ite c a b iha ihb =>
    simp only [spent, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    refine (priced L).opt.bind0 (p_shown _ _) fun v _ => ?_
    by_cases h : v = 0
    · simp only [h, if_true]
      exact (priced L).opt.mono (ihb hs hy zero) (Nat.add_le_add (Nat.le_max_right ..) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))) fun _ h => h
    · simp only [h, if_false]
      exact (priced L).opt.mono (iha hs hx zero) (Nat.add_le_add (Nat.le_max_left ..) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))) fun _ h => h
  | «for» i lo hi body ih =>
    simp only [spent, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, u, hu, v, hv, rfl⟩ := hn
    refine (priced L).opt.bind0 (p_shown _ _) fun l hl => (priced L).opt.bind0 (p_shown _ _) fun h hh =>
      (priced L).opt.mono ((priced L).loop (I := Sz L Γ) (fun k t ht => ih (s := t.set i k) ht hx zero) _ _ _ hs) ?_ fun _ h => h
    have a := times_le hu hl hh
    have b := Nat.mul_le_mul_right (L / 136) (times_le hv hl hh)
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add a b
  | call h body res y args arrs ih =>
    refine (priced L).opt.bind0 ((priced L).opt.mapM0 (p_value s) _) fun vs _ => (priced L).opt.bind0
      ((priced L).opt.mapM (p_region hs) (fun l k => Und L (l.map (·.bound Γ)) (k.map s.read)) .nil ?_ arrs) fun rs hrs =>
      (priced L).opt.bind0 (p_check _) fun _ _ => (priced L).opt.bind (b := 0) (ih (Sz.frame hrs h vs) (by rwa [spent] at hn)
        fun h => (priced L).opt.mono h (Nat.zero_le _) fun _ h => h) fun t _ =>
      (priced L).opt.bind0 (p_value _ _) fun _ _ => (priced L).opt.pure ?_
    · intro l k a b hR hb
      rw [List.map_append, List.map_append]
      refine hR.append (.cons (Nat.le_trans ?_ hb) .nil)
      simp only [Lang.St.read, slice, Array.size_extract]; omega
    · cases y <;> exact hs.back _ _ _ _
  | xof d dst parts =>
    simp only [spent, Option.bind_eq_some_iff] at hn
    obtain ⟨k, hk, hn⟩ := hn
    split at hn
    case isFalse => cases hn
    rename_i sh
    cases hn
    refine (priced L).opt.bind0 ((priced L).opt.mapM (p_region hs) (fun l k => (k.map (·.len)).sum ≤
        (l.map fun y => (y.bound Γ).getD 0).sum + l.countP (·.bound Γ == none) * L) (Nat.zero_le _) ?_ parts) fun rs hrs =>
      (priced L).opt.bind0 (p_region hs _) fun r hr => (priced L).opt.mono ((priced L).opt.bind (b := 0) ((priced L).lift (emit_price _ fun _ l n m => ?_)) fun _ _ =>
        (priced L).opt.bind0 ((priced L).lift (p_xof O _ _ _)) fun _ _ => (priced L).opt.pure (hs.write _ _)) ?_ fun _ h => h
    · intro l k a b hR hb
      simp only [List.map_append, List.sum_append, List.countP_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.countP_cons, List.countP_nil, Nat.add_mul]
      generalize List.countP _ l * L = z at hR ⊢
      cases e : a.bound Γ <;> rw [e] at hb <;> simp at hb ⊢ <;> omega
    · cases List.mem_singleton.1 m
      rw [hk] at hr
      refine ⟨fun e => by have := sh.1 e; rw [this.1] at hrs; omega, Nat.le_trans (hashCost_mono d hrs hr) (Nat.le_trans (hashCost_open ..) ?_)⟩
      have := Nat.mul_le_mul_right (L / 136) sh.2.1
      unfold depth; simp only [Option.getD_some]; omega
    · rw [hk] at hr
      exact Nat.le_trans (Nat.le_of_eq (by simp [price])) (Nat.le_trans (hashCost_mono d hrs hr) (hashCost_open ..))
  | reveal x e =>
    cases hn; exact zero ((priced L).opt.bind0 (p_value _ _) fun _ _ => (priced L).opt.bind0 (lifted _ rfl) fun _ _ => (priced L).opt.pure hs)
  | reveals dst src =>
    cases hn
    exact zero ((priced L).opt.bind0 (p_region hs _) fun _ _ => (priced L).opt.bind0 (p_region hs _) fun _ _ =>
      (priced L).opt.bind0 (p_check _) fun _ _ => (priced L).opt.bind0 (lifted _ rfl) fun _ _ => (priced L).opt.pure (hs.write _ _))
  | reply a b =>
    cases hn
    exact zero ((priced L).opt.bind0 (p_region hs _) fun _ _ => (priced L).opt.bind0 (p_region hs _) fun _ _ =>
      (priced L).opt.bind0 (lifted _ rfl) fun _ _ => (priced L).opt.pure hs)
  | stop => cases hn; exact zero (priced L).fail

theorem und_ins : ∀ {Γ : Sizes} {ins : List Bytes}, Γ.length = ins.length →
    (∀ j b, ins[j]? = some b → b.length ≤ (Γ.getD j none).getD L) → Und L Γ (ins.map (·.toArray))
  | [], [], _, _ => .nil
  | _ :: _, b :: _, hl, h => .cons (h 0 b rfl) (und_ins (Nat.succ.inj hl) fun j => h (j + 1))
theorem price_trace (O : Oracle) (p : Proc) (ins : List Bytes) {Γ : Sizes} {x y L : Nat} (h : spent (p.head.sizes Γ) p.body = some (x, y))
    (hl : Γ.length = ins.length) (hΓ : ∀ j b, ins[j]? = some b → b.length ≤ (Γ.getD j none).getD L) :
    price (trace O p ins) ≤ x + y * (L / 136) := by
  cases f : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins f]; exact Nat.zero_le _
  · rw [trace_of_fits O p ins f]
    exact Nat.le_trans (p_exec O p.body (Sz.frame (und_ins hl hΓ) _ _) h []).1.1 (Nat.le_of_eq (Nat.zero_add _))
theorem brief_trace (O : Oracle) (p : Proc) (ins : List Bytes) {Γ : Sizes} {x y L : Nat} (h : spent (p.head.sizes Γ) p.body = some (x, y))
    (hl : Γ.length = ins.length) (hΓ : ∀ j b, ins[j]? = some b → b.length ≤ (Γ.getD j none).getD L) : Brief L (trace O p ins) := by
  cases f : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins f]; exact fun _ _ _ m => nomatch List.mem_singleton.1 m
  · rw [trace_of_fits O p ins f]
    exact (p_exec O p.body (Sz.frame (und_ins hl hΓ) _ _) h []).1.2 nofun
end MlDsa.Sponge
