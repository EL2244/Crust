import Aggregate.Circuit.Statement.Fidelity.ListMeaning
open Aggregate.Iop.Placement

namespace Aggregate.Iop.Fidelity.Tie

open Aggregate.Iop.Fields Aggregate.Iop.Placement

section Sums
variable {C : Type} (φ : C → E4)

noncomputable def tot (l : List (ℕ × C)) (y : ℕ) : E4 :=
  (l.map fun t => if t.1 = y then φ t.2 else 0).sum

theorem map_sumAt [Add C] (hadd : ∀ a b, φ (a + b) = φ a + φ b) (l : List (ℕ × C)) (z : C) (y : ℕ) :
    φ (sumAt z l y) = φ z + tot φ l y := by
  induction l generalizing z with
  | nil => simp [sumAt, tot]
  | cons t l ih =>
    have := ih (if t.1 = y then z + t.2 else z)
    simp only [sumAt, tot, List.foldl_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [this]
    split_ifs <;> simp [hadd, add_assoc]

theorem tot_zero (l : List (ℕ × C)) (y : ℕ) (h : ∀ t ∈ l, t.1 ≠ y) : tot φ l y = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact if_neg (h t ht)

theorem same_tot [Add C] [DecidableEq C] (hadd : ∀ a b, φ (a + b) = φ a + φ b) {z : C} {a b : List (ℕ × C)}
    (h : same z a b = true) (y : ℕ) : tot φ a y = tot φ b y := by
  by_cases hy : ∃ t ∈ a ++ b, t.1 = y
  · obtain ⟨t, ht, rfl⟩ := hy
    have := congrArg φ (of_decide_eq_true (List.all_eq_true.1 h t ht))
    rwa [map_sumAt φ hadd, map_sumAt φ hadd, add_right_inj] at this
  · rw [tot_zero φ a y fun t ht e => hy ⟨t, List.mem_append_left _ ht, e⟩,
      tot_zero φ b y fun t ht e => hy ⟨t, List.mem_append_right _ ht, e⟩]

noncomputable def ent (l : List (Entry C)) (j x y : ℕ) : E4 :=
  (l.map fun e => if e.sel = j ∧ e.row = x ∧ e.col = y then φ e.e else 0).sum

theorem size_put (T : Table C) (e : Entry C) : (put T e).size = T.size := by
  unfold put; split_ifs <;> simp

theorem tot_put (T : Table C) (e : Entry C) {j x : ℕ} (hj : j < 4) (hx : 4 * x + j < T.size) (y : ℕ) :
    tot φ ((put T e).getD (4 * x + j) []) y = tot φ (T.getD (4 * x + j) []) y +
      if e.sel = j ∧ e.row = x ∧ e.col = y then φ e.e else 0 := by
  unfold put
  by_cases h4 : e.sel < 4
  · rw [if_pos h4]
    by_cases hk : 4 * e.row + e.sel = 4 * x + j
    · have h1 : e.sel = j := by omega
      have h2 : e.row = x := by omega
      rw [add_comm (tot φ _ _), hk]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hx, tot, h1, h2]
    · have : ¬ (e.sel = j ∧ e.row = x ∧ e.col = y) := fun h => hk (by rw [h.1, h.2.1])
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hk, this]
  · have : ¬ (e.sel = j ∧ e.row = x ∧ e.col = y) := fun h => h4 (by omega)
    rw [if_neg h4, if_neg this, add_zero]

theorem tot_foldl (l : List (Entry C)) (T : Table C) {j x : ℕ} (hj : j < 4) (hx : 4 * x + j < T.size)
    (y : ℕ) : tot φ ((l.foldl put T).getD (4 * x + j) []) y =
      tot φ (T.getD (4 * x + j) []) y + ent φ l j x y := by
  induction l generalizing T with
  | nil => simp [ent]
  | cons e l ih =>
    rw [List.foldl_cons, ih _ (by rwa [size_put]), tot_put φ T e hj hx]
    simp [ent, add_assoc]

theorem table_eq [Mul C] (val : Limbs → C) (L : Terms) (m : ℕ) :
    table val L m = (L.entries val 0).foldl put (Array.replicate (4 * 2 ^ m) []) := by
  simp only [table, Terms.entries, List.foldl_flatMap, List.foldl_map]

theorem entries_map [Mul C] (hmul : ∀ a b, φ (a * b) = φ a * φ b) (val : Limbs → C)
    (hval : ∀ v, φ (val v) = val4 v) (L : Terms) (ty : ℕ) :
    L.entries val4 ty = (L.entries val ty).map fun e => ⟨e.sel, e.row, e.col, φ e.e⟩ := by
  simp only [Terms.entries, Terms.block, List.map_flatMap, List.map_map]
  congr 1; funext t; congr 1; funext i; congr 1; funext x
  simp [Terms.moved, Terms.value, hmul, hval]

theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → E4) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem mats_eq [Mul C] (hmul : ∀ a b, φ (a * b) = φ a * φ b) (val : Limbs → C)
    (hval : ∀ v, φ (val v) = val4 v) (L : Terms) (m : ℕ) (j : Fin 4) {x : ℕ} (hx : x < 2 ^ m) (y : ℕ) :
    mats L 0 j x y = tot φ ((table val L m).getD (4 * x + j) []) y := by
  have hj := j.2
  have hk : 4 * x + j < 4 * 2 ^ m := by omega
  rw [table_eq, tot_foldl φ _ _ hj (by simpa using hk), mats, sum_filter, entries_map φ hmul val hval]
  simp [ent, tot, Array.getD_eq_getD_getElem?, hk, List.map_map, Function.comp_def]

end Sums

theorem addr_eq {C : Type} (S : Sys K E2 E4) (P : Cert) (s : Sh C) (v : ℕ) :
    addr S.ly (placement P s) v = addrOf (layOf S) P v := rfl

theorem at_eq {C : Type} (φ : C → E4) (S : Sys K E2 E4) (P : Cert) (s : Sh C) (l : Lc C) (y : ℕ) :
    Placement.at' S.ly (placement P s) (l.map φ) y =
      tot φ (List.map (fun t => (addrOf (layOf S) P t.1, t.2)) l) y := by
  rw [Placement.at', sum_filter]
  simp only [tot, Lc.map, List.map_map, Function.comp_def, addr_eq]
  congr 2; funext t; by_cases h : addrOf (layOf S) P t.1 = y <;> simp [h]

theorem check_sound : CheckStmt := by
  intro C _ _ _ val φ S L P s hadd hmul hval hty hMs h
  have st : ∀ (j : Fin 4) x (l : Lc C), x < 2 ^ (S.ly.mi + 5) →
      stands val (layOf S) P (table val L (S.ly.mi + 5)) j x l = true →
      (∀ t ∈ l.map φ, addr S.ly (placement P s) t.1 < 2 ^ S.ly.mu) ∧
        ∀ y, S.Ms S.ty j x y = Placement.at' S.ly (placement P s) (l.map φ) y := by
    intro j x l hx hs
    simp only [stands, Bool.and_eq_true] at hs
    refine ⟨fun t ht => ?_, fun y => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact of_decide_eq_true (List.all_eq_true.1 hs.1 _ (List.mem_map.2 ⟨u, hu, rfl⟩))
    · rw [hty, hMs, mats_eq φ hmul val hval L _ j hx, at_eq, same_tot φ hadd hs.2]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hbad⟩, hpend⟩, hp⟩, hg⟩, hl⟩, hu⟩, hn⟩, hsl⟩, ha⟩, hb⟩ := h
  have pl : ∀ r ∈ s.plain, let x := P.row.getD r.1 0
      x < 2 ^ S.ly.m ∧ x.testBit 4 = false ∧ _ ∧ _ ∧ _ := fun r hr => by
    have := hp r hr
    simp only [plainOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, st 0 _ _ this.1.1.1.1 this.1.1.2,
      st 1 _ _ this.1.1.1.1 this.1.2, st 2 _ _ this.1.1.1.1 this.2⟩
  have gr : ∀ g ∈ s.grp, let n := P.group.getD g.1 0
      g.2.1.length ≤ 16 ∧ n < 2 ^ S.ly.mi ∧ ∀ r : Fin 16, _ ∧ _ ∧ _ := fun g hg' => by
    have := hg g hg'
    simp only [groupOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
    refine ⟨this.1.1, this.1.2, fun r => ?_⟩
    have hx : r + 16 + 32 * P.group.getD g.1 0 < 2 ^ (S.ly.mi + 5) := by
      have h16 := r.2
      have hn' : P.group.getD g.1 0 < 2 ^ S.ly.mi := this.1.2
      rw [pow_add]; omega
    have t := this.2 r r.2
    exact ⟨st 0 _ _ hx t.1.1, st 1 _ _ hx t.1.2, st 2 _ _ hx t.2⟩
  have li : ∀ r ∈ s.lin, let x := P.lin.getD r.1 0
      x < 2 ^ S.ly.m ∧ _ := fun r hr => by
    have := hl r hr
    simp only [linOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, st 3 _ _ this.1 this.2⟩
  have pad : ∀ (l : List (Lc C × Lc C)) (i : ℕ),
      (l.map fun p => (p.1.map φ, p.2.map φ)).getD i ([], []) =
        ((l.getD i ([], [])).1.map φ, (l.getD i ([], [])).2.map φ) := fun l i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? <;> rfl
  have rhs : ∀ (r : Fin 16) (c : Lc C), (if r = 0 then c.map φ else []) =
      Lc.map φ (if (r : ℕ) = 0 then c else []) := fun r c => by
    by_cases h0 : r = 0
    · simp [h0]
    · rw [if_neg h0, if_neg (fun h : (r : ℕ) = 0 => h0 (Fin.ext h))]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨hn, hsl⟩, ?_⟩, ⟨⟨hbad, by simp [Sh.map, hpend]⟩, ?_, ?_, ?_, ?_, ha⟩, h1, h2⟩
  · intro l hl'
    simp only [recorded, Sh.map, List.mem_append, List.mem_flatMap, List.mem_map, List.map_map] at hl'
    rcases hl' with (⟨_, ⟨r, hr, rfl⟩, hl'⟩ | ⟨_, ⟨g, hg', rfl⟩, r, _, hl'⟩) | ⟨r, hr, rfl⟩
    · obtain ⟨_, _, a, b, c⟩ := pl r hr
      simp only [Function.comp, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      exacts [a.1, b.1, c.1]
    · obtain ⟨a, b, c⟩ := (gr g hg').2.2 r
      simp only [Function.comp, pad, rhs, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      exacts [a.1, b.1, c.1]
    · exact (li r hr).2.1
  · intro i hi
    have hi' : i < s.plain.length := by simpa [recorded, Sh.map] using hi
    obtain ⟨x, b4, a, b, c⟩ := pl _ (List.getElem_mem hi')
    have e : (placement P s).row i = P.row.getD s.plain[i].1 0 := by simp [placement, hi']
    rw [e]
    refine ⟨x, b4, fun y => ?_⟩
    simp only [recorded, Sh.map, List.getElem_map]
    exact ⟨a.2 y, b.2 y, c.2 y⟩
  · intro i hi
    have hi' : i < s.grp.length := by simpa [recorded, Sh.map] using hi
    obtain ⟨_, n, t⟩ := gr _ (List.getElem_mem hi')
    have e : (placement P s).group i = P.group.getD s.grp[i].1 0 := by simp [placement, hi']
    rw [e]
    refine ⟨n, fun r y => ?_⟩
    have g : (recorded (s.map φ)).groups[i] r = (((s.grp[i].2.1.getD r ([], [])).1.map φ,
        (s.grp[i].2.1.getD r ([], [])).2.map φ, Lc.map φ (if (r : ℕ) = 0 then s.grp[i].2.2 else []))) := by
      rw [← rhs]
      exact (congrFun (List.getElem_map _) r).trans (by simp only [Sh.map, List.getElem_map, pad])
    rw [g]
    exact ⟨(t r).1.2 y, (t r).2.1.2 y, (t r).2.2.2 y⟩
  · intro i hi
    have hi' : i < s.lin.length := by simpa [recorded, Sh.map] using hi
    obtain ⟨x, a⟩ := li _ (List.getElem_mem hi')
    have e : (placement P s).lin i = P.lin.getD s.lin[i].1 0 := by simp [placement, hi']
    rw [e]
    refine ⟨x, fun y => ?_⟩
    simp only [recorded, Sh.map, List.getElem_map]
    exact a.2 y
  · intro u hu'
    have := hu u hu'
    simp only [unitOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.2, fun _ => this.1.2, fun _ => rfl⟩
  · intro n hn'
    have := hb n (List.mem_range.2 hn')
    simp only [andOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · exact fun r hr => List.mem_map_of_mem hr
  · intro r hr
    refine ⟨?_, List.mem_map.2 ⟨r, hr, rfl⟩⟩
    obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hr
    simpa using (gr g hg').1
  · exact fun r hr => List.mem_map_of_mem hr
  · exact fun u hu' => ⟨hu', rfl⟩

theorem lays_pins : LaysStmt := ⟨by decide, fun _ _ _ => rfl⟩

theorem read_formed {bytes : List UInt8} {L : Terms} (h : read bytes = some L) : L.formed = true := by
  unfold read at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split_ifs at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact (Bool.and_eq_true _ _ ▸ hc).2
  · cases h

theorem inside : InsideStmt := by
  intro bytes L ty h e he
  have hf := read_formed h
  simp only [Terms.formed, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at hf
  obtain ⟨⟨⟨_, hd⟩, hp⟩, ht⟩ := hf
  simp only [Terms.entries, Terms.block, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq] at he
  obtain ⟨t, ⟨htm, rfl⟩, i, hi, _, ⟨x, hx, rfl⟩, rfl⟩ := he
  have h1 := ht t htm
  split at h1
  · rename_i d p ed ep
    have e : L.template t = p := by simp [Terms.template, Array.getD_eq_getD_getElem?, ep]
    rw [e] at hx
    have h2 := hp p (Array.mem_of_getElem? ep) x hx
    have h3 := hd d (Array.mem_of_getElem? ed)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨rb, _⟩, hr⟩, hc⟩ := h1
    have ir : t.r0 + t.sr * i + 1 ≤ 2 ^ (d.2.1 - d.2.2) :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt hr
    have ic : t.c0 + t.sc * i + 1 ≤ 2 ^ (d.1 - 6) :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt hc
    refine ⟨d, ed, ?_, ?_, ?_, h3.2, h3.1.1.2⟩ <;> simp only [Terms.moved, e]
    · omega
    · have : 2 ^ d.2.1 = 2 ^ p.1 * 2 ^ (d.2.1 - d.2.2) := by rw [← pow_add]; congr 1; omega
      have := Nat.mul_le_mul_left (2 ^ p.1) ir
      have := h2.1.2
      rw [mul_add_one] at *; omega
    · have : 2 ^ d.1 = 64 * 2 ^ (d.1 - 6) := by
        rw [show 64 = 2 ^ 6 from rfl, ← pow_add]; congr 1; omega
      omega
  · cases h1

theorem tie_sound : TieStmt := by
  intro byte bytes P s h
  unfold tie at h
  split at h
  · rename_i ly L hl hr
    have mem : (byte, ly) ∈ lays := by
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 hl
      rw [e]; simp
    refine ⟨L, hr, ?_, fun p hp hb gm st => ?_⟩
    · rw [lays_pins.2 0 (mats L) []] at mem
      obtain ⟨p, hp, e⟩ := List.mem_map.1 mem
      exact ⟨p, hp, congrArg Prod.fst e⟩
    · have mem' : (byte, layOf (p.sys gm (mats L) st)) ∈ lays := by
        rw [lays_pins.2 gm (mats L) st]; exact List.mem_map.2 ⟨p, hp, by rw [hb]⟩
      have e : ly = layOf (p.sys gm (mats L) st) :=
        congrArg Prod.snd (List.inj_on_of_nodup_map lays_pins.1 mem mem' rfl)
      have := check_sound Q valQ emb (p.sys gm (mats L) st) L P s emb_add emb_mul
        (fun _ => emb_of4 _ _ _ _) rfl rfl (e ▸ h)
      exact ⟨this.1, this.2.1⟩
  · cases h

end Aggregate.Iop.Fidelity.Tie
