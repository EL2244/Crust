import Model.PF2.BlkDef
import Model.PF.Prod
/-! The strings of encrypted shares of responses under closed keys are uniform, and keys open in turn. -/
namespace E2E.PF2.Bk
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog

theorem zipWith_app {α β γ : Type} (f : α → β → γ) (a b : List β) (t : List α) :
    List.zipWith f t (a ++ b) = List.zipWith f (t.take a.length) a ++ List.zipWith f (t.drop a.length) b := by
  induction a generalizing t with
  | nil => simp
  | cons x a ih => cases t with
    | nil => simp
    | cons y t => simp [ih]
def xY (u : Bytes) (y : Y) : Y := fun i => Fin.ofNat 256 (u.getD i 0 ^^^ (y i).val)
theorem xY_val {u : Bytes} (hu : ∀ x ∈ u, x < 256) (y : Y) (i : Fin 64) : (xY u y i).val = u.getD i 0 ^^^ (y i).val := by
  have h1 : u.getD i 0 < 2 ^ 8 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : u[i.val]? with
    | none => decide
    | some x => exact hu x (List.mem_of_getElem? e)
  have h2 : (y i).val < 2 ^ 8 := (y i).isLt
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h1 h2)
theorem xor_one {u : Bytes} (hl : u.length ≤ 64) (hu : ∀ x ∈ u, x < 256) (F : Bytes → Rat) :
    (unifT Y).E (fun y => F (List.zipWith (· ^^^ ·) u (bytesOf y))) = (unifT Y).E fun y => F ((bytesOf y).take u.length) := by
  rw [← PF.unifT_inj (xY u) (fun a b e => funext fun i => Fin.ext ?_) fun y => F ((bytesOf y).take u.length)]
  · refine E_congr _ fun y => congrArg F (List.ext_getElem (by simp [bytesOf]) fun m h1 h2 => ?_)
    have hm : m < u.length := by simp at h1; omega
    have := xY_val hu y ⟨m, by omega⟩
    simp only [List.getElem_zipWith, List.getElem_take, bytesOf, List.getElem_map, List.getElem_finRange]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] at this
    exact this.symm
  · have := congrArg (fun z : Y => u.getD i 0 ^^^ (z i).val) e
    simp only [xY_val hu] at this
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
theorem xor_law (n : Nat) (t : Bytes) (hl : t.length ≤ 64 * n) (ht : ∀ x ∈ t, x < 256) (F : Bytes → Rat) :
    (iid (unifT Y) n).E (fun l => F (xorY t l)) = (iid (unifT Y) n).E fun l => F ((l.flatMap bytesOf).take t.length) := by
  induction n generalizing t F with
  | zero =>
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [iid, xorY]
  | succ n ih =>
    have b64 : ∀ y : Y, (bytesOf y).length = 64 := fun y => by simp [bytesOf]
    simp only [iid, E_bind, E_map, xorY, List.flatMap_cons, zipWith_app, List.take_append, b64]
    have e1 := fun y : Y => ih (t.drop 64) (by simp; omega) (fun x hx => ht x (List.mem_of_mem_drop hx))
      fun c => F (List.zipWith (· ^^^ ·) (t.take 64) (bytesOf y) ++ c)
    simp only [xorY, List.length_drop] at e1
    simp only [e1]
    rw [E_comm, E_comm (unifT Y)]
    refine E_congr _ fun l => (xor_one (u := t.take 64) (by simp; omega) (fun x hx => ht x (List.mem_of_mem_take hx))
      fun c => F (c ++ (l.flatMap bytesOf).take (t.length - 64))).trans (E_congr _ fun y => ?_)
    congr 2
    rw [List.length_take]
    by_cases h : 64 ≤ t.length
    · rw [Nat.min_eq_left h, List.take_of_length_le (by rw [b64]; omega), List.take_of_length_le (by rw [b64]; omega)]
    · rw [Nat.min_eq_right (by omega)]
theorem flat_len {α : Type} (g : α → Bytes) (c : Nat) (h : ∀ x, (g x).length = c) (l : List α) : (l.flatMap g).length = c * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ]; omega
theorem tab_len {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by unfold tab; simp
theorem plain_len (g : ChalIxIn) (i : Id) (j : Nat) (z) : (plain g i j z).length = 3104 := by
  unfold plain encRespText
  rw [List.length_append, flat_len _ 3 (fun _ => tab_len ..), tab_len, List.length_replicate]
theorem plain_lt (g : ChalIxIn) (i : Id) (j : Nat) (z) : ∀ x ∈ plain g i j z, x < 256 := by
  intro x hx
  unfold plain encRespText at hx
  rcases List.mem_append.1 hx with h | h
  · rw [(List.mem_replicate.1 h).2]; decide
  · obtain ⟨y, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
    exact Nat.mod_lt _ (by decide)
theorem plain_congr (g : ChalIxIn) (i : Id) (j : Nat) {z z' : Nat → Fq} (h : ∀ m, m < 1024 → z m = z' m) : plain g i j z = plain g i j z' := by
  unfold plain tab
  exact congrArg _ (List.map_congr_left fun m hm => by rw [h m (List.mem_range.1 hm)])

abbrev Kv := Id × List FP × List Y
def put (b p j : Nat) (t : PSt) (x : Kv) : PSt :=
  { ov := (tab 49 (encRespPt x.2.1)).zip x.2.2 ++ t.ov, vals := ((b, p, some (x.1, j)), x.2.2) :: t.vals,
    opened := ((b, p, some (x.1, j)), x.2.1) :: t.opened }
theorem put_ov (b p j : Nat) (ks : List Kv) (t : PSt) :
    (ks.foldl (put b p j) t).ov = (ks.reverse.flatMap fun x => (tab 49 (encRespPt x.2.1)).zip x.2.2) ++ t.ov := by
  induction ks generalizing t with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]; rfl
theorem put_keep (b p j : Nat) (ks : List Kv) (t : PSt) (y : Ix2) (h : ∀ x ∈ ks, y ≠ (b, p, some (x.1, j))) :
    look (ks.foldl (put b p j) t).vals y = look t.vals y ∧ look (ks.foldl (put b p j) t).opened y = look t.opened y := by
  induction ks generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    have := ih (put b p j t x) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have n := (h x List.mem_cons_self).symm
    rw [List.foldl_cons, this.1, this.2]
    simp only [put, look, n, if_false, and_self]
theorem run_openAll (n b p j : Nat) (l : List Id) (hl : l.Nodup) (hx : ∀ i, (b, p, some (i, j)) ∈ (pool n).ix) (t : PSt) (τ : Tb)
    (h : ∀ i ∈ l, look t.vals (b, p, some (i, j)) = none ∧ look t.opened (b, p, some (i, j)) = none) (g) :
    ((openAll b p j l).run (stI n) (t, τ)).E g = (drawKeys l).E fun ks => g (ks, (ks.foldl (put b p j) t, τ)) := by
  induction l generalizing t g with
  | nil => simp only [openAll, run, drawKeys, E_pure, List.foldl_nil]
  | cons i l ih =>
    have a := h i List.mem_cons_self
    obtain ⟨ni, nl⟩ := List.nodup_cons.1 hl
    simp only [openAll, openP, run, drawKeys, E_bind, E_map]
    rw [stI_opn n (t, τ) _ (hx i) a.1 a.2]
    refine E_congr _ fun v => E_congr _ fun x => ?_
    simp only [E_run_map, List.foldl_cons]
    refine ih nl (put b p j t (i, x, v)) (fun i' hi => ?_) _
    have c := h i' (List.mem_cons_of_mem _ hi)
    have d : ((b, p, some (i, j)) : Ix2) ≠ (b, p, some (i', j)) := fun e => ni (by cases e; exact hi)
    simp only [put, look, d, if_false]; exact c
theorem keys_len {l : List Id} {ks : List Kv} (h : (drawKeys l).Supp ks) : ∀ x ∈ ks, x.2.1.length = 10 := by
  induction l generalizing ks with
  | nil => rw [supp_pure h]; exact fun _ hx => nomatch hx
  | cons i l ih =>
    obtain ⟨v, _, h⟩ := supp_bind h
    obtain ⟨x, hx, h⟩ := supp_bind h
    obtain ⟨r, hr, rfl⟩ := supp_map h
    obtain ⟨y, _, rfl⟩ := supp_map hx
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact tab_len ..
    · exact ih hr z hz
theorem put_len {ks : List Kv} (h : ∀ x ∈ ks, x.2.1.length = 10) :
    ∀ e ∈ (ks.reverse.flatMap fun x => (tab 49 (encRespPt x.2.1)).zip x.2.2), e.1.length = 52 := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, _, e'⟩ := List.mem_map.1 (List.of_mem_zip (a := e.1) (b := e.2) he).1
  rw [← e']
  simp only [encRespPt, six, List.length_cons, List.length_append, List.length_nil]
  rw [flat_len _ 5 (fun _ => tab_len ..), h x (List.mem_reverse.1 hx)]

end E2E.PF2.Bk
