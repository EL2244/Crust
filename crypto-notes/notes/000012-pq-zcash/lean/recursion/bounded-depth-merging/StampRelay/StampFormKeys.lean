import StampRelay.StampWords
/-! mem v = the bundles a stamp was proved on, cl k = words of bundle k,
    L = live forms (template now ++ template at the tip). A key names a FORM. -/
namespace LedgerRules.Relay.StayingRule
variable {α : Type} (mem : α → List Nat) (cl : Nat → Nat)
def cs (k : List Nat) : Nat := (k.map cl).sum
def nw (v : α) : Nat := (mem v).length
def okShape (L : List Nat) (anc : Item α → Bool) (x : Item α) : Bool := anc x && (x.keys.all L.contains || decide (cs cl (mem x.val) ≤ 2 * cs cl (x.keys.filter L.contains)))
def stayPool (la : Item α → Nat) (L : List Nat) (anc : Item α → Bool) (p : Pool α) : Pool α := stay (nw mem) L.contains (okShape mem cl L anc) la p
def resc (low : Item α → Bool) (x : Item α) : Nat := if x.u < nw mem x.val then 2 * x.u - 3 else score x.u (low x)
def G (L : List Nat) (x : Item α) : Prop := x.keys.Nodup ∧ (∀ k ∈ x.keys, k ∈ L) ∧ (x.u = x.keys.length ∧ x.w = x.u ∧ 2 ≤ x.u ∧ x.u ≤ nw mem x.val ∧ nw mem x.val ≤ 2 * x.u) ∧
  cs cl (mem x.val) ≤ 2 * cs cl x.keys ∧ (x.u < nw mem x.val → x.aged = true ∧ x.fee = 2 * x.u - 3)
def Form (L : List Nat) (x : Item α) : Prop := G mem cl L x ∧ x.aged = false ∧ x.fee + 1 ≤ 2 * x.u ∧ mem x.val = x.keys
instance (L x) : Decidable (G mem cl L x) := by unfold G; infer_instance
instance (L x) : Decidable (Form mem cl L x) := by unfold Form; infer_instance
def guardStay (p : Pool α) (x : Item α) : Bool := p.l.all fun y => !(y.aged && clash x y) || y.keys.all x.keys.contains || decide ((nw mem y.val).log2 + 1 < x.c top)
def enter (L : List Nat) (h : Nat) (p : Pool α) (x : Item α) := offerG (fun p x => decide (Form mem cl L x) && guardStay mem p x) h p x
def Good (L : List Nat) (p : Pool α) : Prop := Inv top p ∧ p.floor = 1 ∧ L.length ≤ 1000 ∧ ∀ x ∈ p.l, G mem cl L x
inductive Ev (α : Type) | off (h : Nat) (x : Item α) | ex (L : List Nat) (anc : Item α → Bool) | tp (L : List Nat) (anc low : Item α → Bool)
def step (la : Item α → Nat) (s : List Nat × Pool α) : Ev α → List Nat × Pool α
  | .off h x => match enter mem cl s.1 h s.2 x with | .ok r => (s.1, r.1) | .error _ => s
  | .ex L anc => (L, stayPool mem cl la L anc s.2)
  | .tp L anc low => (L, age (stayPool mem cl la L anc s.2) (fun _ => true) (resc mem low))
def Small : Ev α → Prop | .off .. => True | .ex L _ => L.length ≤ 1000 | .tp L .. => L.length ≤ 1000
variable {mem cl} {la : Item α → Nat} {L : List Nat}
/-- Two block templates, each with a budget of 500, name at most 1,000 versions of transactions. -/
theorem live_le {β σ} {st : σ → Item β → Option σ} (a b : List (Item β)) (s s') (f : Item β → Nat) (q : Nat → Bool) (t : ∀ x ∈ a ++ b, 1 ≤ x.t) :
    (((tmpl st 500 s a).map f ++ (tmpl st 500 s' b).map f).filter q).length ≤ 1000 := by
  have k : ∀ l : List (Item β), (∀ x ∈ l, 1 ≤ x.t) → l.length ≤ tw l := fun l h => by
    induction l with
    | nil => simp
    | cons y r ih => have := h y (by simp); have := ih fun z m => h z (List.mem_cons_of_mem _ m); rw [tw_cons, List.length_cons]; omega
  have A := tmpl_ok (step := st) a 500 s; have B := tmpl_ok (step := st) b 500 s'
  have := k _ fun x m => t x (List.mem_append_left _ (A.2.1.subset m)); have := k _ fun x m => t x (List.mem_append_right _ (B.2.1.subset m))
  have := List.length_filter_le q ((tmpl st 500 s a).map f ++ (tmpl st 500 s' b).map f)
  simp only [List.length_append, List.length_map] at this; omega
theorem nd_le : ∀ {a L : List Nat}, a.Nodup → (∀ k ∈ a, k ∈ L) → a.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | k :: t, L, n, s => by
    have m : k ∈ L := s k (by simp); have n := List.nodup_cons.1 n
    have := nd_le (L := L.erase k) n.2 fun j mj => (List.mem_erase_of_ne fun e : j = k => n.1 (e ▸ mj)).2 (s j (List.mem_cons_of_mem _ mj))
    rw [List.length_erase_of_mem m] at this; have := List.length_pos_of_mem m; rw [List.length_cons]; omega
theorem flat (l : List (Item α)) (d : l.Pairwise fun a b => clash a b = false) (g : ∀ x ∈ l, G mem cl L x) : (l.flatMap (·.keys)).Nodup ∧ (l.flatMap (·.keys)).length = size l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have c := List.pairwise_cons.1 d; have i := ih c.2 fun y m => g y (List.mem_cons_of_mem _ m); have gx := g x (by simp)
    rw [List.flatMap_cons, List.length_append, size_cons, i.2, gx.2.2.1.1]
    refine ⟨List.nodup_append.2 ⟨gx.1, i.1, fun a ma b mb e => ?_⟩, rfl⟩
    obtain ⟨y, my, k⟩ := List.mem_flatMap.1 mb; exact (clash_iff _ _).1 (c.1 y my) b k (e ▸ ma)
theorem room {p : Pool α} {x} (g : Good mem cl L p) (gx : G mem cl L x) : x.u + size (p.l.filter (!clash x ·)) ≤ 1000 := by
  have a : ∀ y ∈ x :: p.l.filter (!clash x ·), G mem cl L y := fun y m => by
    rcases List.mem_cons.1 m with rfl | m; exact gx; exact g.2.2.2 y (List.mem_filter.1 m).1
  have f := flat _ (List.pairwise_cons.2 ⟨fun y m => by simpa using (List.mem_filter.1 m).2, g.1.dis.filter _⟩) a
  have := nd_le (L := L) f.1 fun k m => by obtain ⟨y, my, mk⟩ := List.mem_flatMap.1 m; exact (a y my).2.1 k mk
  rw [f.2, size_cons] at this; have := g.2.2.1; omega
theorem fresh {x : Item α} (f : Form mem cl L x) : Fresh x ∨ x.aged = true := by
  cases a : x.aged; · exact .inl ⟨a, f.1.2.2.1.2.1.symm, by have := f.1.2.2.1.2.1; have := f.2.2.1; omega⟩
  exact .inr rfl
theorem ent {h} {p : Pool α} {x r} (o : enter mem cl L h p x = .ok r) : offer top h p x = .ok (r.1, r.2) ∧ Form mem cl L x ∧ guardStay mem p x = true := by
  have := g_ok.1 r o; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
theorem split2 (x : Item α) (l : List (Item α)) : size l = size (l.filter (x.c top ≤ ·.c top)) + size (l.filter (·.c top < x.c top)) :=
  size_split _ _ (fun y => by by_cases h : x.c top ≤ y.c top <;> simp [h] <;> omega) l
/-- no stamp is evicted for room: only rivals leave, all others stay -/
theorem no_evict {h} {p : Pool α} {x r} (g : Good mem cl L p) (o : enter mem cl L h p x = .ok r) :
    r.2 = p.l.filter (clash x) ∧ Good mem cl L r.1 ∧ x ∈ r.1.l ∧ ∀ y ∈ p.l, y ∈ r.1.l ∨ clash x y = true := by
  obtain ⟨o, f, _⟩ := ent o
  have s := (same g.1 (fresh f) o).1; obtain ⟨a, k, e, A⟩ := offer_ok o; rw [s] at A
  have z : e = [] := by
    cases e with
    | nil => rfl
    | cons y t =>
      have := A.room.2 y (by simp); have := room g f.1; have q := split2 x (p.l.filter (!clash x ·))
      rw [← A.ea, ← A.b, size_app, size_cons] at q; have U : top.cap = 1000 := rfl; omega
  subst z
  refine ⟨by simpa using A.eo, ⟨A.inv g.1, by have := A.fl; simp [g.2.1] at this; exact this, g.2.2.1, fun y m => ?_⟩, by rw [A.l]; simp, fun y m => ?_⟩
  · rw [A.l] at m
    rcases List.mem_append.1 m with m | m
    · exact g.2.2.2 y (A.ma y m).1
    rcases List.mem_cons.1 m with rfl | m
    · exact f.1
    · exact g.2.2.2 y (A.mb y (by simp [m])).1
  · cases c : clash x y; rotate_left; · exact .inr rfl
    left; rw [A.l]; have b := A.b; rw [List.append_nil] at b
    by_cases q : x.c top ≤ y.c top
    · rw [A.ea]; simp [m, c, q]
    · rw [b]; simp [m, c]; omega
/-- and none is refused for room -/
theorem not_full {h} {p : Pool α} {x} (g : Good mem cl L p) (f : Form mem cl L x) : offer top h p x ≠ .error .full := fun o => by
  rw [offer_def] at o; dsimp only at o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; rotate_left; · cases o
  rename_i h1 h2 h3 h4 h5
  simp only [not_or] at h1 h2 h4
  have e : pad p x = x := by
    cases n : p.l.filter (clash (pad p x)) with
    | nil => have n : p.l.filter (clash x) = [] := n
             simp [pad, n]
    | cons y t =>
      have my : y ∈ p.l.filter (clash (pad p x)) := by rw [n]; simp
      have c : ¬ (pad p x).c top ≤ y.c top := fun c => h4.2.2.1 (List.any_eq_true.2 ⟨y, my, decide_eq_true c⟩)
      have := (g.1.wf y (List.mem_filter.1 my).1).2.2.2.2
      rcases fresh f with q | q
      · have d : 1 ≤ topCls x.fee (max x.w (wt (p.l.filter (clash x)))) := by
          have : (pad p x).c top = topCls x.fee (max x.w (wt (p.l.filter (clash x)))) := by simp [Item.c, pad, q.1, top]
          omega
        have d := cls_pos d; have := q.2.2; have := q.2.1
        have s := size_wt (l := p.l.filter (clash x)) fun y m => (g.1.wf y (List.mem_filter.1 m).1).2.2.2.1.2.1
        unfold pad; rw [Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]
      · have : (pad p x).c top = 1 := by simp [Item.c, pad, q]
        omega
  rw [e] at h3 h5; have := room g f.1; have := split2 x (p.l.filter (!clash x ·)); have := g.2.1
  have U : top.cap = 1000 ∧ top.blk = 1000 ∧ top.U = 500 ∧ top.W = 500 := ⟨rfl, rfl, rfl, rfl⟩
  rw [U.2.1] at h5; have := h1.2.2.2.2.2; have := h2.1; omega
theorem shape {p : Pool α} (g : Good mem cl L p) : Shape (nw mem) p.l := fun x m => by have := (g.2.2.2 x m).2.2.1; omega
theorem good_stay {L' anc} {p : Pool α} (g : Good mem cl L p) (s : L'.length ≤ 1000) : Good mem cl L' (stayPool mem cl la L' anc p) := by
  refine ⟨(stay_inv g.1 (shape g)).1, rfl, s, fun y m => ?_⟩
  rcases List.mem_append.1 m with m | m
  · have m := List.mem_filter.1 m; have a := g.2.2.2 y m.1; have w := m.2
    simp only [whole, Bool.and_eq_true, List.all_eq_true] at w
    exact ⟨a.1, fun k mk => by simpa using w.2 k mk, a.2.2⟩
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m; have mx := List.mem_filter.1 mx; have a := g.2.2.2 x mx.1; have k := keeps_spec mx.2
    have b : sz L'.contains x ≤ x.keys.length := List.length_filter_le _ _
    have o := mx.2; simp only [keeps, okShape, k.1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at o
    have := a.2.2.1
    exact ⟨a.1.sublist List.filter_sublist, fun j mj => by simpa using (List.mem_filter.1 mj).2, ⟨rfl, rfl, k.2.1, by show sz L'.contains x ≤ nw mem x.val; omega, k.2.2.1⟩, o.1.1.2, fun _ => ⟨rfl, rfl⟩⟩
theorem good_age {low} {p : Pool α} (g : Good mem cl L p) : Good mem cl L (age p (fun _ => true) (resc mem low)) := by
  refine ⟨inv_age g.1 rfl _ _, rfl, g.2.2.1, fun y m => ?_⟩
  obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m; have a := g.2.2.2 x (List.mem_filter.1 mx).1
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun c => ⟨rfl, ite_eq_left c⟩⟩
theorem good_step {s : List Nat × Pool α} (g : Good mem cl s.1 s.2) (e) (z : Small e) : Good mem cl (step mem cl la s e).1 (step mem cl la s e).2 := by
  cases e with
  | off h x =>
    simp only [step]; split
    · rename_i r o; exact (no_evict g o).2.1
    · exact g
  | ex L anc => exact good_stay g z
  | tp L anc low => exact good_age (good_stay g z)
/-- along any run from the empty pool -/
theorem good_run (es : List (Ev α)) (z : ∀ e ∈ es, Small e) : ∀ s : List Nat × Pool α, Good mem cl s.1 s.2 → Good mem cl (es.foldl (step mem cl la) s).1 (es.foldl (step mem cl la) s).2 := by
  induction es with
  | nil => exact fun _ g => g
  | cons e t ih => exact fun s g => ih (fun y m => z y (List.mem_cons_of_mem _ m)) _ (good_step g e (z e (by simp)))
theorem good_nil : Good mem cl [] ({} : Pool α) := ⟨inv_empty, rfl, by simp, by simp⟩
/-- bounds on bytes, bundles and words -/
theorem memStay {p : Pool α} (g : Good mem cl L p) : (p.l.map (·.bytes)).sum ≤ 64000000 ∧ (p.l.map fun x => nw mem x.val).sum ≤ 2000 ∧
    sm (fun x => cs cl (mem x.val)) p.l ≤ 2 * sm (fun x => cs cl x.keys) p.l := by
  refine ⟨(stay_mem g.1 (shape g)).1, (stay_mem g.1 (shape g)).2, ?_⟩
  have h := g.2.2.2; generalize p.l = l at h
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih => have := (h x (by simp)).2.2.2.1; have := ih fun y m => h y (List.mem_cons_of_mem _ m); rw [sm_cons, sm_cons]; omega
/-- a fresh cut on the live list enters, if its bytes fit and it lives three more blocks; no premise on room -/
theorem cut_enters {h} {p : Pool α} {x y : Item α} (g : Good mem cl L p) (m : y ∈ p.l) (t : y.u < nw mem y.val)
    (fx : x.aged = false ∧ x.keys = y.keys ∧ mem x.val = y.keys ∧ x.u = y.u ∧ x.w = y.u ∧ (∃ low, x.fee = score y.u low) ∧ x.bytes ≤ 64000 * y.u ∧ h + 3 ≤ x.last) :
    ∃ r, enter mem cl L h p x = .ok r ∧ x ∈ r.1.l := by
  have a := g.2.2.2 y m; obtain ⟨f1, f2, f3, f4, f5, ⟨low, f6⟩, f7, f8⟩ := fx; have b := a.2.2.1
  have sc : 2 * y.u ≤ x.fee + 2 ∧ x.fee + 1 ≤ 2 * y.u := by rw [f6]; unfold score; cases low <;> simp <;> omega
  have n : nw mem x.val = y.u := by unfold nw; rw [f3, b.1]
  have F : Form mem cl L x := ⟨⟨f2 ▸ a.1, f2 ▸ a.2.1, ⟨by rw [f2]; omega, by omega, by omega, by omega, by omega⟩, by rw [f2, f3]; omega, fun c => by omega⟩,
    f1, by omega, by rw [f3, f2]⟩
  have u : guardStay mem p x = true := List.all_eq_true.2 fun z mz => by
    by_cases e : y = z
    · subst e
      have : y.keys.all x.keys.contains = true := List.all_eq_true.2 fun a ma => by simpa [f2] using ma
      simp only [this, Bool.or_true, Bool.true_or]
    · have := clash_mono (x' := x) (y' := z) (apart g.1.dis m mz e) (fun a h => f2 ▸ h) (List.Subset.refl _)
      simp [this]
  unfold enter offerG; rw [ite_eq_left (by simp [F, u])]
  refine (aged_replaced (s := y.u) g.1 m ⟨(a.2.2.2.2 t).1, rfl, b.2.1, (a.2.2.2.2 t).2, b.2.2.1, fun e => by rw [e] at b; simp at b; omega⟩ ⟨f1, f4, f5, sc.1, f7, f8⟩ (by simp [f2])).resolve_left (not_full g F)
/-- leaving at an offer: a fresh rival, no smaller than the live list, that covers it or passes n's power of two (so it has more than n members) -/
theorem leave_off {h} {p : Pool α} {x r y} (g : Good mem cl L p) (o : enter mem cl L h p x = .ok r) (m : y ∈ p.l) :
    y ∈ r.1.l ∨ x.aged = false ∧ y.u ≤ x.u ∧ ((∀ k ∈ y.keys, k ∈ x.keys) ∨ (nw mem y.val).log2 + 1 < x.c top ∧ nw mem y.val < x.u) := by
  refine ((no_evict g o).2.2.2 y m).imp_right fun c => ?_
  obtain ⟨o, f, u⟩ := ent o; have a := g.2.2.2 y m; have q := (held_offer g.1 (fresh f) o m).1 c; have b := a.2.2.1; have fb := f.1.2.2.1
  have big : (nw mem y.val).log2 + 1 < x.c top → nw mem y.val < x.u := fun k => by
    have e : x.c top = topCls x.fee x.u := by simp [Item.c, q.1, top, fb.2.1]
    have : x.c top ≤ x.u.log2 + 1 := by rw [e]; unfold topCls; split <;> omega
    have := (Nat.le_log2 (n := x.u) (k := (nw mem y.val).log2 + 1) (by omega)).1 (by omega); have := Nat.lt_log2_self (n := nw mem y.val); omega
  refine ⟨q.1, by omega, ?_⟩
  cases ag : y.aged
  · have k := (paid o).2 y m c; rw [(same g.1 (fresh f) o).1] at k
    have n : nw mem y.val = y.u := by have := fun t => (a.2.2.2.2 t).1; rw [ag] at this; have : ¬ y.u < nw mem y.val := fun t => nomatch this t
                                      omega
    have w := (g.1.wf y m).2.2.2.2
    have e : y.c top = topCls y.fee y.u := by simp [Item.c, ag, top, b.2.1]
    have : y.c top = y.u.log2 + 1 := by rw [e] at w ⊢; unfold topCls at w ⊢; split <;> simp_all
    exact .inr ⟨by rw [n]; omega, big (by rw [n]; omega)⟩
  · have := List.all_eq_true.1 u y m
    simp only [ag, c, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact this.imp (fun t k mk => by simpa using t k mk) fun t => ⟨t, big t⟩
/-- leaving when a member leaves or at a tip: the anchor, half of the bundles, half of the WORDS, or a small n -/
theorem leave_ex {L' anc} {p : Pool α} {y} (m : y ∈ p.l) (b : y.bytes ≤ 128000 ∧ 3 ≤ nw mem y.val ∨ y.bytes ≤ 192000 ∧ 5 ≤ nw mem y.val) :
    y ∈ (stayPool mem cl la L' anc p).l ∨ thin L'.contains la y ∈ (stayPool mem cl la L' anc p).l ∨ anc y = false ∨
    2 * sz L'.contains y < nw mem y.val ∨ 2 * cs cl (y.keys.filter L'.contains) < cs cl (mem y.val) := by
  cases o : anc y; · simp
  cases a : y.keys.all L'.contains; rotate_left
  · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨m, by simp only [whole, okShape, o, a]; rfl⟩))
  by_cases c : 2 * sz L'.contains y < nw mem y.val; · simp [c]
  by_cases d : 2 * cs cl (y.keys.filter L'.contains) < cs cl (mem y.val); · simp [d]
  exact .inr (.inl (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨m, by
    simp only [keeps, okShape, o, a, Bool.false_or, Bool.true_and, Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega⟩))))
/-- a change of L that drops no held member and no anchor changes nothing -/
def quiet (p : Pool α) (L : List Nat) (anc : Item α → Bool) : Bool := p.l.all fun x => anc x && x.keys.all L.contains
theorem stay_quiet {L' anc} {p : Pool α} (q : quiet p L' anc = true) : (stayPool mem cl la L' anc p).l = p.l := by
  have q := fun x m => Bool.and_eq_true_iff.1 (List.all_eq_true.1 q x m)
  simp only [stayPool, stay]
  rw [List.filter_eq_self.2 fun x m => by simp only [whole, okShape, (q x m).1, (q x m).2]; rfl, List.filter_eq_nil_iff.2 fun x m => by simp only [keeps, (q x m).2]; simp]; simp
/-- (units admitted in class d, events that touch a held stamp, tips included) -/
def cnt (mem : α → List Nat) (cl : Nat → Nat) (la : Item α → Nat) (d : Nat) : List Nat × Pool α → List (Ev α) → Nat × Nat
  | _, [] => (0, 0)
  | s, e :: t => let z := cnt mem cl la d (step mem cl la s e) t
    match e with
    | .off h x => match enter mem cl s.1 h s.2 x with | .ok _ => ((if x.c top = d then x.u else 0) + z.1, z.2) | .error _ => z
    | .ex L anc => (z.1, z.2 + if quiet s.2 L anc then 0 else 1)
    | .tp .. => (z.1, z.2 + 1)
theorem workStay {d} (d1 : 1 ≤ d) (es : List (Ev α)) (z : ∀ e ∈ es, Small e) : ∀ s : List Nat × Pool α, Good mem cl s.1 s.2 →
    (cnt mem cl la d s es).1 + hi top d s.2.l ≤ 1000 * ((cnt mem cl la d s es).2 + 1) := by
  have U : top.cap = 1000 := rfl
  induction es with
  | nil => intro s g; have := hi_le (P := top) d s.2.l; have := g.1.cap; simp [cnt]; omega
  | cons e t ih =>
    intro s g; have j := ih (fun y m => z y (List.mem_cons_of_mem _ m)) _ (good_step (la := la) g e (z e (by simp)))
    have := hi_le (P := top) d s.2.l; have := g.1.cap
    cases e with
    | off h x =>
      simp only [cnt, step] at j ⊢
      cases o : enter mem cl s.1 h s.2 x with
      | error _ => simp only [o] at j ⊢; exact j
      | ok r =>
        simp only [o] at j ⊢
        have n := (no_evict g o).2.1; obtain ⟨o, f, _⟩ := ent o
        obtain ⟨a, k, e, A⟩ := offer_ok o; rw [(same g.1 (fresh f) o).1] at A
        have := A.step g.1 (d := d) (by rw [n.2.1]; exact d1); omega
    | ex L anc =>
      simp only [cnt] at j ⊢
      cases q : quiet s.2 L anc
      · simp only [Bool.false_eq_true, ite_false]; omega
      · have e : (step mem cl la s (.ex L anc)).2.l = s.2.l := stay_quiet q
        rw [e] at j; simp only [ite_true]; omega
    | tp L anc low => simp only [cnt] at j ⊢; omega
/-- state by state, against the rule dropAll on the SAME live set that drops a stamp only on leaving the pool (tr_outbid) -/
theorem enters_dropAll {h L' anc} {p : Pool α} {x r} (g : Good mem cl L p) (s : L'.length ≤ 1000) (a : x.aged = false) (o : enter mem cl L' h (stayPool mem cl la L' anc p) x = .ok r) :
    ∃ r', offer top h (dropAll L'.contains (okShape mem cl L' anc) p) x = .ok r' := by
  obtain ⟨o, f, _⟩ := ent o
  obtain ⟨r', _, e, _⟩ := offer_thinned (good_stay (la := la) (anc := anc) g s).1 (fun y m => by obtain ⟨z, _, rfl⟩ := List.mem_map.1 m; rfl) ((fresh f).resolve_right (by simp [a])) o
  exact ⟨r', e⟩
/-! payments at 1,024 with the form test t <= 500 -/
def offerP (m lf h : Nat) (p : Pool α) (x : Item α) : Except No (Pool α × List (Item α)) := if x.t ≤ 500 then offer (pay' m lf) h p x else .error .form
theorem t_inv {m lf h} {p : Pool α} {x r} (I : Inv (pay' m lf) p) (t : ∀ y ∈ p.l, y.t ≤ 500) (o : offerP m lf h p x = .ok r) : Inv (pay' m lf) r.1 ∧ ∀ y ∈ r.1.l, y.t ≤ 500 := by
  unfold offerP at o; split at o; rotate_left; · cases o
  rename_i c; obtain ⟨a, k, e, A⟩ := offer_ok (p' := r.1) (out := r.2) o
  refine ⟨A.inv I, fun y my => ?_⟩; rw [A.l] at my
  rcases List.mem_append.1 my with q | q
  · exact t y (A.ma y q).1
  rcases List.mem_cons.1 q with rfl | q
  · exact c
  · exact t y (A.mb y (by simp [q])).1
theorem lead_all {m lf h} (l : List (Item α)) (z : h % 4 = 0) (t : ∀ y ∈ l, y.t ≤ 500) : ∀ x ∈ l, 64 < x.t → x.fee ≤ fees (plain (pay' m lf) (lead (pay' m lf) h l)) :=
  fun x hx w => (lead_wide l z).2.2 x hx w (t x hx)
theorem memo : tW 574 (574 * 2112) 0 0 = 320 ∧ tW 1024 (1024 * 2112) 0 0 = 570 ∧ tW 1024 (1024 * 288) 0 0 = 256 := by decide
/-! traces; val = the list proved on -/
def fr (k : List Nat) (b := 95000) : Item (List Nat) := { val := k, keys := k, fee := score k.length false, u := k.length, w := k.length, bytes := b, last := 50 }
def tn (k d : List Nat) : Item (List Nat) := { fr k with val := k ++ d, fee := 2 * k.length - 3, aged := true }
def go (cl : Nat → Nat) (es : List (Ev (List Nat))) : List (List Nat) := (es.foldl (step id cl (·.last)) ([], {})).2.l.map (·.keys)
def T (_ : Item (List Nat)) := true
def one (_ : Nat) := 1
def rg (a n : Nat) := List.range' a n
def Lo (x : Item (List Nat)) := x.bytes == 1
/-- nothing enters thin or with an untemplated member -/
theorem tr_thin : go one [.ex (rg 1 8) T, .off 0 (tn [1, 9] [20]), .off 0 (fr [1, 9]), .off 0 (tn [1, 2] [20]), .off 0 (tn [1, 2] [3]), .off 0 { tn [1, 2] [3] with aged := false }] = [] := by decide +kernel
theorem no_thin {h} {p : Pool α} {x r} (o : enter mem cl L h p x = .ok r) : x.aged = false ∧ mem x.val = x.keys ∧ (∀ k ∈ x.keys, k ∈ L) ∧ nw mem x.val ≤ 500 := by
  obtain ⟨o, f, _⟩ := ent o; refine ⟨f.2.1, f.2.2.2, f.1.2.1, ?_⟩
  obtain ⟨_, _, _, A⟩ := offer_ok o; have := A.wf.2.1; have := f.1.2.2.1.1; unfold nw; rw [f.2.2.2]; simp only [pad, top] at *; omega
/-- after one of 16 leaves, a rival of 16 or 31 that shares a member is refused; 32 passes, as for the whole stamp; a whole aged stamp is guarded too -/
theorem tr_leave : go one [.ex (rg 1 60) T, .off 0 (fr (rg 1 16)), .ex (rg 2 59) T, .off 0 (fr (rg 16 16)), .off 0 (fr (rg 16 31))] = [rg 2 15] ∧
    go one [.ex (rg 1 60) T, .off 0 (fr (rg 1 16)), .ex (rg 2 59) T, .off 0 (fr (rg 16 32))] = [rg 16 32] ∧
    go one [.ex (rg 1 60) T, .off 0 (fr (rg 1 16)), .tp (rg 1 60) T T, .off 0 (fr (rg 16 20))] = [rg 1 16] := by decide +kernel
/-- the cut on the live list enters; at a tip with 4 of 10 templated the stamp leaves and the cut on 4 enters. u is on payments -/
theorem tr_cut : go one [.ex (rg 1 10) T, .off 0 (fr (rg 1 10)), .ex (rg 1 9) T, .off 0 (fr (rg 1 4)), .off 0 (fr (rg 1 9).reverse)] = [(rg 1 9).reverse] ∧
    go one [.ex (rg 1 10) T, .off 0 (fr (rg 1 10)), .tp (rg 1 4) T T, .off 0 (fr (rg 1 4))] = [rg 1 4] ∧
    go (fun _ => 4) [.ex (rg 1 3) T, .off 0 (fr (rg 1 3)), .ex (rg 1 2) T, .tp (rg 1 2) T Lo, .off 0 (fr [2, 1])] = [[2, 1]] := by decide +kernel
/-- lifts and re-merges still relay once a tip, copies never; dead stays dead -/
theorem tr_lift : go one [.ex (rg 1 9) T, .off 0 (fr [1, 2, 3]), .tp (rg 1 9) T T, .off 0 (fr [3, 2, 1]), .off 0 (fr [2, 1, 3])] = [[3, 2, 1]] ∧
    go one [.ex (rg 1 9) T, .off 0 (fr [1, 2, 3]), .tp (rg 1 9) T Lo, .off 0 (fr [3, 2, 1])] = [[1, 2, 3]] ∧
    go one [.ex (rg 1 9) T, .off 0 (fr [1, 2, 3]), .ex (rg 2 8) T, .ex (rg 1 9) T] = [[2, 3]] := by decide +kernel
theorem tr_units : units 1 2000000 0 0 = 527 ∧ (offerP 1 162300 0 {} (it 1 527 527)).toBool = false ∧ (offerP 1 162300 0 {} (it 3 1024 256)).toBool = true := by decide +kernel
/-- by half, with n = 2 at once: one member with over half of the words voids the stamp by leaving; at 155 KB n = 3 goes at once and n = 4 AT half -/
theorem tr_words : go (fun k => if k = 1 then 10 else 1) [.ex (rg 1 10) T, .off 0 (fr (rg 1 10)), .ex (rg 2 9) T] = [] ∧
    go one [.ex (rg 1 4) T, .off 0 (fr (rg 1 3) 155000), .ex (rg 2 3) T] = [] ∧ go one [.ex (rg 1 4) T, .off 0 (fr (rg 1 4) 155000), .ex (rg 3 2) T] = [] := by decide +kernel
/-- two thinned stamps (7 words, 4 live) fall to a rival of 8 that shares one member with each; two whole stamps of 7 do not. For one stamp at a time see leave_off -/
theorem tr_two : go one [.ex (rg 1 30) T, .off 0 (fr (rg 1 7)), .off 0 (fr (rg 8 7)), .ex (rg 4 8 ++ rg 15 9) T, .off 0 (fr ([7, 8] ++ rg 15 6))] = [[7, 8] ++ rg 15 6] ∧
    go one [.ex (rg 1 30) T, .off 0 (fr (rg 1 7)), .off 0 (fr (rg 8 7)), .off 0 (fr ([7, 8] ++ rg 15 6))] = [rg 1 7, rg 8 7] := by decide +kernel
def pm (k w fee : Nat) : Item Nat := { val := 0, keys := [k], fee := fee, u := w, w := w, bytes := 1, last := 50 }
def tk (xs : List (Item Nat)) : List Nat := (tmpl (fun _ _ => some ()) 8 () (xs.foldl (fun p x => match offer (pay' 1) 0 p x with | .ok r => r.1 | .error _ => p) {}).l).map (·.keys.headD 0)
/-- what enters here need not enter under dropAll. Block of 8, all forms younger than the tip: ONE dearer item outbids members that stay pooled. Under dropAll the stamp stays whole and refuses the cut; here it thins (1 unit) or is void (3 units) with no member leaving the pool -/
theorem tr_outbid : let a := (rg 1 8).map (pm · 1 1)
    go one [.ex (tk a) T, .off 0 (fr (rg 5 4)), .ex (tk (a ++ [pm 9 1 2])) T, .off 0 (fr [7, 6, 5])] = [[7, 6, 5]] ∧ (run top ⟨[st (rg 5 4)], 1⟩ [st [7, 6, 5]]).1 = [false] ∧
    go one [.ex (tk a) T, .off 0 (fr (rg 5 4)), .ex (tk (a ++ [pm 9 3 6])) T] = [] := by decide +kernel
/-! sizes -/
#guard go one (.ex (rg 0 500) T :: (rg 0 500).map fun i => .off 0 (tn [i, 500 + i] [2000])) == []
#guard go one [.ex (rg 0 500) T, .off 0 (tn (rg 0 500) (rg 500 500)), .off 0 (tn (rg 0 301) (rg 500 301))] == []
#guard (go one [.ex (rg 0 1000) T, .off 0 (fr (rg 0 400)), .off 0 (fr (rg 500 300)), .off 0 (fr (rg 800 200)), .off 0 (fr (rg 402 98)), .ex (rg 1 999) T, .off 0 (fr [400, 401])]).map (·.length) == [300, 200, 98, 2, 399]
#guard go one [.ex (rg 0 500) T, .off 0 (fr (rg 0 256)), .ex (rg 1 499) T, .off 0 (fr (rg 244 256))] == [rg 1 255]
#guard go one [.ex (rg 0 200) T, .off 0 (fr (rg 0 64)), .ex (rg 1 199) T, .off 0 (fr (1 :: rg 100 63))] == [rg 1 63]
end LedgerRules.Relay.StayingRule
#print axioms LedgerRules.Relay.StayingRule.live_le
#print axioms LedgerRules.Relay.StayingRule.no_evict
#print axioms LedgerRules.Relay.StayingRule.not_full
#print axioms LedgerRules.Relay.StayingRule.no_thin
#print axioms LedgerRules.Relay.StayingRule.good_run
#print axioms LedgerRules.Relay.StayingRule.good_nil
#print axioms LedgerRules.Relay.StayingRule.memStay
#print axioms LedgerRules.Relay.StayingRule.cut_enters
#print axioms LedgerRules.Relay.StayingRule.leave_off
#print axioms LedgerRules.Relay.StayingRule.leave_ex
#print axioms LedgerRules.Relay.StayingRule.stay_quiet
#print axioms LedgerRules.Relay.StayingRule.workStay
#print axioms LedgerRules.Relay.StayingRule.enters_dropAll
#print axioms LedgerRules.Relay.StayingRule.t_inv
#print axioms LedgerRules.Relay.StayingRule.lead_all
#print axioms LedgerRules.Relay.StayingRule.memo
#print axioms LedgerRules.Relay.StayingRule.tr_thin
#print axioms LedgerRules.Relay.StayingRule.tr_leave
#print axioms LedgerRules.Relay.StayingRule.tr_cut
#print axioms LedgerRules.Relay.StayingRule.tr_lift
#print axioms LedgerRules.Relay.StayingRule.tr_units
#print axioms LedgerRules.Relay.StayingRule.tr_words
#print axioms LedgerRules.Relay.StayingRule.tr_two
#print axioms LedgerRules.Relay.StayingRule.tr_outbid
#print axioms LedgerRules.Relay.seven
#print axioms LedgerRules.Relay.share_fit
#print axioms LedgerRules.Relay.share_honest
