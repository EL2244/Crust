import Model.PB.Hist
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

variable {E : Env} {cap : Caps} {h h' : VH}

def passOf : VQ × VA → Option Nat
  | (.reply n _ _, .out (.pass ..)) => some n
  | _ => none
theorem passOf_some {x : VQ × VA} {n} : passOf x = some n ↔ ∃ i y o cs f, x = (.reply n i y, .out (.pass o cs f)) := by
  constructor
  · intro e
    unfold passOf at e
    split at e
    · cases e; exact ⟨_, _, _, _, _, rfl⟩
    · cases e
  · rintro ⟨i, y, o, cs, f, rfl⟩; rfl
noncomputable def sel (ps : List Par) (k : Kind) (x : VQ × VA) : Option Nat :=
  (passOf x).bind fun n => if (ps[n]?).map (·.kind) = some k then some n else none
theorem firsts_eq (h : VH) (k : Kind) : h.firsts k = (h.reverse.filterMap (sel h.pars k)).eraseDups := by
  unfold VH.firsts
  congr 2
  funext x
  unfold sel passOf
  split <;> simp
theorem sel_some {ps k x n} : sel ps k x = some n ↔ passOf x = some n ∧ (ps[n]?).map (·.kind) = some k := by
  unfold sel
  cases passOf x with
  | none => simp
  | some m =>
    simp only [Option.bind_some]
    split
    · rename_i e; constructor
      · intro z; cases z; exact ⟨rfl, e⟩
      · intro z; exact z.1
    · rename_i e; constructor
      · intro z; cases z
      · intro z; cases z.1; exact absurd z.2 e
theorem mem_firsts {k n} : n ∈ h.firsts k ↔ (∃ i cs, h.Passed n i cs) ∧ (h.pars[n]?).map (·.kind) = some k := by
  rw [firsts_eq, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨e1, e2⟩ := sel_some.1 e
    obtain ⟨i, y, o, cs, f, rfl⟩ := passOf_some.1 e1
    exact ⟨⟨i, cs, y, o, f, List.mem_reverse.1 hx⟩, e2⟩
  · rintro ⟨⟨i, cs, y, o, f, hx⟩, e⟩
    exact ⟨_, List.mem_reverse.2 hx, sel_some.2 ⟨rfl, e⟩⟩
theorem filterMap_congr' {α β : Type} {f g : α → Option β} {l : List α} (e : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, e x List.mem_cons_self, ih fun y hy => e y (List.mem_cons_of_mem _ hy)]
theorem firsts_cons (hl : AllLegal E cap h) (x : VQ × VA) (k : Kind) : VH.firsts (x :: h) k =
    (h.reverse.filterMap (sel h.pars k) ++ (sel (VH.pars (x :: h)) k x).toList).eraseDups := by
  rw [firsts_eq, List.reverse_cons, List.filterMap_append]
  congr 2
  apply filterMap_congr'
  intro y hy
  unfold sel
  cases e : passOf y with
  | none => rfl
  | some n =>
    obtain ⟨i, z, o, cs, f, rfl⟩ := passOf_some.1 e
    have := passed_lt hl (n := n) (i := i) (cs := cs) ⟨z, o, f, List.mem_reverse.1 hy⟩
    simp only [Option.bind_some, prefix_get_lt (pars_prefix x h) this]
theorem eraseDups_snoc (l : List Nat) (n : Nat) :
    (l ++ [n]).eraseDups = if n ∈ l then l.eraseDups else l.eraseDups ++ [n] := by
  rw [List.eraseDups_append]
  by_cases c : n ∈ l <;> simp [List.removeAll, c, List.eraseDups_cons]
theorem firsts_cons_same (hl : AllLegal E cap h) {x : VQ × VA} {k : Kind}
    (hx : ∀ n, passOf x = some n → (h.pars[n]?).map (·.kind) = some k → n ∈ h.firsts k) : VH.firsts (x :: h) k = h.firsts k := by
  rw [firsts_cons hl]
  cases e : sel (VH.pars (x :: h)) k x with
  | none => rw [firsts_eq]; simp
  | some n =>
    obtain ⟨e1, e2⟩ := sel_some.1 e
    obtain ⟨i, y, o, cs, f, rfl⟩ := passOf_some.1 e1
    rw [pars_cons_of (fun _ z => by cases z)] at e2
    have := hx n rfl e2
    rw [firsts_eq, List.mem_eraseDups] at this
    rw [Option.toList_some, eraseDups_snoc, if_pos this, firsts_eq]
theorem firsts_cons_none (hl : AllLegal E cap h) {x : VQ × VA} (hx : passOf x = none) (k : Kind) :
    VH.firsts (x :: h) k = h.firsts k := firsts_cons_same hl fun n e => by rw [hx] at e; cases e
theorem firsts_cons_new (hl : AllLegal E cap h) {x : VQ × VA} {k : Kind} {n} (hx : passOf x = some n)
    (hk : (h.pars[n]?).map (·.kind) = some k) (hn : n ∉ h.firsts k) : VH.firsts (x :: h) k = h.firsts k ++ [n] := by
  rw [firsts_cons hl]
  obtain ⟨i, y, o, cs, f, rfl⟩ := passOf_some.1 hx
  rw [pars_cons_of (fun _ z => by cases z), sel_some.2 ⟨hx, hk⟩]
  rw [firsts_eq, List.mem_eraseDups] at hn
  rw [Option.toList_some, eraseDups_snoc, if_neg hn, firsts_eq]
theorem firsts_prefix (hl : AllLegal E cap h) (x : VQ × VA) (k : Kind) : h.firsts k <+: VH.firsts (x :: h) k := by
  by_cases c : ∃ n, passOf x = some n ∧ (h.pars[n]?).map (·.kind) = some k ∧ n ∉ h.firsts k
  · obtain ⟨n, c1, c2, c3⟩ := c
    rw [firsts_cons_new hl c1 c2 c3]; exact List.prefix_append _ _
  · rw [firsts_cons_same hl fun n c1 c2 => Classical.byContradiction fun c3 => c ⟨n, c1, c2, c3⟩]
    exact List.prefix_refl _
theorem firsts_suffix (hl : AllLegal E cap h) (hs : h' <:+ h) (k : Kind) : h'.firsts k <+: h.firsts k := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => exact List.prefix_refl _
  | cons y t ih => exact (ih hl.2).trans (firsts_prefix hl.2 y k)
theorem firsts_lt (hl : AllLegal E cap h) {k n} (c : n ∈ h.firsts k) : n < h.pars.length :=
  let ⟨⟨_, _, c⟩, _⟩ := mem_firsts.1 c; passed_lt hl c
theorem target_root {j n : Nat} (c : (h.firsts .keygen)[j]? = some n) : h.Root n n := by
  have := (mem_firsts.1 (List.mem_of_getElem? c)).2
  cases e : h.pars[n]? with
  | none => rw [e] at this; cases this
  | some R => rw [e] at this; exact .self e (Option.some.inj this)

theorem blocks_of (hl : AllLegal E cap h) (x : VQ × VA) (l : List Nat) (e : VH.firsts (x :: h) .batch = h.firsts .batch ++ l) :
    VH.blocks (x :: h) = h.blocks + (l.map fun n => (((VH.pars (x :: h))[n]?).map (·.K / 4)).getD 0).sum := by
  unfold VH.blocks
  rw [e, List.map_append, List.sum_append]
  congr 2
  apply List.map_congr_left
  intro n hn
  rw [prefix_get_lt (pars_prefix x h) (firsts_lt hl hn)]
theorem blocks_le_cons (hl : AllLegal E cap h) (x : VQ × VA) : h.blocks ≤ VH.blocks (x :: h) := by
  obtain ⟨l, e⟩ := firsts_prefix hl x .batch
  rw [blocks_of hl x l e.symm]; omega
theorem blocks_cons_new (hl : AllLegal E cap h) {x : VQ × VA} {n R} (hx : passOf x = some n) (hR : h.pars[n]? = some R)
    (hk : R.kind = .batch) (hn : ¬ ∃ i cs, h.Passed n i cs) : VH.blocks (x :: h) = h.blocks + R.K / 4 := by
  rw [blocks_of hl x [n] (firsts_cons_new hl hx (by rw [hR, Option.map_some, hk]) fun c => hn (mem_firsts.1 c).1)]
  simp [prefix_get (pars_prefix x h) hR]

end E2E.PB
