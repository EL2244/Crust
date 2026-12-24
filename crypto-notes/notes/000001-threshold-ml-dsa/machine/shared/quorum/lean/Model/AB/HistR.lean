import Model.AB.Hist
/-! Roots, first passes and blocks. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {g : VH} {q : VQ} {a : VA} (H : Hs E cap g)
include H
theorem Hs.src_some {n i p} (c : g.Joined n i (some p)) : ∃ R m j k d, g.pars[n]? = some R ∧ R.kind ≠ .keygen ∧ g.Stored m j p k d := by
  obtain ⟨R, c1, _, c4⟩ := H.src _ _ _ c
  split at c4
  · cases c4
  · rename_i e
    obtain ⟨p', m, j, k, d, R', d1, d2, _⟩ := c4
    cases d1
    exact ⟨R, m, j, k, d, c1, fun z => e (.inl z), d2⟩
theorem Hs.parent_kind {n m k d R} (c : g.Parent n m k d) (e : g.pars[n]? = some R) : R.kind ≠ .keygen := by
  obtain ⟨i, p, j, c, _⟩ := c
  obtain ⟨R', _, _, _, _, c1, c2, _⟩ := H.src_some c
  rw [e] at c1; cases c1; exact c2
theorem Hs.root_of_keygen {n r R} (c : g.Root n r) (e : g.pars[n]? = some R) (k : R.kind = .keygen) : n = r := by
  cases c with
  | self _ _ => rfl
  | step p _ => exact absurd k (H.parent_kind p e)
theorem Hs.root_parent {n m k d r} (c : g.Root n r) (p : g.Parent n m k d) : g.Root m r := by
  cases c with
  | self e k => exact absurd k (H.parent_kind p e)
  | step p' c => rw [(H.par1 _ _ _ _ _ _ _ p p').1]; exact c
theorem Hs.root_has {n r R} (c : g.Root n r) (e : g.pars[n]? = some R) (k : R.kind ≠ .keygen) : ∃ m k d, g.Parent n m k d ∧ g.Root m r := by
  cases c with
  | self e' k' => rw [e] at e'; cases e'; exact absurd k' k
  | step p c => exact ⟨_, _, _, p, H.root_parent (.step p c) p⟩
theorem Hs.root_lt {n r} (c : g.Root n r) : n < g.pars.length := by
  cases c with
  | self e _ => exact (List.getElem?_eq_some_iff.1 e).1
  | step p _ =>
    obtain ⟨i, p, j, c, _⟩ := p
    obtain ⟨R, e, _⟩ := H.src _ _ _ c
    exact (List.getElem?_eq_some_iff.1 e).1
/-- A call that is no join adds no parent; a store goes to a new disk. -/
theorem Hs.parent_cons (hq : ∀ n i l k s, q ≠ .join n i l k s) (st : ∀ n i p k d, q = .store n i p k d → ∀ m j k' d', ¬ g.Stored m j p k' d')
    {n m k d} (c : VH.Parent ((q, a) :: g) n m k d) : g.Parent n m k d := by
  obtain ⟨i, p, j, c1, c2⟩ := c
  rcases PB.joined_cons.1 c1 with ⟨l, kn, e⟩ | b1
  · exact absurd e (hq _ _ _ _ _)
  · rcases PB.stored_cons.1 c2 with e | b2
    · obtain ⟨_, m', j', k', d', _, _, s⟩ := H.src_some b1
      exact absurd s (st _ _ _ _ _ e _ _ _ _)
    · exact ⟨i, p, j, b1, b2⟩
theorem Hs.root_cons (hq : ∀ n i l k s, q ≠ .join n i l k s) (st : ∀ n i p k d, q = .store n i p k d → ∀ m j k' d', ¬ g.Stored m j p k' d')
    {n r} (hr : r < g.pars.length) (c : VH.Root ((q, a) :: g) n r) : g.Root n r := by
  induction c with
  | self e k => exact .self ((PB.prefix_get_lt (PB.pars_prefix _ g) hr).symm.trans e) k
  | step p _ ih => exact .step (H.parent_cons hq st p) (ih hr)
theorem Hs.firsts_cons (x : VQ × VA) (k : Kind) : VH.firsts (x :: g) k =
    (g.reverse.filterMap (PB.sel g.pars k) ++ (PB.sel (VH.pars (x :: g)) k x).toList).eraseDups := by
  rw [PB.firsts_eq, List.reverse_cons, List.filterMap_append]
  congr 2
  apply PB.filterMap_congr'
  intro y hy
  unfold PB.sel
  cases e : passOf y with
  | none => rfl
  | some n =>
    obtain ⟨i, z, o, cs, f, rfl⟩ := PB.passOf_some.1 e
    have := H.plt n i cs ⟨z, o, f, List.mem_reverse.1 hy⟩
    simp only [Option.bind_some, PB.prefix_get_lt (PB.pars_prefix x g) this]
theorem Hs.firsts_same {x : VQ × VA} {k : Kind} (hx : ∀ n, passOf x = some n → (g.pars[n]?).map (·.kind) = some k → n ∈ g.firsts k) :
    VH.firsts (x :: g) k = g.firsts k := by
  rw [H.firsts_cons]
  cases e : PB.sel (VH.pars (x :: g)) k x with
  | none => rw [PB.firsts_eq]; simp
  | some n =>
    obtain ⟨e1, e2⟩ := PB.sel_some.1 e
    obtain ⟨i, y, o, cs, f, rfl⟩ := PB.passOf_some.1 e1
    rw [PB.pars_cons_of (fun _ z => by cases z)] at e2
    have := hx n rfl e2
    rw [PB.firsts_eq, List.mem_eraseDups] at this
    rw [Option.toList_some, PB.eraseDups_snoc, if_pos this, PB.firsts_eq]
theorem Hs.firsts_new {x : VQ × VA} {k : Kind} {n} (hx : passOf x = some n) (hk : (g.pars[n]?).map (·.kind) = some k) (hn : n ∉ g.firsts k) :
    VH.firsts (x :: g) k = g.firsts k ++ [n] := by
  rw [H.firsts_cons]
  obtain ⟨i, y, o, cs, f, rfl⟩ := PB.passOf_some.1 hx
  rw [PB.pars_cons_of (fun _ z => by cases z), PB.sel_some.2 ⟨hx, hk⟩]
  rw [PB.firsts_eq, List.mem_eraseDups] at hn
  rw [Option.toList_some, PB.eraseDups_snoc, if_neg hn, PB.firsts_eq]
theorem Hs.firsts_prefix (x : VQ × VA) (k : Kind) : g.firsts k <+: VH.firsts (x :: g) k := by
  by_cases c : ∃ n, passOf x = some n ∧ (g.pars[n]?).map (·.kind) = some k ∧ n ∉ g.firsts k
  · obtain ⟨n, c1, c2, c3⟩ := c
    rw [H.firsts_new c1 c2 c3]; exact List.prefix_append _ _
  · rw [H.firsts_same fun n c1 c2 => Classical.byContradiction fun c3 => c ⟨n, c1, c2, c3⟩]
    exact List.prefix_refl _
theorem Hs.firsts_lt {k n} (c : n ∈ g.firsts k) : n < g.pars.length :=
  let ⟨⟨_, _, c⟩, _⟩ := PB.mem_firsts.1 c; H.plt _ _ _ c
theorem Hs.blocks_of (x : VQ × VA) (l : List Nat) (e : VH.firsts (x :: g) .batch = g.firsts .batch ++ l) :
    VH.blocks (x :: g) = g.blocks + (l.map fun n => (((VH.pars (x :: g))[n]?).map (·.K / 4)).getD 0).sum := by
  unfold VH.blocks
  rw [e, List.map_append, List.sum_append]
  congr 2
  apply List.map_congr_left
  intro n hn
  rw [PB.prefix_get_lt (PB.pars_prefix x g) (H.firsts_lt hn)]
theorem Hs.blocks_le (x : VQ × VA) : g.blocks ≤ VH.blocks (x :: g) := by
  obtain ⟨l, e⟩ := H.firsts_prefix x .batch
  rw [H.blocks_of x l e.symm]; omega
theorem Hs.blocks_new {x : VQ × VA} {n R} (hx : passOf x = some n) (hR : g.pars[n]? = some R) (hk : R.kind = .batch)
    (hn : ¬ ∃ i cs, g.Passed n i cs) : VH.blocks (x :: g) = g.blocks + R.K / 4 := by
  rw [H.blocks_of x [n] (H.firsts_new hx (by rw [hR, Option.map_some, hk]) fun c => hn (PB.mem_firsts.1 c).1)]
  simp [PB.prefix_get (PB.pars_prefix x g) hR]

end E2E.AB
