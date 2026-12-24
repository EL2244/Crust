import Model.PB.RfLink
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}

theorem upd_self {α γ : Type} [DecidableEq α] (f : α → γ) (a : α) (b : γ) : E2E.upd f a b a = b := if_pos rfl
theorem upd_ne {α γ : Type} [DecidableEq α] (f : α → γ) {a x : α} (b : γ) (h : x ≠ a) : E2E.upd f a b x = f x := if_neg h
theorem flatP_len {γ : Type} (o : List (γ × γ)) : (flatP o).length = 2 * o.length := by
  induction o with
  | nil => rfl
  | cons x o ih => unfold flatP at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega
theorem rows_snd (V : Views) (I : List Nat) (o : List (Sig.NP Int)) : (V.rows I o).map (·.2.2) = o := by
  unfold Views.rows withKits
  rw [List.map_map]
  exact List.zipIdx_map_fst 0 o
theorem vat_refl (H : List Id) (V : Views) : VAt H V V := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem work_congr {H : List Id} {V V' : Views} (c : VAt H V V') {i : Id} (hi : i ∈ H) (sh b B w) :
    work E k sh ps b B V i w = work E k sh ps b B V' i w := by
  obtain ⟨a, kv, C, W, vt, live, ins, kn⟩ := V
  obtain ⟨a', kv', C', W', vt', live', ins', kn'⟩ := V'
  obtain ⟨e1, e2, e3, e4, e5, e6, e8⟩ := c
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
  have e9 : a i = a' i := (e8 i hi).1
  have e10 : kv i = kv' i := (e8 i hi).2
  have eo : Views.out ⟨a, kv, C, W, vt, live, ins, kn⟩ k B i = Views.out ⟨a', kv', C, W, vt, live, ins, kn⟩ k B i := by
    unfold Views.out; dsimp only; rw [e9]
  have ek : Views.key ⟨a, kv, C, W, vt, live, ins, kn⟩ k i = Views.key ⟨a', kv', C, W, vt, live, ins, kn⟩ k i := by
    unfold Views.key; dsimp only; rw [e10]
  unfold work
  rw [eo, ek]
  rfl
theorem same_msg {I : List Nat} {M M' : Bytes} (sh : Shape I) (c : (I = I ∧ M' = M) ∨ ∀ a ∈ I, a ∉ I) : M' = M := by
  refine (c.resolve_right fun z => ?_).2
  cases I with
  | nil => exact absurd sh.2.1 (by decide)
  | cons y l => exact z y List.mem_cons_self List.mem_cons_self

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x)
include L0 hB
local notation "VV" => viewsOf E (G2.s g) R (Fix.cs x) n
theorem job_eq (hr : n ∈ s.rdy) {i : Id} (hi : i ∈ R.hon R.S) {sh} (ke : ps.kr.e = some sh) (w : Job) :
    funH E k cap.blk ps (.job (g.s.blk n) i w) = work E k sh ps (g.s.blk n) (g.bat R n) VV i w := by
  obtain ⟨R', x', V, a, b, -, c⟩ := (LB.self L0).rdy n hr
  obtain ⟨rfl, rfl⟩ := bat_uniq hB a
  simp only [funH, ((LB.self L0).bat n _ _ hB).1, b, ke]
  rw [if_pos (show i ∈ (g.bat R' n).H from hi)]
  exact work_congr c hi _ _ _ _
include hI
theorem has_shift : ∃ sh, ps.kr.e = some sh := by
  obtain ⟨a1, a2, ω, t, e⟩ := hB
  obtain ⟨k', c'⟩ := bat_key hI a1 (Tr.par_of_run hI.1 e) a2
  obtain ⟨y, -, -, b2⟩ := key_te hI L0 c'
  exact ⟨_, b2⟩
theorem picks0 {i st I L sh} (ke : ps.kr.e = some sh) (hw : WasLegal E cap h n i (.v st I L)) :
    st = (tab 2816 fun m => ((g.bat R n).d.sh m : FP)) ∧ n ∈ s.rdy ∧
    ∃ φ u, ∃ o : List (Sig.NP Int × Sig.NP Int), ∃ tr μ, ps.at (g.s.blk n) I = some (φ, u) ∧
      (look τ (k.key E sh).pk = some tr ∧ look τ (bytesOf tr ++ φ.M) = some μ) ∧
      SeedT E τ (E.xa k.rho) μ (psiOf (g.bat R n) I) (wTrue E k g R x.cs n I) (o.map some) ∧ L = (VV).rows I (flatP o) ∧
      L.length = 2 * (nonces I).length ∧ L.map (·.2.2) = flatP o := by
  obtain ⟨hst, i', M, v', tr, μ, k', o, τ0, hk', hf, h0, htr, hμ, hs, hL⟩ := truth_v hI hB hw
  obtain ⟨sp, hp, hdis, -⟩ := truth_psi hI hB (.inr ⟨v', hf⟩)
  obtain ⟨y0, -, rfl, ey⟩ := key_te hI L0 hk'
  have es : y0.1 = sh := Option.some.inj (ey.symm.trans ke)
  rw [es] at htr
  have LL := LB.self L0
  have ext : Ext τ0 τ := fun b y c => LL.tbl b y (h0 b y c)
  obtain ⟨rd, has⟩ := LL.cov n R x hB i' _ v' hf
  obtain ⟨φ, u, c, -⟩ := LL.has has
  obtain ⟨c1, c2, rfl⟩ := at_some c
  obtain ⟨i2, v2, f2⟩ := (LL.phAt hB (List.mem_of_getElem? c1) c2).1
  have eM : φ.M = M := same_msg sp (hdis i2 _ _ v2 f2)
  have m1 : look τ (bytesOf tr ++ φ.M) = some μ := eM ▸ ext _ _ hμ
  have lo : o.length = (nonces φ.I).length := by have := hs.1; rwa [wTrue, List.length_map, List.length_map] at this
  have e : L.map (·.2.2) = flatP o := by rw [hL, rows_snd]
  refine ⟨hst, rd, φ, u, o, tr, μ, c, ⟨ext _ _ htr, m1⟩, SeedT.ext ext hs, hL, ?_, e⟩
  rw [← lo, ← flatP_len, ← e, List.length_map]
/-- The challenges of a legal v are those that the functionality holds. -/
theorem picks {i st I L φ u ys} (hw : WasLegal E cap h n i (.v st I L)) (c : ps.at (g.s.blk n) I = some (φ, u))
    (e : φ.y = some ys) : ys = L.map (·.2.2) := by
  obtain ⟨sh, ke⟩ := has_shift hI L0 hB
  obtain ⟨c1, c2, rfl⟩ := at_some c
  obtain ⟨i', st', L', v', f, e2⟩ := ((LB.self L0).phAt hB (List.mem_of_getElem? c1) c2).2 _ e
  obtain ⟨-, -, φ1, u1, o1, t1, μ1, d1, ⟨a1, b1⟩, s1, -, -, z1⟩ := picks0 hI L0 hB ke hw
  obtain ⟨-, -, φ2, u2, o2, t2, μ2, d2, ⟨a2, b2⟩, s2, -, -, z2⟩ := picks0 hI L0 hB ke (.inr ⟨v', f⟩)
  cases Option.some.inj (d1.symm.trans d2)
  cases Option.some.inj (a1.symm.trans a2)
  cases Option.some.inj (b1.symm.trans b2)
  have eo : o1 = o2 := map_some_inj (SeedT.unique s1 s2)
  exact e2.trans (z2.trans (eo ▸ z1.symm))
/-- After a test the functionality holds the challenges of all formed v. -/
theorem picked {I} (t : Tested (h.Formed n) I) : n ∈ s.rdy ∧ ∃ o, (ps.at (g.s.blk n) I).bind (·.1.y) = some o ∧
    o.length = 2 * (nonces I).length ∧ ∀ i st L v, h.Formed n i (.v st I L) v → L = (VV).rows I o := by
  obtain ⟨i, st, L, v, f⟩ := t
  obtain ⟨sh, ke⟩ := has_shift hI L0 hB
  obtain ⟨-, rd, φ, u, o, -, -, c, -, -, -, b, -⟩ := picks0 hI L0 hB ke (.inr ⟨v, f⟩)
  obtain ⟨φ', u', c', e⟩ := (LB.self L0).has ((LB.self L0).cov n R x hB i _ v f)
  cases Option.some.inj (c.symm.trans c')
  obtain ⟨ys, e⟩ := Option.ne_none_iff_exists'.1 e
  refine ⟨rd, ys, by rw [c, Option.bind_some, e], by rw [picks hI L0 hB (.inr ⟨v, f⟩) c e, List.length_map, b], fun i' st' L' v' f' => ?_⟩
  obtain ⟨-, -, _, _, o', -, -, -, -, -, a, -, d⟩ := picks0 hI L0 hB ke (.inr ⟨v', f'⟩)
  rw [picks hI L0 hB (.inr ⟨v', f'⟩) c e, d]; exact a
end

end E2E.PB.Rf
