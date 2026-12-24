import Sponge.FullShaLow
/-! The code of kem_sha over the permutation, as one lump. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {k : Nat}

/-- What the code of kem_sha reveals, for rate r, suffix d and v = io, a, its length, b, its length, out, its length. -/
def Data.shaShows (D : Data) (S : Source) (k base fp sp ra r d : Nat) (v : List Nat) : List (List Nat) :=
  let T := (fnFlow D.cfgFlat (KCode.kem_sha.with flat) ⟨base, v.getD 0 0, fp, [v.getD 5 0, v.getD 1 0, v.getD 3 0], [], fun _ => true⟩ 0
    fun _ => .done).comp (leaks D.T base (fun f => if f = kf then none else (D.hfn S.plus f).bind (D.frag f)) (fun _ _ => permLeak base k)
      (((D.tbl ks).elim 0 (·.deep)) + 1) ks .done fp sp ra fun _ => .done)
  words (T.feed (shaLeaks r d (v.getD 6 0) (v.getD 2 0) (v.getD 4 0))).1
def Data.shaLeak (D : Data) (S : Source) (k base fp sp ra : Nat) : Processor.K Unit := shaRead (D.shaShows S k base fp sp ra)
theorem nine {vs : List Nat} (h : vs.length = 9) : ∃ a b c d e f g i j, vs = [a, b, c, d, e, f, g, i, j] :=
  match vs, h with | [_, _, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩
theorem ks_ne : ks ≠ kf := by decide +kernel

theorem sha_runs (hS0 : S.Ok) (h0 : D.Ok vec S) (hF : D.FullOk vec S) (hK0 : D.Keyed S k) :
    ShaRuns D vec S k (D.shaLeak S k) := by
  intro π c s0 ins N F hR hT hI hN hP hQ q5 i hq5 hi dep vs fp s t z s2 hl hs e sp ra up m en _
  have hS := plus_ok hS0 h0 hF
  have h := plus_data h0 hF
  have hK := plus_perm hK0.perm
  have hp := plus_new hF.look.2.2
  have hq0 : fnOf (D.cfg5 fun _ => none) KCode.Ora.kem_sha = some q5 := hF.plain.1.symm.trans hq5
  obtain ⟨g, hg⟩ : ∃ g, (D.cfg5 fun _ => none).gap.lookup (key KCode.Ora.kem_sha.head.name) = some g := by
    cases w : (D.cfg5 fun _ => none).gap.lookup (key KCode.Ora.kem_sha.head.name) with
    | some g => exact ⟨g, rfl⟩
    | none => unfold fnOf lowFn frameOf at hq0; rw [w] at hq0; cases hq0
  have f1 := sha_form (C := D.cfg5 fun _ => none) rfl hg
  obtain ⟨qa, ha, -⟩ := hF.ask
  have f2 := ask_form (C := D.cfg5 fun _ => none) rfl (show (D.gap ++ [(ka, 16)]).lookup ka = _ by
    simp only [List.lookup_append, hF.free.2.2.2.2, Option.none_or, List.lookup_cons, beq_self_eq_true])
  rw [hq0] at f1
  rw [show fnOf (D.cfg5 fun _ => none) KCode.Ora.kem_ask = some qa from hF.plain.2.1.symm.trans ha] at f2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.add_zero, Nat.lt_irrefl, if_false] at f1 f2
  obtain ⟨p1, p2, p3, p4⟩ := f1
  have bd : q5.body.onto .skip = shaBody := by
    generalize q5.body = b at p4
    cases b
    case seq => simp only [lastPart, Prod.mk.injEq] at p4; obtain ⟨rfl, p⟩ := p4; exact p
    all_goals
      have w : Code.skip = shaBody := (congrArg Prod.fst p4).symm.trans (congrArg Prod.snd p4)
      rw [shaBody] at w; cases w
  have rm : q5.frame + 192 ≤ i.room := by
    obtain ⟨q', i', x1, x2, x3⟩ := hF.sha
    rw [hq5] at x1; rw [hi] at x2; cases x1; cases x2
    simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at x3
    have cl := calls_onto q5.body .skip
    rw [bd] at cl
    obtain ⟨j, y1, y2, -⟩ := x3.2 ka (by
      rw [← List.append_nil q5.body.calls]; exact (show _ = q5.body.calls ++ [] from cl) ▸ (by decide +kernel))
    rw [Data.tbl5, if_pos rfl] at y1; cases y1; exact y2
  rw [p1] at hl hs
  obtain ⟨io, r, d, o, lo, a, la, b, lb, rfl⟩ := nine hl
  have lt : ∀ x ∈ [io, r, d, o, lo, a, la, b, lb], x < 2 ^ 64 := fun x hx => by
    rw [en.args] at hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact load_lt
  have room := en.room
  have wk := hR.lay.write (inside_work (c := c) (Nat.le_refl _) (Nat.le_refl _))
  have sz := en.agree.1.trans en.size
  cases dep with
  | zero => cases e
  | succ dep =>
  have k0 : ∀ E en, exec E en fp q5.frame shaBody = exec E en fp q5.frame q5.body := fun _ _ => by
    rw [← bd, exec_onto, exec_seq', exec_skip']; exact funext fun _ => andThen_skip _
  rw [run, ← k0] at e
  obtain ⟨rfl, h4, dn, l, hl', tn⟩ := sha_inv (E := c.env (Sponge.Five.sponge π) (D.callee5 vec S)) (qa := qa) (s := s) (fp := fp) (fr := q5.frame) (io := io) (o := o) (lo := lo) (a := a) (la := la) (b := b) (lb := lb) (r := r) (d := d)
    (callee5_two h0 hF .shake128 (by simp)) (callee5_two h0 hF .shake256 (by simp)) (callee5_k3 (D := D) (vec := vec) (S := S))
    ((callee5_ka (D := D) (vec := vec) (S := S)).trans (congrArg (Option.map Callee.proc) ha)) ⟨f2.1, f2.2.2.2⟩ (by constructor <;> rw [hs] <;> rfl) (by rw [hs]; rfl) (by rw [hs]; rfl)
    (lt _ (by simp)) (fun x hx => by have := en.below hR hx; omega) (by omega) e
  obtain ⟨q, hq⟩ : ∃ q, D.hfn S.plus ks = some q := by
    have := h.hfns _ (lookup_mem hp)
    cases w : D.hfn S.plus ks with
    | some q => exact ⟨q, rfl⟩
    | none => simp only [Data.hfnOk, w, hp] at this; cases this
  have hq' : fnOf (D.cfg fun _ => none) KCode.kem_sha = some q := by
    simp only [Data.hfn, Data.proc, hp, Option.bind_some] at hq
    exact hq
  obtain ⟨_, i', -, k1, rk, -⟩ := hfn_ok h hq
  rw [hi] at k1; cases k1
  obtain ⟨T, I, L, ent, wk', hd, ls, du, ju, idl⟩ := c
  cases hI
  cases hT
  obtain ⟨l0, u, s', r1, r0, r2, r3, r5, r6⟩ := sha_ir (c := ⟨D.T, D.image, L, ent, wk', hd, ls, du, ju, idl⟩) hS h hK.look (hK.place.imp fun _ x => x.1)
    ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩ rfl keccakOracle hp hq' rk
    ⟨en.1, en.2, en.3, en.4, en.5, en.6, en.7, en.8, en.9, en.10, en.11, en.12⟩ ⟨lt _ (by simp), lt _ (by simp)⟩ h4 dn
  let c' : Call := ⟨D.T, D.imageAt k, L, ent, wk', hd, ls, du, ju, true⟩
  have hR' : c'.Ready s0 ins := ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩
  obtain ⟨j, u', m', a1, a2, a3⟩ := walksOn c' N F keccakOracle (D.hcalleeOn S.plus π) D.tbl
    (fun f => if f = kf then none else (D.hfn S.plus f).bind (D.frag f)) (fun _ _ => permLeak L.code k)
    s0 ins hR' (unpack_lt _) (Two.ok h.two) hN
    (fun f q e => by
      obtain ⟨q', e', e''⟩ := Option.map_eq_some_iff.1 e
      cases e''
      by_cases z : f = kf
      · subst z
        rw [hfnOn_kf hK.look] at e'
        cases e'
        refine .inr ⟨if_pos rfl, fun i hi d vs fp s t b s' hl hv r sp ra up m en far => ?_⟩
        obtain ⟨i', k1, k2, -⟩ := hK.place
        have hi' : D.tbl kf = some i := hi
        rw [hi'] at k1; cases k1
        match vs, hl with
        | [io, ad], _ =>
          obtain ⟨n, u, m', x1, x2, x3⟩ := hP i hi' _ d io ad fp s t b s' hv r sp ra up m
            ⟨en.1, en.2, en.3, en.4, en.5, en.6, en.7, en.8, en.9, en.10, en.11, en.12⟩ far
          refine ⟨n, u, m', x1, x2, ?_⟩
          simp only [Bool.and_false, Bool.false_eq_true, if_false] at x3 ⊢
          obtain ⟨y1, y2, y3⟩ := x3
          exact ⟨⟨y1.1, y1.2, y1.3, y1.4, y1.5⟩, y2, k2 ▸ y3⟩
      · rw [hfnOn_other hS hK.look z] at e'
        obtain ⟨g, -, k1, -⟩ := hfn_ok h e'
        obtain ⟨i, k2, -, k3⟩ := checked_near hK near_at k1
        exact .inl ⟨i, g, k2, by simp only [if_neg z, e', Option.bind_some, k1], k3, fun _ => by
          have := hK.fns _ _ k2 z
          simp [c', Data.imageAt, List.lookup_cons, beq_false_of_ne this]⟩)
    (fun f k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e)
    (fun f d k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e)
    (i.deep + 1) ks q i [io, r, d, o, lo, a, la, b, lb] fp { s with var := Ir.bind q.ps [io, r, d, o, lo, a, la, b, lb] } u false s'
    (by simp only [Data.hcalleeOn, hfnOn_other hS hK.look ks_ne, hq, Option.map_some]) hi l0.symm rfl r1
    sp ra 0 m ⟨en.1, en.2, en.3, en.4, en.5, en.6, en.7, en.8, en.9, en.10, en.11, en.12⟩ nofun
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at a3
  obtain ⟨c1, c2, c3⟩ := a3
  have st := a2.steps
  have sp' : (D.shaShows S k L.code fp sp ra r d [io, a, la, b, lb, o, lo]).map .leak = u' := by
    rw [← hQ _ _ _ _ st (((c3 .done fun _ => .get fun _ => .done).marks).trans r2), ← (r3.comp (c3 .done fun _ => .done)).last,
      Data.shaShows, hi]
    rfl
  have one : ∀ d p o, Steps (lump5 N) j m (.hash d p o :: u') m' := fun d p o =>
    (Steps.step (.inr ⟨d, p, o, _, by rw [sp'], .inl (sp' ▸ st)⟩) (.refl _)).cast rfl (List.append_nil _)
  have all : Steps (lump5 N) j m (l ++ u') m' := by
    obtain ⟨d, p, o, rfl | ⟨d', p', o', rfl⟩⟩ := hl'
    · exact one d p o
    · exact (Steps.step (.inr ⟨d', p', o', [], rfl, .inl (.refl _)⟩) (one d p o)).cast (Nat.zero_add _) rfl
  refine ⟨j, _, m', a1, .inl all, ?_⟩
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine ⟨⟨c1.ip, c1.regs, ⟨dn.size.trans (en.agree.1.trans c1.size.symm), (dn.done.trans r5.symm).trans c1.agree.2.1,
    fun x hx => (r6 x hx).trans (c1.agree.2.2 x hx)⟩, c1.size, c1.frame⟩, fun _ => ⟨(c2 trivial).1, fun x hx w => ?_⟩, fun ex κ => sp' ▸ tn _ κ⟩
  cases hx
  rw [p2]
  exact ((c2 trivial).2 _ rfl w).trans r0
end Small
