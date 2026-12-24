import Sponge.Low
import Sponge.Main
/-! The code of a hash function over the permutation, in the place of the oracle. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open Sponge (sponge firstBlock keccakF)
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {π : Sponge.St → Sponge.St} {k : Nat}
  {c : Call} {s0 : State} {ins : List Bytes}
/-- As sponge_runs, for any steps N that have the instructions but that at k, carry out π there, and reveal leakage only on quiet runs. -/
theorem sponge_runs_on (hS : S.Ok) (h : D.Ok vec S) (hK : D.PermOk S k) (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.imageOn k)
    {N : Next} (F : Next) (hN : Covers { c with I := D.imageAt k, ideal := true } N)
    (hP : ∀ i, D.tbl kf = some i → Permuting π c N F s0.mem i)
    (hQ : ∀ n s u s', Steps N n s u s' → noLeak u = [] → (words u).map .leak = u)
    {f a n : Nat} {d : Dom} (hπ : d = .cshake → π firstBlock = keccakF firstBlock) (hk : D.hook f = some (a, d, n)) {i : Info}
    (hi : D.tbl f = some i) (P) (vs : List Nat) (fp : Nat) (s : Ir.St) (r) (e : hook (c.env (sponge π) P) d n vs s = some r) :
    Runs c (lump N (D.spongeOn S k)) F s0.mem i (fun _ => hookLeak c.P.code a) true vs fp s r.1 r.2.1 none r.2.2 := by
  intro sp ra up m en _
  have hm := lookup_mem hk
  have hp : S.H.lookup f = some (hasher d n) := h.hashers _ hm
  have ok := List.all_eq_true.1 h.hooks _ hm
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ok
  obtain ⟨q, hq⟩ : ∃ q, D.hfn S f = some q := ok.1.1.2
  have hf : f = key (hasher d n).head.name := hS.keys _ (List.mem_append_right _ (lookup_mem hp))
  have ne : f ≠ kf := fun e => by
    rw [e, hK.look] at hp
    have := congrArg (·.head.locals.length) (Option.some.inj hp)
    cases this
  have hq' : fnOf (D.cfg fun _ => none) (hasher d n) = some q := by
    simp only [Data.hfn, Data.proc, hp, Option.bind_some] at hq
    split at hq
    · cases hq
    · exact hq
  obtain ⟨_, i', -, k1, rk, -⟩ := hfn_ok h hq
  rw [hi] at k1; cases k1
  obtain ⟨T, I, L, ent, wk, hd, ls, du, ju, idl⟩ := c
  cases hI
  cases hT
  obtain ⟨l0, l1, b0, ⟨p, o, b1⟩, u, s', r1, r2, r3, r4, r5, r6⟩ := sponge_ir_on (c := ⟨D.T, D.image, L, ent, wk, hd, ls, du, ju, idl⟩) hS h hK.look (hK.place.imp fun _ x => x.1)
    ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩ rfl keccakOracle hπ hp hq' rk
    ⟨en.1, en.2, en.3, en.4, en.5, en.6, en.7, en.8, en.9, en.10, en.11, en.12⟩ e
  let c' : Call := ⟨D.T, D.imageAt k, L, ent, wk, hd, ls, du, ju, true⟩
  have hR' : c'.Ready s0 ins := ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩
  obtain ⟨j, u', m', a1, a2, a3⟩ := walksOn c' N F keccakOracle (D.hcalleeOn S π) D.tbl
    (fun f => if f = kf then none else (D.hfn S f).bind (D.frag f)) (fun _ _ => permLeak L.code k)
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
    (i.deep + 1) f q i vs fp { s with var := Ir.bind q.ps vs } u false s'
    (by simp only [Data.hcalleeOn, hfnOn_other hS hK.look ne, hq, Option.map_some]) hi l0.symm rfl r1
    sp ra 0 m ⟨en.1, en.2, en.3, en.4, en.5, en.6, en.7, en.8, en.9, en.10, en.11, en.12⟩ nofun
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at a3
  obtain ⟨c1, c2, c3⟩ := a3
  have st := a2.steps
  have sp' : (D.spongeOn S k d ((L.code + a) :: ra :: fp :: sp :: vs)).map .leak = u' := by
    rw [← hQ _ _ _ _ st (((c3 .done fun _ => .get fun _ => .done).marks).trans r2)]
    have t := (r3.comp (c3 .done fun _ => .done)).last
    have e1 : (vs.length + 1 + 1 + 1 + 1 - 5) / 2 - 1 = n := by omega
    have e2 : ∀ j, ((L.code + a) :: ra :: fp :: sp :: vs).getD (5 + 2 * j) 0 = vs.getD (2 * j + 1) 0 := fun j => by
      rw [show 5 + 2 * j = 2 * j + 1 + 1 + 1 + 1 + 1 by omega]; rfl
    have e3 : ∀ j, ((L.code + a) :: ra :: fp :: sp :: vs).getD (6 + 2 * j) 0 = vs.getD (2 * j + 1 + 1) 0 := fun j => by
      rw [show 6 + 2 * j = 2 * j + 1 + 1 + 1 + 1 + 1 + 1 by omega]; rfl
    simp only [Data.spongeOn, List.length_cons, e1, e2, e3, ← hf, hk, hi, Option.elim, List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_sub_cancel]
    rw [← t, List.range_succ, List.map_append (f := fun j => vs.getD (2 * j + 1 + 1) 0), List.take_left' (by simp), ← List.range_succ]
    simp [List.getD_eq_getElem?_getD]
    rfl
  rw [b0, b1]
  refine ⟨j, _, m', a1, .inl ((Steps.step (.inr ⟨_, d, p, o, rfl, sp' ▸ st⟩) (.refl _)).cast rfl (List.append_nil _)), ?_⟩
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine ⟨⟨c1.ip, c1.regs, ⟨r4.trans (en.agree.1.trans c1.size.symm), r5.trans c1.agree.2.1, fun x hx => (r6 x hx).trans (c1.agree.2.2 x hx)⟩,
    c1.size, c1.frame⟩, fun _ => ⟨(c2 trivial).1, nofun⟩, fun ex κ => ?_⟩
  show Turns (K.get fun v => Tr.put ((L.code + a) :: ra :: fp :: sp :: v) (K.get fun _ => κ ())) _ _ _
  exact Turns.get_leak vs (Turns.put _ (Turns.get_mark (k := fun _ => κ ()) (fun _ h => nomatch h) (.refl _)))
end Small
