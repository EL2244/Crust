import Frm.SumParty
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type} (S : Src Pt Pb X A C) (uY : List HY) {Γ : Prg Pt Pb In Sl X O HX HY} {kind : Nat → Kind}
  {P : Pol Pt} {B : BoxPar Pt X O} {e : ESt Pt Pb In Sl X O} {τ : Table HX HY} {a : Sl} {p : List Pb}

theorem opn_eq (ln : Sl → Option (Line In X O)) {l res φ} (h : LineA Γ kind B e τ res a p l) (hφ : l.cur = some φ) (r : Rd (Γ.G a) φ) (z) :
    ∃ o, LineA Γ kind B e τ res a p { l with seen := o } ∧ (kind (l.cl.length + 1) ≠ .silent → o = out kind (e.c.val B.x0) l.cl φ) ∧ ∀ G,
      ((opnT a).run (texA S uY Γ kind none P B.x0) (⟨e, put ln a (some l)⟩, z)).E G = G (o, (⟨e, put ln a (some { l with seen := o })⟩, z)) := by
  obtain ⟨o, a1, a2, a3⟩ := h.shown hφ
  refine ⟨o, ⟨h.ok, h.rd, h.cur, fun y w => ⟨φ, hφ, r, a2 y w⟩, h.res⟩, a3, fun G => ?_⟩
  simp only [opnT, E_ask]
  rw [tex_opn (hl := put_self _ _ _) (hφ := hφ), a1]; simp only [E_pure, E_ret, put_twice]
theorem sync_eq (hp : pubs e.c (Γ.G a) = some p) (ln : Sl → Option (Line In X O)) (s : S.σ) {m φ} : ∀ (rest : List (Claim X O)) (l : Line In X O) (res),
    l.m = m → LineA Γ kind B e τ res a p l → Chain Γ τ a p m (l.cl ++ rest) → det τ (Γ.next a p m (vals (l.cl ++ rest))) = some (some φ) →
    (∀ c ∈ rest, Rd (Γ.G a) c.1) → ∃ l' res', l'.m = m ∧ l'.cl = l.cl ++ rest ∧ l'.cur = some φ ∧ LineA Γ kind B e τ res' a p l' ∧ ∀ G,
      ((sync a (vals rest) l.cl.length res).run (texA S uY Γ kind none P B.x0) (⟨e, put ln a (some l)⟩, (s, τ))).E G =
        G (res', (⟨e, put ln a (some l')⟩, (s, τ)))
  | [], l, res, hm, h, _, c, _ => ⟨l, res, hm, by simp, by
      have := h.cur; rw [hm] at this; rw [List.append_nil, this] at c; exact Option.some.inj c, h, fun G => E_ret _ _ _ _⟩
  | (ψ, v) :: rest, l, res, hm, h, ch, c, r => by
    have hψ : l.cur = some ψ := by
      have a1 := ch l.cl.length (ψ, v) (by simp); have a2 := h.cur
      rw [List.take_left' rfl, ← hm, a2] at a1; exact Option.some.inj a1
    have rψ := r _ (List.mem_cons_self ..)
    obtain ⟨o, a1, a2, a3⟩ := opn_eq (P := P) S uY ln h hψ rψ (s, τ)
    have as : l.cl ++ (ψ, v) :: rest = (l.cl ++ [(ψ, v)]) ++ rest := by simp
    obtain ⟨o', d⟩ : ∃ o', det τ (Γ.next a p m (vals (l.cl ++ [(ψ, v)]))) = some o' := by
      cases rest with
      | nil => exact ⟨_, c⟩
      | cons y rest =>
        have := ch (l.cl ++ [(ψ, v)]).length y (by simp); rw [as, List.take_left' rfl] at this; exact ⟨_, this⟩
    obtain ⟨l', res', b1, b2, b3, b4, b5⟩ := sync_eq hp ln s rest
      ⟨m, l.cl ++ [(ψ, v)], l.ok && decide (ψ (e.c.val B.x0) = v), o', none⟩ (put res l.cl.length o) rfl
      ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq, h.ok, Holds, List.mem_append, List.mem_singleton]
          exact ⟨fun z y w => w.elim (z.1 y) fun w => w ▸ z.2, fun z => ⟨fun y w => z y (.inl w), z (ψ, v) (.inr rfl)⟩⟩,
       fun y w => (List.mem_append.1 w).elim (h.rd y) fun w => by rw [List.mem_singleton.1 w]; exact rψ, d, fun _ w => (nomatch w),
       fun j y w k => by
        by_cases n : j < l.cl.length
        · rw [List.getElem?_append_left n] at w
          rw [put_ne _ _ (Nat.ne_of_lt n), List.take_append_of_le_length (Nat.le_of_lt n)]; exact h.res j y w k
        · have : j = l.cl.length := by
            have := (List.getElem?_eq_some_iff.1 w).1; simp only [List.length_append, List.length_singleton] at this; omega
          subst this; simp only [List.getElem?_concat_length, Option.some.injEq] at w; subst w
          rw [put_self, List.take_left' rfl]; exact a2 k⟩
      (as ▸ ch) (as ▸ c) fun y w => r y (List.mem_cons_of_mem _ w)
    refine ⟨l', res', b1, b2.trans as.symm, b3, b4, fun G => ?_⟩
    show ((sync a (v :: vals rest) _ _).run _ _).E G = _
    simp only [sync, E_run_bind, a3, E_ask]
    rw [tex_ext (l := { l with seen := o }) (hl := put_self _ _ _) (hφ := hψ) (hp := hp)]
    dsimp only; rw [hm, ← vals_snoc l.cl ψ v, Run.E_det d, put_twice, ← b5 G, List.length_append]; rfl

variable {u : TSt Pt Pb In Sl X O} {t : SSt Pt Pb In Sl X O}
theorem look_eq (h1 : Γ.once = true) (hB : Reads B) (co : Core Γ kind P B u τ t.log t.len t.res) {x} (ha : AllAsked P.cor t.log x) (s : S.σ) :
    ∃ ln len res, Core Γ kind P B ⟨u.e, ln⟩ τ t.log len res ∧ ∀ G, ((lookS t x).run (texA S uY Γ kind none P B.x0) (u, (s, τ))).E G =
      G ((if x.gate = true → Holds x.chk (u.e.c.val B.x0) then some (x.r.fn (u.e.c.val B.x0)) else none, { t with len := len, res := res }),
        (⟨u.e, ln⟩, (s, τ))) := by
  obtain ⟨j, hj⟩ := ha.1
  obtain ⟨a, p, W, m, cl, φ, rfl, c, k, ok⟩ := co.entry _ hj
  have rφ : Rd (Γ.G a) φ := hB _ _ ok.1
  have rcl : ∀ y ∈ cl, Rd (Γ.G a) y.1 := fun y w => hB _ _ (ok.2 y w)
  have fin : ∀ (l : Line In X O) rest, l.m = m → cl = l.cl ++ rest → LineA Γ kind B u.e τ (t.res a) a p l →
      ∃ ln len res, Core Γ kind P B ⟨u.e, ln⟩ τ t.log len res ∧ ∀ G,
        (((sync a ((vals cl).drop l.cl.length) l.cl.length (t.res a)).bind fun res => (opnT a).map fun o =>
          (o, { t with len := put t.len a (some cl.length), res := put t.res a res })).run (texA S uY Γ kind none P B.x0)
            (⟨u.e, put u.ln a (some l)⟩, (s, τ))).E G = G ((out kind (u.e.c.val B.x0) cl φ, { t with len := len, res := res }), (⟨u.e, ln⟩, (s, τ))) :=
    fun l rest hm hc h => by
      obtain ⟨l', res', b1, b2, b3, b4, b5⟩ := sync_eq (P := P) S uY c.pb u.ln s rest l _ hm h (hc ▸ c.chain) (hc ▸ c.cur)
        fun y w => rcl y (hc ▸ List.mem_append_right _ w)
      rw [← hc] at b2
      obtain ⟨o, d1, d2, d3⟩ := opn_eq (P := P) S uY u.ln b4 b3 rφ (s, τ)
      refine ⟨put u.ln a (some { l' with seen := o }), put t.len a (some cl.length), put t.res a res', ⟨co.entry, co.one, fun b => ?_⟩, fun G => ?_⟩
      · by_cases w : b = a
        · subst w; simp only [put_self]; exact ⟨by rw [b2], p, _, c.pb, ha, rfl, b1.symm, by rw [b2]; exact List.prefix_refl _, d1⟩
        · simp only [put_ne _ _ w]; exact co.line b
      · have : (vals cl).drop l.cl.length = vals rest := by rw [hc]; simp [vals]
        rw [this, E_run_bind, b5, E_run_map, d3, d2 (b2 ▸ k), b2]
  have L := co.line a
  rw [show (if (req Γ kind a W m cl φ).gate = true → Holds (req Γ kind a W m cl φ).chk (u.e.c.val B.x0) then
    some ((req Γ kind a W m cl φ).r.fn (u.e.c.val B.x0)) else none) = out kind (u.e.c.val B.x0) cl φ from rfl]
  cases y : u.ln a with
  | none =>
    rw [y] at L
    obtain ⟨o, d⟩ : ∃ o, det τ (Γ.next a p m []) = some o := by
      cases cl with
      | nil => exact ⟨_, c.cur⟩
      | cons z _ => exact ⟨_, c.chain 0 z rfl⟩
    obtain ⟨ln, len, res, a1, a2⟩ := fin ⟨m, [], true, o, none⟩ cl rfl rfl
      ⟨⟨fun _ _ w => (nomatch w), fun _ => rfl⟩, fun _ w => (nomatch w), d, fun _ w => (nomatch w), fun _ _ w => (nomatch w)⟩
    refine ⟨ln, len, res, a1, fun G => ?_⟩
    have rdy : u.e.Ready Γ P a m := ⟨p, W, c.pb, c.hW, ⟨W, c.ok, by
      unfold Pol.Gate; rw [if_pos h1]; intro i hi hc
      obtain ⟨_, _, W', m', _, _, e, c', _⟩ := co.entry _ (ha.2 i hi hc)
      have e1 : W = W' := congrArg (·.r.W) e
      have e2 : m = m' := congrArg (·.r.lab.2.1) e
      exact e1 ▸ e2 ▸ c'.appr⟩, j, c.hon, c.held⟩
    have L : t.len a = none := L
    simp only [lookS, req, L, Option.getD_none, Nat.not_lt_zero, if_false, Option.isSome_none, bindT, Bool.false_eq_true]
    rw [E_run_bind, E_ask, tex_bind, c.pb]; dsimp only; rw [if_pos ⟨y, rdy⟩, Run.E_det d, E_ret]; exact a2 G
  | some l =>
    rw [y] at L; obtain ⟨L, p', x0, b1, b2, b3, b4, b5, b6⟩ := L
    obtain rfl : p' = p := Option.some.inj (b1.symm.trans c.pb)
    obtain ⟨j0, h0⟩ := b2.1
    obtain ⟨a0, p0, W0, m0, cl0, φ0, rfl, c0, _⟩ := co.entry _ h0
    obtain rfl : a0 = a := b3
    obtain rfl : p0 = p' := Option.some.inj (c0.pb.symm.trans b1)
    obtain rfl : W0 = W := Option.some.inj (c0.hW.symm.trans c.hW)
    obtain ⟨e1, e2⟩ := co.one j _ _ hj (b2.2 j c.mem c.hon) rfl
    have hm : l.m = m := b4.symm.trans e1.symm
    by_cases n : cl.length < l.cl.length
    · refine ⟨u.ln, t.len, t.res, co, fun G => ?_⟩
      have pre : cl <+: l.cl := List.prefix_of_prefix_length_le (e2.elim id fun z => absurd z.length_le
        (by have := b5.length_le; simp only [req] at this ⊢; omega)) b5 (Nat.le_of_lt n)
      have g : l.cl[cl.length]? = some l.cl[cl.length] := List.getElem?_eq_getElem n
      have tk : l.cl.take cl.length = cl := (List.prefix_iff_eq_take.1 pre).symm
      have := c0.chain cl.length l.cl[cl.length] (by
        obtain ⟨r, e⟩ : l.cl <+: cl0 := b5
        exact e ▸ (List.getElem?_append_left n).trans g)
      have tk0 : cl0.take cl.length = cl := (List.prefix_iff_eq_take.1 (pre.trans b5)).symm
      rw [tk0, show m0 = m from e1.symm, c.cur] at this
      have r := b6.res _ _ g k
      rw [tk, ← Option.some.inj (Option.some.inj this)] at r
      simp only [lookS, req, L, Option.getD_some, n, if_true, E_ret, r]
    · have pre : l.cl <+: cl := e2.elim (fun z => List.prefix_of_prefix_length_le b5 z (Nat.le_of_not_lt n)) fun z => b5.trans z
      obtain ⟨rest, e⟩ := pre
      obtain ⟨ln, len, res, a1, a2⟩ := fin l rest hm e.symm b6
      refine ⟨ln, len, res, a1, fun G => ?_⟩
      simp only [lookS, req, L, Option.getD_some, n, if_false, Option.isSome_some, bindT, if_true]
      rw [E_run_bind, E_ret, ← a2 G, ← y, put_id]

end Frm.Sum
