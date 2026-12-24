import Gyre.Async.Proof.Keys.MapInjBase
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}

theorem Twins.eq_of_plan (h : Twins E a n ω ω₂)
    (hp : E.plan ω (E.oneAt a n ω) (realAt E ω a n).st = E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st)
    (ht : ∀ s D r u, s.hd.kind = .sign → heldOf (realAt E ω a n).st s = some D →
      r < E.p.counts.tau s ((E.c ω).shape .none s 1 D) → u < 137077 →
      ω.t (Game.origin s) (attemptNo s r) u = ω₂.t (Game.origin s) (attemptNo s r) u)
    (hβ : ∀ κ, (keygenOf (realAt E ω a n).st κ).isSome → table I.K ω.2.2.1 κ = table I.K ω₂.2.2.1 κ)
    (hρ : ∀ i s j k, (made E ω a n)[i]? = some (s, j, k) → (comsOf (realAt E ω a n).st s).isSome → ω.ρ i = ω₂.ρ i) :
    ω = ω₂ := by
  have hT := h.traded
  have hH := h.hid
  have e : ((Φtab E ω (realAt E ω a n).st (E.plan ω (E.oneAt a n ω) (realAt E ω a n).st),
      Φtape E ω (realAt E ω a n).st (made E ω a n)) : Ω I) =
      (Φtab E ω₂ (realAt E ω₂ a n).st (E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st),
        Φtape E ω₂ (realAt E ω₂ a n).st (made E ω₂ a n)) := h.image
  have cell {s b i l u} (htr : Traded E ω (realAt E ω a n).st s b i l u) (κ : V L) : Place.stream s b i l κ u ∈ I.S := by
    obtain ⟨⟨z, hz, hu⟩, -, hl, -⟩ := htr
    obtain ⟨hb, rfl⟩ := dealtOf_spec hz
    exact (h.enough.2 ω n).1 s i z.1 z.2 hb l (List.mem_of_mem_filter hl) κ u hu
  have k1 : ∀ y, ω.raw y = ω₂.raw y := by
    intro y
    by_cases hx : ∃ s b i l u, Traded E ω (realAt E ω a n).st s b i l u ∧ y = .stream s b i l (Base.hid ω.τ s b i l) u
    · obtain ⟨s, b, i, l, u, htr, rfl⟩ := hx
      have htr₂ : Traded E ω₂ (realAt E ω₂ a n).st s b i l u := hT ▸ htr
      have c1 := raw_copy_traded (T := Φtape E ω (realAt E ω a n).st (made E ω a n)) (pl := E.plan ω (E.oneAt a n ω) (realAt E ω a n).st) htr (cell htr 0)
      have c2 := raw_copy_traded (T := Φtape E ω₂ (realAt E ω₂ a n).st (made E ω₂ a n)) (pl := E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st) htr₂ (cell htr 0)
      rw [e, c2, hp, hH] at c1
      rw [hH]
      exact (add_right_cancel c1).symm
    · exact h.raw_untraded fun s b i l u htr hy => hx ⟨s, b, i, l, u, htr, hy⟩
  have k2 : ∀ y, ω.raw' y = ω₂.raw' y := by
    intro y
    by_cases hx : ∃ s b i l u, Traded E ω (realAt E ω a n).st s b i l u ∧ y = .stream s b i l 0 u
    · obtain ⟨s, b, i, l, u, htr, rfl⟩ := hx
      have htr₂ : Traded E ω₂ (realAt E ω₂ a n).st s b i l u := hT ▸ htr
      have c1 := raw_traded (T := Φtape E ω (realAt E ω a n).st (made E ω a n)) (pl := E.plan ω (E.oneAt a n ω) (realAt E ω a n).st) htr (cell htr _)
      have c2 := raw_traded (T := Φtape E ω₂ (realAt E ω₂ a n).st (made E ω₂ a n)) (pl := E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st) htr₂ (by rw [← hH]; exact cell htr _)
      rw [e, hH, c2] at c1
      exact c1.symm
    · have c1 := raw_copy_rest (T := Φtape E ω (realAt E ω a n).st (made E ω a n)) (E := E) (ω := ω) (σ := (realAt E ω a n).st) (pl := E.plan ω (E.oneAt a n ω) (realAt E ω a n).st) (x := y)
        fun s b i l u htr hy => hx ⟨s, b, i, l, u, htr, hy⟩
      have c2 := raw_copy_rest (T := Φtape E ω₂ (realAt E ω₂ a n).st (made E ω₂ a n)) (E := E) (ω := ω₂) (σ := (realAt E ω₂ a n).st) (pl := E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st) (x := y)
        fun s b i l u htr hy => hx ⟨s, b, i, l, u, hT ▸ htr, hy⟩
      rw [e, c2] at c1
      exact c1.symm
  have hshape : (E.c ω).shape = (E.c ω₂).shape := by
    obtain ⟨S, Q, hc⟩ := h.ctx
    rw [hc]
    rfl
  have hcell : TapeCell E ω (realAt E ω a n).st = TapeCell E ω₂ (realAt E ω₂ a n).st := by
    funext t
    simp only [TapeCell, h.alike.held, hshape]
  have k3 (x : I.P) : ω.π x = ω₂.π x := by
    have c1 := pad_cell (T := Φtape E ω (realAt E ω a n).st (made E ω a n)) (E := E) (ω := ω) (σ := (realAt E ω a n).st)
      (pl := E.plan ω (E.oneAt a n ω) (realAt E ω a n).st) x.2
    have c2 := pad_cell (T := Φtape E ω₂ (realAt E ω₂ a n).st (made E ω₂ a n)) (E := E) (ω := ω₂) (σ := (realAt E ω₂ a n).st)
      (pl := E.plan ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st) x.2
    rw [e, c2, hp] at c1
    exact (sub_left_injective c1).symm
  have et := (Prod.mk.inj e).2
  have k4 (t : I.T) : ω.2.1 t = ω₂.2.1 t := by
    by_cases hx : TapeCell E ω (realAt E ω a n).st t.1
    · obtain ⟨⟨s, D, r⟩, hk, hD, hr, e'⟩ := hx
      funext u
      have := ht s D r u hk hD hr u.2
      simp only [Ω.t, ← e', table, t.2, dif_pos, nth, u.2] at this
      exact this
    · rw [← tape_rest (ms := made E ω a n) hx, et, tape_rest (hcell ▸ hx)]
  have k5 (κ : I.K) : ω.2.2.1 κ = ω₂.2.2.1 κ := by
    cases hx : keygenOf (realAt E ω a n).st κ.1 with
    | some z => simpa only [table, κ.2, dif_pos] using hβ κ (by simp [hx])
    | none => rw [← blank_rest (E := E) (ms := made E ω a n) hx, et, blank_rest (h.alike.keygen ▸ hx)]
  have k6 (i : I.C) : ω.2.2.2 i = ω₂.2.2.2 i := by
    by_cases hx : ∃ s j k, (made E ω a n)[i.1]? = some (s, j, k) ∧ (comsOf (realAt E ω a n).st s).isSome
    · obtain ⟨s, j, k, h1, h2⟩ := hx
      simpa only [Ω.ρ, i.2, dif_pos] using hρ i s j k h1 h2
    · have hn : ∀ s j k, (made E ω a n)[i.1]? = some (s, j, k) → comsOf (realAt E ω a n).st s = none :=
        fun s j k h1 => Option.not_isSome_iff_eq_none.1 fun h2 => hx ⟨s, j, k, h1, h2⟩
      rw [← opening_rest (E := E) hn, et, opening_rest (h.alike.coms ▸ h.list ▸ hn)]
  have e3 : ω.1.2.2.1 = ω₂.1.2.2.1 := (congrArg (fun w : Ω I => w.1.2.2.1) e :)
  have e4 : ω.1.2.2.2.1 = ω₂.1.2.2.2.1 := (congrArg (fun w : Ω I => w.1.2.2.2.1) e :)
  have e5 : ω.1.2.2.2.2.1 = ω₂.1.2.2.2.2.1 := (congrArg (fun w : Ω I => w.1.2.2.2.2.1) e :)
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext e3 (Prod.ext e4 (Prod.ext e5 ?_)))))
    (Prod.ext (funext k4) (Prod.ext (funext k5) (funext k6)))
  · funext x
    simpa only [Ω.raw, table, x.2, dif_pos] using k1 x.1
  · funext x
    simpa only [Ω.raw', table, x.2, dif_pos] using k2 x.1
  · funext x
    simpa only [Ω.π, table, x.2, dif_pos] using k3 x
end Gyre.Async.Coupling
