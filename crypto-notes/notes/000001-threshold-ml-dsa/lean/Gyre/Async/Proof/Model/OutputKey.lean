import Gyre.Async.Proof.Model.OutputBind
import Gyre.Async.Proof.Model.OutputGive

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable {c : Ctx K A P} {σ : State P A} {s : Sid P A}

theorem filterMap_pair_fst {β : Type} (g : ℕ → Option β) : ∀ l : List ℕ,
    ((l.filterMap fun i => (g i).map fun x => (i, x)).map (·.1)).Sublist l
  | [] => by simp
  | i :: l => by
    cases hg : g i with
    | none =>
      simp only [List.filterMap_cons, hg, Option.map_none]
      exact (filterMap_pair_fst g l).cons i
    | some x =>
      simp only [List.filterMap_cons, hg, Option.map_some, List.map_cons]
      exact (filterMap_pair_fst g l).cons_cons i

theorem counted_fst (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) :
    ((Ctx.counted F s b sts).map (·.1)).Sublist s.positions :=
  (filterMap_pair_fst (fun i => Ctx.countedAt F s b sts i) s.members).trans List.filter_sublist

theorem lookup_of_mem {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, (l.map (·.1)).Nodup → (a, b) ∈ l →
    l.lookup a = some b
  | [], _, _, _, h => by simp at h
  | (k, v) :: l, a, b, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h with e | h'
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [List.lookup]
    · have hk : a ≠ k := by
        rintro rfl
        exact hn.1 ⟨(a, b), h', rfl⟩
      rw [List.lookup, beq_false_of_ne hk]
      exact lookup_of_mem hn.2 h'

theorem key_eq {sts : Stmts P A} {k : ℕ} {G : ℕ → A} (hr : c.committeeOk s.committee = true)
    (hk : k < s.chunks) (ht : s.t ≤ (Ctx.counted Faults.none s 1 sts).length)
    (hcl : ∀ d ∈ Ctx.counted Faults.none s 1 sts, c.truePt s 0 d.1 d.2 (.share k) = G d.1) (hpoly : IsPoly K s.d G) :
    trueWires c Faults.none s sts (.key k) = G 0 := by
  unfold trueWires
  rw [Values.wire_key hk]
  have e : (Ctx.countedAll Faults.none s [sts]).getD 0 [] = Ctx.counted Faults.none s 1 sts := rfl
  rw [e]
  have hD := counted_fst Faults.none s 1 sts
  generalize Ctx.counted Faults.none s 1 sts = D at *
  have hnd0 : (D.map (·.1)).Nodup := List.Nodup.sublist hD List.nodup_range'
  have hnd : ((D.take (s.d + 1)).map (·.1)).Nodup := by
    rw [List.map_take]
    exact hnd0.sublist (List.take_sublist _ _)
  have hN : 2 * s.n ≤ c.I.N := (committeeOk_spec c hr).2.2.2.2.1
  have hb : ∀ l ∈ (D.take (s.d + 1)).map (·.1), l ≤ c.I.N := by
    intro l hl
    rw [List.map_take] at hl
    have h2 := List.mem_range'_1.1 (hD.subset (List.mem_of_mem_take hl))
    omega
  have hlen : s.d < ((D.take (s.d + 1)).map (·.1)).length := by
    have : s.d < s.t := d_lt_t c hr
    rw [List.length_map, List.length_take]
    omega
  rw [interp_congr c.I (v' := G) ?_]
  · exact interp_of_isPoly c.I hnd hb hpoly hlen 0
  · intro i hi
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hi
    have hd' := List.mem_of_mem_take hd
    rw [lookup_of_mem hnd0 (show (d.1, d.2) ∈ D from hd'), Option.map_some, Option.getD_some]
    exact hcl d hd'

theorem committee_of_out {o : Out P A} (ho : s.out = some o) : s.committee = o.body.committee := by
  cases e : s.src with
  | nil => simp [Sid.out, e] at ho
  | cons x rest =>
    rw [out_cons e, Option.some.injEq] at ho
    subst ho
    simp [Sid.committee, e]

theorem keys_true (hG : c.Good) (hI : Inv c σ) (hF : c.OneFamily Faults.none σ) (hr : c.committeeOk s.committee = true)
    {o : Out P A} (ho : s.out = some o) (hro : o.body.committee = o.sid.hd.target) {ys : ℕ → A} {sh : ℕ → Share A}
    (hT : c.TrueShares Faults.none o ys sh) {D : Stmts P A} (hD : σ.Had (.held (.deal s 1 D))) {k : ℕ}
    (hk : k < o.body.chunks) : trueWires c Faults.none s D (.key k) = ys k := by
  obtain ⟨hech, ht⟩ := held_log hI hD
  have hch : s.chunks = o.body.chunks := by simp [Sid.chunks, ho]
  have hrs := committee_of_out ho
  obtain ⟨hp, h0⟩ := hT.1 k hk
  rw [← h0]
  refine key_eq (G := fun j => ((sh j).getD k 0).1) hr (hch ▸ hk) ht (fun d hd => ?_) (by
    unfold Sid.d
    rw [hrs]
    exact hp)
  obtain ⟨hb, hc⟩ := (hF s 1 D hech d hd).1 (counted_prev hd) k (hch ▸ hk)
  have hmem : d.1 ∈ o.sid.positions' := by
    have h1 := (counted_fst Faults.none s 1 D).subset (List.mem_map.2 ⟨d, hd, rfl⟩)
    unfold Sid.positions Sid.n at h1
    rw [hrs, hro] at h1
    exact h1
  obtain ⟨hb', hc'⟩ := (sharePass_spec c (hT.2 d.1 hmem)).2 k hk
  simp only [Ctx.comOf, ho, Option.bind_some] at hc
  rw [hc] at hc'
  exact congrArg Prod.fst (com_inj c hG hb hb' (Option.some.inj hc'))

theorem origin_cons {y : Head P × Body P A} {rest : List (Head P × Body P A)} (h : s.src = y :: rest) :
    s.origin = (⟨y.1, rest⟩ : Sid P A).origin := by
  simp only [Sid.origin, h]
  cases rest with
  | nil => simp
  | cons z rest =>
    simp only [List.getLast?_cons_cons]
    cases hl : (z :: rest).getLast? with
    | none => simp at hl
    | some w => rfl

end Output

end Gyre.Async
