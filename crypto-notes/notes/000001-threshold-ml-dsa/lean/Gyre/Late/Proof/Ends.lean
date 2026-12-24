import Gyre.Late.Proof.Translate
import Gyre.Late.Proof.Blank
import Gyre.Engine.Proof.Formed
import Gyre.Engine.Proof.Field
import Gyre.Engine.Proof.Padded
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Proof.Quorum
import Gyre.Engine.Proof.Natural
/-! # A win without luck in the late game is one in the game of `Gyre.Engine` -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {κ : Kinds p}

/-- A name that a task of the record names is a name in the log. -/
theorem name_of_job {ν} {ρ : Record κ} (hI : Inv ν ρ) {x : Proc κ} (hx : x ∈ ρ.procs) {c a w B} (hj : x.job = .sign c a w B) :
    ∃ sid V rho t, .datum (.name sid V rho t) a ∈ ρ.log := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨-, -, hs, -⟩ := hI.honest n x hn
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hs c a w B hj)
  have m := List.mem_of_find?_eq_some hk
  have e := List.find?_some hk
  simp only [decide_eq_true_eq] at e
  obtain ⟨-, -, -, -, -, -, -, -, V, -, -, d⟩ := hI.disk k m
  rw [e.2] at d
  exact ⟨_, _, _, _, d⟩

/-- The list of a batch that a process joined. -/
theorem list_of_proc {ν} {ρ : Record κ} (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) {sid M}
    (hb : x.batch = some (sid, M)) : ∃ n, listOf ρ sid = some (x.job, M, n) := by
  obtain ⟨o, l, -⟩ := hI.joined x hx sid M hb
  exact listOf_eq hB l

theorem sid'_of_proc {ν} {ρ : Record κ} (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) {sid M}
    (hb : x.batch = some (sid, M)) : sid' ρ sid = (task' ρ x.job, members ρ sid) := by
  obtain ⟨n, e⟩ := list_of_proc hI hB hx hb
  simp [sid', e]

theorem eraseDups_length_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β) (l : List α)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).eraseDups.length = l.eraseDups.length := by
  have nd₁ : (l.eraseDups.map f).Nodup :=
    (nodup_eraseDups l).map_on fun a ha b hb e => inj a (List.mem_eraseDups.1 ha) b (List.mem_eraseDups.1 hb) e
  apply le_antisymm
  · rw [← List.length_map (f := f)]
    refine (List.subperm_of_subset (nodup_eraseDups _) fun y hy => ?_).length_le
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hy)
    exact List.mem_map.2 ⟨a, List.mem_eraseDups.2 ha, rfl⟩
  · rw [← List.length_map (f := f)]
    refine (List.subperm_of_subset nd₁ fun y hy => ?_).length_le
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨a, List.mem_eraseDups.1 ha, rfl⟩)

theorem view_snoc {D : Finset (Party p)} {h : Party p → Option (Header p)} {rest V : View p} {m : Bytes}
    (e : Event.dealt D h :: rest = V ++ [.message m]) : ∃ V', rest = V' ++ [.message m] := by
  cases V with
  | nil => simp at e
  | cons v V' => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨V', e.2⟩

section Excuse
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank)
  (hB : Bound s.blank.log)
include hI hB

omit hν in
/-- A vouch that the game of `Gyre.Engine` counts, read in the late game. -/
theorem vouch_of {x : Proc κ} (hx : x ∈ s.procs) {sid M} (hb : x.batch = some (sid, M)) {c : Claim κ × View p} (hc : c ∈ x.said)
    {V : View p} {m : Bytes} (e : Statement.vouch (V ++ [.message m]) = claim' s.blank c.1) :
    ∃ Vd W rest, c.1 = .vouch Vd ∧ W ∈ x.seen ∧ Chain s.log W.head c.2 Vd ∧ view s.blank W.head c.2 = V ++ [.message m] ∧
      c.2 = rest ++ [.message m] ∧ ∃ D g u, .datum (.first sid D g u) W.head ∈ s.log := by
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨y, r⟩ := c
  cases y with
  | shares _ _ => simp [claim'] at e
  | vote => simp [claim'] at e
  | vouch Vd =>
    simp only [claim', Statement.vouch.injEq] at e
    obtain ⟨W, hW, -, ch⟩ := hI.said x.blank hx' (.vouch Vd) r hc
    obtain ⟨-, -, -, g, u, f, -⟩ := hI.tested x.blank hx' _ hb W hW
    have ev := viewAt_eq hB ⟨_, _, _, _, f⟩ ch
    rw [ev, view_eq hB f] at e
    obtain ⟨V', hV'⟩ := view_snoc e.symm
    exact ⟨Vd, W, V', rfl, hW, ch, by rw [view_eq hB f]; exact e.symm, hV', _, _, _, f⟩

include hν in
theorem excused_of (hp : p.Ok) {a : κ.Digest} (ha : ∃ sid V rho t, .datum (.name sid V rho t) a ∈ s.log) (s' : Engine.State p)
    (hs : ∀ j sid y, (j, sid, y) ∈ s'.said ↔ ∃ x ∈ s.procs, x.party = j ∧ ∃ b ∈ x.batch, sid = sid' s.blank b.1 ∧
      ∃ c ∈ x.said, y = claim' s.blank c.1) {m : Bytes} (hE : s'.Excused (name' s.blank a) m) : s.Excused a m := by
  obtain ⟨w, B, M', V, hc⟩ := hE
  set S : Finset (Party p) := {j | (j, (Task.sign (name' s.blank a) w B, M'), Statement.vouch (V ++ [.message m])) ∈ s'.said}
  have hS : 0 < #S := by have := hp.2.1; have := hp.2.2.2; omega
  obtain ⟨j₀, hj₀⟩ := card_pos.1 hS
  obtain ⟨x₀, hx₀, -, ⟨sid, M⟩, hb₀, hsid₀, c₀, hc₀, ey₀⟩ := (hs _ _ _).1 (mem_filter.1 hj₀).2
  have hx₀' : x₀.blank ∈ s.blank.procs := mem_blank.2 ⟨x₀, hx₀, rfl⟩
  rw [Option.mem_def] at hb₀
  have es₀ := hsid₀
  rw [sid'_of_proc hI hB hx₀' hb₀] at es₀
  simp only [Prod.mk.injEq] at es₀
  obtain ⟨et, -⟩ := es₀
  cases hj : x₀.job with
  | keygen c => simp [Proc.blank, hj, task'] at et
  | sign c a' w' B' =>
    simp only [Proc.blank, hj, task', Task.sign.injEq] at et
    obtain ⟨en, rfl, rfl⟩ := et
    obtain rfl := name_inj hp hν hI hB (name_of_job (c := c) (w := w) (B := B) hI hx₀' (by simp [Proc.blank, hj])) ha en.symm
    obtain ⟨Vd₀, W₀, rest₀, eC₀, hW₀, ch₀, ev₀, er₀, D₀, g₀, u₀, f₀⟩ := vouch_of hI hB hx₀ hb₀ hc₀ ey₀
    refine ⟨c, w, B, sid, Vd₀, hc.trans (Nat.add_le_add_left (card_le_card fun j hjS => ?_) _)⟩
    obtain ⟨x, hx, hpx, ⟨sid₁, M₁⟩, hb, es, cc, hcc, ey⟩ := (hs _ _ _).1 (mem_filter.1 hjS).2
    have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
    rw [Option.mem_def] at hb
    obtain ⟨o₁, l₁, -⟩ := hI.joined _ hx' _ _ hb
    obtain ⟨o₀, l₀, -⟩ := hI.joined _ hx₀' _ _ hb₀
    have e1 : sid' s.blank sid₁ = sid' s.blank sid := es.symm.trans hsid₀
    obtain rfl := sid_inj hν hI hB l₁ l₀ e1
    obtain ⟨ej, -, -, -⟩ := list_unique hB l₁ l₀
    obtain ⟨Vd, W, rest, eC, hW, ch, ev, er, D, g, u, f⟩ := vouch_of hI hB hx hb hcc ey
    obtain ⟨eh, er'⟩ := view_inj hp hν hI hB f f₀ (ev.trans ev₀.symm)
    rw [eh] at ch
    obtain rfl := chain_det hI (by rw [er'] at ch; exact ch) ch₀
    refine mem_filter.2 ⟨mem_univ _, x, hx, hpx, by simpa [Proc.blank, hj] using ej, by simp [hb], rest, ?_⟩
    have : cc = (.vouch Vd, rest ++ [.message m]) := by rw [← eC, ← er]
    rw [← this]; exact hcc
end Excuse

section Born
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
include hI hB

omit hν in
theorem first_list {y : Job κ × κ.Digest × κ.Digest × ℕ} (hy : y ∈ s.first) :
    sid' s.blank y.2.1 = (task' s.blank y.1, members s.blank y.2.1) ∧ ∃ j M o k, .datum (.list j M o k) y.2.1 ∈ s.log := by
  obtain ⟨x, hx, hj, hb, -⟩ := hI.first y.1 y.2.1 y.2.2.1 y.2.2.2 hy
  obtain ⟨M, e⟩ := batch_of hb
  obtain ⟨o, l, -⟩ := hI.joined x hx _ M e
  exact ⟨by rw [sid'_of_proc hI hB hx e, hj], _, _, _, _, l⟩

include hν in
theorem born_eq (s' : Engine.State p) (hf : s'.first = s.first.map fun y => (sid' s.blank y.2.1, viewAt s.blank y.2.2.1, y.2.2.2)) :
    s'.born.length = s.born.length := by
  unfold Engine.State.born State.born
  rw [hf, ← List.map_reverse, List.filterMap_map]
  trans ((s.first.reverse.filterMap fun x => match x.1 with | .keygen _ => some x.2.1 | _ => none).map (members s.blank)).eraseDups.length
  · congr 2
    rw [List.map_filterMap]
    refine List.filterMap_congr fun y hy => ?_
    obtain ⟨e1, -⟩ := first_list hI hB (List.mem_reverse.1 hy)
    simp only [Function.comp, e1]
    cases y.1 <;> rfl
  refine eraseDups_length_map _ _ fun a ha b hb eab => ?_
  simp only [List.mem_filterMap, List.mem_reverse] at ha hb
  obtain ⟨y, hy, ey⟩ := ha
  obtain ⟨y', hy', ey'⟩ := hb
  obtain ⟨-, _, _, _, _, l⟩ := first_list hI hB hy
  obtain ⟨-, _, _, _, _, l'⟩ := first_list hI hB hy'
  have a1 : y.2.1 = a := by cases hj : y.1 <;> simp [hj] at ey; exact ey
  have a2 : y'.2.1 = b := by cases hj : y'.1 <;> simp [hj] at ey'; exact ey'
  rw [← a1, ← a2] at eab ⊢
  exact members_inj hν hI hB l l' eab
end Born

section Miss
variable {ρ : Record κ}
/-- The headers that a process accepted. -/
def headsOf (ρ : Record κ) (x : Proc κ) : Party p → Option (Head κ) := epsilon fun h => ρ.heads x h
theorem miss_spec (hp : p.Ok) (hB : Bound ρ.log) (sid : κ.Digest) (j : Party p) : ∀ a, ∀ x ∈ ρ.member sid a, ∀ h, ρ.heads x.1 h →
    ∀ i, ∀ k ∈ h i, ∀ b ∈ x.1.batch, ∑ e, point j ^ e.val • k.sigma b.2 i e ≠ miss ρ sid j := by
  apply epsilon_spec (p := fun u => ∀ a, ∀ x ∈ ρ.member sid a, ∀ h, ρ.heads x.1 h → ∀ i, ∀ k ∈ h i, ∀ b ∈ x.1.batch,
    ∑ e, point j ^ e.val • k.sigma b.2 i e ≠ u)
  let val : Party p × Party p → Ext Fq := fun ai => match ρ.member sid ai.1 with
    | some x => match headsOf ρ x.1 ai.2, x.1.batch with
      | some k, some b => ∑ e, point j ^ e.val • k.sigma b.2 ai.2 e
      | _, _ => 0
    | none => 0
  have hsur : ¬ Function.Surjective val := fun hs => by
    have := Fintype.card_le_of_surjective val hs
    rw [card_ext, Fintype.card_prod, Fintype.card_fin] at this
    have h1 : p.N * p.N ≤ 128 * 128 := Nat.mul_le_mul hp.1 hp.1
    have h2 : 128 * 128 < q ^ 16 := by norm_num [q]
    omega
  obtain ⟨u, hu⟩ := not_forall.1 hsur
  refine ⟨u, fun a x hx h hh i k hk b hb e => hu ⟨(a, i), ?_⟩⟩
  rw [Option.mem_def] at hx hk hb
  have eh : headsOf ρ x.1 = h := heads_unique hB (epsilon_spec (p := fun h => ρ.heads x.1 h) ⟨h, hh⟩) hh
  simp only [val, hx, eh, hk, hb]
  exact e
end Miss

theorem filler_total (γ : Ext Fq) (m : Ext Fq) :
    total γ (fun t : Fin (p.rows + 16) => if p.rows ≤ t.val then nth m (t.val - p.rows) else 0) = m := by
  unfold total
  have h0 : ∑ t ∈ range p.rows, nth (fun t : Fin (p.rows + 16) => if p.rows ≤ t.val then nth m (t.val - p.rows) else 0) t •
      γ.pow (t + 1) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have ht' := mem_range.1 ht
    simp [nth, show t < p.rows + 16 by omega, show ¬ p.rows ≤ t by omega]
  rw [h0, add_zero]
  funext k
  simp [Ext.read, nth, show p.rows + k.val < p.rows + 16 by omega, k.isLt]

theorem accepted_blank {s : State κ} {sid : κ.Digest} {i j : Party p} {d : Digests κ} {w : Rows p Fq} (hi : i ∈ p.C)
    (h : s.blank.Accepted sid i d j w) : s.Accepted sid i d j w := by
  obtain ⟨x, hx, g, hh, hd, hw⟩ := h
  rw [Option.mem_def, member_blank, Option.map_eq_some_iff] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨sid', V, u, e1, e2, e3⟩ := hh
  exact ⟨x', hx', g, ⟨sid', V, u, e1, e2, e3⟩, hd, by simpa [Proc.blank, hi] using hw⟩

section Deal
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hp : p.Ok) (hν : Function.Injective ν) (hI : Inv ν s.blank)
  (hB : Bound s.blank.log)
include hp hν hI hB

/-- A member that passes the header of a corrupt dealer in `Gyre.Engine` accepted those points in the late game. -/
theorem passing_accepted {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {g u}
    (hf : .datum (.first sid W.D g u) W.head ∈ s.log) {i : Party p} (hi : i ∈ p.C) {k₀ : Head κ} (hk : g i = some k₀) {j : Party p}
    (hj : j ∈ passing (members s.blank sid) (header' s.blank sid i k₀) (pointsFor s.blank sid i k₀.digests)) :
    s.blank.Accepted sid i k₀.digests j (pointsFor s.blank sid i k₀.digests j) := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy'
  have hm := member_eq (sid := sid) hν hI hB hn rfl (by simp [Proc.blank, hb])
  obtain ⟨nl, el⟩ := list_of_proc hI hB hy' (by simpa [Proc.blank] using hb)
  simp only [passing, mem_filter, mem_univ, true_and] at hj
  obtain ⟨hjC, -, hs⟩ := hj
  by_cases ha : ∃ w, s.blank.Accepted sid i k₀.digests j w
  · obtain ⟨w, hw⟩ := ha
    rw [accepted hi hjC hw]; exact hw
  · exfalso
    have hne : j ≠ i := fun e => hjC (e ▸ hi)
    have pf : pointsFor s.blank sid i k₀.digests j =
        fun t => if p.rows ≤ t.val then nth (miss s.blank sid j) (t.val - p.rows) else 0 := by
      simp only [pointsFor, if_neg hne, dif_neg ha]
    rw [pf, filler_total] at hs
    have hσ : (header' s.blank sid i k₀).sigma = k₀.sigma ML i := by simp [header', el]
    rw [hσ] at hs
    refine miss_spec hp hB sid j y.party (y.blank, n) hm g ⟨sid, W, u, by simp [Proc.blank, hb], by simpa [Proc.blank] using hW, hf⟩
      i k₀ hk (sid, ML) (by simpa [Proc.blank] using hb) hs

theorem deal_luck {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {g u}
    (hf : .datum (.first sid W.D g u) W.head ∈ s.log) {i : Party p} (hi : i ∈ p.C) {k₀ : Head κ} (hk : g i = some k₀)
    (hnf : ¬ Fit (passing (members s.blank sid) (header' s.blank sid i k₀) (pointsFor s.blank sid i k₀.digests))
      (pointsFor s.blank sid i k₀.digests)) : DealLuck s := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  set A := passing (members s.blank sid) (header' s.blank sid i k₀) (pointsFor s.blank sid i k₀.digests)
  set v := pointsFor s.blank sid i k₀.digests
  obtain ⟨t, ht⟩ := not_forall.1 hnf
  have : ∃ J ⊆ A, #J = p.f + 2 ∧ ¬ ∃ P : Polynomial Fq, P.natDegree ≤ p.f ∧ ∀ j ∈ J, P.eval (point j) = v j t := by
    by_contra hc
    push Not at hc
    exact ht (fits_of_subsets hp A (fun j => v j t) fun J hJ hc' => hc J hJ hc')
  obtain ⟨J, hJ, hc, hJf⟩ := this
  have t₀ := tested_first hI hB hy' (by simpa [Proc.blank] using hb) (by simpa [Proc.blank] using hW) hf i
  have hiD : i ∈ W.D := by
    by_contra hiD; rw [if_neg hiD, hk] at t₀; cases t₀
  rw [if_pos hiD] at t₀
  obtain ⟨-, k', hk', r⟩ := t₀
  rw [Option.mem_def, hk] at hk'; cases hk'
  rw [if_pos hi] at r
  obtain ⟨w, key, a, γ, u', -, -, -, r4, r5, -, -⟩ := r
  refine ⟨sid, i, k₀.digests, a, γ, hi, r4, r5, J, v, hc, fun j hj => accepted_blank hi
    (passing_accepted hp hν hI hB hy hb hW hf hi hk (hJ hj)), fun hF => hJf (hF t), (header' s.blank sid i k₀).sigma, fun j hj => ?_⟩
  have := hJ hj
  simp only [A, passing, mem_filter, mem_univ, true_and] at this
  rw [this.2.2]
  congr 1
  simp only [header']
  exact gamma_eq hI r4 r5
end Deal

section Shape
variable {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
include G in
theorem shape_eq (n : ℕ) (task : Task p) (s1 s1' : Vec 5 Fq) (τ τ' : ℕ → Fq) (V : View p) :
    ((programIn Γ H E n s1 τ task).run V).2 = ((programIn Γ H E n s1' τ' task).run V).2 ∧
    ((programIn Γ H E n s1 τ task).run V).1.front.1 = ((programIn Γ H E n s1' τ' task).run V).1.front.1 := by
  have a := programIn_map (forget Fq) G H E n s1 τ task
  have b := programIn_map (forget Fq) G H E n s1' τ' task
  have e : (programIn Γ H E n (⇑(forget Fq) ∘ s1) (⇑(forget Fq) ∘ τ) task) = programIn Γ H E n (⇑(forget Fq) ∘ s1') (⇑(forget Fq) ∘ τ') task := rfl
  rw [a, b] at e
  have e2 := congrArg (fun c => (c.run V).2) e
  have e1 := congrArg (fun c => (c.run V).1.front.1) e
  simp only [Plan.run_map, Plan.front_map] at e1 e2
  exact ⟨e2, e1⟩
end Shape

theorem programIn_task {S : Type} [CommRing S] [Algebra Fq S] {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S)
    {name name' : Name p} (w B : ℕ) (h1 : name.rho = name'.rho) (h2 : name.t = name'.t) :
    programIn Γ H E n s1 τ (.sign name w B) = programIn Γ H E n s1 τ (.sign name' w B) := by
  simp only [programIn, h1, h2]

section Rows
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
include hν hI hB
theorem rowsOf_eq {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) :
    rowsOf (sid' s.blank sid) = rows y.job ML := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  obtain ⟨o, l, -⟩ := hI.joined _ hy' _ _ (by simpa [Proc.blank] using hb)
  rw [sid'_of_proc hI hB hy' (by simpa [Proc.blank] using hb)]
  have hc : #{i | (members s.blank sid i).isSome} = #{i | (listed ML i).isSome} := by
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and, listed, Option.isSome_map]
    exact (members_eq hν hI hB l i).1
  simp only [rowsOf, rows, hc]
  congr 2
  show (match task' s.blank y.job with | .keygen => none | .sign _ _ B => some B) = _
  cases y.job <;> rfl
end Rows

section Node
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
  {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
include hν hI hB

omit hν in
theorem prog_task {y : Proc κ} (hy : y ∈ s.procs) {S : Type} [CommRing S] [Algebra Fq S] (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) :
    programIn Γ H E n s1 τ (task' s.blank y.job) = programIn Γ H E n s1 τ (y.job.task (p := p) (s.key y).1 (s.key y).2.1) := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  cases hj : y.job with
  | keygen c => rfl
  | sign c a w B =>
    obtain ⟨n', hn'⟩ := List.mem_iff_getElem?.1 hy'
    obtain ⟨-, -, hs, -⟩ := hI.honest n' _ hn'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hs c a w B (by simp [Proc.blank, hj]))
    rw [stored_blank, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    have m := List.mem_of_find?_eq_some hk'
    have e := List.find?_some hk'
    simp only [decide_eq_true_eq] at e
    obtain ⟨-, -, -, -, -, -, -, -, V, -, -, d⟩ := hI.disk _ (blank_disk.2 ⟨k', m, rfl⟩)
    simp only at d
    rw [e.2] at d
    have en := name'_eq hB d
    simp only [task', Job.task, State.key, hj, Proc.blank] at *
    rw [hk']
    exact programIn_task n s1 τ w B (by rw [en]; rfl) (by rw [en]; rfl)

include G in
theorem node_shape {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) {D g u head}
    (hf : .datum (.first sid D g u) head ∈ s.log) (rest : View p) :
    (skeleton Γ H E (sid' s.blank sid) (view s.blank head rest)).2 = (node Γ H E s y D rest).2 ∧
    (skeleton Γ H E (sid' s.blank sid) (view s.blank head rest)).1.front.1 = (node Γ H E s y D rest).1.front.1 := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  rw [view_eq hB hf rest, skeleton_eq G H E _ D _ (s.key y).2.2 (tape D y.points) rest]
  have hsize : size (sid' s.blank sid) D = rows y.job ML * (#D - p.f) := by
    simp only [Engine.size, rowsOf_eq hν hI hB hy hb]
  have htask : (sid' s.blank sid).1 = task' s.blank y.job := by
    rw [sid'_of_proc hI hB hy' (by simpa [Proc.blank] using hb)]; rfl
  simp only [node, hb, Option.elim, program_eq, hsize, htask, prog_task hI hB H E hy, Plan.front_map]
  constructor <;> first | rfl | trivial
end Node

section Coin
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
include hν hI hB

theorem members_self {y : Proc κ} {n : ℕ} (hn : s.procs[n]? = some y) {sid ML} (hb : y.batch = some (sid, ML)) :
    members s.blank sid y.party = some n := by
  have hn' : s.blank.procs[n]? = some y.blank := by rw [blank_get, hn]; rfl
  have hy' := List.mem_of_getElem? hn'
  obtain ⟨o, l, -⟩ := hI.joined _ hy' _ _ (by simpa [Proc.blank] using hb)
  have hl := hI.listed _ hy' (sid, ML) (by simpa [Proc.blank] using hb)
  obtain ⟨n', e, y', hy'', hh, -⟩ := (members_eq hν hI hB l y.party).2 (hI.honest n _ hn').1 y.hello hl
  rw [e, hello_inj hν hI hy'' hn' hh]

theorem engine_member {s' : Engine.State p} (hp' : s'.procs = s.procs.map (proc' s.blank)) {y : Proc κ} {n : ℕ}
    (hn : s.procs[n]? = some y) {sid ML} (hb : y.batch = some (sid, ML)) :
    s'.member (sid' s.blank sid) y.party = some (proc' s.blank y) := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, List.mem_of_getElem? hn, rfl⟩
  have e := sid'_of_proc hI hB hy' (by simpa [Proc.blank] using hb)
  simp only [Engine.State.member, Option.filter_eq_some_iff, Option.bind_eq_some_iff, decide_eq_true_eq]
  refine ⟨⟨n, ?_, by rw [hp', List.getElem?_map, hn]; rfl⟩, rfl, ?_, ?_⟩
  · rw [e]; exact members_self hν hI hB hn hb
  · rw [e]; rfl
  · rw [e]; simp [proc', hb]

/-- The points of member `x` in `Gyre.Engine` are its points in the late game. -/
theorem pointsOf_eq {ω : Coins p} {s' : Engine.State p} (hR : Rel s.blank ω s s') {x : Proc κ} (hx : x ∈ s.procs) {sid ML}
    (hb : x.batch = some (sid, ML)) {W} (hW : x.seen = some W) {g u} (hf : .datum (.first sid W.D g u) W.head ∈ s.log)
    {i : Party p} (hi : i ∈ W.D) :
    pointsOf ω (members s.blank sid) (fun i => (g i).map (header' s.blank sid i)) i x.party = x.points i := by
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨nl, el⟩ := list_of_proc hI hB hx' (by simpa [Proc.blank] using hb)
  have t₀ := tested_first hI hB hx' (by simpa [Proc.blank] using hb) (by simpa [Proc.blank] using hW) hf i
  rw [if_pos hi] at t₀
  obtain ⟨-, k₀, hk, r⟩ := t₀
  rw [Option.mem_def] at hk
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  have hn' : s.blank.procs[n]? = some x.blank := by rw [blank_get, hn]; rfl
  have hm := member_eq (sid := sid) hν hI hB hn' rfl (by simp [Proc.blank, hb])
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at r
    have acc : s.blank.Accepted sid i k₀.digests x.party (x.points i) :=
      ⟨(x.blank, n), hm, g, ⟨sid, W, u, by simp [Proc.blank, hb], by simpa [Proc.blank] using hW, hf⟩, by simp [hk],
        by simp [Proc.blank, hC]⟩
    have hj : x.party ∉ p.C := (hI.honest n _ hn').1
    simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_pos hC]
    exact accepted hC hj acc
  · rw [if_neg hC] at r
    obtain ⟨z, hz, hzo⟩ := r
    rw [Option.mem_def, member_blank, Option.map_eq_some_iff] at hz
    obtain ⟨z', hz', ez⟩ := hz
    obtain ⟨zn, zp, zb⟩ := Late.member_spec (ρ := s) (Option.mem_def.2 hz')
    obtain ⟨Mz, ezb⟩ := batch_of zb
    have hmz := members_self hν hI hB zn ezb
    rw [zp] at hmz
    have := hR.points x hx (sid, ML) hb W hW i hi hC z' (Option.mem_def.2 hz')
    rw [this]
    simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_neg hC, hmz, Option.getD_some, Option.elim, el]
    rfl

theorem passed_of (hp : p.Ok) (hL : ¬ DealLuck s) {x : Proc κ} (hx : x ∈ s.procs) {sid ML}
    (hb : x.batch = some (sid, ML)) {W} (hW : x.seen = some W) {g u} (hf : .datum (.first sid W.D g u) W.head ∈ s.log) :
    Passed (members s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) x.party := by
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨nl, el⟩ := list_of_proc hI hB hx' (by simpa [Proc.blank] using hb)
  obtain ⟨o, l, -⟩ := hI.joined _ hx' _ _ (by simpa [Proc.blank] using hb)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  have hn' : s.blank.procs[n]? = some x.blank := by rw [blank_get, hn]; rfl
  have hj : x.party ∉ p.C := (hI.honest n _ hn').1
  have iso (i : Party p) := (members_eq hν hI hB l i).1
  refine ⟨?_, fun i hi => ?_⟩
  · have := (hI.lists _ _ _ _ _ l).2.2.1
    refine le_trans (le_of_eq ?_) this
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; exact iso i
  have t₀ := tested_first hI hB hx' (by simpa [Proc.blank] using hb) (by simpa [Proc.blank] using hW) hf i
  rw [if_pos hi] at t₀
  obtain ⟨-, k₀, hk, r⟩ := t₀
  rw [Option.mem_def] at hk
  refine ⟨header' s.blank sid i k₀, by simp [hk], ?_⟩
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at r
    obtain ⟨w, key, a, γ, u', -, -, -, r4, r5, r6, r7⟩ := r
    refine .inr ⟨pointsFor s.blank sid i k₀.digests, by simp [header', hC], ?_, ?_⟩
    · have hl := hI.listed _ hx' (sid, ML) (by simpa [Proc.blank] using hb)
      have hm := member_eq (sid := sid) hν hI hB hn' rfl (by simp [Proc.blank, hb])
      have acc : s.blank.Accepted sid i k₀.digests x.party (x.points i) :=
        ⟨(x.blank, n), hm, g, ⟨sid, W, u, by simp [Proc.blank, hb], by simpa [Proc.blank] using hW, hf⟩, by simp [hk],
          by simp [Proc.blank, hC]⟩
      simp only [passing, mem_filter, mem_univ, true_and]
      refine ⟨hj, (iso _).2 (by simp only [Proc.blank] at hl; simp [hl]), ?_⟩
      rw [accepted hC hj acc]
      have ex : x.blank.points i = x.points i := by simp [Proc.blank, hC]
      simp only [header', el, Option.elim, gamma_eq hI r4 r5]
      rw [← ex]; exact r7
    · by_contra hnf
      push Not at hnf
      exact hL (deal_luck hp hν hI hB hx hb hW hf hC hk hnf.2)
  · exact .inl (by simp [header', hC])

/-- A lock in `Gyre.Engine` rests on `f + 1` honest members with the same first transcript. -/
theorem quorum_of (hp : p.Ok) {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s' : Engine.State p}
    (hR : Rel s.blank ω s s') (hBa : Basic Γ H E ω s') {y : Proc κ} {n : ℕ} (hn : s.procs[n]? = some y) {sid ML}
    (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {g u} (hf : .datum (.first sid W.D g u) W.head ∈ s.log)
    (hlock : (skeleton Γ H E (sid' s.blank sid) (view s.blank W.head W.rest)).2 = true) :
    ∃ J : Finset (Party p), #J = p.f + 1 ∧ ∀ j ∈ J, ∃ (x : Proc κ) (m : ℕ), s.procs[m]? = some x ∧ x.party = j ∧
      x.batch.map (·.1) = some sid ∧ ∃ Wx ∈ x.seen, Wx.head = W.head ∧ Wx.D = W.D := by
  have hm := engine_member hν hI hB hR.procs hn hb
  have hview : (proc' s.blank y).view = view s.blank W.head W.rest := by simp [proc', hW]
  obtain ⟨L, hL, hLa⟩ := exists_lockedAt (hview ▸ hlock : (skeleton Γ H E (sid' s.blank sid) (proc' s.blank y).view).2 = true)
  obtain ⟨D, hd, V₁, o, rfl, -, -, -⟩ := hLa.shape
  rw [hview, view_eq hB hf] at hL
  have hL' := hL
  obtain ⟨U, hU⟩ := hL'
  simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hU
  obtain ⟨⟨rfl, rfl⟩, hU⟩ := hU
  have hpre : V₁ ++ [Event.shown o] <+: W.rest := ⟨U, by rw [← hU]; simp⟩
  obtain ⟨P, -, hc⟩ := hBa.shown _ _ _ (.dealt W.D (fun i => (g i).map (header' s.blank sid i)) :: V₁) o hm
    (by rw [hview, view_eq hB hf, List.cons_append]; exact hL)
  set A : Finset (Party p) := {i | s'.valid (sid' s.blank sid) (.shares (.dealt W.D (fun i => (g i).map (header' s.blank sid i)) :: V₁)
    (P.map (·.at i))) i}
  have hA : p.f + 1 ≤ #(A \ p.C) := by
    have := le_card_sdiff p.C A; have := hp.2.2.2; omega
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hA
  refine ⟨J, hJc, fun j hj => ?_⟩
  obtain ⟨hjA, hjC⟩ := mem_sdiff.1 (hJ hj)
  have hv := (mem_filter.1 hjA).2.2.resolve_left hjC
  obtain ⟨x, hx, hpx, ⟨sid₁, M₁⟩, hb₁, es, c, hc', ey⟩ := (hR.said _ _ _).1 hv
  rw [Option.mem_def] at hb₁
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, List.mem_of_getElem? hn, rfl⟩
  obtain ⟨o₁, l₁, -⟩ := hI.joined _ hx' _ _ (by simpa [Proc.blank] using hb₁)
  obtain ⟨o₀, l₀, -⟩ := hI.joined _ hy' _ _ (by simpa [Proc.blank] using hb)
  obtain rfl := sid_inj hν hI hB l₁ l₀ es.symm
  obtain ⟨cy, cr⟩ := c
  cases cy with
  | vouch _ => simp [claim'] at ey
  | vote => simp [claim'] at ey
  | shares Vd bd =>
    simp only [claim', Statement.shares.injEq] at ey
    obtain ⟨⟨Wx, hWx, -, ch⟩, -⟩ := hI.said x.blank hx' (.shares Vd bd) cr hc'
    obtain ⟨-, -, -, gx, ux, fx, -⟩ := hI.tested x.blank hx' _ (by simpa [Proc.blank] using hb₁) Wx hWx
    have ev := viewAt_eq hB ⟨_, _, _, _, fx⟩ ch
    have e2 : view s.blank Wx.head cr = view s.blank W.head V₁ := ev.symm.trans (ey.1.symm.trans (view_eq hB hf V₁).symm)
    obtain ⟨eh, -⟩ := view_inj hp hν hI hB fx hf e2
    obtain ⟨m, hm'⟩ := List.mem_iff_getElem?.1 hx
    rw [eh] at fx
    have := hB _ _ _ fx hf; simp only [Datum.first.injEq] at this
    exact ⟨x, m, hm', hpx, by simp [hb₁], Wx, by simpa [Proc.blank] using hWx, eh, this.2.1⟩

theorem coin_luck (hp : p.Ok) {Γ : Suite} (G : Γ.Good) {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s' : Engine.State p}
    (hIs : Inv ν s) (hR : Rel s.blank ω s s') (hBa : Basic Γ H E ω s') (hL : ¬ DealLuck s) {y : Proc κ} {n : ℕ}
    (hn : s.procs[n]? = some y) {sid ML} (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {g u}
    (hf : .datum (.first sid W.D g u) W.head ∈ s.log) {V₀ : View p} {r : Ext Fq} (hpre : V₀ ++ [.coin r] <+: W.rest)
    (hr : r ∈ badCoin Γ H E ω (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) V₀)
    (hlock : (skeleton Γ H E (sid' s.blank sid) (view s.blank W.head W.rest)).2 = true) : CoinLuck Γ H E s := by
  have hy := List.mem_of_getElem? hn
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  obtain ⟨J, hJc, hJ⟩ := quorum_of hν hI hB hp hR hBa hn hb hW hf hlock
  choose xf' mf hxf' using hJ
  let xf : Party p → Proc κ := fun j => if h : j ∈ J then xf' j h else y
  let mfn : Party p → ℕ := fun j => if h : j ∈ J then mf j h else 0
  have hxf : ∀ j ∈ J, s.procs[mfn j]? = some (xf j) ∧ (xf j).party = j ∧ (xf j).batch.map (·.1) = some sid ∧
      ∃ Wx ∈ (xf j).seen, Wx.head = W.head ∧ Wx.D = W.D := fun j hj => by
    simp only [xf, mfn, dif_pos hj]; exact hxf' j hj
  have hm := engine_member hν hI hB hR.procs hn hb
  have hview : (proc' s.blank y).view = view s.blank W.head W.rest := by simp [proc', hW]
  refine ⟨y, hy, (sid, ML), hb, W, hW, ?_, J, xf, hJc, fun j hj => ?_, V₀, r, hpre, ?_, ?_⟩
  · simp only [place, hW, Option.elim]
    rw [← (node_shape hν hI hB G H E hy hb hf W.rest).1]; exact hlock
  · obtain ⟨hm', hp', hb', Wx, hWx, eh, -⟩ := hxf j hj
    refine ⟨?_, by rw [Option.mem_def] at hWx; rw [hWx]; simp [eh]⟩
    rw [member_eq hν hIs hB hm' hp' hb']; rfl
  · have := hBa.fits _ _ _ (.dealt W.D (fun i => (g i).map (header' s.blank sid i)) :: V₀) (.coin r) hm (List.cons_ne_nil _ _)
      (by rw [hview, view_eq hB hf, List.cons_append]; exact List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
    rw [← (node_shape hν hI hB G H E hy hb hf V₀).2, view_eq hB hf]; exact this
  · have hP : ∀ j ∈ J, Passed (members s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) j := fun j hj => by
      obtain ⟨hm', hp', hb', Wx, hWx, eh, eD⟩ := hxf j hj
      obtain ⟨Mx, ex⟩ := batch_of hb'
      have := passed_of hν hI hB hp hL (List.mem_of_getElem? hm') ex (Option.mem_def.1 hWx) (g := g) (u := u) (by rw [eh, eD]; exact hf)
      rwa [eD, hp'] at this
    have hτ : tapeClear ω (members s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) =
        fun u => ∑ j ∈ J, weight J j * tape W.D (xf j).points u := by
      funext v
      obtain ⟨j₀, hj₀⟩ := card_pos.1 (by omega : 0 < #J)
      unfold tapeClear
      rw [← sum_weight_eval hp.1 J (by have := (tapePoly_at hp ω (hP j₀ hj₀) v).1; omega)]
      refine sum_congr rfl fun j hj => ?_
      rw [(tapePoly_at hp ω (hP j hj) v).2]
      congr 1
      obtain ⟨hm', hp', hb', Wx, hWx, eh, eD⟩ := hxf j hj
      obtain ⟨Mx, ex⟩ := batch_of hb'
      unfold tape
      refine sum_congr rfl fun i hi => ?_
      have := pointsOf_eq hν hI hB hR (List.mem_of_getElem? hm') ex (Option.mem_def.1 hWx) (g := g) (u := u)
        (by rw [eh, eD]; exact hf) (by rw [eD]; exact hi)
      rw [hp'] at this; simp only [this]
    have hc : clear Γ H E ω (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) = fun s1 =>
        programIn Γ H E (rows y.job ML * (#W.D - p.f)) s1 (fun u => ∑ j ∈ J, weight J j * tape W.D (xf j).points u)
          (y.job.task (p := p) (s.key y).1 (s.key y).2.1) := by
      funext s1
      have hsize : Engine.size (sid' s.blank sid) W.D = rows y.job ML * (#W.D - p.f) := by
        simp only [Engine.size, rowsOf_eq hν hI hB hy hb]
      have htask : (sid' s.blank sid).1 = task' s.blank y.job := by
        rw [sid'_of_proc hI hB hy' (by simpa [Proc.blank] using hb)]; rfl
      simp only [clear, hsize, htask, prog_task hI hB H E hy]
      rw [show (sid' s.blank sid).2 = members s.blank sid from rfl, hτ]
    have hr' : r ∈ badOf (clear Γ H E ω (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i))) V₀ := hr
    rw [hc] at hr'
    exact hr'
end Coin

theorem ends : Ends := by
  rintro p κ Γ G H E ω s s' a k m hp ⟨hν, hI, hB, -⟩ hIs hR hBa hL hk hex
  have hkm := List.mem_of_find?_eq_some hk
  have hka : k.name = a := by simpa using List.find?_some hk
  obtain ⟨-, -, -, -, -, -, -, -, Vn, -, -, d⟩ := hI.disk _ (blank_disk.2 ⟨k, hkm, rfl⟩)
  simp only [hka] at d
  have en := name'_eq hB d
  have hDL : ¬ DealLuck s := fun h => hL (.inr (.inl h))
  refine ⟨by rw [en], by rw [en], ⟨k.party, ?_⟩, fun hE => hex (excused_of hν hI hB hp ⟨_, _, _, _, d⟩ s' hR.said hE),
    born_eq hν hI hB s' hR.first, by rw [hR.first, List.map_map]; rfl, ?_⟩
  · simp only [Engine.State.stored, Option.isSome_map, hR.disk]
    refine List.find?_isSome.2 ⟨_, List.mem_map.2 ⟨k, hkm, rfl⟩, by simp [hka]⟩
  · rintro ⟨x', hx', M, hM, D, h, V, hv, hcase⟩
    rw [hR.procs] at hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
    have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
    simp only [proc', Option.mem_def, Option.map_eq_some_iff] at hM
    obtain ⟨⟨sid, ML⟩, hb, rfl⟩ := hM
    cases hW : y.seen with
    | none => simp [proc', hW] at hv
    | some W =>
      obtain ⟨-, -, -, g, u, hf, -⟩ := hI.tested _ hy' (sid, ML) (by simpa [Proc.blank] using hb) W (by simpa [Proc.blank] using hW)
      have hview : (proc' s.blank y).view = view s.blank W.head W.rest := by simp [proc', hW]
      rw [hview, view_eq hB hf] at hv
      simp only [List.cons.injEq, Event.dealt.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      have hsid : ((proc' s.blank y).task, members s.blank sid) = sid' s.blank sid := by
        rw [sid'_of_proc hI hB hy' (by simpa [Proc.blank] using hb)]; rfl
      rcases hcase with ⟨i, k', hk', v, hv', -, hnf⟩ | ⟨V₀, r, hpre, hr, hlock⟩
      · rw [Option.mem_def, Option.map_eq_some_iff] at hk'
        obtain ⟨k₀, hk₀, rfl⟩ := hk'
        by_cases hi : i ∈ p.C
        · simp only [header', if_pos hi, Option.mem_def, Option.some.injEq] at hv'
          subst hv'
          exact hDL (deal_luck hp hν hI hB hy hb hW hf hi hk₀ hnf)
        · simp [header', hi] at hv'
      · rw [hsid] at hr hlock
        rw [hview, view_eq hB hf] at hlock
        rw [← view_eq hB hf] at hlock
        exact hL (.inr (.inr (coin_luck hν hI hB hp G hIs hR hBa hDL hn hb hW hf hpre hr hlock)))
end Gyre.Late
