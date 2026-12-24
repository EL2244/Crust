import LargeTables.Proof.Engine.Tests.Lists
import LargeTables.Proof.Engine.Move.Given

/-! Off the lucky events a good log is sound. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting LargeTables.Engine.Move
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {ω : Omega G} {moved : Bool}

/-- All honest parties hold one view up to a digest that all have used. -/
theorem mates (F : Facts C X z τ) {rid j p k i} (hp : z.past rid j = some p) (hk : k ≤ p.L.taken) (hi : i ≤ pubs p.L.prog k)
    (h : (z.snap p).Others C j (p.upto k) k i) {l} (hl : l ∉ C) : ∃ p', z.past rid l = some p' ∧ k ≤ p'.L.taken ∧ p.L.prog = p'.L.prog ∧
      p.L.seen.take i = p'.L.seen.take i ∧ ∀ m ≤ i, p.digest m = p'.digest m := by
  by_cases e : l = j
  · subst e; exact ⟨p, hp, hk, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨p', a, b, c⟩ := h l hl e
  rw [snap_runs F hp, Option.mem_def] at a
  have one := F.one rid j l p p' hp a
  exact ⟨p', a, b, one, same_view F hp a hk b hi one (c.trans (upto_digest p hi))⟩
theorem notes_stand (F : Facts C X z τ) {rid j p k i} (hp : z.past rid j = some p) (hk : k ≤ p.L.taken) (hi : i ≤ pubs p.L.prog k) (i1 : 1 ≤ i)
    (hd : p.L.prog.depth ≤ k) (h : (z.snap p).Others C j (p.upto k) k i) :
    ∀ n c, p.L.seen[0]? = some (.notes n, c) → ∀ l ∉ C, ∃ p' ∈ (z.snap p).runs l, p.L.prog.depth ≤ p'.L.taken ∧ n l = p'.L.note := by
  intro n c e l hl
  obtain ⟨p', a, b, -, v, -⟩ := mates F hp hk hi h hl
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F a
  have e' : p'.L.seen[0]? = some (.notes n, c) := by
    have := congrArg (·[0]?) v
    simp only [List.getElem?_take, show 0 < i from i1, if_true] at this
    exact this ▸ e
  exact ⟨p', (snap_runs F hp l).trans a, hd.trans b, (ok.kinds 0 _ _ e').2⟩

section
variable (g : Given G C C' X η) (F : Facts C X z τ) (K : Kept C z τ) (hw : (world C C' false moved).weight ω τ ≠ 0)
include g F K hw
/-- After a passed test of form the batch fits. -/
theorem fits_form (nl : ¬ Lucky C C' false ω z) {rid j p} (hp : z.past rid j = some p) (hk : p.L.levels + 1 < p.L.taken) :
    (z.snap p).Fits C C' false ω p.L.prog := by
  by_contra unfit
  obtain ⟨S, sum, y, o, b, hb, he, uf⟩ := K.form rid j p hp hk
  have e : p.L.levels = p.L.prog.depth + 1 + p.L.prog.height := rfl
  obtain ⟨others, listed⟩ := not_not.1 uf
  have pb : p.L.prog.height + 1 ≤ pubs p.L.prog (p.L.levels + 1) := (pubs_one _).ge
  obtain ⟨n, st, -, -, ok, r⟩ := past_ok F hp
  refine nl ⟨rid, j, p, hp, by omega, notes_stand F hp hk.le pb (by omega) (by omega) others, .inr ⟨by omega, unfit, fun ρ hρ => ?_⟩⟩
  obtain ⟨f, hf, ev, -⟩ := has_list ρ g.ok.shown.2 y
  refine ⟨f, hf, fun l hl => (ev l (mem_univ _)).trans ?_⟩
  obtain ⟨p', a, le, one, -, dg⟩ := mates F hp hk.le pb others hl
  obtain ⟨n', st', -, -, ok', -⟩ := past_ok F a
  have lv : p'.L.levels = p.L.levels := by simp only [Live.levels, one]
  have coins : p'.L.formCoins = p.L.formCoins := by
    have h1 := ok.form (by omega); have h2 := ok'.form (by omega)
    rw [← one, ← dg _ le_rfl, h1] at h2
    exact (Option.some.inj h2).symm
  have tab : (z.snap p').table C C' ω.1 = (z.snap p).table C C' ω.1 := by simp only [Snap.table, Pub.snap, one]
  have key : (p.upto (p.L.levels + 1)).L.computed G.f' y l = (p'.upto (p'.L.levels + 1)).L.listed ((z.snap p).table C C' ω.1) l false := by
    by_cases lj : l = j
    · subst lj
      cases hp.symm.trans a
      have t : b = _ := pure_ne (factor_ne hw he)
      rw [table_eq (C' := C') F he rfl (p := p) (r ▸ hp) ω.1] at t
      exact (t ▸ hb : Live.Holds ..).1
    · rw [← tab]
      refine listed_eq F hw a false ?_
      have := listed l hl lj
      rw [lv]; exact r ▸ this
  have := congrFun key ρ
  simp only [Live.computed, Live.listed, Bool.false_eq_true, if_false] at this
  rw [if_pos (show ρ ∈ (p.upto _).L.prog.rings from hρ)] at this
  refine this.trans ?_
  rw [snap_points F hp a]
  have pts := upto_points (C' := C') p' (good_of g F a) (k := p'.L.levels + 1) (by simp only [Live.levels]; omega) false ((z.snap p).table C C' ω.1) l
  change p'.L.prog.formPoint l (((p'.upto _).as C' false l).points _ l) (if p'.L.levels < p'.L.levels + 1 then p'.L.formCoins else 0) ρ = _
  rw [pts, if_pos (by omega), coins, one]
  rfl
omit g K in
/-- The points of a passed last list. -/
theorem last_points {rid j p S sum y} {b : Prop} (hp : z.past rid j = some p) (hk : p.L.levels + 3 < p.L.taken) (hb : b)
    (he : ⟨.test j (p.upto (p.L.levels + 3)) S (.last sum y), b⟩ ∈ τ) (uf : ¬ z.Forges C j (p.upto (p.L.levels + 3)) (.last sum y))
    (good : p.L.prog.Good) {ρ} (hρ : ρ ∈ p.L.prog.rings) {l} (hl : l ∉ C) :
    listAt ρ G.f y ((G.kind ρ).pts.x l) = (G.kind ρ).glue ((z.snap p).points C C' false ω.1 l ρ <| .last ·) := by
  obtain ⟨others, listed⟩ := not_not.1 uf
  obtain ⟨n, st, -, -, ok, r⟩ := past_ok F hp
  obtain ⟨p', a, le, one, -, -⟩ := mates F hp hk.le (pubs_three _).ge others hl
  have lv : p'.L.levels = p.L.levels := by simp only [Live.levels, one]
  have tab : (z.snap p').table C C' ω.1 = (z.snap p).table C C' ω.1 := by simp only [Snap.table, Pub.snap, one]
  have key : (p.upto (p.L.levels + 3)).L.computed G.f y l = (p'.upto (p'.L.levels + 3)).L.listed ((z.snap p).table C C' ω.1) l true := by
    by_cases lj : l = j
    · subst lj
      cases hp.symm.trans a
      have t : b = _ := pure_ne (factor_ne hw he)
      rw [table_eq (C' := C') F he rfl (p := p) (r ▸ hp) ω.1] at t
      exact (t ▸ hb : Live.Holds ..).1
    · rw [← tab]
      refine listed_eq F hw a true ?_
      have := listed l hl lj
      rw [lv]; exact r ▸ this
  have := congrFun key ρ
  simp only [Live.computed, Live.listed, if_true] at this
  rw [if_pos (show ρ ∈ (p.upto _).L.prog.rings from hρ)] at this
  refine this.trans ?_
  rw [snap_points F hp a]
  have pts := upto_points (C' := C') p' (one ▸ good) (k := p'.L.levels + 3) (by simp only [Live.levels]; omega) false ((z.snap p).table C C' ω.1) l
  change p'.L.prog.lastPoint (((p'.upto _).as C' false l).points _ l) ρ = _
  rw [pts, Program.lastPoint, if_pos (one ▸ hρ)]
  rfl
omit g F K hw in
theorem glue_extend (ρ : G.Rg) (S : Finset G.H) (y : G.H → Fin (G.kind ρ).d → G.P ρ) (a : G.P ρ) :
    (G.kind ρ).glue (fun t => (G.kind ρ).extend S (y · t) a) = ∑ l ∈ S, (G.kind ρ).up ((G.kind ρ).pts.weight a S l) * (G.kind ρ).glue (y l) := by
  simp only [Kind.glue, Ring.extend, sum_smul, mul_smul, mul_sum, ← Algebra.smul_def, smul_sum]
  exact sum_comm
/-- At a first pass the batch fits, and all honest parties have sent the last list. -/
theorem first_fits (nl : ¬ Lucky C C' false ω z) {Pr S y r} (he : ⟨.first Pr S y, r⟩ ∈ τ) :
    S.Fits C C' false ω Pr ∧ ∀ l ∉ C, ∃ p ∈ S.runs l, p.L.levels + 3 ≤ p.L.taken := by
  obtain ⟨j, p, own, rfl, tk, B, -⟩ := F.firsts Pr S y r he
  obtain ⟨p', hp', le, eq, -⟩ := B j p own
  have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
  have lv : p.L.levels = p'.L.prog.depth + 1 + p'.L.prog.height := by simp only [Live.levels, pp]
  have all : ∀ l ∉ C, ∃ q ∈ S.runs l, p.L.levels + 3 ≤ q.L.taken := fun l hl => by
    by_cases lj : l = j
    · exact ⟨p, lj ▸ own, by omega⟩
    obtain ⟨q', h1, h2, -⟩ := (K.tight _ he j p own).2.2 (by omega) l hl lj
    exact ⟨q', h1, h2⟩
  have full : Full C S p'.L.prog.depth := fun l hl => let ⟨q, a, b⟩ := all l hl; ⟨q, a, by omega⟩
  refine ⟨pp ▸ fits_of g F hp' B full false ω (fits_form g F K hw nl hp' (by simp only [Live.levels]; omega)), fun l hl => ?_⟩
  obtain ⟨q, a, b⟩ := all l hl
  obtain ⟨q', hq', -, eq', -⟩ := B l q a
  have : q.L.prog = p'.L.prog := by rw [eq']; exact (F.one _ j l p' q' hp' hq').symm
  exact ⟨q, a, by simp only [Live.levels, this]; omega⟩
/-- Given wires fit, from the fit at earlier first passes alone. -/
theorem given_fits' (reach : Reach C C' X z τ) (nl : ¬ Lucky C C' false ω z)
    (Pr : G.Program) (ρ : G.Rg) (x : G.Wire ρ) : (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (z.given Pr ρ x) := by
  have ans : Answered C C' false ω τ := answered_of_weight hw
  have zero {y : G.H → G.P ρ} (h : ∀ l, y l = 0) : (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) y := fits_congr (Ring.Has.zero _ _ _).fits fun l _ => h l
  cases r : Pr.role ρ x with
  | stored l =>
    by_cases c : G.storedAt ρ l = (Pr.shape ρ x).used
    · cases e : z.store ρ l with
      | none => exact zero fun j => by simp [Pub.given, Program.given, r, e]
      | some y => exact fits_congr (by simpa only [c, Ring.Shape.deg] using store_fits reach ρ l y e) fun j _ => by simp [Pub.given, Program.given, r, e, c]
    · exact zero fun j => by simp [Pub.given, Program.given, r, c]
  | carried ρ' g' x' map =>
    cases e : z.made g' with
    | none => exact zero fun j => by simp [Pub.given, Program.given, r, Pub.outs, e]
    | some m =>
      obtain ⟨P₀, S, y, he⟩ := made_peek reach g' m e
      have a := pure_ne (ans _ he)
      simp only [Bool.false_eq_true, if_false, Option.some.injEq] at a
      by_cases c : P₀.output ρ' x' ∧ (P₀.shape ρ' x').used = (Pr.shape ρ x).used
      swap
      · refine zero fun j => ?_
        by_cases o : P₀.output ρ' x'
        · simp [Pub.given, Program.given, r, Pub.outs, e, a, o, not_and.1 c o]
        · simp [Pub.given, Program.given, r, Pub.outs, e, a, o]
      obtain ⟨j₀, p₀, own₀, rfl, -, B, -⟩ := F.firsts _ S y _ he
      obtain ⟨q₀, hq₀, -, eq₀, -⟩ := B j₀ p₀ own₀
      have pp : p₀.L.prog = q₀.L.prog := by rw [eq₀]; rfl
      obtain ⟨fit, all⟩ := first_fits g F K hw nl he
      obtain ⟨q, d, sl, hq⟩ := snap_eq (C' := C') (fake := false) (S := S) (Pr := p₀.L.prog) (fun l hl => by
        obtain ⟨u, a, -⟩ := all l hl
        obtain ⟨u', a', -, eq, -⟩ := B l u a
        exact ⟨u, a, by rw [eq, upto_prog, pp]; exact (F.one _ j₀ l q₀ u' hq₀ a').symm⟩) ω.1
      obtain ⟨m₀, h₀⟩ := Ring.fits_iff.1 (prog_fits (pp ▸ good_of g F hq₀) (fun l hl => (hq l hl).2) fit x' fun n => absurd c.1 n)
      have lt : (p₀.L.prog.shape ρ' x').deg G.f < #Cᶜ := (Ring.Shape.deg_le ..).trans_lt (honest_lt g)
      have := ((h₀.extended lt univ).moved map).fits
      simp only [Ring.Shape.deg, c.2] at this
      exact fits_congr this fun j _ => by simp [Pub.given, Program.given, r, Pub.outs, e, a, c.1, c.2, Snap.vectors, Ring.extend]
  | _ => exact zero fun j => by simp [Pub.given, Program.given, r]
theorem wires_fit (hF : StepFacts) (reach : Reach C C' X z τ) (good : z.Good) (nl : ¬ Lucky C C' false ω z) {rid j p} (hp : z.past rid j = some p)
    (all : ∀ l ∉ C, (z.past rid l).isSome) (fit : (z.snap p).Fits C C' false ω p.L.prog) (ρ x) :
    (G.kind ρ).Fits Cᶜ G.f' fun l => (z.snap p).points C C' false ω.1 l ρ (.prog x) := by
  have gv := givens hF g reach good (answered_of_weight hw)
  have one {l u} (a : z.past rid l = some u) : u.L.prog = p.L.prog := (F.one _ j l p u hp a).symm
  obtain ⟨q, d, sl, hq⟩ := snap_eq (C' := C') (fake := false) (S := z.snap p) (Pr := p.L.prog)
    (fun l hl => let ⟨u, a⟩ := Option.isSome_iff_exists.1 (all l hl); ⟨u, (snap_runs F hp l).trans a, one a⟩) ω.1
  obtain ⟨f, a, b⟩ := prog_fits (good_of g F hp) (fun l hl => (hq l hl).2) fit x fun _ => by
    obtain ⟨f, a, b⟩ := given_fits' g F K hw reach nl p.L.prog ρ x
    exact ⟨f, a, fun l hl => (b l (mem_univ l)).trans (by
      have h := (snap_runs F hp l).symm.trans (hq l hl).1
      rw [← one h]; exact (gv.given rid l _ h ρ x).symm)⟩
  exact ⟨f, a.trans (Ring.Shape.deg_le ..), b⟩
/-- At a pass all rows hold. -/
theorem rows_hold (hF : StepFacts) (reach : Reach C C' X z τ) (good : z.Good) (nl : ¬ Lucky C C' false ω z) (nh : ¬ Has (LastHit C C' false ω) τ) {rid j p} (hp : z.past rid j = some p)
    (hk : p.L.levels + 3 < p.L.taken) : p.L.prog.RowsHold ((z.snap p).values C C' false ω.1) := by
  intro ρ hρ row
  by_contra bad
  have e : p.L.levels = p.L.prog.depth + 1 + p.L.prog.height := rfl
  have fit := fits_form g F K hw nl hp (by omega)
  obtain ⟨S, sum, y, b, hb, he, due, uf⟩ := K.last rid j p hp hk
  have others := (not_not.1 uf).1
  have pb : p.L.prog.height + 3 ≤ pubs p.L.prog (p.L.levels + 3) := (pubs_three _).ge
  refine nl ⟨rid, j, p, hp, by omega, notes_stand F hp hk.le pb (by omega) (by omega) others, .inl ⟨fit, ρ, hρ, ⟨row, bad⟩, ?_⟩⟩
  obtain ⟨l, q, S₀, m, he₀, r, first⟩ := K.lead rid j p hp hk.le
  obtain ⟨own, B, -⟩ := F.peeks _ he₀ l q S₀ rfl
  obtain ⟨p₀, hp₀, le, eq, -⟩ := B l q own
  rw [r] at B hp₀
  obtain ⟨_, _, -, -, ok₀, -⟩ := past_ok F hp₀
  obtain ⟨p', a, -, one, v, -⟩ := mates F hp hk.le pb others ok₀.honest
  cases (Option.mem_def.1 hp₀).symm.trans a
  have qp : q.L.prog = p.L.prog := by rw [eq]; exact one.symm
  have lv : q.L.levels = p.L.levels := by simp only [Live.levels, qp]
  have tk : q.L.taken = p.L.levels + 3 := lv ▸ first.2.1
  have full : Full C S₀ p.L.prog.depth := fun l' hl' => by
    by_cases c : l' = l
    · exact ⟨q, c ▸ own, by omega⟩
    obtain ⟨q', h1, h2, -⟩ := (K.tight _ he₀ l q own).2.1 (by omega) l' hl' c
    exact ⟨q', h1, by omega⟩
  have seen : q.L.seen = p.L.seen.take (p.L.prog.height + 3) := by
    rw [eq, v, tk]; simp only [Past.upto, ← one]; rw [e, pubs_three]
  have vals := values_eq g F hp B full false ω.1
  by_contra nz
  refine nh ⟨_, he₀, first, qp ▸ fits_of g F hp B full false ω fit, fun ρ x => fits_congr (wires_fit g F K hw hF reach good nl hp
    (fun l hl => let ⟨_, a, _⟩ := mates F hp hk.le pb others hl; a ▸ rfl) fit ρ x) fun l hl => by
      simp only [points_eq g F hp B full false ω.1 (mem_compl.1 hl)], ρ, qp ▸ hρ, ?_, fun c => nz ?_⟩
  · have h1 := ((has_list ρ g.ok.shown.1 y).subset (subset_univ Cᶜ)).congr
      (fun l hl => last_points F hw hp hk hb he uf (good_of g F hp) hρ (mem_compl.1 hl)) fun _ => rfl
    have h2 := h1.slot subset_rfl ((f_le (G := G)).trans_lt (honest_lt g)) G.base
    have bl : q.L.blinded = (p.upto (p.L.levels + 3)).L.blinded := by
      simp only [Live.blinded, seen, qp, Past.upto]; rw [e, pubs_three]
    rw [vals, qp, Program.lastPoint, if_pos hρ, bl, ← due.2 ρ hρ, ← h2]
    exact congrArg (· + _) (glue_extend ρ Cᶜ _ _)
  · have := c.2.1
    rwa [vals, qp, seen, error_take _ _ _ _ ((length_le_height hρ).trans_lt (by omega))] at this
end

theorem stepSound (hF : StepFacts) (hK : StepKept) : StepSound := by
  intro G C C' X η g z τ ω reach good hw nl nh e he
  have F := hF G C C' X η g z τ reach good.1
  have K := hK G C C' X η g z τ reach good
  obtain ⟨q, r⟩ := e
  cases q with
  | send j p S =>
    intro c
    obtain ⟨own, B, -⟩ := F.peeks _ he j p S rfl
    obtain ⟨p', hp', le, eq, -⟩ := B j p own
    have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
    have lv : p.L.levels = p'.L.prog.depth + 1 + p'.L.prog.height := by simp only [Live.levels, pp]
    have := c.1
    refine pp ▸ fits_of g F hp' B (fun l hl => ?_) false ω (fits_form g F K hw nl hp' (by simp only [Live.levels]; omega))
    by_cases lj : l = j
    · exact ⟨p, lj ▸ own, by omega⟩
    obtain ⟨q', h1, h2, -⟩ := c.2 l hl lj
    exact ⟨q', h1, by omega⟩
  | first Pr S y =>
    obtain ⟨j, p, own, rfl, tk, B, -⟩ := F.firsts Pr S y r he
    obtain ⟨p', hp', le, eq, -⟩ := B j p own
    have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
    have lv : p.L.levels = p'.L.prog.depth + 1 + p'.L.prog.height := by simp only [Live.levels, pp]
    have all : ∀ l ∉ C, ∃ q ∈ S.runs l, p.L.levels + 3 ≤ q.L.taken := fun l hl => by
      by_cases lj : l = j
      · exact ⟨p, lj ▸ own, by omega⟩
      obtain ⟨q', h1, h2, -⟩ := (K.tight _ he j p own).2.2 (by omega) l hl lj
      exact ⟨q', h1, h2⟩
    have full : Full C S p'.L.prog.depth := fun l hl => let ⟨q, a, b⟩ := all l hl; ⟨q, a, by omega⟩
    refine ⟨pp ▸ fits_of g F hp' B full false ω (fits_form g F K hw nl hp' (by simp only [Live.levels]; omega)), ?_, fun l hl => ?_⟩
    · rw [values_eq g F hp' B full, pp]
      exact rows_hold g F K hw hF reach good nl nh hp' (by simp only [Live.levels]; omega)
    · obtain ⟨q, a, b⟩ := all l hl
      obtain ⟨q', hq', -, eq', -⟩ := B l q a
      have : q.L.prog = p'.L.prog := by rw [eq']; exact (F.one _ j l p' q' hp' hq').symm
      exact ⟨q, a, by simp only [Live.levels, this]; omega⟩
  | test => trivial
  | result => trivial

end LargeTables.Engine.Tests
