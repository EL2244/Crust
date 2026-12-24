import LargeTables.Proof.Engine.Luck.Lucky
import LargeTables.Proof.Engine.Move.Reach
import LargeTables.Proof.Engine.Move.Calm
import LargeTables.Proof.Engine.Marked

/-! The chance that weights or coins lower the ideal of the error, in a ring with further rows. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {s s' : Pub G} {d : Draw G} {fake : Bool} {ω : Omega G}

variable (C C' fake ω) in
def held (s : Pub G) (p : Past G) : G.H → G.Pts := (s.snap p).points C C' fake ω.1
/-- The newest weights or coin of the view lower the ideal. -/
def Lowers (P : G.Program) (w : G.Slotted) (v : G.Seen) (ρ : G.Rg) : Prop :=
  (v.length = 1 ∧ ¬ ∀ z : G.Row ρ, algebraMap _ _ (P.rowValue w z) ∈ Ideal.span {P.error w v ρ 0}) ∨
  ∃ i < (P.blocks ρ).length, v.length = i + 2 ∧ ¬ (P.error w v ρ i ∈ Ideal.span {P.error w v ρ (i + 1)} ∧ ∀ m : Fin 14,
    m.val < 2 * (P.blocks ρ).getD i 0 - 2 → P.slip w v ρ i m ∈ Ideal.span {P.error w v ρ (i + 1)})
variable (C) in
def Sinks (P : G.Program) (y : G.H → G.Pts) (v : G.Seen) : Prop := ∃ ρ ∈ (univ.filter fun ρ => Nonempty (G.Further ρ)), ρ ∈ P.rings ∧ Lowers P (through Cᶜ y) v ρ
variable (C C' fake ω) in
def Sunk (s : Pub G) : Prop := ∃ rid j p v g, s.past rid j = some p ∧ Leads s.tab rid v g ∧ Noted C s rid v ∧ Sinks C p.L.prog (held C C' fake ω s p) v
variable (C C' fake ω) in
def Sink (s : Pub G) : (z : G.Hash) → Hash.Ans G z → Prop
  | .chain r g e, a => ∃ rid j p v, s.past rid j = some p ∧ Leads s.tab rid v g ∧ v.length = r ∧ Sinks C p.L.prog (held C C' fake ω s p) (v ++ [(e, a.2)])
  | _, _ => False
theorem sunk_step (g : Given G C C' X η) (st : Step C X s s' d) (b : Base C X s) (b' : Base C X s') (k : Clean s) (k' : Clean s') (nc : ¬ s'.clash)
    (ne : ¬ s'.early) (h : Sunk C C' fake ω s') : Sunk C C' fake ω s ∨ ∃ z a, d = .hash z a ∧ s.tab z = none ∧ Sink C C' fake ω s z a := by
  obtain ⟨rid, j, p', v, dg, hp', ld, ⟨n, c₀, h₀, nt⟩, bad⟩ := h
  have old (l) (hl : l ∉ C) : ∃ q q', s.past rid l = some q ∧ s'.past rid l = some q' ∧ Kept q q' ∧ q.L.prog.depth ≤ q.L.taken ∧ n l = q.L.note := by
    obtain ⟨q', u, t, m⟩ := nt l hl
    rcases st.2.1.late g b' k u t with ⟨q, w, t⟩ | ⟨_, _, _, _, _, x⟩
    · obtain ⟨q'', u', kp⟩ := st.2.1.past b k' w
      cases u.symm.trans u'
      exact ⟨q, q', w, u, kp, t, m.trans (kp.late t).2⟩
    · exact absurd (x ⟨n, ld.head h₀, nt⟩) ne
  obtain ⟨p, _, hp, u, kp, -⟩ := old j (honest b' hp')
  cases hp'.symm.trans u
  have nt' {v : G.Seen} (h₀ : v[0]? = some (.notes n, c₀)) : Noted C s rid v := ⟨n, c₀, h₀, fun l hl => let ⟨q, _, a, _, _, x⟩ := old l hl; ⟨q, a, x⟩⟩
  have same : held C C' fake ω s' p' = held C C' fake ω s p := by
    obtain ⟨m, a, -, y⟩ := past_iff.1 hp
    have kn := st.2.2 (b.runs _ _ _ _ y).known
    funext l
    simp only [held, Snap.points, Pub.snap, Snap.table, kn, kp.fixed.1, b.past_rid hp, b'.past_rid hp']
    by_cases hl : l ∈ C
    · have x : s.past rid l = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => honest b e hl
      have x' : s'.past rid l = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => honest b' e hl
      rw [x, x']
    · obtain ⟨q, q', a, a', kq, t, -⟩ := old l hl
      obtain ⟨f₁, f₂, f₃, f₄⟩ := kq.fixed
      cases fake <;> simp only [a, a', Option.map_some, Option.getD_some, Past.as, Bool.false_eq_true, if_false, if_true, Live.points, Live.drafts, f₁, f₂, f₃, f₄,
        (kq.late t).1, kq.fake]
  rw [same, kp.fixed.1] at bad
  have stay (t : s'.tab = s.tab) : Sunk C C' fake ω s := ⟨rid, j, p, v, dg, hp, t ▸ ld, nt' h₀, bad⟩
  cases d with
  | hash z a =>
    obtain ⟨t, ag, -, cl⟩ := st.1
    rcases hz : s.tab z with _ | a'
    swap
    · exact .inl (stay (by rw [t, ag a' hz, ← hz, update_eq_self]))
    rw [t] at ld
    have ld' := ld.old hz fun x => nc (cl.2 (.inr x))
    clear ld
    rcases ld' with ld | ⟨v₀, g₀, e, a', u, ld, rfl, rfl⟩
    · exact .inl ⟨rid, j, p, v, dg, hp, ld, nt' h₀, bad⟩
    · cases u; exact .inr ⟨_, _, rfl, hz, rid, j, p, v₀, hp, ld, rfl, bad⟩
  | _ => exact .inl (stay st.1.1)
variable (C C' fake ω) in
/-- A view with all honest notes and all levels, on which D does not generate the ideal. -/
def Dropped (z : Pub G) : Prop := ∃ rid j, ∃ p ∈ z.past rid j, let S := z.snap p; let Pr := p.L.prog; let w := S.values C C' fake ω.1
  p.L.levels ≤ p.L.taken ∧ (∀ n c, p.L.seen[0]? = some (.notes n, c) → ∀ l ∉ C, ∃ p' ∈ S.runs l, Pr.depth ≤ p'.L.taken ∧ n l = p'.L.note) ∧
  ∃ ρ ∈ Pr.rings, ¬ Pr.reach w p.L.seen ρ ≤ Ideal.span {Pr.error w p.L.seen ρ (Pr.blocks ρ).length}
theorem sunk_of (b : Base C X s) (k : Clean s) (h : Dropped C C' fake ω s) : Sunk C C' fake ω s := by
  obtain ⟨rid, j, p, hp, lv, nt, ρ, hρ, bad⟩ := h
  have r := b.past_rid hp
  obtain ⟨m, a, -, y⟩ := past_iff.1 hp
  have rb := b.runs _ _ _ _ y
  have len : p.L.prog.height + 1 ≤ p.L.seen.length := by rw [rb.shaped.seen]; unfold pubs Live.levels at *; split_ifs <;> omega
  have ld : ∀ i ≤ p.L.seen.length, Leads s.tab rid (p.L.seen.take i) (p.digest i) := fun i hi => by
    induction i with
    | zero => exact r ▸ .base
    | succ i ih =>
      have e : p.L.seen[i]? = some (p.L.seen[i].1, p.L.seen[i].2) := by simp
      have := Leads.step (a := (_, _)) (ih (by omega)) (by rw [List.length_take_of_le (by omega)]; exact rb.tabled.chain _ _ _ e)
      rwa [← List.take_succ_eq_append_getElem] at this
  have nt' (i) (hi : 1 ≤ i) : Noted C s rid (p.L.seen.take i) := by
    have e : p.L.seen[0]? = some (p.L.seen[0].1, p.L.seen[0].2) := by simp
    have kd := rb.shaped.kinds _ _ _ e
    generalize p.L.seen[0].1 = x at e kd
    cases x with
    | notes n =>
      refine ⟨n, _, by rw [List.getElem?_take_of_lt hi]; exact e, fun l hl => ?_⟩
      obtain ⟨q, u, t⟩ := nt n _ e l hl
      have u' : s.past rid l = some q := r ▸ u
      obtain ⟨_, _, -, y'⟩ := past_iff.1 u'
      exact ⟨q, u', same_prog k.apart rb (b.runs _ _ _ _ y') (r.trans (b.past_rid u').symm) ▸ t⟩
    | _ => simp at kd
  have le : (p.L.prog.blocks ρ).length ≤ p.L.prog.height := le_sup (f := fun ρ => (p.L.prog.blocks ρ).length) hρ
  have c : Nonempty (G.Further ρ) := by_contra fun c => bad (by simp only [Program.reach, if_neg c, le_refl])
  by_contra cold
  have no (i) (hi : i ≤ (p.L.prog.blocks ρ).length) : ¬ Lowers p.L.prog (through Cᶜ (held C C' fake ω s p)) (p.L.seen.take (i + 1)) ρ := fun x =>
    cold ⟨rid, j, p, _, _, hp, ld (i + 1) (by omega), nt' _ (by omega), ρ, by simpa using c, hρ, x⟩
  set w := through Cᶜ (held C C' fake ω s p)
  have cut (i m) (hm : m ≤ i) := error_congr (P := p.L.prog) (ρ := ρ) (v := p.L.seen.take (i + 1)) (v' := p.L.seen) w m fun u hu => List.getElem?_take_of_lt (by omega)
  have up (i) (hi : i ≤ (p.L.prog.blocks ρ).length) : (∀ z : G.Row ρ, algebraMap _ _ (p.L.prog.rowValue w z) ∈ Ideal.span {p.L.prog.error w p.L.seen ρ i}) ∧
      ∀ u < i, ∀ m : Fin 14, m.val < 2 * (p.L.prog.blocks ρ).getD u 0 - 2 → p.L.prog.slip w p.L.seen ρ u m ∈ Ideal.span {p.L.prog.error w p.L.seen ρ i} := by
    induction i with
    | zero => exact ⟨by_contra fun x => no 0 hi (.inl ⟨List.length_take_of_le (by omega), by rwa [cut 0 0 le_rfl]⟩), nofun⟩
    | succ i ih =>
      obtain ⟨e₁, e₂⟩ := not_not.1 fun x => no (i + 1) hi (.inr ⟨i, hi, List.length_take_of_le (by omega), x⟩)
      rw [cut _ _ le_rfl, cut _ i (by omega)] at e₁
      simp only [cut _ _ le_rfl, Program.slip_congr (v := p.L.seen.take (i + 1 + 1)) (v' := p.L.seen) (i := i) fun u hu => List.getElem?_take_of_lt (by omega)] at e₂
      have sub := (Ideal.span_singleton_le_iff_mem _).2 e₁
      refine ⟨fun z => sub ((ih (by omega)).1 z), fun u hu m hm => ?_⟩
      obtain rfl | lt : u = i ∨ u < i := by omega
      exacts [e₂ m hm, sub ((ih (by omega)).2 u lt m hm)]
  refine bad ?_
  simp only [Program.reach, if_pos c]
  refine Ideal.span_le.2 ?_
  rintro _ (⟨z, rfl⟩ | ⟨i, hi, m, hm, rfl⟩)
  exacts [(up _ le_rfl).1 z, (up _ le_rfl).2 i hi m hm]
theorem sink_le (g : Given G C C' X η) (b : Base C X s) (k : Clean s) (z : G.Hash) :
    mean (Hash.law G z) (fun a => ind (Sink C C' fake ω s z a)) ≤ .ofReal (14 * G.spare) := by
  by_cases ex : ∃ a, Sink C C' fake ω s z a
  swap
  · exact mean_le _ fun a _ => (ind_neg fun h => ex ⟨a, h⟩).le.trans zero_le
  obtain ⟨a₀, h₀⟩ := ex
  cases z with
  | name x => exact h₀.elim
  | form x => exact h₀.elim
  | chain r dg e =>
    obtain ⟨rid, j, p, v, hp, ld, rfl, -⟩ := h₀
    obtain ⟨_, _, -, y⟩ := past_iff.1 hp
    obtain ⟨good, -⟩ := good_prog g b y
    show mean (unif (G.Dg × G.Coins)) _ ≤ _
    rw [mean_unif_prod]
    refine mean_le _ fun a _ => le_trans (mean_ind_mono _ (E' := fun c => Sinks C p.L.prog (held C C' fake ω s p) (v ++ [(e, c)])) fun c _ h => ?_) ?_
    · obtain ⟨rid', j', p', v', hp', ld', l, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ld.unique k.apart ld' rfl (.inl l.symm)
      have e₁ := (same_pts (C' := C') (ω := ω) b k hp hp').1
      rwa [show held C C' fake ω s p' = held C C' fake ω s p by simp only [held, Pub.snap, e₁, b.past_rid hp, b.past_rid hp'], e₁] at h
    refine (mean_ind_exists_le _ _ _).trans ((sum_le_sum (g := fun ρ => (14 : ℝ≥0∞) / SeedEngine.residues (G.Λ ρ)) fun ρ _ => ?_).trans (le_of_eq ?_))
    swap
    · rw [Setting.spare, mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine sum_congr rfl fun ρ _ => ?_
      rw [mul_one_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast residues_pos _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    by_cases hρ : ρ ∈ p.L.prog.rings
    swap
    · exact mean_le _ fun c _ => (ind_neg fun h => hρ h.1).le.trans zero_le
    cases v using List.reverseRec with
    | nil =>
      refine le_trans (mean_ind_mono _ fun c _ h => ?_) ((Program.rows_drop good hρ (through Cᶜ (held C C' fake ω s p)) e).trans two_le)
      rcases h.2 with h | ⟨i, -, h, -⟩
      exacts [h.2, by simp at h]
    | append_singleton u x =>
      have lu : (u ++ [x]).length = u.length + 1 := by simp
      generalize u ++ [x] = v at *
      by_cases up : u.length < (p.L.prog.blocks ρ).length
      · refine le_trans (mean_ind_mono _ fun c _ h => ?_) (Program.level_drop good hρ (through Cᶜ (held C C' fake ω s p)) lu up e)
        rcases h.2 with h | ⟨i, -, h₂, h₃⟩
        · have := h.1; simp [lu] at this
        · obtain rfl : i = u.length := by simp [lu] at h₂; omega
          exact h₃
      · refine mean_le _ fun c _ => (ind_neg fun h => ?_).le.trans zero_le
        rcases h.2 with h | ⟨i, h₁, h₂, -⟩
        · have := h.1; simp [lu] at this
        · simp [lu] at h₂; omega

section
variable (W : Peeks.World (Peek.Ans (G := G)) (Omega G))
theorem mean_on (ω : Omega G) (c : G.Call) {s : Pub G × Log G} (hs : Reach C C' X s.1 s.2) {Ψ : Pub G × Log G → ℝ≥0∞}
    {Φ : Draw G → ℝ≥0∞} {B} (h : ∀ d s' τ', Reach C C' X s' τ' → Step C X s.1 s' d → Ψ (s', τ') ≤ Φ d) (hB : Laws c s.1 Φ B) :
    mean (under (W.host ω) (whole C C' X) c s) (fun r => Ψ r.2) ≤ B := by
  have reach : ∀ r ∈ (under (W.host ω) (whole C C' X) c s).support, Reach C C' X r.2.1 r.2.2 := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .step c (r := y.1) hs fun e => ends_support _ ω e y hy ⟨rfl, rfl⟩
  rw [mean_congr _ (g' := fun r => if Reach C C' X r.2.1 r.2.2 then Ψ r.2 else 0) fun r hr => (if_pos (reach r hr)).symm]
  rw [under, mean_map]
  refine mean_whole _ ω c s.1 s.2 (Ψ := fun s' τ' => if Reach C C' X s' τ' then Ψ (s', τ') else 0) (fun d s' τ' st => ?_) hB
  split_ifs with r
  exacts [h d s' τ' r st, zero_le]
theorem dropped_le (g : Given G C C' X η) {α : Type} (A : Prog G.Call (Call.Ans G) α) {N : Setting.Counts} (hN : N.Bound A) :
    avgOn C C' X W A (fun ω _ z _ => ind (z.Good ∧ Dropped C C' fake ω z)) ≤ N.calls * .ofReal (14 * G.spare) := by
  set δ : ℝ≥0∞ := .ofReal (14 * G.spare)
  simp only [avgOn, Peeks.World.run, mean_bind, mean_map]
  refine mean_le _ fun ω _ => le_trans (le_of_eq (mean_lawWith_serve _ _ A {} [] fun r => ind (r.1.2.Good ∧ Dropped C C' fake ω r.1.2))) ?_
  let Ψ (m : ℕ) (s : Pub G × Log G) : ℝ≥0∞ := if Reach C C' X s.1 s.2 then
    if s.1.clash ∨ s.1.early then 0 else ind (Sunk C C' fake ω s.1) + m * δ else ⊤
  refine (budget (fun m _ s => Ψ m s) (fun s => ind (s.1.Good ∧ Dropped C C' fake ω s.1)) (fun c s m n hm _ => ?_) (fun m n s => ?_)
    (calls_hashes hN) (calls_hashes hN) ({}, [])).trans ?_
  · by_cases hs : Reach C C' X s.1 s.2
    swap; · exact le_top.trans_eq (if_neg hs).symm
    set m' := m - (hashes c).toNat
    by_cases cl : s.1.clash ∨ s.1.early
    · refine mean_on W ω c hs (Φ := fun _ => 0) (Ψ := Ψ m') (fun d s' τ' r st => ?_) ⟨zero_le, by simp, by simp, by simp⟩
      simp only [Ψ, if_pos r, if_pos (cl.imp st.1.clash st.2.1.early), le_refl]
    have k := hs.clean fun x => cl (.inl x)
    simp only [Ψ, if_pos hs, if_neg cl]
    let Φ : Draw G → ℝ≥0∞ := fun d => ind (Sunk C C' fake ω s.1 ∨ ∃ z a, d = .hash z a ∧ s.1.tab z = none ∧ Sink C C' fake ω s.1 z a) + m' * δ
    have less (d : Draw G) (no : ∀ z a, d ≠ .hash z a) : Φ d ≤ ind (Sunk C C' fake ω s.1) + m * δ :=
      add_le_add (ind_mono fun h => h.resolve_right fun ⟨_, _, e, _⟩ => no _ _ e) (by gcongr; omega)
    refine mean_on W ω c hs (Φ := Φ) (Ψ := Ψ m') (fun d s' τ' r st => ?_)
      ⟨less _ nofun, fun hc z => ?_, fun _ => mean_le _ fun _ _ => less _ nofun, fun _ i n => mean_le _ fun _ _ => less _ nofun⟩
    · simp only [Ψ, if_pos r]
      split_ifs with cl'
      · exact zero_le
      · have nc : ¬ s'.clash := fun x => cl' (.inl x)
        exact add_le_add (ind_mono (sunk_step g st hs.base r.base k (r.clean nc) nc fun x => cl' (.inr x))) le_rfl
    · have : (hashes c).toNat = 1 := by simp [hc]
      simp only [Φ]
      rw [mean_add_const, show m = 1 + m' by omega, Nat.cast_add, add_mul, ← add_assoc, Nat.cast_one, one_mul]
      refine add_le_add ((mean_ind_or_le _ _ _).trans (add_le_add (mean_const _ _).le ?_)) le_rfl
      rcases hz : s.1.tab z with _ | a
      · rw [ro_none _ hz, mean_map]
        exact le_trans (mean_ind_mono _ fun a _ ⟨_, _, e, _, h⟩ => by cases e; exact h) (sink_le g hs.base k z)
      · exact mean_le _ fun r _ => (ind_neg fun ⟨_, _, e, h, _⟩ => by cases e; cases hz.symm.trans h).le.trans zero_le
  · simp only [Ψ]
    split_ifs with r cl
    · exact (ind_neg fun h => cl.elim h.1.1 h.1.2.1).le
    · exact (ind_mono fun h => sunk_of r.base (r.clean h.1.1) h.2).trans le_self_add
    · exact le_top
  · simp only [Ψ]
    rw [if_pos .start, if_neg (by simp), ind_neg (by rintro ⟨_, _, _, _, _, h, -⟩; simp [Pub.past] at h), zero_add]
end

theorem stepDrop (hF : StepFacts) : StepDrop := by
  intro G C C' X η g fake W α A N hN
  refine le_trans (mean_mono _ fun r hr => ind_mono fun ⟨good, ⟨q, a⟩, he, x⟩ => ⟨good, ?_⟩) (dropped_le (fake := fake) W g A hN)
  have reach := (W.mem_run (stepReach G C C' X α A).1 r hr).1
  generalize r.2.1.2 = z at *
  generalize r.2.2 = τ at *
  have h : Move.Scene C C' X z τ η := ⟨g, reach, good, hF G C C' X η g z τ reach good.1, Tests.stepKept hF G C C' X η g z τ reach good, Move.prior hF g reach good⟩
  cases q <;> try exact x.elim
  rename_i j p S
  obtain ⟨c, ρ, hρ, x⟩ := x
  obtain ⟨p', hp', e', le, dg, full'⟩ := h.last (a := (j, p)) ⟨S, a, he, rfl, c⟩
  obtain ⟨p'', hp'', pp, B, full, -⟩ := h.closing he c
  cases hp'.symm.trans hp''
  dsimp only at hp' e'
  obtain ⟨_, _, -, -, ok, -⟩ := Tests.past_ok h.facts hp'
  obtain ⟨q₀, b₀, -, d₀⟩ := full' j ok.honest
  cases hp'.symm.trans b₀
  refine ⟨_, j, p', hp', by omega, fun n c e l hl => ?_, ρ, pp ▸ hρ, ?_⟩
  · obtain ⟨q, b, k, d⟩ := full' l hl
    obtain ⟨_, _, -, -, ok', -⟩ := Tests.past_ok h.facts b
    have := congrArg (·[0]?) (Tests.same_view h.facts hp' b le k (Tests.pubs_two _).ge (h.facts.one _ _ _ _ _ hp' b) (d.trans d₀.symm)).1
    simp only [List.getElem?_take, Nat.succ_pos, if_true] at this
    exact ⟨q, (Tests.snap_runs h.facts hp' l).trans b, by unfold Live.levels at k; omega, (ok'.kinds 0 (.notes n) c (this ▸ e)).2⟩
  · have hl := Tests.length_le_height hρ
    have sn : p.L.seen = p'.L.seen.take (p'.L.prog.height + 2) := by rw [e', upto_seen, Live.levels, Tests.pubs_two]
    have vw := Program.reach_views (P := p'.L.prog) (ρ := ρ) (v := p.L.seen) (v' := p'.L.seen)
      (fun m hm => by rw [sn]; exact List.getElem?_take_of_lt (by rw [pp] at hl; omega)) ((z.snap p').values C C' fake r.1.1)
    simpa only [Tests.values_eq g h.facts hp' B full, pp, vw.1, vw.2.1] using x

end LargeTables.Engine.Luck
