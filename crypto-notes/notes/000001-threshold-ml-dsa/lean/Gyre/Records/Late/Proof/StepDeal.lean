import Gyre.Records.Late.Proof.StepCode
/-! # The step of a deal -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- The check of a list in the late game. -/
def DealOk (s : State κ) (x : Proc κ) (M : Hellos κ) (obj : Finset (Party p × Party p)) (d : Digests κ) : Prop :=
  x.batch = none ∧ M x.party = some x.hello ∧ (∀ i, (M i).isSome → i ∈ x.job.com.members) ∧ x.job.com.T ≤ count M ∧
    count M ≤ x.job.com.T + x.job.com.f ∧ (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = x.job ∧ y.hello = m) ∧
    (∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) ∧ κ.sized (count M) d
def afterDeal (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (d : Digests κ) (u : Fin (p.f + 1) → Ext Fq) : Proc κ :=
  { x with batch := some (sid, M), own := some ⟨d, (κ.coeff x.job.com (listed M) x.party).symm u⟩ }
/-- The points of a dealing at the corrupt members. -/
def shown (com : Committee p) (r : ℕ) (c : Rows p (Poly p)) : List Fq :=
  (p.C ∩ com.members).toList.flatMap fun i => List.ofFn fun t => com.at (trim r c t) i
theorem late_deal (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} {x : Proc κ} (hx : s.procs[n]? = some x) {M obj d}
    (ok : DealOk s x M obj d) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ)) {sid a : κ.Digest} {γ : Ext Fq}
    (h₁ : digest F T (.list x.job M obj x.named) = sid) (h₂ : digest F T (.dealt sid (num x.job.com x.party) d) = a)
    (h₃ : T (.challenge a) = γ) :
    (drive F Γ H E hook ω (.deal n M obj d) s z).serve (resolveT F T) l = pure ((shown x.job.com (rows x.job M) (dealt ω.1 x.job.com n),
      { s with procs := s.procs.set n (afterDeal x sid M d (header (rows x.job M) (dealt ω.1 x.job.com n) γ).sigma) }, z),
      .read (.challenge a) γ :: .datum (.dealt sid (num x.job.com x.party) d) a :: .datum (.list x.job M obj x.named) sid :: l) := by
  subst h₁ h₂ h₃
  simp only [drive, Move.proc, hx]
  rw [if_pos (by exact ok)]
  simp only [hash, look, serve_seq, serve_call, resolveT, pure_bind, serve_pure]
  rfl
theorem late_deal_no (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} {M obj d}
    (no : ∀ x, s.procs[n]? = some x → ¬ DealOk s x M obj d) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.deal n M obj d) s z).serve (resolveT F T) l = pure (([], s, z), l) := by
  cases hx : s.procs[n]? with
  | none => simp only [drive, Move.proc, hx]; rfl
  | some x => simp only [drive, Move.proc, hx]; rw [if_neg (by exact no x hx)]; rfl
theorem dealOk_blank (s : State κ) (x : Proc κ) (M : Hellos κ) (obj d) : DealOk s.blank x.blank M obj d ↔ DealOk s x M obj d := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => ?_
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun m => forall_congr' fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 hy
    exact ⟨y₀, hy₀, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y.blank, List.mem_map_of_mem hy, h⟩
theorem named_shadow (x : Proc κ) : x.blank.named = x.named := rfl

/-- The check of a list in the game of `Gyre.Reshare`. -/
def EngineOk (s : Reshare.State p) (x : Reshare.Proc p) (n : ℕ) (M : Members p) : Prop :=
  x.members = none ∧ M x.party = some n ∧ (∀ i, (M i).isSome → i ∈ x.task.com.members) ∧ x.task.com.T ≤ #{i | (M i).isSome} ∧
    #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f ∧ ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task
theorem engine_deal (g : Tables κ) (hook' : Reshare.Hook p Q R σ') (ω : Coins p) {n : ℕ} {s : Reshare.State p} {x : Reshare.Proc p}
    (hx : s.procs[n]? = some x) (M : Members p) (z : σ') :
    let k := header (Reshare.rowsOf (x.task, M)) (dealt ω x.task.com n) (g.1 (.inl ((x.task, M), .inl (x.party, none))))
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g hook' ω (.inl (.deal n M)) (s, z) = pure (if EngineOk s x n M then
      (shown x.task.com (Reshare.rowsOf (x.task, M)) (dealt ω x.task.com n) ++ flat k.sigma,
        { s with procs := s.procs.set n { x with members := some M, own := some k } }, z) else ([], s, z)) := by
  intro k
  simp only [engineHost, Reshare.answer, Reshare.Move.proc, hx]
  by_cases ok : EngineOk s x n M
  · rw [if_pos ok, if_pos (by exact ok)]
    simp only [Reshare.hashG, via_bind, via_call, pure_bind, via_pure]
    rfl
  · rw [if_neg ok, if_neg (by exact ok)]; rfl
theorem length_shown (com : Committee p) (r : ℕ) (c : Rows p (Poly p)) : (shown com r c).length = #(p.C ∩ com.members) * (p.rows + 16) := by
  unfold shown
  rw [List.length_flatMap]
  simp only [List.length_ofFn, List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul]
theorem flat_inj {a b : Fin (p.f + 1) → Ext Fq} (h : flat a = flat b) : a = b := by
  have e : ∀ l l' : List (Ext Fq), l.length = l'.length → l.flatMap List.ofFn = l'.flatMap List.ofFn → l = l' := by
    intro l
    induction l with
    | nil => intro l' hl _; exact (List.length_eq_zero_iff.1 hl.symm).symm
    | cons u l ih =>
      intro l' hl hh
      cases l' with
      | nil => cases hl
      | cons u' l' =>
        rw [List.flatMap_cons, List.flatMap_cons] at hh
        obtain ⟨h1, h2⟩ := List.append_inj hh (by simp only [List.length_ofFn])
        rw [List.ofFn_injective h1, ih l' (Nat.succ.inj hl) h2]
  exact List.ofFn_injective (e _ _ (by simp only [List.length_ofFn]) h)

theorem member_isSome {s : State κ} {sid : κ.Digest} {i : Party p} :
    (s.member sid i).isSome ↔ ∃ y ∈ s.procs, y.party = i ∧ y.batch.map (·.1) = some sid := by
  unfold State.member
  rw [List.find?_isSome]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y.1, List.fst_mem_of_mem_zipIdx hy, of_decide_eq_true h⟩, fun ⟨y, hy, h⟩ => ?_⟩
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
  exact ⟨(y, n), List.mem_zipIdx_iff_getElem?.2 hn, decide_eq_true h⟩

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ} {s' : Reshare.State p}
include hf
/-- Under the record, a party has one process in a batch. -/
theorem same_index {a b : ℕ} {y y' : Proc κ} (ha : ρ.procs[a]? = some y) (hb : ρ.procs[b]? = some y') (hp : y.party = y'.party) {sid}
    (h₁ : y.batch.map (·.1) = some sid) (h₂ : y'.batch.map (·.1) = some sid) : a = b := by
  have e := (hf.member_eq sid y.party a y ha rfl h₁).symm.trans (hf.member_eq sid y.party b y' hb hp.symm h₂)
  exact (Prod.ext_iff.1 (Option.some.inj e)).2
theorem engineOk_of (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hi : Inv ν s) {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {M obj d key sid}
    (ok : DealOk s x M obj d) (hl : .datum (.list x.job M obj key) sid ∈ ρ.log) : EngineOk s' (proc' ρ x) n (members ρ sid) := by
  obtain ⟨h1, h2, hs, h3, h4, h5, -⟩ := ok
  have hm := hf.members_eq _ _ _ _ _ hl
  have hcom : (proc' ρ x).task.com = x.job.com := (hf.list_ok _ _ _ _ _ hl).2.1
  have hc : #{i | (members ρ sid i).isSome} = count M := by
    unfold count; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; exact (hm i).1
  have idx : ∀ (a : ℕ) y, s.procs[a]? = some y → M y.party = some y.hello → members ρ sid y.party = some a := fun a y hy hM => by
    obtain ⟨b, e, y', hy', hh, -⟩ := (hm y.party).2 (hi.honest a y hy).1 _ hM
    obtain ⟨w, hw, hg⟩ := hu.2.1 a y hy
    rw [e, hf.hello_inj b a y' w hy' hw (hh.trans hg.2.2.2.1.symm)]
  refine ⟨by rw [proc'_members, h1]; rfl, idx n x hx h2, fun i h => hcom ▸ hs i ((hm i).1.1 h), by rw [hcom, hc]; exact h3,
    by rw [hcom, hc]; exact h4, fun i hC m hmem => ?_⟩
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 ((hm i).1.1 (by rw [Option.mem_def.1 hmem]; rfl))
  obtain ⟨y, hy, rfl, hj, rfl⟩ := h5 i hC u hu'
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hy
  have := (idx a y ha hu').symm.trans (Option.mem_def.1 hmem)
  cases this
  exact ⟨_, engine_at hr ha, rfl, by rw [proc'_task, proc'_task, hj]⟩
theorem rel_deal (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hi : Inv ν s) {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) (hb : x.batch = none)
    {sid M d} {y : Proc κ} (hy : ρ.procs[n]? = some y) (hyb : y.batch = some (sid, M)) {obj key}
    (hl : .datum (.list x.job M obj key) sid ∈ ρ.log) (l : List (Entry κ)) :
    let x₁ := afterDeal x sid M d (header (rows x.job M) (dealt ω x.job.com n) (gamma ρ sid x.party d)).sigma
    Rel Γ H E ρ ω { s with procs := s.procs.set n x₁, log := l } { s' with procs := s'.procs.set n (proc' ρ x₁) } := by
  intro x₁
  obtain ⟨-, -, -, -, h0⟩ := hi.honest n x hx
  obtain ⟨-, hseen, hsaid, -⟩ := h0 hb
  have hn : n < s.procs.length := (List.getElem?_eq_some_iff.1 hx).1
  refine ⟨by simp only [hr.procs, List.map_set], fun j a c => (hr.said j a c).trans ⟨?_, ?_⟩,
    fun j a => (hr.disclosed j a).trans (exists_congr fun sid₀ => and_congr_right fun _ => and_congr_left fun hd => ?_), hr.disk, hr.first,
    fun m w hw b hwb k hk => ?_, fun w hw b hwb V hV i hD hC m hm => ?_, hr.gifts⟩
  · rintro ⟨w, hw, e, b, hwb, h⟩
    rcases mem_set_other (a := x₁) hx hw with h' | rfl
    · exact ⟨w, h', e, b, hwb, h⟩
    · rw [hb] at hwb; cases hwb
  · rintro ⟨w, hw, e, b, hwb, e', c, hc, h⟩
    rcases mem_set_cases hw with rfl | h'
    · have : c ∈ x.said := hc
      rw [hsaid] at this; cases this
    · exact ⟨w, h', e, b, hwb, e', c, hc, h⟩
  · rw [member_isSome, member_isSome]
    refine ⟨fun ⟨w, hw, e, hwb⟩ => ?_, fun ⟨w, hw, e, hwb⟩ => ?_⟩
    · rcases mem_set_other (a := x₁) hx hw with h' | rfl
      · exact ⟨w, h', e, hwb⟩
      · rw [hb] at hwb; cases hwb
    · rcases mem_set_cases hw with rfl | h'
      swap; · exact ⟨w, h', e, hwb⟩
      cases hwb; subst e
      obtain ⟨j', w, hw, e⟩ := hi.disclosed _ _ hd
      obtain ⟨a₁, a₂, a₃⟩ := member_idx hw
      have hm := List.mem_of_getElem? a₁
      obtain ⟨M', a₄⟩ := Option.map_eq_some_iff.1 a₃
      obtain ⟨o', lw, -⟩ := hi.joined w.1 hm M'.1 M'.2 a₄.1
      rw [a₄.2] at lw
      have c₁ := hf.comOf_eq _ _ _ _ _ hl
      have c₂ := (hf.comOf_eq _ _ _ _ _ (log_sub hu lw)).symm.trans c₁
      obtain ⟨o₁, -, o₂, -⟩ := hi.sound x (List.mem_of_getElem? hx)
      rw [c₁, c₂] at e
      exact ⟨w.1, hm, a₂.trans (num_inj o₁ o₂ (c₂ ▸ a₂ ▸ (hi.sound w.1 hm).2.2.1) e).symm, a₃⟩
  · by_cases e : m = n
    · subst e
      have : x₁ = w := by simpa only [List.getElem?_set_self hn, Option.some.injEq] using hw
      subst this
      cases hwb; cases hk
      exact (κ.coeff _ _ _).apply_symm_apply _
    · exact hr.own m w (by simpa only [List.getElem?_set_ne (Ne.symm e)] using hw) b hwb k hk
  · rcases mem_set_cases hw with rfl | hw
    · have : x.seen = some V := hV
      rw [hseen] at this; cases this
    obtain ⟨-, -, -, h, u, -, hc⟩ := hi.tested w hw b hwb V hV
    have hc := hc i
    rw [if_pos hD] at hc
    obtain ⟨-, k, -, hc⟩ := hc
    rw [if_neg hC] at hc
    obtain ⟨m₀, hm₀, -⟩ := hc
    rw [hr.points w hw b hwb V hV i hD hC m₀ hm₀]
    obtain ⟨a₁, a₂, a₃⟩ := member_idx hm₀
    obtain ⟨b₁, b₂, b₃⟩ := member_idx hm
    obtain ⟨w₀, c₁, c₂⟩ := hu.2.1 _ _ a₁
    obtain ⟨M₀, hM₀⟩ := Option.map_eq_some_iff.1 a₃
    have c₃ : w₀.batch.map (·.1) = some b.1 := by rw [(c₂.2.2.2.2.1 M₀ hM₀.1).1]; exact congrArg some hM₀.2
    suffices m.2 = m₀.2 by rw [this]
    by_cases e : m.2 = n
    · have e₁ : x₁ = m.1 := by rw [e] at b₁; simpa only [List.getElem?_set_self hn, Option.some.injEq] using b₁
      obtain ⟨y', d₁, d₂⟩ := hu.2.1 n x hx
      rw [hy] at d₁; cases d₁
      rw [← e₁] at b₂ b₃
      exact e.trans (same_index hf hy c₁ (d₂.1.trans (b₂.trans (c₂.1.trans a₂).symm)) (by rw [hyb]; exact b₃) c₃)
    · have b₁' : s.procs[m.2]? = some m.1 := by simpa only [List.getElem?_set_ne (Ne.symm e)] using b₁
      obtain ⟨w₁, d₁, d₂⟩ := hu.2.1 _ _ b₁'
      obtain ⟨M₁, hM₁⟩ := Option.map_eq_some_iff.1 b₃
      exact same_index hf d₁ c₁ (d₂.1.trans (b₂.trans (c₂.1.trans a₂).symm))
        (by rw [(d₂.2.2.2.2.1 M₁ hM₁.1).1]; exact congrArg some hM₁.2) c₃
end

theorem step_deal (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z')
    (n : ℕ) (M : Hellos κ) (obj : Finset (Party p × Party p)) (d : Digests κ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.deal n M obj d)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.deal n M obj d)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t)]
  by_cases ok : ∃ x, s.procs[n]? = some x ∧ DealOk s x M obj d
  swap
  · rw [late_deal_no _ _ fun x hx h => ok ⟨x, hx, h⟩, late_deal_no _ _ fun x hx h => ?_]
    swap
    · rw [blank_getElem] at hx
      obtain ⟨x₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact ok ⟨x₀, h₀, (dealOk_blank ..).1 h⟩
    simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G]
    have e : ({ s.blank with log := s.blank.log } : State κ).blank = s.blank := State.blank_blank s
    rw [e]
    cases hx : s.procs[n]? with
    | none =>
      simp only [blank_none hx]
      exact .ret fun _ => ⟨rfl, rfl, hr, hZ⟩
    | some x =>
      simp only [blank_at hx, blank_batch]
      cases x.batch <;> exact .ret fun _ => ⟨rfl, rfl, hr, hZ⟩
  obtain ⟨x, hx, ok⟩ := ok
  have hn : n < s.procs.length := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨sid, h₁⟩ : ∃ sid, digest F (table ρ F Γ H E g) (.list x.job M obj x.named) = sid := ⟨_, rfl⟩
  obtain ⟨a, h₂⟩ : ∃ a, digest F (table ρ F Γ H E g) (.dealt sid (num x.job.com x.party) d) = a := ⟨_, rfl⟩
  obtain ⟨γ, h₃⟩ : ∃ γ, table ρ F Γ H E g (.challenge a) = γ := ⟨_, rfl⟩
  rw [late_deal _ _ hx ok _ _ _ h₁ h₂ h₃,
    late_deal _ _ (blank_at hx) ((dealOk_blank ..).2 ok) _ (table0 F ρ Γ H E g) _ h₁ h₂ h₃]
  have hn' : n < (s.procs.map (Proc.blank ∘ Proc.blank)).length := by rwa [List.length_map]
  have hn₁ : n < (s.procs.map Proc.blank).length := by rwa [List.length_map]
  have hxb : (s.procs.map Proc.blank)[n]? = some x.blank := blank_at hx
  obtain ⟨hC, -, -, -, h0⟩ := hi.honest n x hx
  obtain ⟨-, hseen, -⟩ := h0 ok.1
  simp only [serve_pure, map_pure, pure_bind, Move.proc, named_shadow, blank_job, blank_party, hxb, blank_procs_s, place, blank_seen, hseen,
    Option.elim, List.getElem?_set_self hn₁, blank_halted, blank_said, blank_log_s, List.set_set, List.map_set,
    List.map_map, List.getElem?_set_self hn, List.getElem?_set_self hn', blank_batch, ok.1, Option.map_some, afterDeal, blank_own, serve_seq, move,
    serve_call, engine_deal g hook' ω (engine_at hr hx), proc'_task, proc'_party]
  generalize hE : (if EngineOk s' (proc' ρ x) n (members ρ sid) then _ else _ : List Fq × Reshare.State p × σ') = r
  refine .ret fun hU => ?_
  obtain ⟨hlog, y, hy, hyb, hyo⟩ : (Entry.read (.challenge a) γ :: .datum (.dealt sid (num x.job.com x.party) d) a ::
      .datum (.list x.job M obj x.named) sid :: s.log) <:+ ρ.log ∧
      ∃ y, ρ.procs[n]? = some y ∧ y.batch = some (sid, M) ∧ y.own.map (·.digests) = some d := by
    rcases hU with h | h
    · obtain ⟨y, hy, gr⟩ := h.2.1 n _ (List.getElem?_set_self hn)
      exact ⟨h.1, y, hy, (gr.2.2.2.2.1 _ rfl).1, by rw [(gr.2.2.2.2.1 _ rfl).2]; rfl⟩
    · obtain ⟨y, hy, gr⟩ := h.2.1 n _ (List.getElem?_set_self hn')
      exact ⟨h.1, y, hy, (gr.2.2.2.2.1 _ rfl).1, by rw [(gr.2.2.2.2.1 _ rfl).2]; rfl⟩
  have hl := hlog.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hd := hlog.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcom := hf.comOf_eq _ _ _ _ _ hl
  have htc := (hf.list_ok _ _ _ _ _ hl).2.1
  rw [← hcom] at hd
  have hγ := hf.gamma_eq _ _ _ _ _ hd (hlog.subset List.mem_cons_self)
  have hsid := sid'_eq hf hl
  have hrows := rowsOf_eq_s hf hl
  obtain ⟨n₀, hn₀⟩ := hf.listOf_eq _ _ _ _ _ hl
  have hyp : y.party = x.party := by
    obtain ⟨y', d₁, d₂⟩ := hu.2.1 n x hx
    rw [hy] at d₁; cases d₁; exact d₂.1
  have hro := hf.routeG_eq a (sid' ρ sid, .inl (x.party, none)) (.inl ⟨sid, d, x.party, hcom ▸ (hi.sound x (List.mem_of_getElem? hx)).2.2.1, hd, by
    rw [if_neg hC]; exact ⟨⟨(y, n), hf.member_eq sid _ n y hy hyp (by rw [hyb]; rfl), hyo⟩, rfl⟩⟩)
  simp only [table, hro, Option.elim] at h₃
  rw [hsid] at h₃ hrows
  rw [if_pos (engineOk_of hf hu hr hi hx ok hl), h₃, hrows, htc] at hE
  subst hE
  have eps : ∀ u : Fin (p.f + 1) → Ext Fq, (epsilon fun σ => flat σ = flat u) = u := fun u =>
    flat_inj (epsilon_spec (p := fun σ => flat σ = flat u) ⟨u, rfl⟩)
  simp only [List.take_left' (length_shown _ _ _), List.drop_left' (length_shown _ _ _), eps]
  refine ⟨rfl, ?_, ?_, hZm _ ((List.suffix_cons ..).trans ((List.suffix_cons ..).trans (List.suffix_cons ..)))
    (grows_set hx ⟨rfl, rfl, rfl, rfl, fun b h => ?_, fun V h => ?_⟩)⟩
  · unfold State.blank
    simp only [List.map_set, List.map_map, Function.comp_def, Proc.blank_blank_s]
    congr 3
    exact congrArg Proc.points (Proc.blank_blank_s x)
  · have hd' : header' ρ sid x.party ⟨d, (κ.coeff x.job.com (listed M) x.party).symm (header (rows x.job M) (dealt ω x.job.com n) γ).sigma⟩ =
        header (rows x.job M) (dealt ω x.job.com n) γ := by
      simp only [header', if_neg hC, hn₀, Option.elim, Head.sigma, Equiv.apply_symm_apply, hγ]; rfl
    have := rel_deal hf hu hr hi hx ok.1 (d := d) hy hyb hl (Entry.read (.challenge a) γ :: .datum (.dealt sid (num x.job.com x.party) d) a ::
      .datum (.list x.job M obj x.named) sid :: s.log)
    simp only [afterDeal, hseen, hγ, proc', Option.map_some, Option.bind_some, hd', Option.elim] at this
    simpa only [proc', hseen, Option.elim] using this
  · rw [ok.1] at h; cases h
  · rw [hseen] at h; cases h
end Gyre.Records.Late
