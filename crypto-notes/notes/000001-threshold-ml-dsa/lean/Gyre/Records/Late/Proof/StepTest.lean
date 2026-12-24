import Gyre.Records.Late.Proof.StepTestCode
/-! # The step of a test -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

theorem member_shadow (s : State κ) (sid : κ.Digest) (i : Party p) :
    s.blank.member sid i = (s.member sid i).map fun y => (y.1.blank, y.2) := by
  unfold State.member
  simp only [blank_procs_s, List.zipIdx_map, List.find?_map]
  rfl
theorem under_shadow {ρ : Record κ} {s : State κ} (h : Under ρ s.blank) : Under ρ s :=
  ⟨h.1, fun n x hx => by simpa only [Proc.blank_blank_s] using h.2.1 n _ (blank_at hx), by simpa only [State.blank_blank] using h.2.2⟩
theorem pt_shadow (ρ : Record κ) (g : Tables κ) (ω : Coins p) (s : State κ) (x : Proc κ) (sid M i k w) :
    let a := pt F (table0 F ρ Γ H E g) 0 s.blank x.blank sid M i k w; let b := pt F (table ρ F Γ H E g) ω s x sid M i k w
    (i ∈ p.C → a = b) ∧ a.isSome = b.isSome := by
  cases k with
  | none => exact ⟨fun _ => rfl, rfl⟩
  | some k =>
    simp only [pt, Option.bind_some]
    by_cases hC : i ∈ p.C
    · rw [if_pos hC, if_pos hC]; exact ⟨fun _ => rfl, rfl⟩
    · rw [if_neg hC, if_neg hC, member_shadow]
      refine ⟨fun h => absurd h hC, ?_⟩
      cases s.member sid i with
      | none => rfl
      | some y => simp only [Option.map_some, Option.isSome_map, Option.filter_some, blank_own]; by_cases e : y.1.own = some k <;> simp [e]
/-- A change of one process that keeps its claims. -/
theorem rel_put {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hr : Rel Γ H E ρ ω s s') {n : ℕ} {x x₁ : Proc κ}
    (hx : s.procs[n]? = some x) (hp : x₁.party = x.party) (hb : x₁.batch = x.batch) (hj : x₁.job = x.job) (ho : x₁.own = x.own)
    (hs : x₁.said = x.said) (hnew : ∀ b ∈ x.batch, ∀ V ∈ x₁.seen, ∀ i ∈ V.D, i ∉ p.C → ∀ y ∈ s.member b.1 i,
      x₁.points i = fun t => x.job.com.at (trim (rows x.job b.2) (dealt ω x.job.com y.2) t) x.party) (l : List (Entry κ)) :
    Rel Γ H E ρ ω { s with procs := s.procs.set n x₁, log := l } { s' with procs := s'.procs.set n (proc' ρ x₁) } := by
  have hn : n < s.procs.length := (List.getElem?_eq_some_iff.1 hx).1
  refine ⟨by simp only [hr.procs, List.map_set], fun j a c => (hr.said j a c).trans ⟨?_, ?_⟩,
    fun j a => (hr.disclosed j a).trans (exists_congr fun sid => and_congr_right fun _ => and_congr_left fun _ => ?_), hr.disk, hr.first,
    fun m w hw b hwb k hk => ?_, fun w hw b hwb V hV i hD hC m hm => ?_, hr.gifts⟩
  · rintro ⟨w, hw, e, b, hwb, e', c, hc, h⟩
    rcases mem_set_other (a := x₁) hx hw with h' | rfl
    · exact ⟨w, h', e, b, hwb, e', c, hc, h⟩
    · exact ⟨x₁, mem_set_self hx, hp.trans e, b, hb ▸ hwb, e', c, hs ▸ hc, h⟩
  · rintro ⟨w, hw, e, b, hwb, e', c, hc, h⟩
    rcases mem_set_cases hw with rfl | h'
    · exact ⟨x, List.mem_of_getElem? hx, hp.symm.trans e, b, hb ▸ hwb, e', c, hs ▸ hc, h⟩
    · exact ⟨w, h', e, b, hwb, e', c, hc, h⟩
  · have := congrArg Option.isSome (member_set s hx hp hb sid j)
    rw [Option.isSome_map] at this
    exact (Bool.coe_iff_coe.2 this).symm
  · by_cases e : m = n
    · subst e
      have : x₁ = w := by simpa only [List.getElem?_set_self hn, Option.some.injEq] using hw
      subst this
      rw [hp, hj]
      exact hr.own m x hx b (hb ▸ hwb) k (ho ▸ hk)
    · exact hr.own m w (by simpa only [List.getElem?_set_ne (Ne.symm e)] using hw) b hwb k hk
  · have hm : m ∈ ({ s with procs := s.procs.set n x₁ } : State κ).member b.1 i := hm
    rw [member_set s hx hp hb] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := Option.mem_map.1 hm
    have hidx : (if m₀.2 = n then (x₁, n) else m₀).2 = m₀.2 := by split <;> simp_all
    rw [hidx]
    rcases mem_set_cases hw with rfl | hw
    · rw [hp, hj]; exact hnew b (hb ▸ hwb) V hV i hD hC m₀ hm₀
    · exact hr.points w hw b hwb V hV i hD hC m₀ hm₀

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ} {s' : Reshare.State p}
include hf
theorem member_facts (hu : Under ρ s) (hi : Inv ν s) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ s.procs) {sid M}
    (hb : x.batch = some (sid, M)) {i y} (hy : s.member sid i = some y) :
    y.1.batch = some (sid, M) ∧ y.1.job = x.job ∧ members ρ sid i = some y.2 := by
  obtain ⟨a₁, rfl, a₃⟩ := member_idx hy
  obtain ⟨⟨_, M'⟩, hM, rfl⟩ := Option.map_eq_some_iff.1 a₃
  have hm := List.mem_of_getElem? a₁
  obtain ⟨o, h₁, -⟩ := hi.joined x hx _ M hb
  obtain ⟨o', h₂, -⟩ := hi.joined y.1 hm _ M' hM
  have e := hB _ _ _ (log_sub hu h₁) (log_sub hu h₂)
  simp only [Datum.list.injEq] at e
  obtain ⟨e₁, rfl, -⟩ := e
  obtain ⟨b, e, y', hy', hh, -⟩ := (hf.members_eq _ _ _ _ _ (log_sub hu h₁) y.1.party).2 (hi.honest _ _ a₁).1 _ (hi.listed y.1 hm _ hM)
  obtain ⟨w, hw, hg⟩ := hu.2.1 _ _ a₁
  exact ⟨hM, e₁.symm, by rw [e, hf.hello_inj b y.2 y' w hy' hw (hh.trans hg.2.2.2.1.symm)]⟩
theorem enginePass_of (g : Tables κ) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hi : Inv ν s) (hB : Bound ρ.log) {n : ℕ} {x : Proc κ}
    (hx : s.procs[n]? = some x) {sid M} (hb : x.batch = some (sid, M)) {D h u V pads} {w : Party p → Option (κ.Parcel × κ.Key)}
    (ok : TestOk x.job.com x.party M D h fun i => pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i))
    (hfirst : .datum (.first sid x.job.com (count M) D h u) V ∈ ρ.log)
    (hlog : ∀ i, ∀ e ∈ ptLog F (table ρ F Γ H E g) x.job.com x.party sid i (headAt x.job.com M h i) (w i), e ∈ ρ.log)
    {y : Proc κ} (hy : ρ.procs[n]? = some y)
    (gr : (tested x D V (fun i => pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i)) pads).blank.Grows y) :
    EnginePass g ω s' (task' ρ x.job, members ρ sid) x.party D fun i => (h i).map (header' ρ sid i) := by
  have hxm := List.mem_of_getElem? hx
  obtain ⟨obj, hl, -⟩ := hi.joined x hxm sid M hb
  have hl := log_sub hu hl
  obtain ⟨n₀, hn₀⟩ := hf.listOf_eq _ _ _ _ _ hl
  have hcom := hf.comOf_eq _ _ _ _ _ hl
  obtain ⟨-, htc, -, hin⟩ := hf.list_ok _ _ _ _ _ hl
  have hrows := rowsOf_eq_s hf hl
  rw [sid'_eq hf hl] at hrows
  refine ⟨ok.1, htc ▸ ok.2.1, fun i => ?_⟩
  have hc := ok.2.2 i
  split
  swap
  · rename_i hD; rw [if_neg hD] at hc; exact congrArg (Option.map _) hc
  rename_i hD
  rw [if_pos hD] at hc
  refine ⟨(hf.members_eq _ _ _ _ _ hl i).1.2 hc.1, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc.2
  have hv' := hv
  obtain ⟨k, hk', hv⟩ := Option.bind_eq_some_iff.1 hv
  have hk := headAt_some hk'
  dsimp only at hv
  refine ⟨header' ρ sid i k, congrArg (Option.map _) hk, ?_⟩
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at hv ⊢
    obtain ⟨c, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    split at hv
    swap; · cases hv
    rename_i hp
    cases hv
    have hlog := hlog i
    simp only [ptLog, hk', hw, Option.elim, if_pos hC] at hlog
    have hd : Entry.datum (.dealt sid (num (comOf ρ sid) i) k.digests)
        (digest F (table ρ F Γ H E g) (.dealt sid (num x.job.com i) k.digests)) ∈ ρ.log := by
      rw [hcom]; exact hlog _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hγ := hf.gamma_eq _ _ _ _ _ hd (hlog _ List.mem_cons_self)
    obtain ⟨W, hW, hWD, hWh, -, hpts, -⟩ := gr.2.2.2.2.2 ⟨D, V, [], V⟩ rfl
    have hyb : y.batch = some (sid, M) := (gr.2.2.2.2.1 _ hb).1
    have acc : ρ.Accepted sid i k.digests x.party _ := ⟨(y, n), hf.member_eq sid _ n y hy gr.1 (by rw [hyb]; rfl), h,
      ⟨(sid, M), W, u, hyb, hW, by rw [hWD, hWh, gr.2.1]; exact hfirst⟩, by rw [hk]; rfl,
      (congrFun hpts i).trans ((if_pos hC).trans (congrArg (·.getD 0) hv'))⟩
    have hro := hf.routeG_eq _ (sid' ρ sid, .inl (i, some (pointsFor ρ sid i k.digests)))
      (.inl ⟨sid, k.digests, i, hcom ▸ hin i hc.1, hd, by rw [if_pos hC]; exact ⟨⟨_, _, acc⟩, rfl⟩⟩)
    have hpf := hf.accepted _ _ _ _ _ hC (hi.honest n x hx).1 acc
    have e : ((h i).map (header' ρ sid i)).bind (·.points) = some (pointsFor ρ sid i k.digests) := by rw [hk]; exact if_pos hC
    simp only [Reshare.pointsOf, e, htc, if_pos (mem_inter.2 ⟨hC, hin i hc.1⟩)]
    simp only [header', if_pos hC, hn₀, Option.elim, hpf, hγ]
    refine ⟨⟨rfl, ?_, (κ.cuts _ _ _ _).1 hp.2.2.2.1⟩, hp.2.2.2.2⟩
    simp only [table, hro, Option.elim, sid'_eq hf hl]
    rw [e]
  · rw [if_neg hC] at hv ⊢
    obtain ⟨m, hm, -⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨hm, ho⟩ := Option.filter_eq_some_iff.1 hm
    have ho : m.1.own = some k := of_decide_eq_true ho
    obtain ⟨b₁, b₂, b₃⟩ := member_facts hf hu hi hB hxm hb hm
    obtain ⟨a₁, a₂, -⟩ := member_idx hm
    refine ⟨⟨m.2, b₃, _, engine_at hr a₁, by rw [proc'_members, b₁]; rfl, by simp only [proc', b₁, ho, a₂]; rfl⟩, ?_⟩
    have e := hr.own _ _ a₁ _ b₁ k ho
    rw [a₂, b₂] at e
    simp only [header', Reshare.pointsOf, hk, if_neg hC, Option.map_some, Option.bind_some, hn₀, Option.elim, b₃, Option.getD_some, e, htc, hrows]
    exact Reshare.header_passes' ..
end

theorem step_test (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z')
    (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (w : Party p → Option (κ.Parcel × κ.Key)) (pads : Party p → κ.Key) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.test n D h w pads)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.test n D h w pads)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t)]
  by_cases no : ∀ x, s.procs[n]? = some x → x.batch = none ∨ x.halted ∨ x.seen.isSome
  · rw [late_test_no _ _ no, late_test_no _ _ fun x hx => ?_]
    swap
    · rw [blank_getElem] at hx
      obtain ⟨x₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact no x₀ h₀
    simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G]
    have e : ({ s.blank with log := s.blank.log } : State κ).blank = s.blank := State.blank_blank s
    rw [e]
    cases hx : s.procs[n]? with
    | none =>
      simp only [blank_none hx]
      exact .ret fun _ => ⟨rfl, rfl, hr, hZ⟩
    | some x =>
      simp only [blank_at hx, blank_batch, blank_seen, and_not_self, if_false]
      cases x.batch <;> cases x.seen <;> exact .ret fun _ => ⟨rfl, rfl, hr, hZ⟩
  obtain ⟨x, hx, no⟩ : ∃ x, s.procs[n]? = some x ∧ ¬ (x.batch = none ∨ x.halted ∨ x.seen.isSome) := by
    simpa only [not_forall, exists_prop] using no
  obtain ⟨⟨sid, M⟩, hb⟩ := Option.ne_none_iff_exists'.1 fun e => no (.inl e)
  have h0 : ¬ (x.halted ∨ x.seen.isSome) := fun e => no (.inr e)
  have hh : x.halted = false := by simpa using fun e => h0 (.inl e)
  have hseen : x.seen = none := by simpa using fun e => h0 (.inr e)
  have hn : n < s.procs.length := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨v, hv⟩ : ∃ v, (fun i => pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i)) = v := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v, (fun i => pt F (table0 F ρ Γ H E g) 0 s.blank x.blank sid M i (headAt x.job.com M h i) (w i)) = v := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, stack p.N (fun i => ptLog F (table ρ F Γ H E g) x.job.com x.party sid i (headAt x.job.com M h i) (w i)) = L := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, digest F (table ρ F Γ H E g) (.first sid x.job.com (count M) D h (F.aux x.named)) = V := ⟨_, rfl⟩
  have sh : ∀ i, (i ∈ p.C → v₀ i = v i) ∧ (v₀ i).isSome = (v i).isSome := fun i => by
    rw [← hv, ← hv₀]; exact pt_shadow ..
  have oks : TestOk x.blank.job.com x.blank.party M D h v₀ ↔ TestOk x.job.com x.party M D h v := by simp only [TestOk, (sh _).2, blank_party, blank_job]
  rw [late_test _ (ω, ν) hx hb h0 D h w pads _ _ _ hv hL rfl hV,
    late_test _ (0, ν) (blank_at hx) hb h0 D h w pads _ (table0 F ρ Γ H E g) _ hv₀ hL rfl hV]
  have hE := engine_test (Γ := Γ) (H := H) (E := E) g hook' ω (engine_at hr hx) (M := members ρ sid) (by rw [proc'_members, hb]; rfl)
    (by rw [proc'_halted, hh, proc'_view, hseen]; simp)
  have key : ∀ (x₁ x₂ : Proc κ) (l : List (Entry κ)), x₂.blank = x₁.blank →
      ({ s.blank with procs := s.blank.procs.set n x₂, log := l } : State κ).blank =
        ({ s with procs := s.procs.set n x₁, log := l } : State κ).blank := fun x₁ x₂ l e => by
    unfold State.blank
    simp only [List.map_set, List.map_map, Function.comp_def, Proc.blank_blank_s, e]
  have face : ∀ (x₁ x₂ : Proc κ), x₂.blank = x₁.blank →
      (x₂.toFace, kind (place Γ H E { s.blank with procs := s.blank.procs.set n x₂ } x₂).1,
        (place Γ H E { s.blank with procs := s.blank.procs.set n x₂ } x₂).2) =
      (x₁.toFace, kind (place Γ H E { s with procs := s.procs.set n x₁ } x₁).1, (place Γ H E { s with procs := s.procs.set n x₁ } x₁).2) :=
    fun x₁ x₂ e => by
      rw [← face_blank G _ x₁, ← face_blank G _ x₂, e]
      exact congrArg (fun t => (x₁.blank.toFace, kind (place Γ H E t x₁.blank).1, (place Γ H E t x₁.blank).2)) (key x₁ x₂ s.log e)
  have hn₁ : n < s.blank.procs.length := by rwa [blank_procs_s, List.length_map]
  have hn₂ : n < (s.procs.map Proc.blank).length := hn₁
  by_cases ok : TestOk x.job.com x.party M D h v
  · have e : (tested x.blank D V v₀ pads).blank = (tested x D V v pads).blank := by
      simp only [tested, Proc.blank]
      congr 1
      funext i
      split
      · rw [(sh i).1 ‹_›]
      · rfl
    rw [if_pos ok, if_pos (oks.2 ok)]
    simp only [serve_pure, map_pure, pure_bind, Move.proc, List.getElem?_set_self hn, List.getElem?_set_self hn₁, Option.map_some,
      face _ _ e, key _ _ _ e, blank_at hx]
    have ts : (tested x D V v pads).seen = some ⟨D, V, [], V⟩ := rfl
    simp only [blank_procs_s, List.map_set, List.getElem?_set_self hn₂, blank_batch, blank_seen, hb, hseen, ts, serve_map, move,
      serve_call, hE, map_pure]
    refine .ret fun hU => ?_
    have hU : Under ρ ⟨s.procs.set n (tested x D V v pads), s.disk, s.first, s.disclosed, s.gifts,
        .datum (.first sid x.job.com (count M) D h (F.aux x.named)) V :: (L ++ s.log)⟩ := hU.elim id under_shadow
    obtain ⟨y, hy, gr⟩ := hU.2.1 n _ (List.getElem?_set_self hn)
    have hfirst := hU.1.subset List.mem_cons_self
    subst hv
    have pass := enginePass_of hf g hu hr hi hS.2.2.1 hx hb ok hfirst
      (fun i e he => hU.1.subset (List.mem_cons_of_mem _ (List.mem_append_left _ (hL ▸ mem_stack _ i he)))) hy gr
    refine ⟨rfl, rfl, ?_, hZm _ ((List.suffix_append ..).trans (List.suffix_cons ..))
      (grows_set hx ⟨rfl, rfl, rfl, rfl, fun b h => ⟨h, rfl⟩, fun V h => by rw [hseen] at h; cases h⟩)⟩
    dsimp only
    rw [if_pos (by exact pass)]
    have := rel_put hr hx (x₁ := tested x D V (fun i => pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i)) pads) rfl rfl rfl rfl rfl
      (fun b hb' W hW i hD hC m hm => ?_) (.datum (.first sid x.job.com (count M) D h (F.aux x.named)) V :: (L ++ s.log))
    · have e' : proc' ρ (tested x D V (fun i => pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i)) pads) =
          { proc' ρ x with view := (proc' ρ x).view ++ [.dealt D fun i => (h i).map (header' ρ sid i)] } := by
        simp only [proc', tested, hseen, Option.elim, hf.view_eq _ _ _ _ _ _ _ [] hfirst, List.nil_append]
      rwa [e'] at this
    · cases hW
      rw [hb] at hb'; cases hb'
      have hc := ok.2.2 i
      rw [if_pos hD] at hc
      obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hc.2
      show (pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i)).getD 0 = _
      rw [show pt F (table ρ F Γ H E g) ω s x sid M i (headAt x.job.com M h i) (w i) = some u from hu']
      obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.1 hu'
      dsimp only at hk
      rw [if_neg hC] at hk
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 hk
      rw [(Option.filter_eq_some_iff.1 hm').1] at hm
      cases hm; rfl
  · have e : ({ x.blank with halted := true } : Proc κ).blank = ({ x with halted := true } : Proc κ).blank :=
      congrArg (fun y : Proc κ => ({ y with halted := true } : Proc κ)) (Proc.blank_blank_s x)
    rw [if_neg ok, if_neg (mt oks.1 ok)]
    simp only [serve_pure, map_pure, pure_bind, Move.proc, List.getElem?_set_self hn, List.getElem?_set_self hn₁, Option.map_some,
      face _ _ e, key _ _ _ e, blank_at hx]
    simp only [blank_procs_s, List.map_set, List.getElem?_set_self hn₂, blank_batch, blank_seen, blank_halted, hb, hseen, hh, serve_map, move,
      serve_call, hE, map_pure, Bool.false_eq_true, not_false_eq_true, and_self, if_true]
    rw [if_neg fun a : EnginePass _ _ _ _ _ ∅ _ => notMem_empty _ a.1]
    refine .ret fun _ => ⟨rfl, rfl, ?_, hZm _ (List.suffix_append ..)
      (grows_set hx ⟨rfl, rfl, rfl, rfl, fun b h => ⟨hb.symm.trans h, rfl⟩, fun V h => by rw [hseen] at h; cases h⟩)⟩
    have := rel_put hr hx (x₁ := { x with halted := true }) rfl rfl rfl rfl rfl
      (fun b _ W hW => by rw [show x.seen = some W from hW] at hseen; cases hseen) (L ++ s.log)
    simpa only [hb, hseen, proc', Option.elim] using this
end Gyre.Records.Late
