import Gyre.Records.Late.Proof.StepNext
/-! # The relation after a transcript grows, and the four steps that grow one -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

theorem rel_log {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hr : Rel Γ H E ρ ω s s') (l : List (Entry κ)) :
    Rel Γ H E ρ ω { s with log := l } s' :=
  ⟨hr.procs, hr.said, hr.disclosed, hr.disk, hr.first, hr.own, hr.points, hr.gifts⟩

theorem proc'_next {ν} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {s : State κ} (hu : Under ρ s) (hi : Inv ν s) {x : Proc κ}
    (hx : x ∈ s.procs) {b} (hb : x.batch = some b) {V : Seen κ} (hV : x.seen = some V) (e : Event p) (d : κ.Digest) :
    proc' ρ { x with seen := some { V with rest := V.rest ++ [e], V := d } } = { proc' ρ x with view := (proc' ρ x).view ++ [e] } := by
  obtain ⟨-, -, -, h, u, hfirst, -⟩ := hi.tested x hx b hb V hV
  have h1 := hf.view_eq _ _ _ _ _ _ _ (V.rest ++ [e]) (log_sub hu hfirst)
  have h2 := hf.view_eq _ _ _ _ _ _ _ V.rest (log_sub hu hfirst)
  simp only [proc', hV, Option.elim, h1, h2, List.cons_append]

theorem rel_next {ν} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hr : Rel Γ H E ρ ω s s')
    (hu : Under ρ s) (hi : Inv ν s) {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {b} (hb : x.batch = some b) {V : Seen κ}
    (hV : x.seen = some V) (e : Event p) (d : κ.Digest) (l : List (Entry κ)) :
    Rel Γ H E ρ ω { nextState s n x V e d with log := l } (engineNext s' n (proc' ρ x) e) := by
  refine rel_log ?_ l
  have h := rel_set hr hx (x₁ := { x with seen := some { V with rest := V.rest ++ [e], V := d } }) rfl rfl rfl rfl
    (fun V' hV' => ⟨V, hV, by cases hV'; rfl, rfl⟩) (fun c hc => hc) s'.said (fun e' => by
      constructor
      · exact .inl
      · rintro (h | ⟨c, hc1, hc2, -⟩)
        · exact h
        · exact absurd hc1 hc2)
  rw [proc'_next hf hu hi (List.mem_of_getElem? hx) hb hV] at h
  exact h

theorem digest_table0 (ρ : Record κ) (g : Tables κ) (a : Datum κ) :
    digest F (table0 F ρ Γ H E g) a = digest F (table ρ F Γ H E g) a := rfl
@[simp] theorem table0_challenge (ρ : Record κ) (g : Tables κ) (a : κ.Digest) :
    table0 F ρ Γ H E g (.challenge a) = table ρ F Γ H E g (.challenge a) := rfl
theorem grows_next (x : Proc κ) (V : Seen κ) (hV : x.seen = some V) (e : Event p) (d : κ.Digest) :
    x.Grows { x with seen := some { V with rest := V.rest ++ [e], V := d } } :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V' h => by
    rw [hV] at h; cases h; exact ⟨_, rfl, rfl, rfl, List.prefix_append _ _, rfl, rfl⟩⟩

theorem step_sums (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ)
    (o : List Fq) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.sums n o)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.sums n o)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_sums]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_sums,
    extend_blank G (table ρ F Γ H E g) _ s n (okSums o) (okSums o) _ _ _ (fun x V => by
      have h := (shape_cases (place_blank (H := H) (E := E) G s x).1)
      have h' := (shape_cases (place_blank (H := H) (E := E) G s x).1.symm)
      constructor
      · rintro ⟨v, k, hc, hl⟩; obtain ⟨v', k', hc', hl'⟩ := h.1 v k hc; exact ⟨v', k', hc', hl.trans hl'.symm⟩
      · rintro ⟨v, k, hc, hl⟩; obtain ⟨v', k', hc', hl'⟩ := h'.1 v k hc; exact ⟨v', k', hc', hl.trans hl'.symm⟩)
    (digest_table0 ρ g)]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_sums, Move.proc, faces_blank G, blank_log_s]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okSums o) (fun _ => .sums o) (fun _ => []) s.log = (s, s.log) := by
      simp [lateExtend, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okSums o) (fun _ => .sums o) (fun _ => []) s.log = (s, s.log) := by
        simp [lateExtend, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      have hen := engine_node hf hr hu hi hB hx hb
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_sums, proc'_halted, proc'_party,
        proc'_task, hen]
      cases hh : x.halted with
      | true =>
        have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okSums o) (fun _ => .sums o) (fun _ => []) s.log = (s, s.log) := by
          simp [lateExtend, hx, hb, hh]
        simp only [h1, hx, if_true, via_pure, map_pure]
        exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
      | false =>
        cases hV : x.seen with
        | none =>
          have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okSums o) (fun _ => .sums o) (fun _ => []) s.log = (s, s.log) := by
            simp [lateExtend, hx, hb, hh, hV]
          have hpl : (place Γ H E s x).1 = .stop := by simp [place, hV]
          simp only [h1, hx, hpl, Bool.false_eq_true, if_false, via_pure, map_pure]
          exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
        | some V =>
          by_cases hok : okSums o x V (place Γ H E s x).1
          · obtain ⟨v, k, hc, hl⟩ := hok
            have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okSums o) (fun _ => .sums o) (fun _ => []) s.log =
                (nextState s n x V (.sums o) (digest F (table ρ F Γ H E g) (.next V.V (.sums o))),
                  .datum (.next V.V (.sums o)) (digest F (table ρ F Γ H E g) (.next V.V (.sums o))) :: s.log) := by
              simp [lateExtend, hx, hb, hh, hV, okSums, hc, hl]
            simp only [h1, hc, hl, Bool.false_eq_true, if_false, if_true, via_pure, map_pure]
            refine .ret fun _ => ⟨rfl, by simp [State.blank, List.map_map, Function.comp_def], rel_next hf hr hu hi hx hb hV _ _ _, ?_⟩
            exact hZm _ (List.suffix_cons _ _) (grows_set hx (grows_next x V hV _ _))
          · have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n (okSums o) (fun _ => .sums o) (fun _ => []) s.log = (s, s.log) := by
              simp [lateExtend, hx, hb, hh, hV, hok]
            simp only [h1, hx, Bool.false_eq_true, if_false]
            rcases hc : (place Γ H E s x).1 with _ | _ | k | _ | _ | _ | _ | _ | _
            all_goals try (simp only [via_pure, map_pure]; exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩)
            rename_i v k
            have : ¬ o.length = v.length := fun h => hok ⟨v, k, hc, h⟩
            simp only [this, if_false, via_pure, map_pure]
            exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩

theorem step_message (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ)
    (m : Bytes) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.message n m)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.message n m)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_message]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_message,
    extend_blank G (table ρ F Γ H E g) _ s n okAsk okAsk _ _ _ (fun x V => by
      have h := (shape_cases (place_blank (H := H) (E := E) G s x).1)
      have h' := (shape_cases (place_blank (H := H) (E := E) G s x).1.symm)
      constructor
      · rintro ⟨k, hc⟩; exact h.2.2.2.2.2.1 k hc
      · rintro ⟨k, hc⟩; exact h'.2.2.2.2.2.1 k hc)
    (digest_table0 ρ g)]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_message, Move.proc, faces_blank G, blank_log_s]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okAsk (fun _ => .message m) (fun _ => []) s.log = (s, s.log) := by
      simp [lateExtend, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okAsk (fun _ => .message m) (fun _ => []) s.log = (s, s.log) := by
        simp [lateExtend, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      have hen := engine_node hf hr hu hi hB hx hb
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_message, proc'_halted, proc'_party,
        proc'_task, hen]
      cases hh : x.halted with
      | true =>
        have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okAsk (fun _ => .message m) (fun _ => []) s.log = (s, s.log) := by
          simp [lateExtend, hx, hb, hh]
        simp only [h1, hx, if_true, via_pure, map_pure]
        exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
      | false =>
        cases hV : x.seen with
        | none =>
          have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okAsk (fun _ => .message m) (fun _ => []) s.log = (s, s.log) := by
            simp [lateExtend, hx, hb, hh, hV]
          have hpl : (place Γ H E s x).1 = .stop := by simp [place, hV]
          simp only [h1, hx, hpl, Bool.false_eq_true, if_false, via_pure, map_pure]
          exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
        | some V =>
          by_cases hok : okAsk x V (place Γ H E s x).1
          · obtain ⟨k, hc⟩ := hok
            have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okAsk (fun _ => .message m) (fun _ => []) s.log =
                (nextState s n x V (.message m) (digest F (table ρ F Γ H E g) (.next V.V (.message m))),
                  .datum (.next V.V (.message m)) (digest F (table ρ F Γ H E g) (.next V.V (.message m))) :: s.log) := by
              simp [lateExtend, hx, hb, hh, hV, okAsk, hc]
            simp only [h1, hc, Bool.false_eq_true, if_false, via_pure, map_pure]
            refine .ret fun _ => ⟨rfl, by simp [State.blank, List.map_map, Function.comp_def], rel_next hf hr hu hi hx hb hV _ _ _, ?_⟩
            exact hZm _ (List.suffix_cons _ _) (grows_set hx (grows_next x V hV _ _))
          · have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okAsk (fun _ => .message m) (fun _ => []) s.log = (s, s.log) := by
              simp [lateExtend, hx, hb, hh, hV, hok]
            simp only [h1, hx, Bool.false_eq_true, if_false]
            rcases hc : (place Γ H E s x).1 with _ | _ | k | _ | _ | _ | _ | _ | _
            all_goals try (simp only [via_pure, map_pure]; exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩)
            exact absurd ⟨_, hc⟩ hok

theorem step_coin (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.coin n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.coin n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_coin]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_coin]
  simp only [table0_challenge]
  rw [extend_blank G (table ρ F Γ H E g) _ s n okCoin okCoin _ _ _ (fun x V => by
      have h := (shape_cases (place_blank (H := H) (E := E) G s x).1)
      have h' := (shape_cases (place_blank (H := H) (E := E) G s x).1.symm)
      constructor
      · rintro ⟨k, hc⟩; exact h.2.1 k hc
      · rintro ⟨k, hc⟩; exact h'.2.1 k hc)
    (digest_table0 ρ g)]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_coin, Move.proc, faces_blank G, blank_log_s]
  have hB := hS.2.2.1
  cases hx : s.procs[n]? with
  | none =>
    have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okCoin (fun V => .coin (table ρ F Γ H E g (.challenge V.V))) (fun V => [.read (.challenge V.V) (table ρ F Γ H E g (.challenge V.V))]) s.log = (s, s.log) := by
      simp [lateExtend, hx]
    simp only [h1, engineStep, engine_none hr hx, hx, Option.map_none, via_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
  | some x =>
    have hxe := engine_at hr hx
    cases hb : x.batch with
    | none =>
      have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okCoin (fun V => .coin (table ρ F Γ H E g (.challenge V.V))) (fun V => [.read (.challenge V.V) (table ρ F Γ H E g (.challenge V.V))]) s.log = (s, s.log) := by
        simp [lateExtend, hx, hb]
      simp only [h1, engineStep, hxe, hx, proc'_members, hb, Option.map_none, Option.elim, via_pure, map_pure, Option.map_some]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    | some b =>
      have hen := engine_node hf hr hu hi hB hx hb
      simp only [engineStep, hxe, proc'_members, hb, Option.map_some, Option.elim, engine_step_coin, proc'_halted, proc'_party,
        proc'_task, hen]
      cases hh : x.halted with
      | true =>
        have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okCoin (fun V => .coin (table ρ F Γ H E g (.challenge V.V))) (fun V => [.read (.challenge V.V) (table ρ F Γ H E g (.challenge V.V))]) s.log = (s, s.log) := by
          simp [lateExtend, hx, hb, hh]
        simp only [h1, hx, if_true, via_pure, map_pure]
        exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
      | false =>
        cases hV : x.seen with
        | none =>
          have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okCoin (fun V => .coin (table ρ F Γ H E g (.challenge V.V))) (fun V => [.read (.challenge V.V) (table ρ F Γ H E g (.challenge V.V))]) s.log = (s, s.log) := by
            simp [lateExtend, hx, hb, hh, hV]
          have hpl : (place Γ H E s x).1 = .stop := by simp [place, hV]
          simp only [h1, hx, hpl, Bool.false_eq_true, if_false, via_pure, map_pure]
          exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩
        | some V =>
          by_cases hok : okCoin x V (place Γ H E s x).1
          · obtain ⟨k, hc⟩ := hok
            set r := table ρ F Γ H E g (.challenge V.V) with hrr
            have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okCoin (fun V => .coin (table ρ F Γ H E g (.challenge V.V)))
                (fun V => [.read (.challenge V.V) (table ρ F Γ H E g (.challenge V.V))]) s.log =
                (nextState s n x V (.coin r) (digest F (table ρ F Γ H E g) (.next V.V (.coin r))),
                  .datum (.next V.V (.coin r)) (digest F (table ρ F Γ H E g) (.next V.V (.coin r))) :: (.read (.challenge V.V) r :: s.log)) := by
              simp [lateExtend, hx, hb, hh, hV, okCoin, hc, hrr]
            obtain ⟨obj, hlist, -⟩ := hi.joined x (List.mem_of_getElem? hx) b.1 b.2 hb
            obtain ⟨hch, -, -, hh0, u0, hfirst, -⟩ := hi.tested x (List.mem_of_getElem? hx) b hb V hV
            have hroute : routeG ρ V.V = some ((task' ρ x.job, members ρ b.1), .inr (view ρ V.head V.rest)) := by
              rw [← sid'_eq hf (log_sub hu hlist)]
              exact hf.routeG_eq _ _ (.inr ⟨_, _, _, _, _, _, _, _, log_sub hu hfirst, hch.mono_s fun e he => log_sub hu he, rfl⟩)
            have hrv : r = g.1 (.inl ((task' ρ x.job, members ρ b.1), .inr (view ρ V.head V.rest))) := by
              rw [hrr]; simp [table, hroute]
            have hpv : (proc' ρ x).view = view ρ V.head V.rest := by simp [proc'_view, hV]
            simp only [h1, hc, Bool.false_eq_true, if_false, via_map, Reshare.hashG, via_call, map_pure, hpv]
            rw [hpv, ← hrv]
            refine .ret fun _ => ⟨rfl, by simp [State.blank, List.map_map, Function.comp_def], ?_, ?_⟩
            · have := rel_next hf hr hu hi hx hb hV (.coin r) (digest F (table ρ F Γ H E g) (.next V.V (.coin r)))
                (.datum (.next V.V (.coin r)) (digest F (table ρ F Γ H E g) (.next V.V (.coin r))) :: (.read (.challenge V.V) r :: s.log))
              exact this
            · exact hZm _ ((List.suffix_cons _ _).trans (List.suffix_cons _ _)) (grows_set hx (grows_next x V hV _ _))
          · have h1 : lateExtend F Γ H E (table ρ F Γ H E g) s n okCoin (fun V => .coin (table ρ F Γ H E g (.challenge V.V)))
                (fun V => [.read (.challenge V.V) (table ρ F Γ H E g (.challenge V.V))]) s.log = (s, s.log) := by
              simp [lateExtend, hx, hb, hh, hV, hok]
            simp only [h1, hx, Bool.false_eq_true, if_false]
            rcases hc : (place Γ H E s x).1 with _ | _ | k | _ | _ | _ | _ | _ | _
            all_goals try (simp only [via_pure, map_pure]; exact .ret fun _ => ⟨by simp, by simp [State.blank], hr, hZ⟩)
            exact absurd ⟨_, hc⟩ hok

end Gyre.Records.Late
