import Gyre.Records.Late.Proof.StepDisclose
import Gyre.Reshare.Proof.Extend
/-! # The step of a take -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- Hashing a datum for each index, in order. -/
def hashLog (T : (x : In κ) → x.Out) (F : Format κ) : (m : ℕ) → (Fin m → Datum κ) → List (Entry κ) → List (Entry κ)
  | 0, _, l => l
  | m + 1, a, l => hashLog T F m (fun i => a i.succ) (.datum (a 0) (digest F T (a 0)) :: l)
theorem serve_each_hash (T : (x : In κ) → x.Out) (m : ℕ) (a : Fin m → Datum κ) (l : List (Entry κ)) :
    (each m fun i => (hash (a i) : Act κ Q R κ.Digest)).serve (resolveT F T) l = pure (fun i => digest F T (a i), hashLog T F m a l) := by
  simp only [hash]
  induction m generalizing l with
  | zero => simp only [each, serve_pure, hashLog]; congr 2; funext i; exact i.elim0
  | succ m ih =>
    simp only [each, serve_seq, serve_call, resolveT_datum, pure_bind]
    rw [ih (fun i => a i.succ)]
    simp only [pure_bind, serve_pure, hashLog]
    congr 2
    funext i
    refine Fin.cases rfl (fun j => rfl) i

/-- The claims that a take reads, and the rule of a robust opening. -/
def TakeOk (T : (x : In κ) → x.Out) (F : Format κ) (s : State κ) (x : Proc κ) (b : κ.Digest × Hellos κ) (V : Seen κ) (v : List Fq)
    (P : List (Poly p)) : Prop :=
  let fits (i : Party p) := s.valid b.1 b.2 (.shares V.V (digest F T (.body (P.map (x.job.com.at · i))))) i
  P.length = v.length ∧ (∀ c ∈ P, x.job.com.cut c = c) ∧ fits x.party ∧ 2 * x.job.com.f + 1 ≤ #{i | fits i}

variable (F Γ H E) in
def lateTake (T : (x : In κ) → x.Out) (s : State κ) (n : ℕ) (P : List (Poly p)) (l : List (Entry κ)) : State κ × List (Entry κ) :=
  match s.procs[n]? with
  | some x => match x.batch, x.halted, x.seen, (place Γ H E s x).1 with
    | some b, false, some V, .show v _ k =>
      let l1 := hashLog T F p.N (fun i => .body (P.map (x.job.com.at · i))) l
      if TakeOk T F s x b V v P then
        let o := P.map (· 0)
        let d := digest F T (.next V.V (.shown o))
        let l2 := Entry.datum (.next V.V (.shown o)) d :: l1
        match k o, x.job with
        | .store rho t s1, .keygen c =>
          ({ nextState s n x V (.shown o) d with disk := s.disk ++ [⟨x.party, .born (digest F T (.name b.1 d rho t)) c b.1 d rho t, s1⟩] },
            .datum (.name b.1 d rho t) (digest F T (.name b.1 d rho t)) :: l2)
        | _, _ => (nextState s n x V (.shown o) d, l2)
      else (s, l1)
    | _, _, _, _ => (s, l)
  | none => (s, l)
theorem late_take (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (P : List (Poly p)) (s : State κ) (z : σ) (T : (x : In κ) → x.Out)
    (l : List (Entry κ)) : (drive F Γ H E hook ω (.take n P) s z).serve (resolveT F T) l =
      pure (([], (lateTake F Γ H E T s n P l).1, z), (lateTake F Γ H E T s n P l).2) := by
  unfold lateTake
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;> simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, hh, hV] <;>
        try rfl
      rename_i V v note k
      simp only [serve_seq, serve_each_hash, pure_bind]
      by_cases hok : TakeOk T F s x b V v P
      · have hok' := hok
        simp only [TakeOk] at hok'
        rw [if_neg (not_not.2 hok'), if_pos hok]
        cases hk : k (P.map (· 0)) <;> cases hj : x.job <;> simp [hash, nextState, hk, hb, hh, hj]
      · have hok' := hok
        simp only [TakeOk] at hok'
        rw [if_pos hok', if_neg hok, serve_pure]

theorem hashLog_congr (T T' : (x : In κ) → x.Out) (hd : ∀ a, digest F T' a = digest F T a) (m : ℕ) (a : Fin m → Datum κ)
    (l : List (Entry κ)) : hashLog T' F m a l = hashLog T F m a l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => simp only [hashLog, hd, ih]

theorem takeOk_blank (T T' : (x : In κ) → x.Out) (hd : ∀ a, digest F T' a = digest F T a) (s : State κ) (x : Proc κ) (b) (V : Seen κ)
    (v v' : List Fq) (hv : v'.length = v.length) (P : List (Poly p)) :
    TakeOk T' F s.blank x.blank b V v' P ↔ TakeOk T F s x b V v P := by
  simp only [TakeOk, hd, hv, valid_blank, blank_party, blank_job]

theorem take_blank (G : Γ.Good) (T T' : (x : In κ) → x.Out) (hd : ∀ a, digest F T' a = digest F T a) (s : State κ) (n : ℕ)
    (P : List (Poly p)) (l : List (Entry κ)) :
    ((lateTake F Γ H E T' s.blank n P l).1.blank, (lateTake F Γ H E T' s.blank n P l).2) =
      ((lateTake F Γ H E T s n P l).1.blank, (lateTake F Γ H E T s n P l).2) := by
  have same : (s.blank.blank, l) = (s.blank, l) := by rw [State.blank_blank]
  unfold lateTake
  cases hx : s.procs[n]? with
  | none => simp [hx]
  | some x =>
    have hxb : s.blank.procs[n]? = some x.blank := by simp [hx]
    rw [hxb]
    simp only [blank_batch, blank_halted, blank_seen, blank_job]
    have hpl := place_blank (H := H) (E := E) G s x
    obtain ⟨hpl1, -⟩ := hpl
    cases hb : x.batch with
    | none => exact same
    | some b =>
    cases hh : x.halted with
    | true => exact same
    | false =>
    cases hV : x.seen with
    | none => exact same
    | some V =>
    rcases hc : (place Γ H E s x).1 with _ | _ | k | ⟨v, note, k⟩ | _ | _ | _ | _ | _ <;>
      rcases hc' : (place Γ H E s.blank x.blank).1 with _ | _ | k' | ⟨v', note', k'⟩ | _ | _ | _ | _ | _ <;>
      rw [hc, hc'] at hpl1 <;> simp only [Plan.map, reduceCtorEq, Plan.show.injEq] at hpl1 <;> try exact same
    obtain ⟨hv, hn, hk⟩ := hpl1
    subst hn
    have hv' : v'.length = v.length := by simpa using congrArg List.length hv
    dsimp only
    rw [hashLog_congr T T' hd]
    by_cases hok : TakeOk T F s x b V v P
    · rw [if_pos ((takeOk_blank T T' hd s x b V v v' hv' P).2 hok), if_pos hok]
      have hko : (k' (P.map (· 0))).map (fun _ => (⟨⟩ : PUnit)) = (k (P.map (· 0))).map fun _ => ⟨⟩ := congrFun hk _
      simp only [hd]
      by_cases hs : ∃ rho t s1, k (P.map (· 0)) = .store rho t s1
      · obtain ⟨rho, t, s1, hk1⟩ := hs
        obtain ⟨s1', hk2⟩ := (shape_cases hko.symm).2.2.2.2.2.2.2.1 rho t s1 hk1
        rw [hk1, hk2]
        have e := congrArg State.procs (nextState_blank s n x V (.shown (P.map (· 0))) (digest F T (.next V.V (.shown (P.map (· 0))))))
        cases x.job
        case keygen c =>
          refine Prod.ext ?_ rfl
          show State.mk _ _ _ _ _ _ = State.mk _ _ _ _ _ _
          congr 1
          · rw [e]; simp [State.blank, List.map_map, Function.comp_def]
          · simp [State.blank, List.map_map, Function.comp_def]
          · simp [State.blank, nextState, List.map_map, Function.comp_def]
        all_goals (dsimp only; rw [nextState_blank, State.blank_blank])
      · have hs' : ¬ ∃ rho t s1, k' (P.map (· 0)) = .store rho t s1 := fun ⟨rho, t, s1, h⟩ =>
          hs ⟨rho, t, ((shape_cases hko).2.2.2.2.2.2.2.1 rho t s1 h)⟩
        split
        · rename_i h _; exact absurd ⟨_, _, _, h⟩ hs'
        · split
          · rename_i h _; exact absurd ⟨_, _, _, h⟩ hs
          · rw [nextState_blank, State.blank_blank]
    · rw [if_neg (mt (takeOk_blank T T' hd s x b V v v' hv' P).1 hok), if_neg hok, State.blank_blank]

def EngineTakes (s : Reshare.State p) (sid : Sid p) (x : Reshare.Proc p) (v : List Fq) (P : List (Poly p)) : Prop :=
  P.length = v.length ∧ (∀ c ∈ P, sid.1.com.cut c = c) ∧ s.valid sid (.shares x.view (P.map (sid.1.com.at · x.party))) x.party ∧
    2 * sid.1.com.f + 1 ≤ #{i | s.valid sid (.shares x.view (P.map (sid.1.com.at · i))) i}
variable (Γ H E) in
def engineTake (ω : Coins p) (s : Reshare.State p) (n : ℕ) (P : List (Poly p)) : Reshare.State p := match s.procs[n]? with
  | some x => match x.members, x.halted, (Reshare.node Γ H E ω s (x.task, x.members.getD fun _ => none) x.party x.view).1 with
    | some M, false, .show v _ k => if EngineTakes s (x.task, M) x v P then match k (P.map (· 0)) with
        | .store rho t s1 => { engineNext s n x (.shown (P.map (· 0))) with
            disk := s.disk ++ [(x.party, .born x.task.com x.task.rows M (x.view ++ [.shown (P.map (· 0))]) rho t, s1)] }
        | _ => engineNext s n x (.shown (P.map (· 0)))
      else s
    | _, _, _ => s
  | none => s
theorem engine_take (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (P : List (Poly p)) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.take n P) (s, z) = pure ([], engineTake Γ H E ω s n P, z) := by
  unfold engineTake
  cases h : s.procs[n]? with
  | none => simp only [Reshare.answer, Reshare.Move.proc, h]
  | some x =>
    simp only [Reshare.answer, Reshare.Move.proc, h]
    cases hM : x.members with
    | none => rfl
    | some M =>
      simp only [Option.elim, Option.getD]
      unfold Reshare.step; dsimp only
      rcases hn : Reshare.node Γ H E ω s (x.task, M) x.party x.view with ⟨c, lk⟩
      cases hh : x.halted <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
      rename_i v note k
      by_cases hok : EngineTakes s (x.task, M) x v P
      · rw [if_pos hok]; unfold EngineTakes at hok; rw [if_pos hok]
        cases k (P.map (· 0)) <;> simp only [engineNext, hh]
      · rw [if_neg hok]; unfold EngineTakes at hok; rw [if_neg hok]

theorem mem_hashLog (T : (x : In κ) → x.Out) (m : ℕ) (a : Fin m → Datum κ) (l : List (Entry κ)) :
    l <:+ hashLog T F m a l ∧ ∀ i, .datum (a i) (digest F T (a i)) ∈ hashLog T F m a l := by
  induction m generalizing l with
  | zero => exact ⟨List.suffix_refl _, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => a i.succ) (.datum (a 0) (digest F T (a 0)) :: l)
    exact ⟨(List.suffix_cons _ _).trans h1, fun i => Fin.cases (h1.subset (List.mem_cons_self ..)) h2 i⟩
/-- A giver holds the share that it moves. -/
theorem giver_holds {ν} {ρ : Record κ} (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hi : Inv ν s)
    (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') : ∀ y ∈ s.gifts, ∀ a ∈ (sid' ρ y.1.2.1).1.name, (s'.stored y.1.1 a).isSome := by
  intro y hy
  obtain ⟨x, hx, e, -, hb, -⟩ := hi.gifts y hy
  obtain ⟨M, hM⟩ := batch_of hb
  obtain ⟨o, hl, -⟩ := hi.joined x hx _ _ hM
  rw [sid'_eq hf (log_sub hu hl), ← e]
  exact (task'_proc hf hi hu hr hx).2
theorem rel_disk {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hr : Rel Γ H E ρ ω s s')
    (hg : ∀ y ∈ s.gifts, ∀ a ∈ (sid' ρ y.1.2.1).1.name, (s'.stored y.1.1 a).isSome) (k : Share κ) :
    Rel Γ H E ρ ω { s with disk := s.disk ++ [k] } { s' with disk := s'.disk ++ [(k.party, name' ρ k.line, k.s1)] } :=
  ⟨hr.procs, hr.said, hr.disclosed, by simp [hr.disk], hr.first, hr.own, hr.points, fun y hy => (hr.gifts y hy).trans <| by
    rw [← (Reshare.extends_keep s' k.party (name' ρ k.line) k.s1).node (hg y hy)]; rfl⟩

/-- If the new list of a take stays in the record, the two games take alike. -/
theorem take_rel (hp : p.N ≤ 2 ^ 20) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (T : (x : In κ) → x.Out) {ω : Coins p}
    {s : State κ} {s' : Reshare.State p} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (n : ℕ) (P : List (Poly p)) :
    s.log <:+ (lateTake F Γ H E T s n P s.log).2 ∧
    (∀ (m : ℕ) x, s.procs[m]? = some x → ∃ y, (lateTake F Γ H E T s n P s.log).1.procs[m]? = some y ∧ x.Grows y) ∧
    ((∀ e ∈ (lateTake F Γ H E T s n P s.log).2, e ∈ ρ.log) → Rel Γ H E ρ ω (lateTake F Γ H E T s n P s.log).1 (engineTake Γ H E ω s' n P)) := by
  have same : s.log <:+ (s, s.log).2 ∧ (∀ (m : ℕ) x, s.procs[m]? = some x → ∃ y, (s, s.log).1.procs[m]? = some y ∧ x.Grows y) ∧
      ((∀ e ∈ (s, s.log).2, e ∈ ρ.log) → Rel Γ H E ρ ω (s, s.log).1 s') := ⟨List.suffix_refl _, fun m x h => ⟨x, h, .refl_s x⟩, fun _ => hr⟩
  unfold lateTake engineTake
  cases hx : s.procs[n]? with
  | none => rw [engine_none hr hx]; exact same
  | some x =>
    rw [engine_at hr hx]
    simp only [proc'_members, proc'_halted, proc'_task, proc'_party]
    cases hb : x.batch with
    | none => exact same
    | some b =>
    have hxm := List.mem_of_getElem? hx
    have hen := engine_node hf hr hu hi hS.2.2.1 hx hb
    have hcom := (task'_proc hf hi hu hr hxm).1
    simp only [Option.map_some, Option.getD, hen]
    cases hh : x.halted with
    | true => exact same
    | false =>
    cases hV : x.seen with
    | none => simp only [place, hV, Option.elim]; exact same
    | some V =>
    rcases hc : (place Γ H E s x).1 with _ | _ | k | ⟨v, note, k⟩ | _ | _ | _ | _ | _ <;> try exact same
    dsimp only
    obtain ⟨obj, hlist, -⟩ := hi.joined x hxm b.1 b.2 hb
    have hsid := sid'_eq hf (log_sub hu hlist)
    obtain ⟨hch, -, -, h0, u0, hfirst, -⟩ := hi.tested x hxm b hb V hV
    have hch' := hch.mono_s fun e he => log_sub hu he
    have hpv : (proc' ρ x).view = view ρ V.head V.rest := by simp [proc'_view, hV]
    obtain ⟨hl1, hl2⟩ := mem_hashLog (F := F) T p.N (fun i => .body (P.map (x.job.com.at · i))) s.log
    have hiff : (∀ e ∈ hashLog T F p.N (fun i => .body (P.map (x.job.com.at · i))) s.log, e ∈ ρ.log) →
        (EngineTakes s' (task' ρ x.job, members ρ b.1) (proc' ρ x) v P ↔ TakeOk T F s x b V v P) := fun hsub => by
      have one : ∀ i, s'.valid (task' ρ x.job, members ρ b.1) (.shares (proc' ρ x).view (P.map (x.job.com.at · i))) i ↔
          s.valid b.1 b.2 (.shares V.V (digest F T (.body (P.map (x.job.com.at · i))))) i := fun i => by
        have hb' := hsub _ (hl2 i)
        have e : Statement.shares (proc' ρ x).view (P.map (x.job.com.at · i)) = claim' ρ (.shares V.V (digest F T (.body (P.map (x.job.com.at · i))))) := by
          simp only [claim', hpv, viewAt_chain hf (log_sub hu hfirst) hch', hf.body_eq _ _ hb']
        unfold Reshare.State.valid State.valid
        rw [e, ← hsid, said_iff hp hS hf hr hu hi ⟨_, _, _, _, log_sub hu hlist⟩
          (y := .shares V.V _) ⟨⟨_, _, _, _, _, _, _, log_sub hu hfirst, hch'⟩, _, hb'⟩ i, hsid]
        rw [show ((task' ρ x.job, members ρ b.1).2 i).isSome = true ↔ _ from (hf.members_eq _ _ _ _ _ (log_sub hu hlist) i).1]
      simp only [EngineTakes, TakeOk, proc'_party, hcom, one]
    have grow := grows_set hx (grows_next x V hV (.shown (P.map (· 0))) (digest F T (.next V.V (.shown (P.map (· 0))))))
    by_cases hok : TakeOk T F s x b V v P
    · rw [if_pos hok]
      cases hk : k (P.map (· 0))
      case store rho t s1 =>
        obtain ⟨c, hj⟩ : ∃ c, x.job = .keygen c := by
          obtain ⟨⟨c, e⟩, -⟩ := Reshare.store_locked Γ H E ω s' _ _ _ ((congrArg Prod.fst hen).trans hc) hk
          cases hj : x.job <;> rw [hj] at e <;> first | exact ⟨_, rfl⟩ | cases e
        have e0 : ∀ {β : Type} (f : Rho → Vec 6 Fq → Vec 5 Fq → κ.Context → β) (d : β),
            (match Plan.store rho t s1, x.job with | .store rho t s1, .keygen c => f rho t s1 c | _, _ => d) = f rho t s1 c := by
          intro β f d; rw [hj]
        rw [e0]
        refine ⟨hl1.trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)), grow, fun hsub => ?_⟩
        simp only [(hiff fun e he => hsub e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))).2 hok, if_true]
        have hn := viewAt_chain hf (log_sub hu hfirst) (hch'.snoc (hsub _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        rw [hf.view_eq _ _ _ _ _ _ _ _ (log_sub hu hfirst), ← List.cons_append, ← hf.view_eq _ _ _ _ _ _ _ _ (log_sub hu hfirst), ← hpv] at hn
        have hg := giver_holds hf hi hu hr
        have := rel_disk (rel_next hf hr hu hi hx hb hV (.shown (P.map (· 0))) (digest F T (.next V.V (.shown (P.map (· 0))))) s.log)
          hg ⟨x.party, .born (digest F T (.name b.1 (digest F T (.next V.V (.shown (P.map (· 0))))) rho t)) c b.1
            (digest F T (.next V.V (.shown (P.map (· 0))))) rho t, s1⟩
        simp only [name', hn, hf.settingOf_eq _ _ _ _ _ (log_sub hu hlist)] at this
        rw [hcom, show x.job.com = κ.com c by rw [hj]; rfl]
        exact this
      all_goals
        refine ⟨hl1.trans (List.suffix_cons _ _), grow, fun hsub => ?_⟩
        simp only [(hiff fun e he => hsub e (List.mem_cons_of_mem _ he)).2 hok, if_true]
        exact rel_next hf hr hu hi hx hb hV _ _ s.log
    · rw [if_neg hok]
      refine ⟨hl1, same.2.1, fun hsub => ?_⟩
      simp only [mt (hiff hsub).1 hok, if_false]
      exact hr

/-- A shadow with the same blank state shows the same faces. -/
theorem faces_of_blank (G : Γ.Good) {t t' : State κ} (h : t'.blank = t.blank) (n : ℕ) :
    ((t'.procs[n]?).map fun x => (x.toFace, kind (place Γ H E t' x).1, (place Γ H E t' x).2)) =
      (t.procs[n]?).map fun x => (x.toFace, kind (place Γ H E t x).1, (place Γ H E t x).2) := by
  rw [← faces_blank G t', h, faces_blank G t]

theorem step_take (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ}
    {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ)
    (P : List (Poly p)) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.take n P)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.take n P)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq, late_take]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_take]
  simp only [serve_pure, map_pure, pure_bind, serve_map, move, serve_call, engineHost, engine_take, via_pure, Move.proc, blank_log_s]
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (take_blank G (table ρ F Γ H E g) _ (digest_table0 ρ g) s n P s.log)
  obtain ⟨h1, h2, h3⟩ := take_rel hp hS hf (table ρ F Γ H E g) hi hu hr n P
  simp only at e1 e2
  refine .ret fun hU => ⟨?_, ?_, rel_log (h3 fun e he => ?_) _, hZm _ h1 h2⟩
  · exact Prod.ext rfl (faces_of_blank G e1 n).symm
  · exact (log_blank _ _).trans (by rw [e1, e2]; rfl)
  · rcases hU with hU | hU
    · exact hU.1.subset he
    · exact hU.1.subset (e2 ▸ he)
end Gyre.Records.Late
