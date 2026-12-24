import Gyre.Records.Late.Proof.StepTake
import Gyre.Engine.Proof.PartsTwin
/-! # The step of a release -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

variable (Γ H E) in
/-- Process `n` stands where it releases the values `v`. -/
structure Gives (s : State κ) (n : ℕ) (x : Proc κ) (b : κ.Digest × Hellos κ) (V : Seen κ) (v : List Fq) (note : Note) (told : Bool) : Prop where
  proc : s.procs[n]? = some x
  batch : x.batch = some b
  live : x.halted = false
  seen : x.seen = some V
  node : (told = false ∧ ∃ k, (place Γ H E s x).1 = .show v note k) ∨ (told = true ∧ note = [] ∧ ∃ k, (place Γ H E s x).1 = .tell v k)
  plain : told = true → ∀ c a, x.job ≠ .reshare c a
/-- The process after it released `u`. -/
def Proc.gave (T : (x : In κ) → x.Out) (F : Format κ) (x : Proc κ) (V : Seen κ) (told : Bool) (u : List Fq) : Proc κ :=
  { x with said := (.shares V.V (digest F T (.body u)), V.rest) :: x.said,
           seen := some (if told then { V with rest := V.rest ++ [.told], V := digest F T (.next V.V .told) } else V) }
def lateGive (T : (x : In κ) → x.Out) (F : Format κ) (s : State κ) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (V : Seen κ) (lk : Bool)
    (k : ℕ) (told : Bool) (u : List Fq) : State κ :=
  { s with procs := s.procs.set n (x.gave T F V told u),
           first := if lk ∧ ¬ ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V.V then ⟨x.job, x.line, sid, V.V, k⟩ :: s.first else s.first }
def giveLog (T : (x : In κ) → x.Out) (F : Format κ) (V : Seen κ) (told : Bool) (u : List Fq) (l : List (Entry κ)) : List (Entry κ) :=
  (if told then [.datum (.next V.V .told) (digest F T (.next V.V .told))] else []) ++ .datum (.body u) (digest F T (.body u)) :: l
theorem serve_lift (T : (x : In κ) → x.Out) {α : Type} (c : Prog Q R α) (l : List (Entry κ)) :
    (c.via fun a => call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inl a)).serve (resolveT F T) l = (·, l) <$> c := by
  rw [serve_via]
  simp only [serve_call, resolveT]
  rw [serve_still, via_self]
theorem late_gives (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ))
    {x b V v note told} (h : Gives Γ H E s n x b V v note told) :
    (drive F Γ H E hook ω (.release n) s z).serve (resolveT F T) l =
      (fun y => ((y.1, lateGive T F s n x b.1 V (place Γ H E s x).2 note.length told y.1, y.2), giveLog T F V told y.1 l)) <$>
        hook (place Γ H E s x).2 s x b.1 V note v z := by
  obtain ⟨hx, hb, hh, hV, hc, hj⟩ := h
  rcases hp : place Γ H E s x with ⟨c, lk⟩
  rw [hp] at hc
  rcases hc with ⟨rfl, k, hc⟩ | ⟨rfl, rfl, k, hc⟩ <;> obtain rfl : c = _ := hc <;>
    simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, hh, hV] <;>
    [skip; (split; (rename_i e; exact absurd e (hj rfl _ _)))] <;>
    simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, hh, hV, serve_seq, serve_lift, bind_map_left, hash, serve_call,
      resolveT_datum, pure_bind, Bool.false_eq_true, if_false, if_true, serve_pure, serve_map, map_pure] <;>
    rw [← bind_pure_comp] <;> congr 1 <;> funext y <;> simp only [lateGive, giveLog, Proc.gave, hb, hh, Bool.false_eq_true, if_false, if_true] <;>
    by_cases hm : (∃ y ∈ s.first, y.job = x.job ∧ y.sid = b.1 ∧ y.V = V.V) <;> cases lk <;>
    simp only [hm, Bool.false_eq_true, if_false, if_true, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false] <;> rfl
theorem gives_blank (G : Γ.Good) {s : State κ} {n x b V v note told} (h : Gives Γ H E s n x b V v note told) :
    ∃ v', Gives Γ H E s.blank n x.blank b V v' note told := by
  have sh := shape_cases (place_blank (H := H) (E := E) G s x).1.symm
  rcases h.node with ⟨e, k, hc⟩ | ⟨e, e', k, hc⟩
  · obtain ⟨v', k', hc', -⟩ := sh.2.2.2.1 _ _ _ hc
    exact ⟨v', blank_at h.proc, h.batch, h.live, h.seen, .inl ⟨e, k', hc'⟩, h.plain⟩
  · obtain ⟨v', k', hc', -⟩ := sh.2.2.2.2.1 _ _ hc
    exact ⟨v', blank_at h.proc, h.batch, h.live, h.seen, .inr ⟨e, e', k', hc'⟩, h.plain⟩
theorem gives_of_blank (G : Γ.Good) {s : State κ} {n y b V v note told} (h : Gives Γ H E s.blank n y b V v note told) :
    ∃ x v', Gives Γ H E s n x b V v' note told := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, s.procs[n]? = some x ∧ x.blank = y := by simpa using h.proc
  have sh := shape_cases (place_blank (H := H) (E := E) G s x).1
  rcases h.node with ⟨e, k, hc⟩ | ⟨e, e', k, hc⟩
  · obtain ⟨v', k', hc', -⟩ := sh.2.2.2.1 _ _ _ hc
    exact ⟨x, v', hx, h.batch, h.live, h.seen, .inl ⟨e, k', hc'⟩, h.plain⟩
  · obtain ⟨v', k', hc', -⟩ := sh.2.2.2.2.1 _ _ hc
    exact ⟨x, v', hx, h.batch, h.live, h.seen, .inr ⟨e, e', k', hc'⟩, h.plain⟩
theorem give_blank (T T' : (x : In κ) → x.Out) (hd : ∀ a, digest F T' a = digest F T a) (s : State κ) (n x sid V lk k told u) :
    lateGive T' F s.blank n x.blank sid V lk k told u = (lateGive T F s n x sid V lk k told u).blank := by
  simp only [lateGive, Proc.gave, hd, State.blank, List.map_set]; rfl

/-- The state of `Gyre.Reshare` after a release of `u`. -/
def engineGive (s : Reshare.State p) (n : ℕ) (x : Reshare.Proc p) (sid : Sid p) (lk : Bool) (k : ℕ) (told : Bool) (u : List Fq) : Reshare.State p :=
  { s with procs := if told then s.procs.set n { x with view := x.view ++ [.told] } else s.procs,
           said := (x.party, sid, .shares x.view u) :: s.said,
           first := if lk ∧ ¬ ∃ k, (sid, x.view, k) ∈ s.first then (sid, x.view, k) :: s.first else s.first }
theorem engine_gives (hook : Reshare.Hook p Q R σ) (ω : Coins p) (g : (x : Ask p) → x.Reply) {n : ℕ} {s : Reshare.State p} (z : σ)
    {x : Reshare.Proc p} {M lk v note told} (hx : s.procs[n]? = some x) (hM : x.members = some M) (hh : x.halted = false)
    (hl : (Reshare.node Γ H E ω s (x.task, M) x.party x.view).2 = lk)
    (hc : (told = false ∧ ∃ k, (Reshare.node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k) ∨
      (told = true ∧ note = [] ∧ ∃ k, (Reshare.node Γ H E ω s (x.task, M) x.party x.view).1 = .tell v k))
    (hj : told = true → ∀ old new, x.task.kind ≠ .reshare old new) :
    (Reshare.answer Γ H E hook ω (.release n) (s, z)).via (fun | .inl a => call a | .inr y => pure (g y)) =
      (fun y => (y.1, engineGive s n x (x.task, M) lk note.length told y.1, y.2)) <$>
        (if lk then hook s (x.task, M) x.party x.view note v z else pure (v, z)) := by
  simp only [Reshare.answer, Reshare.Move.proc, hx, hM, Option.elim]
  unfold Reshare.step; dsimp only
  rcases hn : Reshare.node Γ H E ω s (x.task, M) x.party x.view with ⟨c, lk'⟩
  rw [hn] at hl hc
  obtain rfl : lk' = lk := hl
  rcases hc with ⟨rfl, k, hc⟩ | ⟨rfl, rfl, k, hc⟩ <;> obtain rfl : c = _ := hc <;>
    simp only [hh, Bool.false_eq_true, if_false] <;> [skip; (split; (rename_i e; exact absurd e (hj rfl _ _)))] <;> cases lk' <;>
    simp only [hh, Bool.false_eq_true, if_false, if_true, via_pure, map_pure, via_map, via_via, via_call, via_self, engineGive, false_and,
      true_and, ite_not]

/-- Both games know whether a release is the first at its transcript. -/
theorem first_iff (hp : p.N ≤ 2 ^ 20) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) {ω : Coins p} {s : State κ} {s' : Reshare.State p}
    (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') {x : Proc κ} (hx : x ∈ s.procs) {b} (hb : x.batch = some b) {V : κ.Digest}
    (hV : ClaimOk ρ b.1 (.vouch V)) : (∃ k, (sid' ρ b.1, viewAt ρ V, k) ∈ s'.first) ↔ ∃ y ∈ s.first, y.job = x.job ∧ y.sid = b.1 ∧ y.V = V := by
  rw [hr.first]
  refine ⟨fun ⟨k, h⟩ => ?_, fun ⟨y, h, _, e1, e2⟩ => ⟨y.count, List.mem_map.2 ⟨_, h, by rw [e1, e2]⟩⟩⟩
  obtain ⟨⟨job, line, sid, V', k'⟩, hm, e⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, rfl⟩ := e
  obtain ⟨y, hy, rfl, -, hyb, W, hW, rest, -, hch⟩ := hi.first _ hm
  obtain ⟨M, hM⟩ := batch_of hyb
  obtain ⟨o, hl, -⟩ := hi.joined y hy sid M hM
  obtain ⟨o', hl', -⟩ := hi.joined x hx b.1 b.2 hb
  obtain rfl : sid = b.1 := hf.sid_inj _ _ _ _ _ _ _ _ _ _ (log_sub hu hl) (log_sub hu hl') e1
  obtain ⟨-, -, -, h0, u0, hfirst, -⟩ := hi.tested y hy (b.1, M) hM W hW
  have e3 := claim_inj hp hS hf (y₁ := .vouch V') ⟨_, _, _, _, _, _, _, log_sub hu hfirst, hch.mono_s fun e he => log_sub hu he⟩ hV
    (congrArg Statement.vouch e2)
  have e4 := hS.2.2.1 _ _ _ (log_sub hu hl) (log_sub hu hl')
  simp only [Datum.list.injEq] at e4
  obtain rfl : V' = V := by simpa using e3
  exact ⟨_, hm, e4.1, rfl, rfl⟩

theorem give_rel (hp : p.N ≤ 2 ^ 20) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (T : (x : In κ) → x.Out) {ω : Coins p}
    {s : State κ} {s' : Reshare.State p} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') {n : ℕ} {x : Proc κ} {b V}
    (hx : s.procs[n]? = some x) (hb : x.batch = some b) (hV : x.seen = some V) (lk : Bool) (k : ℕ) (told : Bool) (u : List Fq) (hsub : .datum (.body u) (digest F T (.body u)) ∈ ρ.log) :
    Rel Γ H E ρ ω (lateGive T F s n x b.1 V lk k told u) (engineGive s' n (proc' ρ x) (sid' ρ b.1) lk k told u) := by
  have hxm := List.mem_of_getElem? hx
  obtain ⟨hch, -, -, h0, u0, hfirst, -⟩ := hi.tested x hxm b hb V hV
  have hch' := hch.mono_s fun e he => log_sub hu he
  have hpv : (proc' ρ x).view = viewAt ρ V.V := by simp [proc'_view, hV, viewAt_chain hf (log_sub hu hfirst) hch']
  have hc : claim' ρ (.shares V.V (digest F T (.body u))) = .shares (proc' ρ x).view u := by simp only [claim', hpv, hf.body_eq _ _ hsub]
  have base := rel_set hr hx (x₁ := x.gave T F V told u) rfl rfl rfl rfl
    (fun V' hV' => ⟨V, hV, by cases hV'; cases told <;> rfl, rfl⟩) (fun c hc => List.mem_cons_of_mem _ hc)
    ((x.party, sid' ρ b.1, .shares (proc' ρ x).view u) :: s'.said) fun e => by
      constructor
      · intro he
        rcases List.mem_cons.1 he with rfl | he
        · by_cases h0 : ((Claim.shares V.V (digest F T (.body u)), V.rest) : Claim κ × View p) ∈ x.said
          · exact .inl ((hr.said _ _ _).2 ⟨x, hxm, rfl, b, hb, rfl, _, h0, hc.symm⟩)
          · exact .inr ⟨_, List.mem_cons_self .., h0, b, hb, by rw [hc]⟩
        · exact .inl he
      · rintro (he | ⟨c, hc1, hc2, b', hb', rfl⟩)
        · exact List.mem_cons_of_mem _ he
        · rcases List.mem_cons.1 hc1 with rfl | hc3
          · rw [hb] at hb'; cases hb'; rw [hc]; exact List.mem_cons_self ..
          · exact absurd hc3 hc2
  refine ⟨?_, base.said, base.disclosed, base.disk, ?_, base.own, base.points, base.gifts⟩
  · refine Eq.trans ?_ base.procs
    cases told
    · have : proc' ρ (x.gave T F V false u) = proc' ρ x := by simp only [proc', Proc.gave, hV]; rfl
      rw [this]; exact (set_self_of (engine_at hr hx)).symm
    · exact congrArg (s'.procs.set n) (proc'_next hf hu hi hxm hb hV .told _).symm
  · have := first_iff hp hS hf hi hu hr hxm hb (V := V.V) ⟨_, _, _, _, _, _, _, log_sub hu hfirst, hch'⟩
    simp only [engineGive, lateGive, hpv, this]
    split_ifs
    · rw [hr.first]; rfl
    · exact hr.first

theorem step_gives (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
    (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') {Z : State κ → σ → σ' → Prop}
    (hfit : Fitting Γ H E ρ (ω, ν) hook hook' Z) {s : State κ} {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s)
    (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z') {n x b V v note told} (h : Gives Γ H E s n x b V v note told) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.release n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.release n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t)]
  obtain ⟨v', h'⟩ := gives_blank G h
  have hxm := List.mem_of_getElem? h.proc
  obtain ⟨obj, hlist, -⟩ := hi.joined x hxm b.1 b.2 h.batch
  have hsid := sid'_eq hf (log_sub hu hlist)
  have hen := engine_node hf hr hu hi hS.2.2.1 h.proc h.batch
  have hpv : (proc' ρ x).view = view ρ V.head V.rest := by simp [proc'_view, h.seen]
  have eng := engine_gives (Γ := Γ) (H := H) (E := E) hook' ω g.1 z' (engine_at hr h.proc) (M := members ρ b.1) (v := v) (note := note)
    (told := told) (by simp [h.batch]) h.live (congrArg Prod.snd hen) (by simpa only [proc'_task, proc'_party, hen] using h.node)
    (fun ht old new e => by have := h.plain ht; cases hj : x.job <;> simp_all [task'])
  rw [late_gives _ _ _ _ _ h, late_gives _ _ _ _ _ h', (place_blank_kind (H := H) (E := E) G s x).2]
  have eng' : engineHost (Γ := Γ) (H := H) (E := E) g hook' ω (.inl (.release n)) (s', z') = _ := eng
  have hlen : ∀ lk k u l, ({ (lateGive (table ρ F Γ H E g) F s n x b.1 V lk k told u).blank with log := l } : State κ).blank.gifts.length =
      s.blank.gifts.length := fun _ _ _ _ => by simp [State.blank, lateGive]
  simp only [serve_map, serve_call, Move.proc, bind_map_left, Functor.map_map,
    give_blank (table ρ F Γ H E g) _ (digest_table0 ρ g), faces_blank G, hlen, if_true, serve_pure, bind_pure_comp]
  rw [eng']
  simp only [Functor.map_map, proc'_task, proc'_party, ← hsid]
  have tw : Twin (fun y y' => y.1 = y'.1 ∧ Z s y.2 y'.2) (hook (place Γ H E s x).2 s x b.1 V note v z)
      (if (place Γ H E s x).2 then hook' s' (sid' ρ b.1) x.party (proc' ρ x).view note v z' else pure (v, z')) := by
    cases hl : (place Γ H E s x).2
    · rw [hfit.1]; exact .ret ⟨rfl, hZ⟩
    · rw [if_pos rfl, hpv]
      refine hfit.2.2 s s' x b.2 b.1 V note v z z' hi hu hr hxm h.batch h.seen hl ?_ ?_ ?_ hZ <;>
        rcases h.node with ⟨e, k, hc⟩ | ⟨-, e, k, hc⟩ <;> simp [hc, Plan.front, e]
  refine tw.map fun y y' ⟨e, hz⟩ hU => ⟨by rw [e], ?_, ?_, ?_⟩
  · rw [← e]; exact (blank_with_log _ _).trans rfl
  · rw [← e]
    refine rel_log (give_rel hp hS hf _ hi hu hr h.proc h.batch h.seen _ _ _ _ ?_) _
    rcases hU with hU | hU
    · exact hU.1.subset (List.mem_append_right _ (List.mem_cons_self ..))
    · exact hU.1.subset (List.mem_append_right _ (e ▸ List.mem_cons_self ..))
  · refine hfit.2.1 s _ _ _ ((List.suffix_cons _ _).trans (List.suffix_append _ _)) (grows_set h.proc ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩,
      fun V' hV' => ?_⟩) hz
    rw [h.seen] at hV'; cases hV'
    cases told
    · exact ⟨_, rfl, rfl, rfl, List.prefix_refl _, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, rfl, List.prefix_append _ _, rfl, rfl⟩
end Gyre.Records.Late
