import Graupel.Turns.Crew.Proof.FollowOthers
/-! # Graupel by turns: the simulation of a start and of a message -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans}
  {table : Table} {handle : Digest} {c w : Config (scheme F Z)} {u : Late} {γ : Ghost E} {d : Low F Z} {side : Side E}
  {i : Party} {r : ℕ} {x : Command types ⊕ Graupel.Input} {l : List (HashInput E)}
  {X : (Output × State E) × Late × Ghost E → ℝ≥0∞} {X' : (Output × State E) × Side E → Under F Z → ℝ≥0∞}

variable (F Z C g table handle c w i r x X X') in
/-- What is asked of the two tests after a step. -/
structure Tests : Prop where
  le : ∀ y s copy u γ side d l, Rel F Z C g table handle (after F Z c i r x (y, s)) u γ d (after F Z w i r x (y, copy)) side →
    X ((y, s), u, γ) ≤ X' ((y, copy), side) (d, l)
  top : ∀ z, X z ≤ 1
  broken : ∀ z (side : Side E) t, ¬ Apart F.toPrimitives side.hashed → 1 ≤ X' (z, side) t
variable (keeps : Keeps) (h : Rel F Z C g table handle c u γ d w side) (hi : i ∉ C) (ok : Allowed F Z c.log i r x)
  (tests : Tests F Z C g table handle c w i r x X X')
variable {s : State E} (es : c.state i = s)
include keeps h hi es in
theorem Rel.kept {y} (no : ∀ S rid I m, y ≠ .sign S rid I m) {z}
    (mem : z ∈ (fixed g (Ghost.act F Z C call lowCell r (.other y) s (u, γ))).support) :
    Sound F Z C handle (after F Z c i r x z.1).state z.2.1 z.2.2 ∧ z.1.2.secrets = (c.state i : State E).secrets := by
  subst es
  have := mem_fixed ((keeps E F Z C _ _ call lowCell handle c.state u γ h.sound).2 i hi r (.other y)
    fun _ _ _ _ e => no _ _ _ _ (Input.other.inj e)) g z mem
  rw [after_state]
  exact ⟨this.1, this.2.2⟩
include keeps h hi ok tests es

theorem Rel.start (t : Task) (e : x = .inl (.other (.start t))) :
    avg (fixed g (Ghost.act F Z C call lowCell r (.other (.start t)) s (u, γ))) X ≤
      under C g (act C r (.other (.start t)) (bare C (Follow.lowered s (γ.under i))) side) (d, l) X' := by
  have id : s.secrets.id = i := es ▸ (h.sound.secrets i hi).1
  have kept := fun z => h.kept (x := x) (r := r) keeps hi es (y := .start t) nofun (z := z)
  have pass : Passes x (.inl (.other (.inl t))) := .inl ⟨t, e, rfl⟩
  have same : u.guarded C s r (.start t) = .start t := by
    rcases guarded_cases (u := u) (C := C) (r := r) s (.start t) with a | ⟨_, _, _, _, _, _, _, -, a, -⟩
    exacts [a, nomatch a]
  have low : d.state i = Follow.lowered s (γ.under i) := es ▸ h.lowered i hi
  have views : ∀ r', Shows (side.view i r') (s.run r') := es ▸ h.views i hi
  have id' : (bare C (Follow.lowered s (γ.under i))).secrets.id = i := id
  rw [ghost_other id] at kept ⊢
  rw [act_other, guard_eq h hi es]
  simp only [same, step_start] at kept ⊢
  rw [id', under_bind, moveOf, under_pass C g (pass.allowed h.logs ok), low]
  show _ ≤ avg (fixed g ((Graupel.step (Follow.lowered s (γ.under i)) r (.start t)).serve _ l)) _
  rw [step_start]
  simp only [starts_low]
  have stands {c' γ' y} (n : ∀ w m k, y ≠ .openers w m k) :
      Stands F Z C table handle c' u γ' i r (.inl (.other (.inl t))) y := .inl ⟨t, rfl, n⟩
  by_cases go : Starts s r t
  swap
  · simp only [if_neg go] at kept ⊢
    rw [avg_mapped, avg_done, avg_done, follow, under_pure]
    have k := kept _ ((PMF.mem_support_pure_iff ..).2 rfl)
    exact tests.le _ _ _ _ _ _ _ _ (h.step (G := (.refused, _)) (view := side.view) pass k.1 k.2 (by rw [update_eq_self]) rfl
      views (fun _ _ => rfl) h.hashed.1 h.hashed.2 (stands nofun))
  simp only [if_pos go] at kept ⊢
  have honest : s.secrets.id ∉ C := id ▸ hi
  have left (string) := fixed_placing (F := F) (C := C) (g := g) (p := s.secrets) (v := γ.under i r) (x := .start t)
    (noDraw_startAt s r t string) γ.hashed (apart_of h.hashed.2 h.hashed.1)
  rw [avg_mapped, avg_drawn, avg_drawn]
  refine avg_le_avg fun string m => ?_
  have k := kept _ (mem_mapped (mem_drawn m (by rw [left string]; exact (PMF.mem_support_pure_iff ..).2 rfl)))
  have idle : (bare C (Follow.lowered s (γ.under i))).run r = .idle := (starts_bare.2 (starts_low.2 go)).1
  rw [left string, avg_pure, avg_listed _ (noDraw_startAt _ r t string)]
  obtain ⟨tid, o, n, eT, eG, e0⟩ : ∃ tid o n, eval (told F C (oraOf g) (fun c => cellAt (cellOf g) c
      (lowView F (γ.under i r) (.start t) (viewIn c.2))) s.secrets) (startAt s r t string) =
      (.coinCommitment n, s.put r (.coinCommitted t string tid o n)) ∧
      eval (told F C (oraOf g) (cellOf g) (Follow.lowered s (γ.under i)).secrets) (startAt (Follow.lowered s (γ.under i)) r t string) =
      (.coinCommitment n, (Follow.lowered s (γ.under i)).put r (.coinCommitted t string tid o n)) ∧ ∀ p a, ∃ o n,
      eval (told F C (oraOf g) (fun c => zero c.2) p) (startAt (bare C (Follow.lowered s (γ.under i))) r t a) =
      (.coinCommitment n, (bare C (Follow.lowered s (γ.under i))).put r (.coinCommitted t a tid o n)) :=
    ⟨_, _, _, eval_startAt _ _ s _ honest r t string, eval_startAt _ _ (Follow.lowered s (γ.under i)) _ honest r t string,
      fun p a => ⟨_, _, eval_startAt _ _ (bare C (Follow.lowered s (γ.under i))) p honest r t a⟩⟩
  rw [eT, hashes_startAt] at k ⊢
  rw [eG]
  dsimp only at k ⊢
  rw [follow_pass (y := .coinCommitment n) nofun nofun, both]
  simp only [dressed_idle idle, step_start, if_pos (starts_bare.2 (starts_low.2 go)), under_bind, under_drawn]
  refine le_avg _ fun a => ?_
  rw [under_copied C g _ (noDraw_startAt _ r t a)]
  refine le_avg _ fun b => ?_
  rw [under_copied C g _ (noDraw_startAt _ r t b), under_pure]
  obtain ⟨_, _, ea⟩ := e0 (bare C (Follow.lowered s (γ.under i))).secrets a
  obtain ⟨_, _, eb⟩ := e0 (bare C (Follow.lowered s (γ.under i))).secrets b
  simp only [hashes_startAt, ea, eb, id']
  by_cases apart : Apart F.toPrimitives ([.task s.secrets.handle t] ++ ([.task s.secrets.handle t] ++ side.hashed))
  swap
  · exact (tests.top _).trans (tests.broken _ _ _ apart)
  refine tests.le _ _ _ _ _ _ _ _ (h.step pass k.1 k.2 ?_ ?_ (fun r' => ?_) (fun j e => update_of_ne e ..)
    (List.Subset.trans h.hashed.1 (List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..))) apart (stands nofun))
  · rw [update_eq_self]
    refine congrArg (State.mk _ · _) (funext fun r' => ?_)
    by_cases e : r' = r
    · subst e; simp only [State.put, update_self, lowRun]
    · simp only [State.put, update_of_ne e, Follow.lowered]
  · simp only [settle, State.put, update_self, update_idem]
    refine congrArg (State.mk _ · _) (funext fun r' => ?_)
    by_cases e : r' = r
    · subst e; simp only [update_self, bareRun]
    · simp only [update_of_ne e, bare]
  · by_cases e : r' = r
    · subst e; simp only [State.put, update_self, Shows]
    · simp only [State.put, update_self, update_of_ne e]; exact views r'

theorem Rel.message (pure : Pure) {y} (e : x = .inr y) (a : ∀ t, y ≠ .start t) (b : ∀ S rid I m, y ≠ .sign S rid I m) :
    avg (fixed g (Ghost.act F Z C call lowCell r (.other y) s (u, γ))) X ≤
      under C g (act C r (.other y) (bare C (Follow.lowered s (γ.under i))) side) (d, l) X' := by
  have id : s.secrets.id = i := es ▸ (h.sound.secrets i hi).1
  have named : s.secrets.handle = handle := es ▸ (h.sound.secrets i hi).2
  have kept := fun z => h.kept (x := x) (r := r) keeps hi es b (z := z)
  have low : d.state i = Follow.lowered s (γ.under i) := es ▸ h.lowered i hi
  have views : ∀ r', Shows (side.view i r') (s.run r') := es ▸ h.views i hi
  have fits : RunFits F C handle u γ i r (s.run r) := es ▸ h.sound.runs i hi r
  have id' : (bare C (Follow.lowered s (γ.under i))).secrets.id = i := id
  have cases := guarded_cases (u := u) (C := C) (r := r) s y
  rw [ghost_other id] at kept ⊢
  rw [act_other, guard_eq h hi es]
  dsimp only at kept ⊢
  generalize u.guarded C s r y = y' at cases kept ⊢
  have a' (t) : y' ≠ .start t := by
    rcases cases with rfl | ⟨_, _, _, _, _, _, _, -, -, rfl, -⟩
    exacts [a t, nofun]
  have b' (S rid I m) : y' ≠ .sign S rid I m := by
    rcases cases with rfl | ⟨_, _, _, _, _, _, _, -, -, rfl, -⟩
    exacts [b S rid I m, nofun]
  have move : moveOf y' = .inr y' := by cases y' <;> first | rfl | exact (a' _ rfl).elim
  have moved : Out.moved (d.state i : State E) r (.inr y') = Graupel.step (Follow.lowered s (γ.under i)) r y' := by
    rw [low]; cases y' <;> first | rfl | exact (a' _ rfl).elim | exact (b' _ _ _ _ rfl).elim
  have pass : Passes x (.inr y') := .inr ⟨y, y', e, rfl⟩
  obtain ⟨n1, n2, n3, n4, lower, noOpen, refused, dropped, passed, runs, w2, w3⟩ :=
    pure E F C (oraOf g) (cellOf g) s (γ.under i) r (side.view i r) y' (id ▸ hi) (views r) a' b'
  have left := fixed_placing (F := F) (C := C) (g := g) (p := s.secrets) (v := γ.under i r) (x := y') n1 γ.hashed
  rw [id', move, under_bind, under_pass C g (pass.allowed h.logs ok), moved, low, avg_listed _ n2, avg_mapped]
  dsimp only at left
  rw [show (Follow.lowered s (γ.under i)).secrets = s.secrets from rfl]
  dsimp only
  generalize Hop.eval (told F C (oraOf g) (cellOf g) s.secrets) (Graupel.step (Follow.lowered s (γ.under i)) r y') = G at *
  generalize (hashesOf (Hop.asked _ (Graupel.step s r y'))).flatMap (twins (γ.under i r)) = listed at *
  generalize Hop.eval _ (Graupel.step s r y') = T at *
  have close {copy view l' l''} (sub : listed ++ γ.hashed ⊆ l') (apart : Apart F.toPrimitives l') (bare' : copy = bare C G.2)
      (shows : ∀ r', Shows (view i r') (T.2.run r')) (others : ∀ j ≠ i, view j = side.view j) {Φ}
      (eΦ : Φ = fun z : (Graupel.Output × State E) × List (HashInput E) => X ((.other z.1.1, z.1.2), u, { γ with
        hashed := z.2, under := update γ.under i (update (γ.under i) r
          (match z.1.1 with | .valueShares _ => lowView F (γ.under i r) y' 0 | _ => γ.under i r)) })) :
      avg (fixed g ((Graupel.step s r y').serve (placing F C call lowCell s.secrets (γ.under i r) y') γ.hashed)) Φ ≤
        X' ((.other T.1, copy), { side with view := view, hashed := l' }) (Out.after F.toPrimitives _ _ d i r (.inr y') G, l'') := by
    have left := left (apart_of apart sub)
    have k := kept _ (mem_mapped (by rw [left]; exact (PMF.mem_support_pure_iff ..).2 rfl))
    rw [left, avg_pure, eΦ]
    refine tests.le _ _ _ _ _ _ _ _ (h.step pass k.1 k.2 lower bare' shows others sub apart
      ⟨noOpen, fun o v e₁ e₂ => ?_, fun o v e₁ e₂ => ?_⟩)
    · obtain ⟨⟨v', eT⟩, t, rid, w', live, run⟩ := w2 o v e₁ e₂
      have now := k.1.runs i hi r
      rw [after_self, run] at now
      obtain ⟨q, runs, opened, -⟩ := now
      refine ⟨⟨v', ?_⟩, q, runs.1, runs.2.1, runs.2.2.1, opened⟩
      rcases cases with rfl | ⟨t', rid', view', μ, _, _, _, run', -, -, shut⟩
      · rw [← eT, e]; exact List.mem_cons_self ..
      · rw [run'] at fits
        obtain ⟨q', runs', rfl, rfl, -⟩ := fits
        obtain rfl := h.logs.unique q runs.1 q' runs'.1 (runs.2.1.trans runs'.2.1.symm) (runs.2.2.1.trans runs'.2.2.1.symm)
        refine (shut ?_).elim
        rw [named, id, runs'.2.2.2.2.2, ← runs'.2.2.2.1, ← runs'.2.2.2.2.1, ← runs'.2.1]
        exact opened
    · obtain ⟨v', eT⟩ := w3 o v e₁ e₂
      rcases cases with rfl | ⟨_, _, _, _, _, _, _, -, -, rfl, -⟩
      · exact ⟨v', by rw [← eT, e]; exact List.mem_cons_self ..⟩
      · cases e₁
  by_cases no : G.1 = .refused
  · obtain ⟨rfl, rfl⟩ := refused no
    rw [no, follow, under_pure]
    exact close h.hashed.1 h.hashed.2 (by rw [lower, update_eq_self]) views (fun _ _ => rfl) rfl
  by_cases drop : G.1 = .dropped
  · obtain ⟨eT, bare', rfl, shows⟩ := dropped drop
    rw [drop, follow, under_pure, ← eT]
    refine close h.hashed.1 h.hashed.2 bare'.symm (fun r' => ?_) (fun _ _ => rfl) rfl
    by_cases e : r' = r
    exacts [e ▸ shows _, runs r' e ▸ views r']
  obtain ⟨eT, bare', shows, sub⟩ := passed no drop
  rw [follow_pass no drop, both]
  simp only [under_bind, id']
  rw [under_copied C g _ n3, under_copied C g _ n4, under_pure]
  dsimp only
  by_cases apart : Apart F.toPrimitives (hashesOf (Hop.asked (told F C (oraOf g) (fun c => zero c.2) (bareSecrets C s.secrets))
      (Graupel.step (dressed (bare C (Follow.lowered s (γ.under i))) r none y') r y')) ++
    (hashesOf (Hop.asked (told F C (oraOf g) (fun c => zero c.2) (bareSecrets C s.secrets))
      (Graupel.step (dressed (bare C (Follow.lowered s (γ.under i))) r (some (side.view i r)) y') r y')) ++ side.hashed))
  swap
  · exact (avg_le_one _ fun _ => tests.top _).trans (tests.broken _ _ _ apart)
  refine (close ?_ apart bare'.symm (fun r' => ?_) (fun j e => update_of_ne e ..) rfl).trans_eq (by rw [eT]; rfl)
  · rw [← List.append_assoc]
    exact List.append_subset.2 ⟨List.Subset.trans sub (List.subset_append_left ..), List.Subset.trans h.hashed.1 (List.subset_append_right ..)⟩
  · rw [update_self]
    by_cases e : r' = r
    · subst e; rw [update_self]; exact shows
    · rw [update_of_ne e, runs r' e]; exact views r'
omit keeps h hi ok tests es

theorem others : Others := fun keeps _ pure E F Z C g table handle i r x kind s t X X' tied le top broken => by
  obtain ⟨c, u, γ⟩ := s
  obtain ⟨⟨w, side⟩, d, l⟩ := t
  have h : Rel F Z C g table handle c u γ d w side := tied
  rw [right_eq, leftHost]
  erw [hosting_step, hosting_step, h.log]
  split_ifs with ok
  swap
  · erw [under_pure]; exact (avg_pure ..).trans_le (le _ _ _ tied)
  have hi : i ∉ C := fun m => ok.1 ((h.logs.corrupt.1 i).2 m)
  have copy : w.state i = bare C (Follow.lowered (c.state i) (γ.under i)) := (h.copies i hi).trans (congrArg _ (h.lowered i hi))
  have same : input Z (State.secrets (w.state i)) x = input Z (State.secrets (c.state i)) x := by
    rw [copy]; exact input_same Z rfl rfl x
  erw [fixed_map, avg_map, under_map, same]
  cases e : input Z (State.secrets (c.state i)) x with
  | none =>
    erw [under_pure]
    exact (avg_pure ..).trans_le (le _ _ ((after F Z w i r x (.other .refused, w.state i), side), d, l) (h.refuse _))
  | some z =>
    obtain ⟨y, rfl⟩ := kind _ z e
    have tests : Tests F Z C g table handle c w i r x (fun y => X (some (y.1.1, []), after F Z c i r x y.1, y.2))
        fun y s => X' (some (y.1.1, []), (after F Z w i r x y.1, y.2), s) :=
      ⟨fun _ _ _ _ _ _ _ _ k => le _ _ _ k, fun _ => top _, fun _ _ _ k => broken _ _ k⟩
    refine le_of_le_of_eq ?_ (congrArg (fun z => under C g (act C r (.other y) z side) (d, l) _) copy.symm)
    rcases input_other e with ⟨t, e', rfl⟩ | ⟨e', a, b⟩
    exacts [h.start keeps hi ok tests rfl t e', h.message keeps hi ok tests rfl pure e' a b]
end Graupel.Turns.Crew.Follow
