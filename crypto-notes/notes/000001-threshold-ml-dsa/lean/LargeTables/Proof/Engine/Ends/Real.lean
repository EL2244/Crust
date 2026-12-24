import LargeTables.Proof.Engine.Ends.Reply

/-! The real world is the public program on real values. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {fake : Bool} {ω : Omega G}

variable (C') in
def face (fake : Bool) (j : G.H) : Option (Past G × Status) → G.Run
  | none => .unused | some (p, .live) => .live (p.as C' fake j) | some (p, .stopped) => .stopped (p.as C' fake j) | some (p, .passed) => .passed (p.as C' fake j)
variable (C') in
/-- The runs of honest parties behind a public state. -/
def parties (fake : Bool) (ω : Omega G) (z : Pub G) : G.Parties := ⟨ω.1, z.known, fun j n => face C' fake j (z.runs j n)⟩
theorem parties_table {z : Pub G} (h : z.known.isSome) {p : Past G} {Pr : G.Program} (e : p.L.prog = Pr) :
    (parties C' fake ω z).table C C' Pr = (z.snap p).table C C' ω.1 := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  simp only [Parties.table, parties, Snap.table, Pub.snap, hk, Option.getD_some, e]
theorem parties_put {z z' : Pub G} {i n p a} (hk : z'.known = z.known) (hr : z'.runs = put z.runs i n (some (p, a))) :
    parties C' fake ω z' = { parties C' fake ω z with runs := put (parties C' fake ω z).runs i n (face C' fake i (some (p, a))) } := by
  simp only [parties, hk, hr, Parties.mk.injEq, true_and]
  funext j m
  rcases put_cases z.runs i n (some (p, a)) j m with ⟨rfl, rfl, x⟩ | ⟨q, x⟩
  · rw [x, put_self]
  · rw [x, put_ne _ _ q]
theorem as_prog (p : Past G) (j : G.H) : (p.as C' fake j).prog = p.L.prog := by cases fake <;> rfl
theorem as_taken (p : Past G) (j : G.H) : (p.as C' fake j).taken = p.L.taken := by cases fake <;> rfl
theorem as_levels (p : Past G) (j : G.H) : (p.as C' fake j).levels = p.L.levels := by cases fake <;> rfl
theorem face_live {j o L} (h : face C' fake j o = .live L) : ∃ p, o = some (p, .live) ∧ L = p.as C' fake j := by
  rcases o with _ | ⟨p, _ | _ | _⟩ <;> cases h; exact ⟨p, rfl, rfl⟩
/-- The mean over a reply to a live run, by the outcome of take. -/
theorem mean_reply {z : Pub G} (b : Base z) {i n p} (hp : z.runs i n = some (p, .live)) (e : G.Reply) (T : Tab (Hash.Ans G))
    (F : (G.Sent × G.Parties) × Tab (Hash.Ans G) → ℝ≥0∞) :
    mean (lawWith (ro (Hash.law G)) ((parties C' fake ω z).reply C C' i n e) T) F = let t := (z.snap p).table C C' ω.1; let s := parties C' fake ω z
      mean (lawWith (ro (Hash.law G)) ((p.as C' fake i).take t i e) T) fun r => match r.1 with
        | none => F ((.stop, { s with runs := put s.runs i n (.stopped (p.as C' fake i)) }), r.2)
        | some L => if L.taken = p.L.levels + 4 then F ((.stop, { s with runs := put s.runs i n (.passed L) }), r.2)
          else F ((L.message t i, { s with runs := put s.runs i n (.live L) }), r.2) := by
  have e₁ : (parties C' fake ω z).runs i n = .live (p.as C' fake i) := by simp only [parties, hp, face]
  simp only [Parties.reply, e₁, Live.step, mean_lawWith_map, parties_table (b.known i n (by simp [hp])) (as_prog p i).symm, as_levels]
  refine congrArg _ (funext fun ⟨o, _⟩ => ?_)
  cases o with
  | none => rfl
  | some L => simp only []; split_ifs <;> rfl

/-- The real state behind a public state. -/
def Behind (C C' : Finset G.H) (ω : Omega G) (s : Pub G × Log G) (t : G.Real × Tab (Hash.Ans G)) : Prop :=
  t = (⟨parties C' false ω s.1, s.1.store, s.1.salts, s.1.memory⟩, s.1.tab) ∧ ∀ i n, s.1.results i n = (parties C' false ω s.1).result C C' i n

theorem result_put {s : G.Parties} {i n j m} (a : G.Run) (h : ¬ (j = i ∧ m = n)) :
    Parties.result C C' { s with runs := put s.runs i n a } j m = s.result C C' j m := by
  simp only [Parties.result, put_ne _ _ h]; rfl

theorem real_step (c : G.Call) (s : Pub G × Log G) (t : G.Real × Tab (Hash.Ans G)) (hs : Reach C C' X s.1 s.2) (hr : Behind C C' ω s t)
    (F : Call.Ans G c × Pub G × Log G → ℝ≥0∞) (F' : Call.Ans G c × G.Real × Tab (Hash.Ans G) → ℝ≥0∞)
    (h : ∀ a s' t', Behind C C' ω s' t' → F (a, s') ≤ F' (a, t')) :
    mean (host C C' X false ω c s) F ≤ mean (under (ro (Hash.law G)) (engine C C' X) c t) F' := by
  obtain ⟨z, τ⟩ := s
  obtain ⟨rfl, res⟩ := hr
  have b : Base z := base hs
  rw [under, mean_map]
  dsimp only at res ⊢
  cases c with
  | hash y =>
    rw [mean_host, whole, mean_ask, engine, mean_lawWith_map, lawWith_call]
    exact mean_mono _ fun r _ => h _ _ _ ⟨rfl, res⟩
  | fix k =>
    rw [mean_host, whole, engine, mean_lawWith_pure, mean_lawWith_pure]
    refine h _ _ _ ⟨rfl, fun i n => (res i n).trans ?_⟩
    cases e : z.known with
    | some k' => simp only [parties, e, Option.getD_some]
    | none =>
      have : z.runs i n = none := Option.not_isSome_iff_eq_none.1 fun x => by simpa [e] using b.known i n x
      simp only [Parties.result, parties, this, face]
  | store ρ l y => rw [mean_host, whole, engine, mean_lawWith_pure, mean_lawWith_pure]; exact h _ _ _ ⟨rfl, res⟩
  | result i n => rw [mean_host, whole, engine, mean_lawWith_pure, mean_lawWith_pure, res]; exact h _ _ _ ⟨rfl, res⟩
  | draw i =>
    rw [mean_host, whole, engine]
    by_cases d : i ∉ C ∧ z.known.isSome
    · rw [if_pos d, if_pos (show i ∉ C ∧ (parties C' false ω z).known.isSome from d), mean_lawWith_map, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_sample]
      exact mean_mono _ fun r _ => h _ _ _ ⟨rfl, res⟩
    · rw [if_neg d, if_neg (show ¬ (i ∉ C ∧ (parties C' false ω z).known.isSome) from d), mean_lawWith_pure, mean_lawWith_pure]; exact h _ _ _ ⟨rfl, res⟩
  | start i x priv =>
    cases hx : X x with
    | none => rw [mean_host]; simp only [whole, engine, hx, mean_lawWith_pure]; exact h _ _ _ ⟨rfl, res⟩
    | some y =>
      by_cases hc : z.salts.newest i = some (y.salt i) ∧ ∀ ρ w, (y.prog.given i z.store (z.memory i) ρ w).isSome
      · rw [start_eq false ω priv τ hx hc]
        simp only [engine, hx]
        rw [if_pos hc, mean_lawWith_map, lawWith_call]
        obtain ⟨k, blank, -⟩ := b.newest i (by simp [hc.1])
        refine mean_mono _ fun r _ => ?_
        have e := parties_put (C' := C') (fake := false) (ω := ω) (z := z) (z' := (Pub.begun { z with tab := r.2, clash := z.clash ∨ Clash X z.tab (.name x) r.1 } i
          (z.born C' i y r.1 priv)).say i (z.salts.count i) .stop) rfl rfl
        simp only [Parties.begin, parties_table (C := C) (p := z.born C' i y r.1 priv) (Pr := y.prog) k rfl]
        refine h _ _ _ ⟨congrArg (fun a => ((⟨a, _, _, _⟩ : G.Real), r.2)) e.symm, fun j m => (res j m).trans ?_⟩
        refine Eq.trans ?_ (congrArg (Parties.result C C' · j m) e.symm)
        by_cases q : j = i ∧ m = z.salts.count i
        · obtain ⟨rfl, rfl⟩ := q
          simp only [Parties.result, put_self, face, parties, blank]
        · exact (result_put _ q).symm
      · rw [mean_host]; simp only [whole, engine, hx]; rw [if_neg hc, if_neg hc, mean_lawWith_pure, mean_lawWith_pure]; exact h _ _ _ ⟨rfl, res⟩
  | reply i n e =>
    by_cases hl : ∃ p, z.runs i n = some (p, .live)
    · obtain ⟨p, hp⟩ := hl
      have e₁ : (parties C' false ω z).runs i n = .live p.L := by simp only [parties, hp, face]; rfl
      have none : z.results i n = none := Option.not_isSome_iff_eq_none.1 fun x => by obtain ⟨_, x⟩ := b.results i n x; cases hp.symm.trans x
      have keep (z' : Pub G) (p' : Past G) (a : Status) (hk : z'.known = z.known) (hr : z'.runs = put z.runs i n (some (p', a)))
          (o : ∀ j m, ¬ (j = i ∧ m = n) → z'.results j m = z.results j m)
          (o' : z'.results i n = Parties.result C C' { parties C' false ω z with runs := put (parties C' false ω z).runs i n (face C' false i (some (p', a))) } i n) :
          ∀ j m, z'.results j m = (parties C' false ω z').result C C' j m := fun j m => by
        rw [parties_put hk hr]
        by_cases q : j = i ∧ m = n
        · rw [q.1, q.2]; exact o'
        · rw [o j m q, result_put _ q]; exact res j m
      rw [engine, mean_lawWith_map, mean_reply b hp]
      refine reply_le false ω τ e hp F _ (fun s₁ τ' k => ?_) (fun L s₁ τ₁ k w => ?_) fun L s₁ τ₁ _ k w => ?_
      · have f : s₁ = { z with tab := s₁.tab, clash := s₁.clash, forged := s₁.forged } := by rcases k with rfl | k; exacts [rfl, by rw [k.frame]; rfl]
        rw [f]
        simp only [e₁, Parties.result, put_self]
        refine h _ _ _ ⟨congrArg (fun a => ((⟨a, _, _, _⟩ : G.Real), _)) (parties_put (z := z) (p := p) (a := .stopped) (by rfl) (by rfl)).symm, keep _ p .stopped rfl rfl (fun _ _ _ => rfl) ?_⟩
        simp only [Parties.result, put_self, face]; exact none
      · have w' : ¬ ((p.next L).as C' false i).taken = p.L.levels + 4 := fun x => w (by rw [Live.levels, k.next.1]; exact x)
        rw [k.frame]
        simp only [if_neg w', e₁, Parties.result, put_self]
        refine h _ _ _ ⟨congrArg (fun a => ((⟨a, _, _, _⟩ : G.Real), _)) (parties_put (z := z) (p := p.next L) (a := .live) (by rfl) (by rfl)).symm, keep _ (p.next L) .live rfl rfl (fun _ _ _ => rfl) ?_⟩
        simp only [Parties.result, put_self, face]; exact none
      · have w' : ((p.next L).as C' false i).taken = p.L.levels + 4 := by rw [Live.levels, ← k.next.1]; exact w
        have kn : z.known.isSome := b.known i n (by simp [hp])
        have tb := parties_table (C := C) (C' := C') (fake := false) (ω := ω) (p := p.next L) kn rfl
        rw [mean_passes, k.frame]
        simp only [if_pos w', e₁, Parties.result, put_self, Bool.false_eq_true, if_false]
        split_ifs
        · refine mean_le _ fun m _ => h _ _ _ ⟨?_, keep _ (p.next L) .passed rfl rfl (fun _ _ q => put_ne _ _ q) ?_⟩
          · exact congrArg₂ (fun a o => ((⟨a, _, _, update z.memory i (update (z.memory i) L.now (L.outs o i))⟩ : G.Real), _)) (parties_put (z := z) (p := p.next L) (a := .passed) (by rfl) (by rfl)).symm tb
          · simp only [Parties.result, put_self, face, Pub.kept]; exact congrArg (fun o => some (L.now, L.outs o i)) tb.symm
        · refine h _ _ _ ⟨?_, keep _ (p.next L) .passed rfl rfl (fun _ _ q => put_ne _ _ q) ?_⟩
          · exact congrArg₂ (fun a o => ((⟨a, _, _, update z.memory i (update (z.memory i) L.now (L.outs o i))⟩ : G.Real), _)) (parties_put (z := z) (p := p.next L) (a := .passed) (by rfl) (by rfl)).symm tb
          · simp only [Parties.result, put_self, face, Pub.kept]; exact congrArg (fun o => some (L.now, L.outs o i)) tb.symm
    · have l : whole C C' X (.reply i n e) z = pure (.stop, z) := by
        simp only [whole]; split
        · rename_i p hp; exact absurd ⟨p, hp⟩ hl
        · rfl
      have r : engine C C' X (.reply i n e) ⟨parties C' false ω z, z.store, z.salts, z.memory⟩ = pure (.stop, ⟨parties C' false ω z, z.store, z.salts, z.memory⟩) := by
        rcases o : z.runs i n with _ | ⟨p, _ | _ | _⟩
        case some.live => exact absurd ⟨p, o⟩ hl
        all_goals simp only [engine, Parties.reply, parties, o, face]; rfl
      rw [mean_host, l, r, mean_lawWith_pure, mean_lawWith_pure]; exact h _ _ _ ⟨rfl, res⟩

theorem stepReal : StepReal := by
  intro G C C' X η _ α A g
  have le (g : α → ℝ≥0∞) : avg C C' X false false A (fun _ a _ _ => g a) ≤ mean ((real C C' X).law A) g := by
    rw [avg_eq, mean_unif_prod, Env.mean_law]
    simp only [real, oracle, mean_bind, mean_map]
    refine mean_mono _ fun t _ => mean_le _ fun r _ => ?_
    refine le_trans (le_of_eq ?_) ((run_le (Inv := fun s => Reach C C' X s.1 s.2) (Bad := fun _ => False) (Rel := Behind C C' (t, r))
      (fun c s hs r hr => (host_step false _ hs r hr).1) (fun _ _ _ h => h.elim) (fun c s t hs _ hr F F' h _ => real_step c s t hs hr F F' h) g A
      (s := ({}, [])) .start ⟨rfl, fun _ _ => rfl⟩).trans_eq ?_)
    · simp only [not_false_eq_true, ind_true, one_mul]
    · simp only [Env.random, mean_pure]; rfl
  let q : PMF α := ((world C C' false false).run (looks C C' X A)).map fun r => r.2.1.1
  have e : q = (real C C' X).law A := statDist_eq_zero.1 (le_antisymm ((statDist_le_iff le_rfl).2 (excess_le_of_means fun φ _ => by
    rw [ENNReal.ofReal_zero, add_zero, mean_map]; exact le φ)) (statDist_nonneg _ _))
  rw [← e, mean_map]; rfl

end LargeTables.Engine.Ends
