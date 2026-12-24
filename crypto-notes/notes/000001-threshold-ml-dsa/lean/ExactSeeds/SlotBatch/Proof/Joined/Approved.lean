import ExactSeeds.SlotBatch.Statement.Claims
import ExactSeeds.SlotRuns.Proof.TopApproved
/-! A signed message was approved by all honest members of a set of approvers. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open SlotRuns.Proof.Approval (Fair)
open Protocol (Local MayStart settle)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_serve leaves_settle act_runs act_approves
  exists_honest)

section Memory
variable {Γ : Profile} {C : Finset (Fin Γ.N)} {τ Q : Type} {R : Q → Type} {ρ : Rule} {j : Fin Γ.N}
theorem fair_put {st st' : Protocol.State Γ.N τ} (h : Fair j (st.party j)) {i} {p : Local Γ.N}
    (e : st'.party = update st.party i p) (f : Fair i (st.party i) → Fair i p) : Fair j (st'.party j) := by
  rw [e]
  by_cases k : j = i
  · subst k; rw [update_self]; exact f h
  · rwa [update_of_ne k]
theorem fair_settles (val : Values Q R Γ.N ρ τ) {r : RunReq Γ.N} {test : Prop} {_ : Decidable test} {st : Protocol.State Γ.N τ}
    (h : Fair j (st.party j)) : Leaves (fun y : Protocol.Answer ρ × Protocol.State Γ.N τ => Fair j (y.2.party j))
      (if test then (.done, ·) <$> settle Γ ρ val r st else pure (.done, st)) := by
  split_ifs with t
  · refine leaves_map (leaves_settle Γ val r st) ?_
    rintro s ⟨l, z, -, rfl⟩
    exact h
  · exact h
/-- The rules keep, for each party alone, that its runs name messages that it approves. -/
theorem fair_memory {cap : ℕ} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) {G : Engine Γ} (x)
    (st : Protocol.State Γ.N (Held ρ)) (h : Fair j (st.party j)) :
    Leaves (fun y => Fair j (y.2.party j)) (memory (G := G) ρ C cap hash a s x st) := by
  have keep {i} {p : Local Γ.N} {st' : Protocol.State Γ.N (Held ρ)} (e : st'.party = update st.party i p)
      (a : p.approves = (st.party i).approves) (r : p.runs = (st.party i).runs) : Fair j (st'.party j) :=
    fair_put h e fun f => f.of (a ▸ List.Subset.refl _) fun x hx => ⟨x, r ▸ hx, rfl⟩
  cases x with
  | start i r =>
    simp only [memory]
    by_cases c : i ∉ C ∧ MayStart Γ st i r
    · rw [if_pos c]
      obtain ⟨-, -, -, -, card, -, -, -, -, -, -, -, ap, -⟩ := c
      refine fair_settles _ (fair_put h rfl fun f x hx => ?_)
      rcases List.mem_append.1 hx with k | k
      · exact f x k
      · rw [List.mem_singleton.1 k]; exact ⟨card, ap⟩
    · rw [if_neg c]; exact h
  | approved i n =>
    simp only [memory]; split
    · rename_i r v hr
      exact fair_settles _ (fair_put h rfl fun f => f.set rfl hr rfl rfl)
    · exact h
  | reply i n x =>
    simp only [memory]; split
    · rename_i r v hr
      refine leaves_then fun c => ?_
      have g (z : Step) {st' : Protocol.State Γ.N (Held ρ)}
          (e : st'.party = update st.party i ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ z)) : Fair j (st'.party j) :=
        let ⟨_, _, q⟩ := act_runs Γ (st.party i) n ⟨r, true, v ++ [x], true⟩ z
        fair_put h e fun f => f.set q hr rfl (act_approves ..)
      split
      · exact leaves_then fun _ => g _ rfl
      · exact g _ rfl
    · exact h
  | approve i msg => exact fair_put h rfl fun f => f.of (List.subset_cons_self ..) fun x hx => ⟨x, hx, rfl⟩
  | name r => exact h
  | join i b =>
    simp only [memory, Protocol.host]; split
    · split_ifs
      · exact keep rfl rfl rfl
      · exact h
    · exact h
  | go b z named =>
    simp only [memory, Protocol.host]; split
    · split_ifs
      · exact leaves_then fun _ => h
      · exact h
    · exact h
  | spoil b =>
    simp only [memory, Protocol.host]; split
    · exact leaves_then fun _ => h
    · exact h
  | verdict i b pass =>
    simp only [memory, Protocol.host]; split
    · split_ifs
      · exact keep rfl rfl rfl
      · exact h
    · exact h
  | top a => simp only [memory, Protocol.host]; split_ifs <;> exact h
  | look r v a named =>
    simp only [memory, Protocol.host]
    refine (Classical.em _).elim (fun c => (congrArg _ (if_pos c)).mpr ?_) fun c => (congrArg _ (if_neg c)).mpr h
    refine leaves_then fun c => ?_
    split <;> (try split_ifs) <;> exact h
  | closeRun i n =>
    simp only [memory, Protocol.host]; split
    · rename_i x hx
      split_ifs
      · exact fair_put h rfl fun f => f.set rfl hx rfl rfl
      · exact h
    · exact h
  | closeAttempt i a =>
    simp only [memory, Protocol.host]; split_ifs
    · exact keep rfl rfl rfl
    · exact h
  | drop i k x =>
    simp only [memory, Protocol.host]; split_ifs
    · exact keep rfl rfl rfl
    · exact h
  | restart i =>
    refine fair_put h rfl fun f => f.of (List.Subset.refl _) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, rfl⟩
end Memory

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams}
/-- The runs of each party name messages that it approves. -/
def AllFair (st : J.State) : Prop := ∀ j, Fair j (st.party j).mind
theorem AllFair.put {st : J.State} (h : AllFair st) {i} {p : J.Party} (f : Fair i p.mind) : AllFair (st.put i p) := fun j => by
  by_cases k : j = i
  · subst k; simpa only [State.put, update_self] using f
  · simpa only [State.put, update_of_ne k] using h j
theorem fair_rules (i reqs x) {p : Local Γ.N} (h : Fair i p) : Leaves (fun y => Fair i y.2) (rules (J := J) H C a s i reqs x p) :=
  leaves_map (fair_memory (j := i) _ a s x _ h) fun _ => id
theorem fair_acts {st : J.State} (h : AllFair st) (i x) : Leaves (fun y => AllFair y.2) (acts H C a s streams st i x) :=
  have K : SlotRuns.Proof.Approval.Keeps (Fair i) (side H C a s streams st i) :=
    ⟨fun y _ => fair_rules i _ y, fun _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩
  leaves_map (K.front _ _ _ _ _ _ (h i)) fun _ f => h.put f
theorem fair_ends {st : J.State} (h : AllFair st) (i b B out) : Leaves (fun y => AllFair y.2) (ends H C a s st i b B out) := by
  have fold (reqs) (l : List (Protocol.Ask Γ.N noRule)) (p : Local Γ.N) (f : Fair i p) :
      Leaves (Fair i) (l.foldlM (fun m x => Prod.snd <$> rules (J := J) H C a s i reqs x m) p) := by
    induction l generalizing p with
    | nil => exact f
    | cons x l ih => rw [List.foldlM_cons]; exact leaves_bind (leaves_map (fair_rules i reqs x f) fun _ => id) ih
  exact leaves_bind (fold _ _ _ (h i)) fun _ f => h.put f
theorem fair_host (x) (st : J.State) (h : AllFair st) : Leaves (fun y => AllFair y.2) (host H C a s streams x st) := by
  have wait {c : Prop} [Decidable c] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ B, Leaves (fun y => AllFair y.2) (k B)) :
      Leaves (fun y => AllFair y.2) (if c then y.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split
    · cases y; exacts [h, hk _]
    · exact h
  rcases x with (z | z) | x
  · exact leaves_then fun _ => h
  · exact leaves_then fun _ => h
  cases x <;> simp only [host]
  case fix => split; exacts [leaves_then fun _ => h, h]
  case draw i => exact leaves_then fun _ => by split; exacts [h.put (h i), h]
  case start i x =>
    cases J.request x _ _
    · exact h
    · refine leaves_bind (fair_rules i _ _ (h i)) fun _ f => ?_
      split
      · exact leaves_then fun _ => by split; exacts [h.put f, h]
      · exact h
  case join => exact wait fun B => leaves_then fun _ => by split; exacts [fair_ends h .., h]
  case round => exact wait fun B => leaves_then fun _ => by split; exacts [fair_ends h .., h]
  case verdict => exact wait fun B => leaves_then fun _ => leaves_then fun _ => fair_ends h ..
  case fail => exact wait fun B => fair_ends h ..
  case run i r =>
    cases own _ r
    · exact h
    · simp only [Option.elim]
      split_ifs
      exacts [fair_acts h .., h]
  case closeAttempt i x => cases item _ x; exacts [h, fair_acts h ..]
  case drop i k x => cases item _ x; exacts [h, fair_acts h ..]
  all_goals exact fair_acts h ..

/-- A host below a program does not change what the program can return. -/
theorem leaves_under {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q') → σ → Prog Q R (R' x × σ))
    {p : Prog Q' R' α} (hp : Leaves P p) (s : σ) : Leaves (fun y => P y.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_then (k := fun r : R' x × σ => (k r.1).serve h r.2) fun r => ih r.1 (hp r.1) r.2

theorem approved : Approved := by
  intro H Γ G J C a s α B V hC
  refine leaves_then fun hid => leaves_map (leaves_under _ (leaves_serve (I := AllFair) fair_host B fun _ _ hx => absurd hx List.not_mem_nil) _) ?_
  rintro y f m ⟨r, rfl, sub, card, ran, -⟩
  refine ⟨r.S, card, fun j hj hc => ?_, exists_honest hC (by have := V.approvers; omega)⟩
  obtain ⟨x, ⟨u, hu, rfl⟩, e⟩ := ran j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
  rw [← e] at hj ⊢
  exact (f j u hu).2 hj
end ExactSeeds.SlotBatch.Joined.Proof
