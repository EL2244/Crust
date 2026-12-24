import ExactSeeds.SlotRuns.Statement.Completes
import ExactSeeds.Proof.Rules
/-! A signed message was approved by all honest members of a set of approvers. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open Protocol (State Local Run MayStart Started settle host)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_serve leaves_settle act_runs act_approves
  exists_honest)
namespace Approval

/-! ## The order of acts keeps what the side keeps -/

section Front
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {I : τ → Prop}
  {side : G.Side ρ Q R τ}
variable (I side) in
/-- Each part of the side keeps `I`. -/
structure Keeps : Prop where
  rules : ∀ y x, I x → Leaves (fun r => I r.2) (side.rules y x)
  macs : ∀ m i u x, I x → Leaves (fun r => I r.2) (side.macs m i u x)
  admits : ∀ m i u y x, I x → Leaves (fun r => I r.2) (side.admits m i u y x)
  passes : ∀ m i u y x, I x → Leaves (fun r => I r.2) (side.passes m i u y x)
  sends : ∀ m i u l x, I x → Leaves (fun r => I r.2) (side.sends m i u l x)
variable (K : Keeps I side)
include K
theorem Keeps.closes {m i n x} (h : I x) : Leaves (fun r => I r.2.2) (closes side m i n x) :=
  leaves_map (K.rules _ _ h) fun _ => id
theorem Keeps.speaks {pk m i n u l x} (h : I x) : Leaves (fun r => I r.2.2) (speaks pk side m i n u l x) :=
  leaves_map (K.sends _ _ _ _ _ h) fun _ => id
theorem Keeps.fold {i n} (l : List Reply) {s : Protocol.Answer ρ × τ} (h : I s.2) :
    Leaves (fun r => I r.2) (l.foldlM (fun s z => side.rules (.reply i n z) s.2) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons z l ih => rw [List.foldlM_cons]; exact leaves_bind (K.rules _ _ h) fun _ => ih
theorem Keeps.front (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out)
    (pk : Online.Key) (x) (s : G.Mem ρ × τ) (h : I s.2) : Leaves (fun r => I r.2.2) (front up oracle hash pk side x s) := by
  obtain ⟨m, s⟩ := s
  rcases x with (y | z) | ask
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => h
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => h
  cases ask with
  | fix known key => simp only [Engine.front]; split_ifs <;> exact h
  | plain ask =>
    cases ask <;> simp only [Engine.front] <;> first | exact leaves_map (K.rules _ _ h) fun _ => id | exact h
  | offer y =>
    simp only [Engine.front]; split_ifs
    · exact h
    · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => h
  | go g =>
    simp only [Engine.front]; split
    · refine leaves_bind (K.rules _ _ h) fun r hr => ?_
      split <;> exact hr
    · exact h
  | verdict i b pass points =>
    simp only [Engine.front]
    refine leaves_bind (K.rules _ _ h) fun r hr => ?_
    split <;> exact hr
  | start i r =>
    simp only [Engine.front]
    by_cases c : r.attempts.length ≤ G.most ∧ r.gates.length ≤ G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16
    · rw [if_pos c]
      refine leaves_bind (K.rules _ _ h) fun r hr => ?_
      split
      · refine leaves_then fun g => ?_
        split_ifs
        · exact leaves_map (K.macs _ _ _ _ hr) fun _ => id
        · exact K.speaks hr
      · exact hr
    · rw [if_neg c]; exact h
  | approved i n y =>
    simp only [Engine.front]; split
    · refine leaves_bind (K.admits _ _ _ _ _ h) fun r hr => ?_
      split_ifs
      · exact leaves_bind (K.rules _ _ hr) fun _ => K.speaks
      · exact K.closes hr
    · exact h
  | reply i n e y =>
    simp only [Engine.front]; split
    · rename_i u _
      have rest (r : Prop × τ) (hr : I r.2) : Leaves (fun r => I r.2.2) (if ¬ r.1 then Engine.closes side m i n r.2 else do
          let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g (u.keep pk.2 e))
          if u.Stops pk.2 y.2 then Engine.closes side m i n r.2 else do
            let ch ← Protocol.challenges Γ hash pk u.req (u.view ++ [u.said pk.2 (u.keep pk.2 e)])
            let l ← (u.replies pk.2 (u.keep pk.2 e) ch).foldlM (fun s z => side.rules (.reply i n z) s.2) (.done, r.2)
            if (u.next pk.2 (u.keep pk.2 e) ch y).step pk.2 = .stop then pure (.stopped, m.put i n none, l.2)
            else Engine.speaks pk side m i n (u.next pk.2 (u.keep pk.2 e) ch y) l.1 l.2) := by
        split_ifs
        · refine leaves_then fun y => ?_
          split_ifs
          · exact K.closes hr
          · refine leaves_then fun ch => leaves_bind (K.fold _ hr) fun l hl => ?_
            split_ifs
            · exact hl
            · exact K.speaks hl
        · exact K.closes hr
      split_ifs
      · exact rest (True, s) h
      · cases y with
        | none => exact rest (False, s) h
        | some y => exact leaves_bind (K.passes _ _ _ _ _ h) rest
    · exact h
end Front

/-! ## The invariant -/

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {τ : Type} {st st' : State Γ.N τ}
/-- Each run of party `j` names a full set of approvers, and a message that `j` approves if it is one of them. -/
def Fair (j : Fin Γ.N) (p : Local Γ.N) : Prop := ∀ x ∈ p.runs, #x.req.S = Γ.approvers ∧ (j ∈ x.req.S → x.req.msg ∈ p.approves)
variable (C) in
/-- All honest members of a full set of approvers approve the message. -/
def Backed (st : State Γ.N τ) (m : Bytes) : Prop := ∃ S, #S = Γ.approvers ∧ ∀ j ∈ S, j ∉ C → m ∈ (st.party j).approves
variable (C) in
def Good (st : State Γ.N τ) : Prop := (∀ j, Fair j (st.party j)) ∧ ∀ m ∈ st.signed, Backed C st m

theorem Fair.of {j} {p p' : Local Γ.N} (h : Fair j p) (a : p.approves ⊆ p'.approves)
    (r : ∀ x ∈ p'.runs, ∃ y ∈ p.runs, x.req = y.req) : Fair j p' := fun x hx =>
  let ⟨y, hy, e⟩ := r x hx
  e ▸ ⟨(h y hy).1, fun k => a ((h y hy).2 k)⟩
theorem Fair.set {j n} {p p' : Local Γ.N} {x y : Run Γ.N} (h : Fair j p) (r : p'.runs = p.runs.set n x)
    (hy : p.runs[n]? = some y) (e : x.req = y.req) (a : p'.approves = p.approves) : Fair j p' :=
  h.of (a ▸ List.Subset.refl _) fun z hz => (List.mem_or_eq_of_mem_set (r ▸ hz)).elim (fun k => ⟨z, k, rfl⟩) fun k =>
    ⟨y, List.mem_of_getElem? hy, k ▸ e⟩
theorem Good.same (h : Good C st) (p : st'.party = st.party) (s : st'.signed = st.signed) : Good C st' := by
  unfold Good Backed at *
  rwa [p, s]
theorem Backed.put {m} (h : Backed C st m) {i} {p : Local Γ.N} (e : st'.party = update st.party i p)
    (a : (st.party i).approves ⊆ p.approves) : Backed C st' m := by
  obtain ⟨S, c, k⟩ := h
  refine ⟨S, c, fun j hj hc => ?_⟩
  rw [e]
  by_cases q : j = i
  · subst q; rw [update_self]; exact a (k j hj hc)
  · rw [update_of_ne q]; exact k j hj hc
theorem Good.put (h : Good C st) {i} {p : Local Γ.N} (e : st'.party = update st.party i p) (s : st'.signed = st.signed)
    (f : Fair i p) (a : (st.party i).approves ⊆ p.approves) : Good C st' := by
  refine ⟨fun j => ?_, fun m hm => (h.2 m (s ▸ hm)).put e a⟩
  rw [e]
  by_cases k : j = i
  · subst k; rwa [update_self]
  · rw [update_of_ne k]; exact h.1 j
/-- If all honest members of `P` have started a request whose approvers lie in `P`, its message is backed. -/
theorem Good.backed (h : Good C st) {P} {r : RunReq Γ.N} (c : #r.S = Γ.approvers) (sub : r.S ⊆ P) (s : Started Γ C st P r) :
    Backed C st r.msg := ⟨r.S, c, fun j hj hc =>
  let ⟨x, hx, e⟩ := s j (sub hj) hc
  e ▸ (h.1 j x hx).2 (e ▸ hj)⟩

variable {Q : Type} {R : Q → Type} {ρ : Rule}
theorem Good.settles (val : Values Q R Γ.N ρ τ) {r : RunReq Γ.N} {test : Prop} {_ : Decidable test} (h : Good C st)
    (b : Good C st → test → Backed C st r.msg) : Leaves (fun y : Protocol.Answer ρ × State Γ.N τ => Good C y.2)
      (if test then (.done, ·) <$> settle Γ ρ val r st else pure (.done, st)) := by
  split_ifs with t
  · refine leaves_map (leaves_settle Γ val r st) ?_
    rintro s ⟨l, z, hl, rfl⟩
    exact ⟨h.1, fun m hm => ((hl m).1 hm).elim (h.2 m) fun k => k.1 ▸ b h t⟩
  · exact h

theorem good_memory {cap : ℕ} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) {G : Engine Γ} (x)
    (st : State Γ.N (Held ρ)) (h : Good C st) : Leaves (fun y => Good C y.2) (memory (G := G) ρ C cap hash a s x st) := by
  have keep {i} {p : Local Γ.N} {st' : State Γ.N (Held ρ)} (e : st'.party = update st.party i p) (s : st'.signed = st.signed)
      (a : p.approves = (st.party i).approves) (r : p.runs = (st.party i).runs) : Good C st' :=
    h.put e s ((h.1 i).of (a ▸ List.Subset.refl _) fun x hx => ⟨x, r ▸ hx, rfl⟩) (a ▸ List.Subset.refl _)
  cases x with
  | start i r =>
    simp only [memory]
    by_cases c : i ∉ C ∧ MayStart Γ st i r
    · rw [if_pos c]
      obtain ⟨-, -, -, sub, card, -, -, -, -, -, -, -, ap, -⟩ := c
      refine Good.settles _ (h.put rfl rfl (fun x hx => ?_) (List.Subset.refl _)) fun g t => ?_
      · rcases List.mem_append.1 hx with k | k
        · exact h.1 i x k
        · rw [List.mem_singleton.1 k]; exact ⟨card, ap⟩
      · split_ifs at t
        · obtain ⟨-, r', e, t⟩ := t
          simp only [Prod.mk.injEq] at e
          rw [← e.1]
          exact g.backed (e.2.2 ▸ card) e.2.2.subset t
        · exact g.backed card subset_rfl t
        · exact g.backed card sub t
    · rw [if_neg c]; exact h
  | approved i n =>
    simp only [memory]; split
    · rename_i r v hr
      exact Good.settles _ (h.put rfl rfl ((h.1 i).set rfl hr rfl rfl) (List.Subset.refl _)) fun _ t =>
        (h.backed (h.1 i _ (List.mem_of_getElem? hr)).1 subset_rfl t).put rfl (List.Subset.refl _)
    · exact h
  | reply i n x =>
    simp only [memory]; split
    · rename_i r v hr
      refine leaves_then fun c => ?_
      have g (z : Step) {st' : State Γ.N (Held ρ)}
          (e : st'.party = update st.party i ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ z)) (s : st'.signed = st.signed) :
          Good C st' :=
        let ⟨_, _, q⟩ := act_runs Γ (st.party i) n ⟨r, true, v ++ [x], true⟩ z
        h.put e s ((h.1 i).set q hr rfl (act_approves ..)) (by rewrite [act_approves]; exact List.Subset.refl _)
      split
      · exact leaves_then fun _ => g _ rfl rfl
      · exact g _ rfl rfl
    · exact h
  | approve i msg =>
    exact h.put rfl rfl ((h.1 i).of (List.subset_cons_self ..) fun x hx => ⟨x, hx, rfl⟩) (List.subset_cons_self ..)
  | name r => exact h.same rfl rfl
  | join i b =>
    simp only [memory, host]; split
    · split_ifs
      · exact keep rfl rfl rfl rfl
      · exact h
    · exact h
  | go b z named =>
    simp only [memory, host]; split
    · split_ifs
      · exact leaves_then fun _ => h.same rfl rfl
      · exact h
    · exact h
  | spoil b =>
    simp only [memory, host]; split
    · exact leaves_then fun _ => h.same rfl rfl
    · exact h
  | verdict i b pass =>
    simp only [memory, host]; split
    · split_ifs
      · exact keep rfl rfl rfl rfl
      · exact h
    · exact h
  | top a => simp only [memory, host]; split_ifs <;> exact h
  | look r v a named =>
    simp only [memory, host]
    refine (Classical.em _).elim (fun c => (congrArg _ (if_pos c)).mpr ?_) fun c => (congrArg _ (if_neg c)).mpr h
    refine leaves_then fun c => ?_
    split <;> (try split_ifs) <;> exact h
  | closeRun i n =>
    simp only [memory, host]; split
    · rename_i x hx
      split_ifs
      · exact h.put rfl rfl ((h.1 i).set rfl hx rfl rfl) (List.Subset.refl _)
      · exact h
    · exact h
  | closeAttempt i a =>
    simp only [memory, host]; split_ifs
    · exact keep rfl rfl rfl rfl
    · exact h
  | drop i k x =>
    simp only [memory, host]; split_ifs
    · exact keep rfl rfl rfl rfl
    · exact h
  | restart i =>
    refine h.put rfl rfl ((h.1 i).of (List.Subset.refl _) fun x hx => ?_) (List.Subset.refl _)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, rfl⟩
end Approval
open Approval

theorem approved : Approved := by
  intro H E Γ G ρ C cap a s hid α B V hC
  have K : Keeps (Good C) (parties (Q := G.Hash) (R := Hash.Ans) ρ C cap (fun y => pure (H y)) a s hid) :=
    ⟨good_memory _ a s, fun _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩
  refine leaves_mono (leaves_serve (I := fun s => Good C s.2) (K.front _ _ _ _) B ⟨fun _ _ hx => (nomatch hx), fun _ hx => nomatch hx⟩)
    fun y i m hm => ?_
  obtain ⟨S, c, k⟩ := i.2 m hm
  exact ⟨S, c, k, exists_honest hC (by have := V.approvers; omega)⟩
end ExactSeeds.SlotRuns.Proof
