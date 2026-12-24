import ExactSeeds.Statement.Approvals
import ExactSeeds.Proof.RulesGrow
import ExactSeeds.Proof.KeysPlant
import ExactSeeds.Proof.GameAsks
/-! # The oracle calls of the reductions above the online game -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Function Common Protocol Keys Approvals ManyKeys
namespace Votes

section General
variable {Q Q₀ X α σ : Type} {R : Q → Type} {R' : Q₀ ⊕ X → Type} {o : Q → Bool}
/-- A host that pays `a` marked calls for an oracle call and `b` for an ask, on the states of an invariant. -/
theorem calls_paid {h : (x : Q₀ ⊕ X) → σ → Prog Q R (R' x × σ)} {I : σ → Prop} {barred : X → Bool} {a b : ℕ}
    (hl : ∀ y s, I s → ManyKeys.Costs o a (fun r => I r.2) (h (.inl y) s))
    (hr : ∀ x s, barred x = false → I s → ManyKeys.Costs o b (fun r => I r.2) (h (.inr x) s))
    {p : Prog (Q₀ ⊕ X) R' α} {m n : ℕ} (hp : Approvals.Budget barred p m n) {s : σ} (hs : I s) :
    (p.serve h s).Calls o (a * m + b * n) := by
  induction p generalizing m n s with
  | ret => trivial
  | draw l k ih => exact fun x => ih x ⟨hp.1 x, hp.2 x, hp.3 x⟩ hs
  | ask x k ih =>
    rcases x with y | x
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hp.1.1)
      exact (calls_seq (hl y s hs).1 (hl y s hs).2 fun r i => ih r.1 (m := m) (n := n) ⟨hp.1.2 _, hp.2.2 _, hp.3.2 _⟩ i).mono
        (by simp [Nat.mul_add]; omega)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hp.2.1)
      have e : barred x = false := by simpa using hp.3.1
      exact (calls_seq (hr x s e hs).1 (hr x s e hs).2 fun r i =>
        ih r.1 (m := m) (n := n) ⟨hp.1.2 _, hp.2.2 _, by simpa using hp.3.2 r.1⟩ i).mono (by simp [Nat.mul_add]; omega)
theorem leaves_via {Q' : Type} {R'' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (g : (x : Q) → Prog Q' R'' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact leaves_then fun b => ih b (h b)
theorem calls_via {Q' : Type} {R'' : Q' → Type} {o' : Q' → Bool} {p : Prog Q R α} {n : ℕ} {g : (x : Q) → Prog Q' R'' (R x)}
    (hg : ∀ x, (g x).Calls o' 1) (h : p.Calls (fun _ => true) n) : (p.via g).Calls o' n :=
  (Prog.Calls.via (k := 1) hg h).mono (Nat.one_mul n).le
theorem costs_up {P : α → Prop} {p : Prog Q R α} {m n : ℕ} (h : ManyKeys.Costs o m P p) (l : m ≤ n) : ManyKeys.Costs o n P p := ⟨h.1.mono l, h.2⟩
end General

section Host
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)}
  {cap k : ℕ} {up : (y : Q₀) → Prog Q R (R₀ y)} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ}
/-- All runs are on requests with at most `k` attempts. -/
def Short (k : ℕ) {N : ℕ} (party : Fin N → Local N) : Prop := ∀ j, ∀ x ∈ (party j).runs, x.req.attempts.length ≤ k
theorem short_update {N : ℕ} {party : Fin N → Local N} (h : Short k party) (i) {p : Local N}
    (hp : ∀ x ∈ p.runs, x.req.attempts.length ≤ k) : Short k (update party i p) := fun j => by
  by_cases e : j = i
  · rwa [e, update_self]
  · rw [update_of_ne e]; exact h j
theorem short_set {N : ℕ} {l : List (Run N)} (h : ∀ x ∈ l, x.req.attempts.length ≤ k) {n : ℕ} {x y : Run N} (hx : l[n]? = some x)
    (e : y.req = x.req) : ∀ z ∈ l.set n y, z.req.attempts.length ≤ k := fun z hz =>
  (List.mem_or_eq_of_mem_set hz).elim (h z) fun q => q ▸ e ▸ h x (List.mem_of_getElem? hx)
theorem calls_hashes (hh : ∀ x, (hash x).Calls o 1) (r : RunReq Γ.N) (v : List Reply) (l : r.attempts.length ≤ k) :
    (challenges Γ hash pk r v).Calls o (2 + 2 * k) := by
  unfold challenges
  split
  · exact Prog.Calls.bind_le (.digest hh _ _) (fun _ => (Prog.Calls.each fun _ => .challengeOf hh _ _).map) (by omega)
  · trivial
theorem settle_short (hv : ManyKeys.Quiet o val) (r : RunReq Γ.N) (st : State Γ.N τ) (h : Short k st.party) :
    ManyKeys.Costs o 0 (fun s => Short k s.party) (settle Γ ρ val r st) :=
  ⟨(costs_settle hv r st rfl).1, leaves_mono (leaves_settle Γ val r st) fun _ ⟨_, _, _, e⟩ => e ▸ h⟩
/-- Each ask costs at most `2 + 2k` hash values, if the values make no marked call. -/
theorem costs_ask (hh : ∀ x, (hash x).Calls o 1) (hv : ManyKeys.Quiet o val) (go : ∀ b r z n x, (val.go b r z n x).Calls o 0)
    (x : Ask Γ.N ρ) (st : State Γ.N τ) (e : long k x = false) (h : Short k st.party) :
    ManyKeys.Costs o (2 + 2 * k) (fun r => Short k r.2.party) (host Γ ρ C cap up hash pk val (.inr x) st) := by
  cases x
  case look r v a named =>
    unfold host; dsimp only
    refine .ite (.bind (calls_hashes hh _ _ (by simpa [long] using e)) fun _ => ?_) (.pure h)
    repeat' first
      | exact ManyKeys.Costs.pure h
      | refine ManyKeys.Costs.ite ?_ ?_
      | refine ManyKeys.Costs.bind (hv.shift ..) fun _ => ?_
      | refine ManyKeys.Costs.bind (hv.mark ..) fun _ => ?_
      | split
  case reply i n x =>
    unfold host; dsimp only
    split
    · rename_i r v hx
      have this (s) : Short k (update st.party i ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ s)) := short_update h i (by
        obtain ⟨b, -, q⟩ := act_runs Γ (st.party i) n ⟨r, true, v ++ [x], true⟩ s
        rw [q]; exact short_set (h i) hx rfl)
      refine .ite (.pure h) (.bind (calls_hashes hh _ _ (h i _ (List.mem_of_getElem? hx))) fun _ => .ite ?_ (.pure h))
      repeat' first
        | exact ManyKeys.Costs.pure (this _)
        | refine ManyKeys.Costs.bind (hv.low ..) fun _ => ?_
        | refine ManyKeys.Costs.bind (hv.release ..) fun _ => ?_
        | split
    · exact .pure h
  case start i r =>
    unfold host; dsimp only
    have : Short k (update st.party i (startAt Γ (st.party i) r)) := short_update h i fun x hx =>
      (List.mem_append.1 hx).elim (h i x) fun q => List.mem_singleton.1 q ▸ by simpa [long] using e
    exact .ite (.ite (costs_up (.map (settle_short hv _ _ this)) (Nat.zero_le _)) (.pure this)) (.pure h)
  case approved i n =>
    unfold host; dsimp only
    split
    · rename_i hx
      exact .ite (costs_up (.map (settle_short hv _ _ (short_update h i (short_set (h i) hx rfl)))) (Nat.zero_le _)) (.pure h)
    · exact .pure h
  case closeRun i n =>
    unfold host; dsimp only
    split
    · rename_i hx
      exact .ite (.pure (short_update h i (short_set (h i) hx rfl))) (.pure h)
    · exact .pure h
  case restart i =>
    exact .pure (short_update h i fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h i y hy)
  all_goals
    refine costs_up (m := 0) ?_ (Nat.zero_le _)
    unfold host; dsimp only
    repeat' first
      | exact ManyKeys.Costs.pure h
      | exact ManyKeys.Costs.pure (short_update h _ (h _))
      | refine ManyKeys.Costs.ite ?_ ?_
      | refine ManyKeys.Costs.bind (hv.spoil ..) fun _ => ?_
      | refine ManyKeys.Costs.bind (go ..) fun _ => ?_
      | split
end Host

variable (W : World) (N : ℕ) (ρ : Rule) (σ : Slots)
theorem true_go {Q : Type} {R : Q → Type} {o : Q → Bool} (A s b r z n x) :
    ((trueValues (Q := Q) (R := R) N ρ σ A s).go b r z n x).Calls o 0 :=
  calls_then (calls_several _ _) fun _ => calls_then (calls_several _ _) fun _ => calls_then (calls_several _ _) fun _ =>
    .sample_bind fun _ => calls_then (calls_masks _ _) fun _ => trivial
theorem true_quiet {Q : Type} {R : Q → Type} {o : Q → Bool} (A s) : ManyKeys.Quiet o (trueValues (Q := Q) (R := R) N ρ σ A s) :=
  ⟨fun _ _ _ _ _ => (true_go ..).mono (Nat.zero_le _), fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
theorem ask_free (x : Online.Ask) : (ask W x).Calls Sum.isLeft 0 :=
  Prog.Calls.call_zero (R := Two W.R Online.Ask.Reply) (x := .inr x) rfl _
theorem sim_go (b r z n x) : ((simValues W N ρ σ).go b r z n x).Calls Sum.isLeft 0 := by
  unfold simValues; dsimp only
  refine calls_fold (k := 0) (fun s a => ?_) _ _
  exact calls_then (ask_free ..) fun _ => trivial
theorem sim_quiet : ManyKeys.Quiet Sum.isLeft (simValues W N ρ σ) := by
  refine ⟨fun _ _ _ _ _ => (sim_go ..).mono (Nat.zero_le _), fun b r x => ?_, fun a m x => ?_, fun a side c δ x => ?_,
    fun a side w c v x => ?_, fun a g w c x => ?_, fun a c x => ?_⟩ <;> unfold simValues <;> dsimp only
  · split
    · trivial
    · exact calls_then (calls_each fun _ => ask_free ..) fun _ => calls_then (calls_several _ _) fun _ =>
        calls_then (calls_several _ _) fun _ => calls_then (calls_several _ _) fun _ => .sample_bind fun _ =>
          calls_then (calls_masks _ _) fun _ => trivial
  · exact calls_then (ask_free ..) fun _ => trivial
  · split
    · trivial
    · exact calls_then (calls_uniformSlots _ _) fun _ => trivial
  · split
    · trivial
    · trivial
    · exact .ite (calls_then (ask_free ..).map fun _ => trivial) (calls_then (ask_free ..).map fun _ => trivial)
  · split
    · trivial
    · exact calls_then (ask_free ..) fun _ => trivial
  · split
    · trivial
    · exact calls_then (ask_free ..) fun _ => trivial
variable {W ρ} {Γ : Profile} {C : Finset (Fin Γ.N)} {cap k : ℕ}
theorem costs_own (hh : ∀ x, (W.hash x).Calls (fun _ => true) 1) (hm : W.matrix.Calls (fun _ => true) 1) (x : KeyAsk Γ ρ)
    (ks : List (KeyRec Γ ρ)) (e : longUnder k x = false) (i : ∀ y ∈ ks, Short k y.st.party) :
    ManyKeys.Costs (fun _ => true) (2 + 2 * k) (fun r => ∀ y ∈ r.2, Short k y.st.party) (own W Γ ρ C cap (.inr x) ks) := by
  have set {j a s f} {st' : State Γ.N (Held ρ)} (h : Short k st'.party) : ∀ y ∈ ks.set j ⟨a, s, f, st'⟩, Short k y.st.party :=
    fun y hy => (List.mem_or_eq_of_mem_set hy).elim (i y) fun e => e ▸ h
  rcases x with _ | j | j | ⟨j, x⟩
  · refine costs_up (.bind hm fun _ => ⟨fun _ => trivial, fun _ y hy => ?_⟩) (by omega)
    exact (List.mem_append.1 hy).elim (i y) fun e => List.mem_singleton.1 e ▸ fun _ _ h => nomatch h
  all_goals unfold own; dsimp only; split
  · exact .pure (set (i _ (List.mem_of_getElem? ‹_›)))
  · exact .pure i
  · exact .pure (set (i _ (List.mem_of_getElem? ‹_›)))
  · exact .pure i
  · rename_i a s st hx
    have := costs_ask (C := C) (cap := cap) (up := fun y => call y) (pk := (a, image a.2 s)) hh (true_quiet _ ρ Γ.σ a.2 s)
      (true_go _ ρ Γ.σ a.2 s) x st e (i _ (List.mem_of_getElem? hx))
    exact ⟨this.1.bind (b := 0) fun _ => trivial, leaves_bind this.2 fun _ h => set h⟩
  · exact .pure i
theorem costs_upKey {α : Type} {P : α → Prop} {p : W.Prog α} {n : ℕ} (h : ManyKeys.Costs (fun _ => true) n P p) :
    ManyKeys.Costs Sum.isLeft n P (upKey Γ ρ p) :=
  ⟨calls_via (fun _ => .call_one _) h.1, leaves_via h.2 _⟩
theorem free_upKey {α : Type} {o : Ask Γ.N ρ → Bool} (p : W.Prog α) (n : ℕ) :
    ManyKeys.Costs (Sum.elim (fun _ => false) o) n (fun _ => True) (upKey Γ ρ p) :=
  ⟨(Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun y => .call_zero rfl _) (.none _ 0)).mono (Nat.zero_le _),
    leaves_any _ fun _ => trivial⟩
/-- The asks that the host with a planted key passes on. -/
theorem plant_passes {o : Ask Γ.N ρ → Bool} {barred : KeyAsk Γ ρ → Bool} {b j : ℕ} {pk}
    (hb : ∀ i x, barred (.under i x) = false → (o x).toNat ≤ b) {B : Keys.Forger W Γ ρ} {m n} (hB : Approvals.Budget barred B m n) :
    (B.serve (plant W C cap j pk) []).Calls (Sum.elim (fun _ => false) o) (0 * m + b * n) := by
  refine calls_paid (I := fun _ => True) (fun y s _ => free_upKey ..) (fun x s e _ => ?_) hB trivial
  rcases x with _ | i | i | ⟨i, x⟩
  · exact .ite (.pure trivial) (free_upKey ..)
  · exact .ite (.pure trivial) (free_upKey ..)
  · exact free_upKey ..
  · exact .ite (.map ⟨(Prog.Calls.call _).mono (hb i x e), leaves_any _ fun _ => trivial⟩) (free_upKey ..)
end Votes
open Votes

theorem hashesOnline : HashesOnline := fun W Γ ρ C cap h n k B pk hh hB => by
  refine (Prog.Calls.mono (calls_paid (a := 1) (I := fun st : State Γ.N (Sim ρ) => Short k st.party)
    (fun y s i => .map ⟨.call_one _, leaves_any _ fun _ => i⟩) (fun x s => costs_ask (fun x => ?_) (sim_quiet ..) (sim_go _ _ _ _) x s)
    hB fun _ _ h => by simp [State.start] at h) (by rw [Nat.one_mul, Nat.mul_comm])).map
  exact calls_via (fun _ => .call_one _) (hh x)
theorem hashesGuess : HashesGuess := fun W Γ ρ C cap runs h n k B pk hh hm hB => by
  rw [guess_eq]
  refine ⟨.sample_bind fun j => .bind (b := 0) ?_ fun _ => trivial, .sample_bind fun j => .bind (b := 0) ?_ fun _ => trivial,
    .sample_bind fun j => .bind (a := 0) (b := 0) ?_ fun _ => trivial⟩
  · refine (calls_paid (a := 1) (b := 2 + 2 * k) (I := fun ks => ∀ y ∈ ks, Short k y.st.party)
      (fun y s i => costs_upKey (.map ⟨.call_one _, leaves_any _ fun _ => i⟩)) (fun x s e i => ?_) hB (by simp)).mono
      (by rw [Nat.one_mul, Nat.mul_comm]; rfl)
    have own := costs_upKey (Γ := Γ) (ρ := ρ) (costs_own (C := C) (cap := cap) hh hm x s e i)
    rcases x with _ | j | j | ⟨j, x⟩
    · exact .ite (.pure fun y hy => (List.mem_append.1 hy).elim (i y) fun e => List.mem_singleton.1 e ▸ fun _ _ h => nomatch h) own
    · exact .ite (.pure i) own
    · exact own
    · exact .ite (.map ⟨.call_zero rfl _, leaves_any _ fun _ => i⟩) own
  · exact ((plant_passes (o := fun _ => true) (b := 1) (fun _ _ _ => le_rfl) hB).mono (by omega)).of_le
      fun x => by cases x <;> simp
  · exact (plant_passes (b := 0) (fun _ x e => by rw [show long k x = false from e]; rfl) hB).mono (by omega)
theorem keysHashes : Approvals.Hashes := fun W Γ ρ C Q runs L h n k B pk hh hm hB =>
  hashes W Γ.setting L Q _ _ hh (bounded W Γ ρ C Q _) (fun pk => (hashesOnline W Γ ρ C Q _ n k _ pk hh
    (hashesGuess W Γ ρ C Q runs h n k B pk hh hm hB)).mono (by rw [Nat.mul_assoc]; omega)) pk
end ExactSeeds.Proof
