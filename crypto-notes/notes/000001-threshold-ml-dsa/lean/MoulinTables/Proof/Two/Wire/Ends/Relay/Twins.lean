import MoulinTables.Proof.Two.Wire.Ends.Defs
import MoulinTables.Proof.Wire.Ends.Relay.Sem

/-! # The last board and the translator make up one message, and open the same sums -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both)
open MoulinTables.Wire.Ends.Relay (bind_same bind_rel)
variable {p : Profile} {R : Rings p}

/-! ## Twins -/
section Twin
variable {X X' α α' β β' σ σ' : Type} {A : X → Type} {A' : X' → Type}
/-- Two programs that make the same draws and the same calls of the further oracles, and end with related values. -/
inductive Twin (Rel : α → α' → Prop) : With R X A α → With R X' A' α' → Prop
  | ret {a a'} : Rel a a' → Twin Rel (.ret a) (.ret a')
  | draw {γ : Type} (μ : PMF γ) {k k'} : (∀ b, Twin Rel (k b) (k' b)) → Twin Rel (.draw μ k) (.draw μ k')
  | ask (z : Table R) {k k'} : (∀ b, Twin Rel (k b) (k' b)) → Twin Rel (.ask (.inr z) k) (.ask (.inr z) k')
namespace Twin
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
theorem pure {a a'} (h : Rel a a') : Twin (R := R) (A := A) (A' := A') Rel (Pure.pure a) (Pure.pure a') := .ret h
theorem bind {c : With R X A α} {c' : With R X' A' α'} {f : α → With R X A β} {f' : α' → With R X' A' β'} (h : Twin Rel c c')
    (hf : ∀ a a', Rel a a' → Twin Rel' (f a) (f' a')) : Twin Rel' (c >>= f) (c' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw μ _ ih => exact .draw μ ih
  | ask z _ ih => exact .ask z ih
theorem same {c : With R X A α} {c' : With R X' A' α} {f : α → With R X A β} {f' : α → With R X' A' β'} (h : Twin Eq c c')
    (hf : ∀ a, Twin Rel' (f a) (f' a)) : Twin Rel' (c >>= f) (c' >>= f') := h.bind fun a _ e => e ▸ hf a
theorem map {c : With R X A α} {c' : With R X' A' α'} {f : α → β} {f' : α' → β'} (h : Twin Rel c c') (hf : ∀ a a', Rel a a' → Rel' (f a) (f' a')) :
    Twin Rel' (f <$> c) (f' <$> c') := h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun _ _ e => .ret (hf _ _ e)
theorem mono {Rel₂ : α → α' → Prop} {c : With R X A α} {c' : With R X' A' α'} (h : Twin Rel c c') (hf : ∀ a a', Rel a a' → Rel₂ a a') :
    Twin Rel₂ c c' := by
  induction h with
  | ret h => exact .ret (hf _ _ h)
  | draw μ _ ih => exact .draw μ ih
  | ask z _ ih => exact .ask z ih
theorem look (z : Table R) : Twin (A := A) (A' := A') Eq (look z) (look z) := .ask z fun _ => .ret rfl
theorem sample (μ : PMF α) : Twin (R := R) (A := A) (A' := A') Eq (sample μ) (sample μ) := .draw μ fun _ => .ret rfl
theorem each {n : ℕ} {f : Fin n → With R X A α} {f' : Fin n → With R X' A' α} (h : ∀ i, Twin Eq (f i) (f' i)) :
    Twin Eq (each n f) (each n f') := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih => exact (h 0).same fun _ => (ih fun i => h i.succ).same fun _ => .ret rfl
theorem all {ι : Type} [Fintype ι] {f : ι → With R X A α} {f' : ι → With R X' A' α} (h : ∀ i, Twin Eq (f i) (f' i)) :
    Twin Eq (all f) (all f') := (each fun _ => h _).map fun _ _ e => e ▸ rfl
theorem ite {P : Prop} {_ : Decidable P} {c d : With R X A α} {c' d' : With R X' A' α'} (h : P → Twin Rel c c') (h' : ¬ P → Twin Rel d d') :
    Twin Rel (if P then c else d) (if P then c' else d') := by split_ifs with e; exacts [h e, h' e]
theorem foldlM {γ : Type} {Rel : α → α' → Prop} {f : α → γ → With R X A α} {f' : α' → γ → With R X' A' α'} (l : List γ)
    (h : ∀ x ∈ l, ∀ a a', Rel a a' → Twin Rel (f a x) (f' a' x)) {a a'} (e : Rel a a') : Twin Rel (l.foldlM f a) (l.foldlM f' a') := by
  induction l generalizing a a' with
  | nil => exact .ret e
  | cons x l ih => exact (h x (by simp) _ _ e).bind fun _ _ e => ih (fun y hy => h y (by simp [hy])) e
theorem coupled {c : With R X A α} {c' : With R X' A' α'} (h : Twin Rel c c') (G : (x : X) → σ → PMF (A x × σ)) (G' : (x : X') → σ' → PMF (A' x × σ'))
    (T s s') : Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2 = s ∧ r'.2.2 = s') 1 0
      (lawWith (both Table.law G) c (T, s)) (lawWith (both Table.law G') c' (T, s')) := by
  induction h generalizing T with
  | ret h => exact .pure ⟨h, rfl, rfl, rfl⟩
  | draw μ _ ih => exact bind_same μ fun b _ => ih b T
  | ask z _ ih =>
    show Coupled _ 1 0 ((both Table.law G (.inr z) (T, s)).bind _) ((both Table.law G' (.inr z) (T, s')).bind _)
    simp only [both, PMF.bind_map]
    exact bind_same _ fun b _ => ih b.1 b.2
end Twin
end Twin

variable (C C' : Finset p.Party) {X X' : Type} {A : X → Type} {A' : X' → Type}
/-- The notes agree but for what the ideal steps have shown. -/
structure Alike (M M' : Notes R) : Prop where
  (who : M.who = M'.who) (sent : M.sent = M'.sent) (points : M.points = M'.points) (passed : M.passed = M'.passed) (set : M.set = M'.set)
  answers : M.answers = M'.answers
/-- The notes keep what the ideal steps have shown. -/
structure Knows (M M' : Notes R) : Prop where (sums : M'.sums = M.sums) (toss : M'.toss = M.toss) (answers : M'.answers = M.answers)
/-- The settings agree on the items of a list. -/
structure Agree (v : View p) (σ σ' : Setting R) : Prop where
  (key : σ.key = σ'.key) (chals : σ.chals = σ'.chals) (coin : σ.coin v = σ'.coin v)
  attempt : ∀ i < v.list.positions.length, σ.attempt v i = σ'.attempt v i
  short : v.steps.sum ≤ v.list.positions.length

variable {v : View p} {σ σ' : Setting R}
namespace Agree
variable (a : Agree v σ σ')
include a
theorem released {i : ℕ} (h : Released v i) : i < v.list.positions.length := h.2.trans_le a.short
theorem response {i : ℕ} (h : i < v.list.positions.length) (o j) : σ.response C' v o i j = σ'.response C' v o i j := by
  simp only [Setting.response, a.key, a.chals, a.attempt i h]
theorem bunch {i : ℕ} (h : i < v.list.positions.length) (s j b) : σ.bunch C C' v s i j b = σ'.bunch C C' v s i j b := by
  simp only [Setting.bunch, a.attempt i h]
theorem chain {i : Fin 16} (h : Released v i) (s j) : σ.chain C C' v s i j = σ'.chain C C' v s i j := by
  simp only [Setting.chain, a.coin]
  exact Prod.ext rfl (List.map_congr_left fun n hn => a.bunch C C' ((List.mem_range.1 hn).trans (a.released h)) ..)
theorem term (o y s j O) : (term C' σ o y s j (.step v) O).1 = (term C' σ' o y s j (.step v) O).1 ∧
    ∀ i : Fin 16, i < v.list.positions.length → (term C' σ o y s j (.step v) O).2 i = (term C' σ' o y s j (.step v) O).2 i :=
  ⟨by simp only [Wire.term, a.coin], fun i h => by simp only [Wire.term, a.attempt i h, a.chals]⟩
end Agree

/-- The message before locks and streams. -/
def msgOf (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) (s : Secrets R) (u : l.Msg R) : l.Msg R :=
  l.gather j fun O => M.hide l (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
variable {M M' : Notes R} {j : p.Party}
theorem msg_step (a : Agree v σ σ') (m : Alike M M') (k : (v.list.signers \ C).erase j ⊆ M'.who (.step v) → M.toss v.list.coin = M'.toss v.list.coin) :
    msgOf C C' σ M j (.step v) = msgOf C C' σ' M' j (.step v) := by
  funext s u
  simp only [msgOf, m.who, m.sent, m.answers, Label.gather, Notes.hide]
  by_cases e : (v.list.signers \ C).erase j ⊆ M'.who (.step v)
  swap
  · simp only [if_neg e]
  simp only [if_pos e]
  refine Prod.ext (funext fun l => if_congr Iff.rfl ?_ rfl) (funext fun i => ite_congr rfl (fun h => ?_) fun _ => rfl)
  · simp only [Notes.total, Prod.fst_sub, Prod.fst_sum, k e, a.coin, fun i => (a.term C' {} 0 s i v.list.signers).1]
  · have lt := a.released h
    simp only [Notes.total, Prod.snd_sub, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply, m.answers, a.attempt i lt,
      fun k => (a.term C' {} 0 s k v.list.signers).2 i lt]
theorem msg_list {l : Listing p} (a : σ.named (.coin l.coin) = σ'.named (.coin l.coin)) (m : Alike M M')
    (k : (l.signers \ C).erase j ⊆ M'.who (.list l) → M.toss l.coin = M'.toss l.coin) : msgOf C C' σ M j (.list l) = msgOf C C' σ' M' j (.list l) := by
  funext s u
  simp only [msgOf, m.who, m.sent, Label.gather, Notes.hide]
  exact ite_congr rfl (fun e => by simp only [Notes.total, k e, term, a]) fun _ => rfl
theorem msg_commit {b : Name} (a : σ.named (.attempt b) = σ'.named (.attempt b)) (a' : σ.A = σ'.A) (m : Alike M M') (k : M.sums b = M'.sums b) :
    msgOf C C' σ M j (.commit b) = msgOf C C' σ' M' j (.commit b) := by
  funext s u
  simp only [msgOf, m.who, m.sent, Notes.total, Notes.hide, k, term, a, a']

theorem twin_hidden (a : Name) : Twin (R := R) (A := A) (A' := A') Eq (hidden a) (hidden a) :=
  (Twin.look _).same fun _ => (Twin.look _).same fun _ => .pure rfl
theorem twin_secrets (l : Label p) : Twin (R := R) (A := A) (A' := A') Eq (secretsOf l) (secretsOf l) := by
  cases l with
  | step v => exact (Twin.look _).same fun _ => (Twin.each fun i => twin_hidden (attemptAt v i)).same fun _ => .pure rfl
  | commit a => exact (twin_hidden a).map fun _ _ e => e ▸ rfl
  | list => exact .pure rfl
theorem twin_garble (m : Named R) (s a g) : Twin (A := A) (A' := A') Eq (garble C C' m s a g) (garble C C' m s a g) :=
  (Twin.all fun _ => (Twin.look (.hash (.first ..))).map fun _ _ e => e ▸ rfl).same fun _ =>
    (Twin.all fun _ => (Twin.look (.hash (.last ..))).map fun _ _ e => e ▸ rfl).same fun _ =>
      (Twin.all fun _ => (Twin.look (.hash (.bundle ..))).map fun _ _ e => e ▸ rfl).same fun _ => .pure rfl
theorem twin_fake {l : Label p} (a : ∀ v, l = .step v → Agree v σ σ') (a' : ∀ b, l = .commit b → σ.named (.attempt b) = σ'.named (.attempt b))
    (m : Alike M M') (e : msgOf C C' σ M j l = msgOf C C' σ' M' j l) :
    Twin (A := A) (A' := A') (fun r r' => r.1 = r'.1 ∧ Alike r.2 r'.2 ∧ Knows M' r'.2 ∧ r'.2.passed = M'.passed ∧
      r'.2.who = update M'.who l (insert j (M'.who l))) (fake C C' σ M j l) (fake C C' σ' M' j l) := by
  refine (twin_secrets l).same fun s => Twin.same (by cases l <;> exact Twin.sample _) fun u => (Twin.sample _).same fun w => ?_
  have e' := congrFun (congrFun e s) u
  simp only [msgOf] at e'
  have lk : Twin (A := A) (A' := A') Eq (bare C C' σ {} s j l) (bare C C' σ' {} s j l) := by
    cases l with
    | step v =>
      simp only [bare]
      refine Twin.map (Twin.each fun i => .ite (fun h => ?_) fun _ => .pure rfl) fun _ _ e => e ▸ rfl
      have := (a v rfl).released h
      rw [(a v rfl).bunch C C' this, (a v rfl).response C' this]
      exact (Twin.look (.hash (.lock ..))).map fun _ _ e => e ▸ rfl
    | commit b =>
      simp only [bare, a' b rfl]
      exact .ite (fun _ => (twin_garble C C' ..).map fun _ _ e => e ▸ rfl) fun _ => .pure rfl
    | list => exact .pure rfl
  have cv (z n) : Twin (A := A) (A' := A') Eq (cover C C' σ s j z l n) (cover C C' σ' s j z l n) := by
    cases l with
    | step v =>
      refine Twin.map (Twin.map (Rel' := Eq) (Twin.each fun i => .ite (fun h => ?_) fun _ => .pure rfl) fun _ _ e => e ▸ rfl) fun _ _ e => e ▸ rfl
      rw [(a v rfl).chain C C' h]; exact Twin.look (.hash (.body ..))
    | commit b =>
      refine (Twin.look (.rows b j)).same fun _ => Twin.same (.ite (fun _ => .pure rfl) fun _ => .ite (fun _ => ?_) fun _ => .pure rfl) fun _ =>
        Twin.same (.ite (fun _ => (Twin.look (.tables b j)).map fun _ _ e => e ▸ rfl) fun _ => .pure rfl) fun _ => .pure rfl
      refine Twin.map (Rel := Eq) (Twin.all fun y => ?_) fun _ _ e => by rw [e]
      exact Twin.look (.hash (.row ..))
    | list => exact .pure rfl
  rw [e']
  refine .ite (fun _ => lk.same fun z => (cv ..).same fun b => .pure ?_) fun _ => (Twin.pure rfl).same fun z => (cv ..).same fun b => .pure ?_ <;>
    exact ⟨rfl, ⟨by rw [m.who], by rw [m.sent], by rw [m.points], m.passed, m.set, m.answers⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
/-- What a part of `unlock` keeps. -/
def Still (M' N N' : Notes R) : Prop := Alike N N' ∧ Knows M' N' ∧ N'.who = M'.who ∧ N'.passed = M'.passed
theorem Still.put {N N' : Notes R} (n : Still M' N N') {z z' : Hash R} {y : z.Val} {y' : z'.Val} (e : z = z') (e' : HEq y y') :
    Still M' (N.put z y) (N'.put z' y') := by
  subst e; obtain rfl := eq_of_heq e'
  exact ⟨⟨n.1.who, n.1.sent, n.1.points, n.1.passed, by simp only [Notes.put, n.1.set], n.1.answers⟩, ⟨n.2.1.sums, n.2.1.toss, n.2.1.answers⟩, n.2.2⟩
theorem Still.foldl {γ : Type} {f f' : Notes R → γ → Notes R} (h : ∀ N N' x, Still M' N N' → Still M' (f N x) (f' N' x)) (l : List γ) {N N'}
    (n : Still M' N N') : Still M' (l.foldl f N) (l.foldl f' N') := by
  induction l generalizing N N' with
  | nil => exact n
  | cons x l ih => exact ih (h _ _ x n)
theorem twin_unlock (a : Agree v σ σ') (m : Alike M M') {i : Fin 16} (h : Released v i) (x z) :
    Twin (A := A) (A' := A') (fun r r' => Alike r r' ∧ Knows M' r' ∧ r'.who = M'.who ∧
      r'.passed = if z.isSome then insert (attemptAt v i) M'.passed else M'.passed) (unlock C C' σ v i x z M) (unlock C C' σ' v i x z M') := by
  have lt := a.released h
  have at' := a.attempt i lt
  have nm : σ.named (.attempt (attemptAt v i)) = σ'.named (.attempt (attemptAt v i)) := at'
  refine (twin_secrets _).same fun s => Twin.same (Twin.all (ι := p.Party) fun _ => Twin.look (.rows ..)) fun rows =>
    Twin.same (Twin.all (ι := p.Party) fun _ => Twin.look (.tables ..)) fun tables => .pure ?_
  dsimp only
  generalize hN : List.foldl _ (List.foldl _ M _) _ = N
  generalize hN' : List.foldl _ (List.foldl _ M' _) _ = N'
  have n : Still M' N N' := by
    rw [← hN, ← hN']
    refine Still.foldl (fun N N' g n => ?_) _ (Still.foldl (fun N N' g n => ?_) _ ⟨m, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩)
    · refine n.put rfl (heq_of_eq ?_)
      simp only [at', Prod.snd_sum, Finset.sum_apply, term, nm]
    · rw [at']
      refine Still.put (Still.put (Still.foldl (fun N N' k n => ?_) _ n) rfl HEq.rfl) rfl HEq.rfl
      exact n.put rfl HEq.rfl
  clear hN hN'
  · cases z with
    | none => exact n
    | some z =>
      have := Still.foldl (M' := { N' with passed := insert (attemptAt v i) N'.passed })
        (f := fun M j => M.put (.lock v i j (σ.bunch C C' v s i j true)) (M.points (.step v) j i - σ.response C' v { μ := fun _ => z } i j))
        (f' := fun M j => M.put (.lock v i j (σ'.bunch C C' v s i j true)) (M.points (.step v) j i - σ'.response C' v { μ := fun _ => z } i j))
        (fun N N' k n => n.put (by rw [a.bunch C C' lt]) (heq_of_eq (by rw [n.1.points, a.response C' lt]))) (v.list.signers \ C').toList
        (N := { N with passed := insert (attemptAt v i) N.passed }) (N' := { N' with passed := insert (attemptAt v i) N'.passed })
        ⟨⟨n.1.who, n.1.sent, n.1.points, by rw [n.1.passed], n.1.set, n.1.answers⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨this.1, ⟨this.2.1.sums.trans n.2.1.sums, this.2.1.toss.trans n.2.1.toss, this.2.1.answers.trans n.2.1.answers⟩, this.2.2.1.trans n.2.2.1, this.2.2.2.trans (by rw [n.2.2.2]; rfl)⟩
/-- The attempts that pass on a view. -/
def Passing (M : Notes R) : Label p → Set Name | .step v => {a | ∃ i x z, M.answers v i = some (x, some z) ∧ attemptAt v i = a} | _ => ∅
theorem twin_unlockAll {l : Label p} (a : ∀ v, l = .step v → Agree v σ σ' ∧ ∀ i, M'.answers v i ≠ none → Released v i) (m : Alike M M') :
    Twin (A := A) (A' := A') (fun r r' => Alike r r' ∧ Knows M' r' ∧ r'.who = M'.who ∧ r'.passed ⊆ M'.passed ∪ Passing M' l)
      (unlockAll C C' σ M l) (unlockAll C C' σ' M' l) := by
  have first : Alike M M' ∧ Knows M' M' ∧ M'.who = M'.who ∧ M'.passed ⊆ M'.passed ∪ Passing M' l := ⟨m, ⟨rfl, rfl, rfl⟩, rfl, Set.subset_union_left⟩
  cases l with
  | step v =>
    unfold unlockAll
    refine Twin.foldlM (Rel := fun r r' => Alike r r' ∧ Knows M' r' ∧ r'.who = M'.who ∧ r'.passed ⊆ M'.passed ∪ Passing M' (.step v)) _
      (fun i _ N N' n => ?_) first
    rw [n.1.answers, n.2.1.answers]
    cases e : M'.answers v i with
    | none => exact .pure n
    | some z =>
      have := twin_unlock (A := A) (A' := A') C C' (a v rfl).1 n.1 ((a v rfl).2 i (by simp [e])) z.1 z.2
      refine this.mono fun r r' ⟨b₁, b₂, b₃, b₄⟩ => ⟨b₁, ⟨b₂.sums.trans n.2.1.sums, b₂.toss.trans n.2.1.toss, b₂.answers.trans n.2.1.answers⟩,
        b₃.trans n.2.2.1, ?_⟩
      rw [b₄]; split_ifs with u
      · obtain ⟨w, u⟩ := Option.isSome_iff_exists.1 u
        exact Set.insert_subset (.inr ⟨i, z.1, w, by rw [e, ← u], rfl⟩) n.2.2.2
      · exact n.2.2.2
  | _ => exact .pure first

end MoulinTables.Two.Wire.Ends.Relay
