import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Adaptive.Whole.Proof.Sealed
import Graupel.Adaptive.Whole.Proof.Sim
/-! # Programs that read fixed tables alone, under a host with a state -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {Q Q' Z τ τ' α β α' β' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {E : Evaluator}

/-- Under the host H the program draws from d and keeps the state. -/
def Draws (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog Q R α) (d : PMF α) : Prop := ∀ t, lawWith H p t = d.map (·, t)
/-- It gives the value a. -/
abbrev Gives (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog Q R α) (a : α) : Prop := Draws H p (.pure a)
variable {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')}
namespace Draws
theorem pure (a : α) : Gives H (pure a) a := fun t => (PMF.pure_map (·, t) a).symm
theorem sample (d : PMF α) : Draws H (sample d) d := fun _ => rfl
theorem bind {p : Prog Q R α} {d f} {e : α → PMF β} (h : Draws H p d) (k : ∀ a, Draws H (f a) (e a)) : Draws H (p >>= f) (d.bind e) :=
  fun t => by rw [lawWith_seq, h t, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun a => k a t)
theorem via {g : (z : Z) → V z} {r : (z : Z) → Prog Q R (V z)} (h : ∀ z, Gives H (r z) (g z)) (p : Prog Z V α) :
    Draws H (p.via r) (fixed g p) := by
  induction p with
  | ret a => exact pure a
  | draw d k ih => exact (sample d).bind ih
  | ask z k ih => have := (h z).bind ih; rwa [PMF.pure_bind] at this
theorem eval {g : (z : Z) → V z} {r : (z : Z) → Prog Q R (V z)} (h : ∀ z, Gives H (r z) (g z)) {p : Prog Z V α} (n : NoDraw p) :
    Gives H (p.via r) (eval g p) := fun t => fixed_eval g n ▸ via h p t
theorem seq {p : Prog Q R α} {d} (h : Draws H p d) (f : α → Prog Q R β) (t) : lawWith H (p >>= f) t = d.bind fun a => lawWith H (f a) t := by
  rw [lawWith_seq, h t, PMF.bind_map]; rfl
theorem give {p : Prog Q R α} {a} (h : Gives H p a) (f : α → Prog Q R β) (t) : lawWith H (p >>= f) t = lawWith H (f a) t := by
  rw [h.seq, PMF.pure_bind]
theorem giveMap {p : Prog Q R α} {a} (h : Gives H p a) (f : α → β) (t) : lawWith H (f <$> p) t = .pure (f a, t) := h.give _ t
theorem seqMap {p : Prog Q R α} {d} (h : Draws H p d) (f : α → β) (t) : lawWith H (f <$> p) t = d.bind fun a => .pure (f a, t) := h.seq _ t
theorem map {p : Prog Q R α} {a} (h : Gives H p a) (f : α → β) : Gives H (f <$> p) (f a) := fun t => (h.giveMap f t).trans (PMF.pure_map (·, t) _).symm
theorem then' {p : Prog Q R α} {a f} {e : PMF β} (h : Gives H p a) (k : Draws H (f a) e) : Draws H (p >>= f) e := fun t => (h.give f t).trans (k t)
theorem each : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α}, (∀ i, Gives H (f i) (v i)) → Gives H (each n f) v
  | 0, _, v, _ => by rw [show v = Fin.elim0 from funext fun i => i.elim0]; exact pure _
  | _ + 1, _, v, h => (h 0).then' ((each fun i => h i.succ).then' (by rw [← Fin.cons_self_tail v]; exact pure _))
theorem ite {c : Prop} [Decidable c] {p q : Prog Q R α} {a b} (h : c → Gives H p a) (h' : Gives H q b) :
    Gives H (if c then p else q) (if c then a else b) := by split_ifs with u; exacts [h u, h']
end Draws

namespace Wide
/-! ## The routines on tables commute with a route -/
section
variable (P : Setting E) (r : (x : Q) → Prog Q' R' (R x)) (read : (z : Place) → Prog Q R z.Ans) (up : (z : Top) → Prog Q R (z.Ans engine))
theorem via_nonce (u : At E) (v) : (u.nonce P read v).via r = u.nonce P (fun z => (read z).via r) v := by
  simp only [At.nonce, Common.via_bind, Common.via_pure]
theorem via_value (y : Live E) (v) : (y.value P read v).via r = y.value P (fun z => (read z).via r) v := Common.via_map ..
theorem via_lock (y : Live E) (v v' l') : (y.lock P read up v v' l').via r =
    y.lock P (fun z => (read z).via r) (fun z => (up z).via r) v v' l' := by
  simp only [Live.lock, Up.multipliers, Common.via_bind, Common.via_pure, via_each]
theorem via_response (y : Live E) (v v' l') : (y.response P read up v v' l').via r =
    y.response P (fun z => (read z).via r) (fun z => (up z).via r) v v' l' := by
  simp only [Live.response, Up.masking, Common.via_bind, Common.via_pure, via_nonce]
theorem via_lateHost (cell : Gate.Cell → Prog Q R Opener) (x s) :
    (Gate.lateHost cell x s).via r = Gate.lateHost (fun z => (cell z).via r) x s := by
  have a (s : Gate.State) (d i κ a) : (s.ask cell d i κ a).via r = s.ask (fun z => (cell z).via r) d i κ a := by
    simp only [Gate.State.ask, via_ite, via_elim, Common.via_pure]
  cases x <;> simp only [Gate.lateHost, Gate.State.send, Common.via_map, Common.via_bind, Common.via_pure, via_sample, via_ite, via_each, a]
theorem nonce_noDraw (h : ∀ z, NoDraw (read z)) (u : At E) (v) : NoDraw (u.nonce P read v) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
end
/-- The sum of signed pads on a table. -/
def amongOf {M G : Type} [AddCommGroup G] (g : M × Party × Party → G) (n : M) (S : Finset Party) (j : Party) : G :=
  ∑ k, Up.signed j k (if j ∈ S ∧ k ∈ S.erase j then g (n, min j k, max j k) else 0)
theorem gives_among {M G : Type} [AddCommGroup G] {g : M × Party × Party → G} {read : M × Party × Party → Prog Q R G}
    (h : ∀ z, Gives H (read z) (g z)) (n S j) : Gives H (Up.among read n S j) (amongOf g n S j) :=
  (Draws.each fun _ => Draws.ite (fun _ => h _) (.pure 0)).map _
theorem sum_sort {G : Type} [AddCommGroup G] (S : Finset Party) (f : Party → G) : ∑ k ∈ S, f k = (S.sort.map f).sum := by
  rw [← Finset.sum_map_toList]; exact ((List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) (sort_nodup ..) (by simp)).map f).sum_eq
theorem amongOf_sort {M G : Type} [AddCommGroup G] (g : M × Party × Party → G) (n : M) {S : Finset Party} {j} (h : j ∈ S) :
    amongOf g n S j = ((S.erase j).sort.map fun k => Up.signed j k (g (n, min j k, max j k))).sum := by
  rw [← sum_sort, amongOf, ← sum_subset (subset_univ (S.erase j)) fun k _ n => by rw [if_neg fun c => n c.2]; simp [Up.signed]]
  exact sum_congr rfl fun k l => by rw [if_pos ⟨h, l⟩]
/-- The value of Memory.due. -/
def dueOf (P : Setting E) (gs : Stem × Digest → Stream) (s : Seals') (m : Memory E) (kept : Coins) (tid : Digest) (L : ByParty Digest)
    (pieces : List Digest) : Option (Digest ⊕ Task × ByParty Digest) :=
  (m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = L).bind fun y => match kept y with
    | some r => if pieces = r.1 then some (.inl r.2) else none
    | none => if Complete P gs s y pieces then some (.inr y) else none
theorem gives_due {P : Setting E} {gs : Stem × Digest → Stream} {stream : Stem × Digest → Prog Q R Stream} (h : ∀ z, Gives H (stream z) (gs z))
    (s : Seals') (m : Memory E) (kept tid L pieces) : Gives H (m.due P s stream kept tid L pieces) (dueOf P gs s m kept tid L pieces) := by
  unfold Memory.due dueOf
  cases e : m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = L with
  | none => exact .pure _
  | some y =>
    have q := List.find?_some e
    rw [decide_eq_true_eq] at q
    obtain ⟨rfl, rfl⟩ := q
    simp only [Option.bind_some]
    cases kept y with
    | some r => exact .pure _
    | none =>
      have b (st c) : Gives H (behind s stream st c) (back gs s st c) := by unfold behind back; split_ifs; exacts [.pure _, h _]
      dsimp only
      by_cases w : ∀ k ∈ y.1.signers, ¬ s.Waits (.coin (P.tid y.1) k) ((y.2 k).getD 0)
      · rw [if_pos w]
        have := (Draws.each fun k => Draws.ite (c := k ∈ y.1.signers) (fun _ => b (.coin (P.tid y.1) k) ((y.2 k).getD 0)) (.pure 0)).map
          fun f => if pieces = y.1.signers.sort.map fun k => (f k).1 then some (Sum.inr y : Digest ⊕ _) else none
        rw [List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)]] at this
        simpa only [Complete, w, implies_true, true_and, not_false_eq_true, eq_true w] using this
      · rw [if_neg w, if_neg fun c : Complete .. => w c.1]; exact .pure _
/-- The flags of the memory stay set. -/
theorem Step.flags {P : Setting E} {m m' : Memory E} (s : Step P m m') : (m.bad → m'.bad) ∧ (m.book.bad → m'.book.bad) := by
  cases s with
  | edge => exact ⟨id, fun h => by simp [Book.edge, h]⟩
  | coin => exact ⟨fun h => by simp [h], id⟩
  | settle => exact ⟨id, fun h => by simp [Book.all, (Book.grows_touch ..).bad h]⟩
  | @«unseal» j B a =>
    refine ⟨id, fun h => ?_⟩
    obtain ⟨v, l, e⟩ := m.reads_eq (P := P) j B a
    dsimp only; split_ifs; exacts [h, e ▸ l h]
  | tell => exact ⟨id, (Book.grows_send ..).bad⟩
  | close => exact ⟨id, (Book.grows_send ..).bad ∘ (Book.grows_send ..).bad⟩
  | sync => exact ⟨id, (Book.grows_drop ..).bad⟩
  | _ => exact ⟨id, id⟩
end Wide
end Graupel.Falls
