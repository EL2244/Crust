import EarnedProperties.Witness.FallsClaims
import EarnedProperties.Proof.FallsTop
import EarnedProperties.Proof.SetsTop
import RimeEarned.Witness.PlaysAny
import RimeEarned.Witness.Rows
/-! # Runs of a caller on given answers of all oracles -/
noncomputable section
namespace EarnedProperties.Wit
open Classical Finset Function Common RimeCapped
open RimeCapped.Wit (Can Is can_bind can_map can_pure can_sample can_call can_of_ro can_via)
open scoped ENNReal
variable {Q Z Z' α β γ σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- Each call gets the answer of g. -/
abbrev By (g : (z : Z) → V z) : (z : Z) → V z → Prop := fun z v => v = g z
theorem by_of_mem {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} {r} (h : r ∈ (lawWith (ro ν) p fun _ => none).support) :
    ∃ g : (z : Z) → V z, (∀ z, g z ∈ (ν z).support) ∧ Can (By g) p r.1 := by
  obtain ⟨a, b⟩ := can_of_ro h
  refine ⟨fun z => (r.2 z).getD (ν z).support_nonempty.some, fun z => ?_, b.mono fun z v k => by simp only [By, k, Option.getD_some]⟩
  rcases k : r.2 z with _ | v <;> simp only [k, Option.getD_none, Option.getD_some]
  · exact Set.Nonempty.some_mem _
  · exact (a.2 z v k).resolve_left nofun
theorem worth_one {ν : (z : Z) → PMF (V z)} {p : Prog Z V Prop} (h : ∀ g : (z : Z) → V z, (∀ z, g z ∈ (ν z).support) → ∀ b, Can (By g) p b → b) :
    worth ν p (fun _ => none) = 1 :=
  le_antisymm (worth_le_one ..) (le_mean _ fun r hr => let ⟨g, f, c⟩ := by_of_mem hr; (ind_pos (h g f _ c)).ge)
theorem worth_zero {ν : (z : Z) → PMF (V z)} {p : Prog Z V Prop} (h : ∀ g : (z : Z) → V z, (∀ z, g z ∈ (ν z).support) → ∀ b, Can (By g) p b → ¬ b) :
    worth ν p (fun _ => none) = 0 := (mean_ind_eq_zero ..).2 fun r hr => let ⟨g, f, c⟩ := by_of_mem hr; h g f _ c
theorem ind_le_worth {ν : (z : Z) → PMF (V z)} {p : Prog Z V Prop} {P : Prop}
    (h : P → ∀ g : (z : Z) → V z, (∀ z, g z ∈ (ν z).support) → ∀ b, Can (By g) p b → b) : ind P ≤ worth ν p fun _ => none := by
  by_cases c : P
  · rw [worth_one (h c)]; exact ind_le_one _
  · rw [ind_neg c]; exact zero_le

/-! ## The list of calls -/
section
variable {G : (z : Z') → V' z → Prop} {r : (z : Z) → Prog Z' V' (V z)}
theorem can_unlog {p : Prog Z V α} {k x} (c : Can G (p.serve (fun c k => (·, c :: k) <$> r c) k) x) : Can G (p.via r) x.1 :=
  logged r p k ▸ can_map.2 ⟨x, c, rfl⟩
theorem log_grows {p : Prog Z V α} {k x} (c : Can G (p.serve (fun c k => (·, c :: k) <$> r c) k) x) : k <:+ x.2 := by
  induction p using Prog.induction_do generalizing k with
  | hp a => cases c; exact List.suffix_refl _
  | hs β l f ih => obtain ⟨b, -, c⟩ := c; exact ih b c
  | hc z f ih =>
    simp only [serve_seq, serve_call, can_bind, can_map] at c
    obtain ⟨_, ⟨v, -, rfl⟩, c⟩ := c
    exact (List.suffix_cons z k).trans (ih v c)
/-- A draw, then a call on the drawn value: the call is on the list. -/
theorem log_first {l : PMF γ} {z : γ → Z} {f : (b : γ) → V (z b) → Prog Z V α} {k x}
    (c : Can G ((sample l >>= fun b => call (z b) >>= f b).serve (fun c k => (·, c :: k) <$> r c) k) x) :
    ∃ b v, z b ∈ x.2 ∧ Can G (r (z b)) v ∧ Can G ((f b v).via r) x.1 := by
  obtain ⟨b, -, c⟩ := c
  change Can G ((call (z b) >>= f b).serve _ k) x at c
  simp only [serve_seq, serve_call, can_bind, can_map] at c
  obtain ⟨_, ⟨v, d, rfl⟩, c⟩ := c
  exact ⟨b, v, (log_grows c).subset List.mem_cons_self, d, can_unlog c⟩
end

/-- The signature under the key 0 on the answers H. -/
def blanked (H : Bytes → Out) (a : Rho × Mat) (msg : Bytes) : Forgery :=
  (msg, ⟨take 48 (H (take 64 (H (take 64 (H (PK.of a 0).encode) ++ msg)) ++ w1Encode 0)), 0, fun _ => false⟩)

/-! ## A caller against a host -/
/-- The code p can give v and lead from s to s'. -/
def Leads (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (v : α) (s' : σ) : Prop := Can (By g) (p.serve h s) (v, s')
namespace Leads
variable {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {s s' : σ}
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {v} (c : Leads g h (p >>= f) s v s') : ∃ b w, Leads g h p s b w ∧ Leads g h (f b) w v s' := by
  rw [Leads, serve_seq] at c
  obtain ⟨w, c, c'⟩ := can_bind.1 c
  exact ⟨w.1, w.2, c, c'⟩
theorem pure {b v : α} (c : Leads g h (pure b) s v s') : v = b ∧ s' = s := Prod.mk.inj c
theorem map {p : Prog Q R α} {f : α → β} {v} (c : Leads g h (f <$> p) s v s') : ∃ b, Leads g h p s b s' ∧ v = f b := by
  obtain ⟨b, w, c, c'⟩ := bind (f := fun a => Pure.pure (f a)) c
  exact ⟨b, c'.pure.2 ▸ c, c'.pure.1⟩
theorem discard {p : Prog Q R α} {v} (c : Leads g h (discard p) s v s') : ∃ b, Leads g h p s b s' := (map (f := fun _ => ()) c).imp fun _ c => c.1
theorem call {x : Q} {v} (c : Leads g h (call x) s v s') : Can (By g) (h x s) (v, s') := serve_call h x s ▸ c
theorem unmapped {n : ℕ} {f : Fin n → Prog Q R β} {v} (c : Leads g h (each n f) s v s') : Leads g h (each n fun k => id <$> f k) s v s' := by
  simpa only [id_map] using c
/-- A round in which each step has facts of its own, which the other steps keep. -/
theorem each {n : ℕ} {f : Fin n → Prog Q R β} {I : σ → Prop} {P : Fin n → σ → Prop} {E : Fin n → β → σ → Prop}
    (step : ∀ k s v s', I s → P k s → Leads g h (f k) s v s' → I s' ∧ E k v s' ∧ ∀ k' ≠ k, (P k' s → P k' s') ∧ ∀ w, E k' w s → E k' w s')
    {v} (i : I s) (p : ∀ k, P k s) (c : Leads g h (each n f) s v s') : I s' ∧ ∀ k, E k (v k) s' := by
  induction n generalizing s I with
  | zero => exact ⟨c.pure.2 ▸ i, fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨b, w, c1, c⟩ := c.bind
    obtain ⟨u, _, c2, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    obtain ⟨i1, e1, k1⟩ := step 0 _ _ _ i (p 0) c1
    obtain ⟨⟨i2, e2⟩, e3⟩ := ih (I := fun s => I s ∧ E 0 b s) (P := fun k => P k.succ) (E := fun k => E k.succ) (fun k s v s' i p c =>
      let ⟨a, e, z⟩ := step k.succ s v s' i.1 p c
      ⟨⟨a, (z 0 (Fin.succ_ne_zero k).symm).2 b i.2⟩, e, fun k' n => z k'.succ fun q => n (Fin.succ_injective _ q)⟩) ⟨i1, e1⟩
      (fun k => (k1 k.succ (Fin.succ_ne_zero k)).1 (p _)) c2
    exact ⟨i2, Fin.cases e2 e3⟩
theorem mapM {f : γ → Prog Q R β} {I : σ → Prop} {val : γ → β} (step : ∀ x s v s', I s → Leads g h (f x) s v s' → v = val x ∧ I s') :
    ∀ (l : List γ) {s v}, I s → Leads g h (l.mapM f) s v s' → v = l.map val
  | [], _, _, _, c => c.pure.1
  | x :: l, s, v, i, c => by
    rw [List.mapM_cons] at c
    obtain ⟨b, w, c1, c⟩ := c.bind
    obtain ⟨u, _, c2, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    obtain ⟨rfl, i1⟩ := step _ _ _ _ i c1
    rw [mapM step l i1 c2]; rfl
/-- The signature under the key 0, from calls of H that keep I. -/
theorem blank {hash : Bytes → Prog Q R Out} {H : Bytes → Out} {I : σ → Prop} (step : ∀ y s v s', I s → Leads g h (hash y) s v s' → v = H y ∧ I s') {a msg v}
    (i : I s) (c : Leads g h (blankBy hash a msg) s v s') :
    v = (blanked H a msg) ∧ I s' := by
  obtain ⟨_, _, c1, c⟩ := c.bind
  obtain ⟨_, _, c2, c⟩ := c.bind
  obtain ⟨rfl, rfl⟩ := c.pure
  obtain ⟨_, _, d1, d⟩ := c1.bind
  obtain ⟨_, _, d2, d⟩ := d.bind
  obtain ⟨_, _, d3, d'⟩ := c2.bind
  obtain ⟨_, _, d4, d'⟩ := d'.bind
  obtain ⟨rfl, rfl⟩ := d.pure
  obtain ⟨rfl, rfl⟩ := d'.pure
  obtain ⟨rfl, i⟩ := step _ _ _ _ i d1
  obtain ⟨rfl, i⟩ := step _ _ _ _ i d2
  obtain ⟨rfl, i⟩ := step _ _ _ _ i d3
  exact ⟨by simp only [blanked], (step _ _ _ _ i d4).2⟩
end Leads
/-- The verifier takes this signature under the key 0. -/
theorem can_blank {g : (z : Z) → V z} {hash : Bytes → Prog Z V Out} {H : Bytes → Out} (hh : ∀ y, Is (By g) (hash y) (H y)) {a msg new b}
    (c : Can (By g) (forged hash (.of a 0) (blanked H a msg) new) b) :
    ∃ mu x, b ↔ new mu x := by
  have d : Is (By g) (digest hash (.of a 0) msg) (take 64 (H (take 64 (H (PK.of a 0).encode) ++ msg))) := (hh _).bind ((hh _).bind (.pure _))
  have r (sg : Sig) : Is (By g) (recompute hash (.of a 0) msg sg) (take 64 (H (take 64 (H (PK.of a 0).encode) ++ msg)), w1At (.of a 0) sg (H sg.ct), sampleInBall (H sg.ct)) :=
    d.bind ((hh _).bind (.pure _))
  have f (sg : Sig) : Is (By g) (forged hash (.of a 0) (msg, sg) new) ((size (centred sg.z) < 524288 - 196 ∧
      sg.ct = take 48 (H (take 64 (H (take 64 (H (PK.of a 0).encode) ++ msg)) ++ w1Encode (w1At (.of a 0) sg (H sg.ct))))) ∧
      new (take 64 (H (take 64 (H (PK.of a 0).encode) ++ msg))) (take 64 (H (take 64 (H (PK.of a 0).encode) ++ msg)) ++ w1Encode (w1At (.of a 0) sg (H sg.ct)))) := by
    refine (r sg).bind (Is.bind ((r sg).bind ((hh _).bind ?_)) (.pure _))
    exact .pure _
  have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 := by simp [size, centred]
  have e := (f _).eq _ c
  simp only [RimeCapped.Wit.w1At_blank, z, true_and] at e
  exact ⟨_, _, e.to_iff⟩
theorem calls_blank {o : Q → Bool} {hash : Bytes → Prog Q R Out} {k : ℕ} (hh : ∀ y, (hash y).Calls o k) (a msg) : (blankBy hash a msg).Calls o (4 * k) :=
  Prog.Calls.bind_le (a := 2 * k) (b := 2 * k) (.digest hh ..) (fun _ => Prog.Calls.bind_le (a := 2 * k) (b := 0) (.challengeOf hh ..) (fun _ => by trivial) le_rfl)
    (by omega)
end EarnedProperties.Wit
