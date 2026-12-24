import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Circuit.Statement.Fidelity.Value
open Aggregate.Iop.Fidelity.Walk

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown
open Aggregate.Iop.Fields (K E4)

section Gives
variable {R α β ι : Type}

def Gives (p : M R α) (Φ : α → Prop) : Prop := ∀ s, Φ (p s).1
def GivesT (p : T R α) (Φ : α → Prop) : Prop := ∀ t s, Φ (p t s).1.1

theorem Gives.bind {p : M R α} {f : α → M R β} {Φ : α → Prop} {Ψ : β → Prop} (hp : Gives p Φ)
    (hf : ∀ a, Φ a → Gives (f a) Ψ) : Gives (p >>= f) Ψ := fun s => hf _ (hp s) _
theorem Gives.skip {p : M R α} {f : α → M R β} {Ψ : β → Prop} (hf : ∀ a, Gives (f a) Ψ) :
    Gives (p >>= f) Ψ := fun _ => hf _ _
theorem GivesT.bind {p : T R α} {f : α → T R β} {Φ : α → Prop} {Ψ : β → Prop} (hp : GivesT p Φ)
    (hf : ∀ a, Φ a → GivesT (f a) Ψ) : GivesT (p >>= f) Ψ := fun t s => hf _ (hp t s) _ _
theorem GivesT.skip {p : T R α} {f : α → T R β} {Ψ : β → Prop} (hf : ∀ a, GivesT (f a) Ψ) :
    GivesT (p >>= f) Ψ := fun _ _ => hf _ _ _

theorem Gives.pure {a : α} {Φ : α → Prop} (h : Φ a) : Gives (Pure.pure a : M R α) Φ := fun _ => h
theorem GivesT.pure {a : α} {Φ : α → Prop} (h : Φ a) : GivesT (Pure.pure a : T R α) Φ := fun _ _ => h

theorem gives_seq {f : ι → M R α} {Φ : α → Prop} (h : ∀ i, Gives (f i) Φ) (l : List ι) :
    Gives (seq f l) fun r => ∀ a ∈ r, Φ a := by
  induction l with
  | nil => exact fun _ a ha => absurd ha List.not_mem_nil
  | cons i l ih =>
    exact (h i).bind fun a ha => ih.bind fun r hr _ x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, hr x hx]

theorem gives_seqT {f : ι → T R α} {Φ : α → Prop} (h : ∀ i, GivesT (f i) Φ) (l : List ι) :
    GivesT (seqT f l) fun r => r.length = l.length ∧ ∀ a ∈ r, Φ a := by
  induction l with
  | nil => exact fun _ _ => ⟨rfl, fun a ha => absurd ha List.not_mem_nil⟩
  | cons i l ih =>
    exact (h i).bind fun a ha => ih.bind fun r hr _ _ => ⟨congrArg (· + 1) hr.1, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, hr.2 x hx]⟩

variable [Add R] [Mul R] (O : Ops R)

def Vars (n : ℕ) (l : List (Lc R)) : Prop := l.length = n ∧ ∀ a ∈ l, ∃ v, a = var O v

theorem gives_readKs (n : ℕ) : GivesT (readKs O n) (Vars O n) := fun t s => by
  have := gives_seqT (f := fun _ : ℕ => readK O) (Φ := fun a => ∃ v, a = var O v)
    (fun _ => GivesT.skip fun _ _ _ => ⟨_, rfl⟩) (List.range n) t s
  exact ⟨this.1.trans List.length_range, this.2⟩

theorem gives_readCalls (n : ℕ) : GivesT (readCalls O n) (Vars O (16 * n)) := by
  refine GivesT.bind (Φ := fun r => r.length = n ∧ ∀ a ∈ r, Vars O 16 a) ?_ fun w hw _ _ => ⟨?_, ?_⟩
  · refine (gives_seqT (Φ := Vars O 16) (fun _ => GivesT.skip fun _ => gives_readKs O 16) _).bind
      fun r hr => GivesT.skip fun _ _ _ => ⟨hr.1.trans List.length_range, hr.2⟩
  · show w.flatten.length = 16 * n
    rw [List.length_flatten, List.map_congr_left (g := fun _ => 16) fun a ha => (hw.2 a ha).1]
    simp [hw.1, Nat.mul_comm]
  · intro a ha
    obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 (show a ∈ w.flatten from ha)
    exact (hw.2 l hl).2 a ha

variable {P G : Type} (salt : ℕ → Lc R) (p : Top.Pins) (Z : Top.Parts R P G)

theorem gives_start (lanes st : List (Lc R)) : GivesT (Top.start O p lanes st) fun s =>
    Vars O (16 * (p.clearWords / 16)) s.2.1 := by
  unfold Top.start
  refine GivesT.skip fun _ => (gives_readCalls O _).bind fun _ h => ?_
  iterate 5 refine GivesT.skip fun _ => ?_
  exact GivesT.pure h

theorem gives_steps (lanes com bitmap digest a : List (Lc R)) (b : Lc R) (c : List (Lc R)) :
    GivesT (Top.steps O salt p Z lanes com bitmap digest a b c) fun r =>
      Vars O (16 * (p.clearWords / 16)) r.clear := by
  unfold Top.steps
  dsimp only
  refine (gives_start O p _ _).bind fun _ h => ?_
  iterate 8 refine GivesT.skip fun _ => ?_
  exact GivesT.pure h

theorem gives_run (lanes digest com bitmap : List (Lc R)) :
    Gives (Top.run O salt p Z lanes digest com bitmap) fun r =>
      Vars O (16 * (p.clearWords / 16)) r.1.clear := by
  unfold Top.run
  refine Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun c => Gives.skip fun t => ?_
  have := gives_steps O salt p Z lanes com bitmap digest c.1 c.2.1 c.2.2 t
  generalize Top.steps O salt p Z lanes com bitmap digest c.1 c.2.1 c.2.2 t = q at this
  exact Gives.bind (p := q) (Φ := fun r => Vars O (16 * (p.clearWords / 16)) r.1.clear) this
    fun _ h => Gives.skip fun _ => Gives.pure h

theorem gives_verify (lanes digest com bitmap : List (Lc R)) :
    Gives (Top.verify O salt p Z lanes digest com bitmap) fun o =>
      Vars O (16 * (p.clearWords / 16)) o.rest.1.clear := by
  unfold Top.verify
  exact (gives_run O salt p Z lanes digest com bitmap).bind fun _ h => Gives.pure h

theorem gives_root7 {γ δ : Type} (D : Dims) (S : Stack)
    (verify : ℕ → (digest com bits : List (Lc R)) → M R (Left R γ))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R δ) {Φ : Left R γ → Prop}
    (h : ∀ j a b c, Gives (verify j a b c) Φ) :
    Gives (outerRows O D S verify fold) fun r => ∀ l ∈ r.1, Φ l.left := by
  have hl : ∀ j, Gives (innerRows O D verify j) fun l => Φ l.left := fun j =>
    Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ =>
      Gives.skip fun _ => (h _ _ _ _).bind fun _ h _ => h
  refine Gives.skip fun _ =>
    Gives.bind (Φ := fun r => ∀ l ∈ r, Φ l.left) ?_ fun _ h => Gives.skip fun _ =>
      Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ _ => h
  exact (gives_seq (fun j => Gives.skip fun _ => hl j) _).bind fun _ h => Gives.skip fun _ _ => h

end Gives

section Oldest
variable {R : Type} [Field R] [Algebra K R] (X : Model K R)

def Full (m : Mach K) : Prop := ∃ r ∈ m.log.getLast?, ∃ b ∈ r.getLast?, b.length = 16

variable {X} {m : Mach K}

theorem Full.call (h : Full m) : Full (m.call X) := by
  obtain ⟨r, hr, b, hb, e⟩ := h
  unfold Mach.call Full
  cases hl : m.log with
  | nil => simp [hl] at hr
  | cons a t =>
    rw [hl] at hr
    cases m.drawn
    · cases t with
      | nil =>
        obtain rfl : a = r := by simpa using hr
        cases a with
        | nil => simp at hb
        | cons c a => exact ⟨m.pend :: c :: a, by simp, b, by simpa using hb, e⟩
      | cons c t => exact ⟨r, by simpa using hr, b, hb, e⟩
    · exact ⟨r, by simpa using hr, b, hb, e⟩

theorem Full.absorb (h : Full m) (w : K) : Full (m.absorb X w) := by
  unfold Mach.absorb
  split
  exacts [h.call (X := X), h]

theorem Full.foldl {ι : Type} {g : Mach K → ι → Mach K} (hg : ∀ m i, Full m → Full (g m i))
    (l : List ι) (h : Full m) : Full (l.foldl g m) := by
  induction l generalizing m with
  | nil => exact h
  | cons i l ih => exact ih (hg _ _ h)

theorem Full.all (h : Full m) (ws : List K) : Full (m.absorbAll X ws) :=
  Full.foldl (fun _ w h => h.absorb w) ws h

theorem Full.boundary (h : Full m) : Full (m.boundary X) := by
  unfold Mach.boundary
  split
  exacts [h.call, h]

theorem Full.digests (h : Full m) (n : ℕ) (ws : List K) : Full (m.digests X n ws) :=
  Full.foldl (fun _ _ h => (h.all _).call) _ h.boundary

theorem Full.absorbs (ops : List Op) (h : Full m) (ws : List K) : Full (Walk.absorbs X ops m ws) := by
  induction ops generalizing m ws with
  | nil => exact h
  | cons o os ih =>
    refine ih ?_ _
    cases o with
    | k n => exact h.all _
    | e n =>
      refine Full.foldl (fun m _ h => Full.all ?_ _) _ h
      split
      exacts [h.call, h]
    | boundary => exact h.boundary
    | list n => exact Full.foldl (fun _ _ h => Full.foldl (fun _ _ h => (h.all _).call) _ h) _ h.boundary
    | digests n => exact h.digests _ _

theorem Full.squeeze (h : Full m) {n : ℕ} {a} (e : m.squeeze X n = some a) : Full a.2 := by
  unfold Mach.squeeze at e
  dsimp only at e
  split_ifs at e <;> cases e
  exacts [h.call (X := X), h, h]

theorem Full.squeezes {l : List ℕ} (h : Full m) {a} (e : Walk.squeezes X l m = some a) : Full a.2 := by
  induction l generalizing m a with
  | nil => cases e; exact h
  | cons n l ih =>
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ih (a := c) (h.squeeze hb) hc

theorem Full.dry (ss : List (Step K)) (h : Full m) : Full (Shown.dry ss m) := by
  induction ss generalizing m with
  | nil => exact h
  | cons s ss ih =>
    cases s with
    | skip ops => exact ih (h.absorbs _ _)
    | msg ops _ => exact ih (h.absorbs _ _)
    | cap i n => exact ih (h.digests _ _)
    | draw now _ _ =>
      refine ih ?_
      cases e : Walk.squeezes limbs now m with
      | none => exact h
      | some a => exact h.squeezes e
    | more n =>
      refine ih ?_
      cases e : m.squeeze limbs n with
      | none => exact h
      | some a => exact h.squeeze e

theorem all_short (m : Mach K) (ws : List K) (h : m.pend.length + ws.length ≤ 16) :
    m.absorbAll X ws = { m with pend := m.pend ++ ws } := by
  induction ws generalizing m with
  | nil => simp [Mach.absorbAll]
  | cons w ws ih =>
    have e : m.absorb X w = { m with pend := m.pend ++ [w] } := by
      simp only [Mach.absorb]; rw [if_neg (by simp at h; omega)]
    have := ih (m.absorb X w) (by rw [e]; simp at h ⊢; omega)
    rw [Mach.absorbAll, List.foldl_cons, ← Mach.absorbAll, this, e]; simp

theorem full_started (salt : ℕ → K) (tag : K) (n : ℕ) (cap : List K) :
    Full (Ran.started X salt tag (List.replicate (17 + n) 0) cap) := by
  refine Full.digests ?_ _ _
  rw [show 17 + n = 16 + (n + 1) by omega, List.replicate_add, Mach.absorbAll, List.foldl_append,
    ← Mach.absorbAll, ← Mach.absorbAll, all_short (Mach.init X salt tag) _ (by simp [Mach.init]),
    List.replicate_succ (n := n), Mach.absorbAll, List.foldl_cons, ← Mach.absorbAll]
  refine Full.all ⟨[List.replicate 16 0], ?_, List.replicate 16 0, rfl, List.length_replicate⟩ _
  simp [Mach.absorb, Mach.init, Mach.call]

end Oldest

theorem first_call (y : Shown.Kind) (h : 17 ≤ y.atCap) (m : sorts.Msg) :
    (y.words 0 m).take 16 = m.1.reverse.headD [] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  have f : Full (dry y.steps (Ran.started limbs 0 0 (List.replicate y.atCap 0)
      (List.replicate (y.len - y.atCap) 0))) := Full.dry _ (hn ▸ full_started _ _ _ _)
  have key : y.cuts = [] ∨ ∃ c rest, y.cuts = (16 :: c) :: rest := by
    unfold Kind.cuts
    generalize dry y.steps _ = d at f
    obtain ⟨r, hr, b, hb, e⟩ := f
    have : d.ended = [] ∨ d.ended.getLast? = some r := by
      unfold Mach.ended
      split
      · exact .inr hr
      · cases hl : d.log with
        | nil => exact .inl rfl
        | cons a t =>
          cases t with
          | nil => exact .inl rfl
          | cons c t => exact .inr (by simpa [hl] using hr)
    rcases this with h | h
    · exact .inl (by simp [h])
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h
      obtain ⟨k, hk⟩ := List.getLast?_eq_some_iff.1 hb
      exact .inr ⟨_, _, by rw [hl, hk]; simp [e]; exact ⟨rfl, rfl⟩⟩
  have len : ∀ b ∈ m.1.reverse, b.length = 16 := fun b hb => m.2.2 b (List.mem_reverse.1 hb)
  unfold Kind.words
  generalize m.1.reverse = u at len
  cases u with
  | nil => rcases key with k | ⟨c, rest, k⟩ <;> simp [k, unfill]
  | cons b u =>
    have := len b List.mem_cons_self
    rcases key with k | ⟨c, rest, k⟩ <;> simp [k, unfill, this, List.take_of_length_le]

end Aggregate.Iop.Fidelity.Pinned
