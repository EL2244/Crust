import GyreHelped.Engine.Proof.Carry.SignTheta
import GyreHelped.Engine.Proof.Carry.Join
/-! # The bijection of a cell, from its parts

The bijection of a cell (`ThetaExists`) is the composite of the key generation's part (`KeyTheta`) and one part for each signing
batch of the planted run that hands off lanes (`SignTheta`). The parts move disjoint places of the draws (the key generation's
dealing, keys and blinds and the key's draws; each batch's dealing and its hand-offs' draws), so they compose, each keeping its
link (Gyre's `exists_compose`, in `Tools`), provided each part's link reads the draws only at its own places (`KeyLinkedLocal`,
`SignLinkedLocal`). The link of the whole (`Linked`) then follows from the parts' links (`LinkOfParts`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## Places of the draws -/

/-- A place of the middle game's draws: a place of the table's streams, a holder's key coordinate, a helper's blind coordinate, the
seed, the key's secret, the honest holders' keys, or a hand-off's draw. -/
inductive Place (p : Setup) (L : Layer.LockField) (n : ℕ)
  | slot (s : Slot p) | key (r : Run p) (i : Fin p.N) (e : Fin L.ℓ) | blind (r : Run p) (a : Fin p.M) (e : Fin 16)
  | rho | sec | k0 | draw (k : Fin n)
/-- The type of the value at a place. -/
abbrev Place.T {n : ℕ} : Place p L n → Type
  | .slot _ => Fq | .key .. => L.F | .blind .. => Fq | .rho => Rho | .sec => KeyDraw
  | .k0 => Fin p.N → Fin L.ℓ → L.F | .draw _ => Circuit.Draw
/-- The value of the draws at a place. -/
def Place.get {n : ℕ} : (c : Place p L n) → Draws p L n → c.T
  | .slot s, x => x.1.1 s
  | .key r i e, x => x.1.2.1 (r, i, e)
  | .blind r a e, x => x.1.2.2 (r, a, e)
  | .rho, x => x.2.1
  | .sec, x => x.2.2.1
  | .k0, x => x.2.2.2.1
  | .draw k, x => x.2.2.2.2 k
/-- The places that a part moves: the key generation's (`none`) or a signing batch's (`some rid`). -/
def Place.Touch {n : ℕ} (π : State p L) (r : Run p) : Option (Rid p) → Place p L n → Prop
  | none, .slot s => s.1 = r ∧ s.2.1 = .inr ()
  | none, .key r' _ _ => r' = r
  | none, .blind r' _ _ => r' = r
  | none, .rho | none, .sec | none, .k0 => True
  | none, .draw _ => False
  | some rid, .slot s => s.1 = rid.run ∧ s.2.1 = .inl (rid.task, rid.nonces)
  | some rid, .draw k => k.val ∈ handedOf π r n rid
  | some _, _ => False

theorem draws_ext {n : ℕ} {x y : Draws p L n} (h : ∀ c : Place p L n, c.get x = c.get y) : x = y := by
  obtain ⟨⟨a, b, c⟩, d, e, f, g⟩ := x
  obtain ⟨⟨a', b', c'⟩, d', e', f', g'⟩ := y
  have h1 : a = a' := funext fun s => h (.slot s)
  have h2 : b = b' := funext fun ⟨r, i, e⟩ => h (.key r i e)
  have h3 : c = c' := funext fun ⟨r, a, e⟩ => h (.blind r a e)
  have h4 : g = g' := funext fun k => h (.draw k)
  have := h .rho; have := h .sec; have := h .k0
  simp_all [Place.get]

/-! ## What the join needs of the parts -/

/-- The key generation's link reads the simulator's draws only at the key generation's places. -/
def KeyLinkedLocal : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (gp n : ℕ) (π : State p L) (r : Run p) (ω₁ : Table p L) (x y : Draws p L n),
  (∀ c : Place p L n, Place.Touch π r none c → c.get x = c.get y) →
    KeyLinked H expandA sl gp n π r ω₁ x → KeyLinked H expandA sl gp n π r ω₁ y
/-- A signing batch's link reads the simulator's draws only at the batch's places. -/
def SignLinkedLocal : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (gp n : ℕ) (π : State p L) (r : Run p) (rid : Rid p) (ω₁ : Table p L) (x y : Draws p L n),
  (∀ c : Place p L n, Place.Touch π r (some rid) c → c.get x = c.get y) →
    SignLinked H expandA sl gp n π r rid ω₁ x → SignLinked H expandA sl gp n π r rid ω₁ y
/-- The signing batches of the planted run that hand off lanes in the cell. -/
def handedBatches (π : State p L) (r : Run p) (n : ℕ) : List (Rid p) := (((π.lanes r).take n).map (·.1.rid)).dedup
/-- **The link from its parts.** A table that reaches the cell with a win, agrees with the simulator's away from the parts' places,
and is linked to the draws by the key generation's part and by each handed-off batch's part, is linked to the draws. -/
def LinkOfParts : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (gp n : ℕ) (π : State p L) (r : Run p) (ω₁ : Table p L) (x : Draws p L n), p.Ok → π.born[gp]? = some r →
    Reached H expandA sl ω₁ π → (∃ b, WonAt H expandA sl gp n ω₁ (b, π)) →
    (∀ c : Place p L n, (¬ Place.Touch π r none c ∧ ∀ rid ∈ handedBatches π r n, ¬ Place.Touch π r (some rid) c) →
      c.get ((ω₁, x.2) : Draws p L n) = c.get x) →
    KeyLinked H expandA sl gp n π r ω₁ x → (∀ rid ∈ handedBatches π r n, SignLinked H expandA sl gp n π r rid ω₁ x) →
    Linked H expandA sl gp n π ω₁ x

/-! ## The composite -/

section Compose
variable {n : ℕ}
/-- Two parts never move one place. -/
theorem touch_apart (π : State p L) (r : Run p) (i i' : Option (Rid p)) (c : Place p L n) (h : Place.Touch π r i c)
    (h' : Place.Touch π r i' c) : i = i' := by
  rcases i with _ | ⟨r1, t1, n1⟩ <;> rcases i' with _ | ⟨r2, t2, n2⟩
  · rfl
  · rcases c with s | _ | _ | _ | _ | _ | k
    · exact absurd (h.2.symm.trans h'.2) (by simp)
    all_goals first | exact (h : False).elim | exact (h' : False).elim
  · rcases c with s | _ | _ | _ | _ | _ | k
    · exact absurd (h'.2.symm.trans h.2) (by simp)
    all_goals first | exact (h : False).elim | exact (h' : False).elim
  · rcases c with s | _ | _ | _ | _ | _ | k
    · have e := h.2.symm.trans h'.2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have e1 : r1 = r2 := h.1.symm.trans h'.1
      subst e1
      rfl
    · exact (h : False).elim
    · exact (h : False).elim
    · exact (h : False).elim
    · exact (h : False).elim
    · exact (h : False).elim
    · simp only [Place.Touch, handedOf, mem_filter, mem_range] at h h'
      obtain ⟨-, a, ha, hr⟩ := h; obtain ⟨-, a', ha', hr'⟩ := h'
      rw [ha] at ha'; cases ha'
      rw [← hr, ← hr']

/-- **The bijection of a cell, from its parts.** -/
theorem thetaExists (hK : KeyTheta) (hS : SignTheta) (hKL : KeyLinkedLocal) (hSL : SignLinkedLocal) (hLP : LinkOfParts) :
    ThetaExists := by
  intro p L sl H expandA gp n π hp hld hw hc
  obtain ⟨ω₀, hr₀, b₀, hw₀⟩ := hw
  have hrun : π.born[gp]? = some b₀.1 := hw₀.2.1
  set r := b₀.1
  let Fact : Option (Rid p) → Draws p L n → Draws p L n → Prop
    | none, x, x' => ∀ ω₁, KeyAgree r ω₁ x'.1 → Reached H expandA sl ω₁ π → (∃ b, WonAt H expandA sl gp n ω₁ (b, π)) →
        KeyLinked H expandA sl gp n π r ω₁ x
    | some rid, x, x' => ∀ ω₁, BatchAgree rid ω₁ x'.1 → Reached H expandA sl ω₁ π →
        (∃ b, WonAt H expandA sl gp n ω₁ (b, π)) → SignLinked H expandA sl gp n π r rid ω₁ x
  have hB : ∀ rid ∈ handedBatches π r n, rid.run = r := by
    intro rid hm
    simp only [handedBatches, List.mem_dedup, List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have := List.mem_of_mem_take ha
    unfold State.lanes at this
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at this
    obtain ⟨lab, ⟨-, hl⟩, g, -, l, -, rfl⟩ := this
    simpa using hl
  obtain ⟨Θ, hΘ⟩ := exists_compose (X := Draws p L n) (C := Place p L n) (T := Place.T) Place.get (Place.Touch π r) Fact
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (none :: (handedBatches π r n).map some)
    (by
      refine List.nodup_cons.2 ⟨by simp, ?_⟩
      exact (List.nodup_dedup _).map (Option.some_injective _))
    (fun i _ i' _ c h h' => touch_apart π r i i' c h h')
    (by
      rintro (_ | rid) - x x' y y' hxy hxy' hf
      · intro ω₁ ha hr hwin
        refine hKL p L sl H expandA gp n π r ω₁ x y hxy (hf ω₁ ?_ hr hwin)
        refine ⟨fun k a b z => ?_, fun i e => ?_, fun a e => ?_⟩
        · rw [ha.streams k a b z]; exact (hxy' (.slot _) ⟨rfl, rfl⟩).symm
        · rw [ha.keys i e]; exact (hxy' (.key r i e) rfl).symm
        · rw [ha.blinds a e]; exact (hxy' (.blind r a e) rfl).symm
      · intro ω₁ ha hr hwin
        refine hSL p L sl H expandA gp n π r rid ω₁ x y hxy (hf ω₁ ?_ hr hwin)
        refine ⟨fun k a b z => ?_⟩
        rw [ha.streams k a b z]; exact (hxy' (.slot _) ⟨rfl, rfl⟩).symm)
    (by
      rintro (_ | rid) hi
      · obtain ⟨Λ, hΛ⟩ := hK p L sl H expandA gp n π r hp hld hrun ⟨ω₀, hr₀, b₀, hw₀⟩ hc
        refine ⟨Λ, fun x => ⟨fun c hc' => ?_, (hΛ x).2.2, trivial⟩⟩
        obtain ⟨ho, hd, -⟩ := hΛ x
        cases c with
        | slot s => exact ho.streams s hc'
        | key r' i e => exact ho.keys r' i e hc'
        | blind r' a e => exact ho.blinds r' a e hc'
        | rho => exact (hc' trivial).elim
        | sec => exact (hc' trivial).elim
        | k0 => exact (hc' trivial).elim
        | draw k => exact congrFun hd k
      · have hrid : rid ∈ handedBatches π r n := by
          simp only [List.mem_cons, List.mem_map] at hi
          rcases hi with h | ⟨rid', h, e⟩
          · cases h
          · cases e; exact h
        obtain ⟨Λ, hΛ⟩ := hS p L sl H expandA gp n π r rid hp hrun (hB rid hrid) ⟨ω₀, hr₀, b₀, hw₀⟩
        refine ⟨Λ, fun x => ⟨fun c hc' => ?_, (hΛ x).2.2.2.2.2, trivial⟩⟩
        obtain ⟨ho, h1, h2, h3, h4, -⟩ := hΛ x
        cases c with
        | slot s => exact ho.streams s hc'
        | key r' i e => exact congrFun (congrArg Prod.fst ho.keys) (r', i, e)
        | blind r' a e => exact congrFun (congrArg Prod.snd ho.keys) (r', a, e)
        | rho => exact h1
        | sec => exact h2
        | k0 => exact h3
        | draw k => exact h4 k hc')
  refine ⟨Θ, fun x hr hwin => ?_⟩
  obtain ⟨hfix, hfacts, -⟩ := hΘ x
  refine hLP p L sl H expandA gp n π r (Θ x).1 x hp hrun hr hwin (fun c hc' => ?_)
    (hfacts none (.head _) (Θ x).1 ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hr hwin)
    (fun rid hrid => hfacts (some rid) (.tail _ (List.mem_map_of_mem hrid)) (Θ x).1 ⟨fun _ _ _ _ => rfl⟩ hr hwin)
  have := hfix c fun i hi => by
    simp only [List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨rid, hrid, rfl⟩
    · exact hc'.1
    · exact hc'.2 rid hrid
  cases c <;> first | exact this | rfl
end Compose
end GyreHelped.Engine
