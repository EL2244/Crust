import ExactSeeds.Robust.Proof.TopCallsFront
import ExactSeeds.SlotRuns.Proof.TopCostsFront
/-! What one ask costs in the order of acts, while all open runs are on short requests. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open SlotRuns.Proof (quiet_then Pays fold_calls)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {a w : ℕ}

theorem pays_when {β : Type} {P : β → Prop} {n : ℕ} {c : Prop} [Decidable c] {p p' : Prog Q R β} (h : c → Pays o n P p)
    (h' : Pays o n P p') : Pays o n P (if c then p else p') := by
  split
  exacts [h ‹_›, h']
theorem challenges_calls {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o w) (pk : Online.Key) {r : Request Γ} {k : ℕ}
    (l : r.attempts.length ≤ k) (v : List Reply) : (challenges hash pk r v).Calls o ((2 + 2 * k) * w) := by
  unfold challenges
  split
  · refine Prog.Calls.bind_le (.digest hh _ _) (fun _ => (Prog.Calls.each fun _ => .challengeOf hh _ _).map) ?_
    have := Nat.mul_le_mul_right (2 * w) l
    calc _ ≤ 2 * w + k * (2 * w) := by omega
      _ = _ := by ring
  · trivial
theorem replies_le_two (t : Vec 6 Fq) (u : G.Sight) (e : G.Msg) (ch : ℕ → Bytes × Chal) : (u.replies t e ch).length ≤ 2 := by
  have : ((u.took t e ch).skips t).length ≤ 1 := by
    unfold Sight.skips
    split <;> simp
  unfold Sight.replies
  rw [List.length_append]
  split <;> simp <;> omega

/-- The view is one of an audit, or of a run within the cap. -/
def Small (u : G.Sight) : Prop := ∀ r l, u.task = .run r l → r.attempts.length ≤ G.most
/-- All open tasks have such views. -/
def Brief (T : Bool → G.H → List (Option G.Sight)) : Prop := ∀ au i u, some u ∈ T au i → Small u
theorem Brief.row {T : Bool → G.H → List (Option G.Sight)} (h : Brief T) (au i) {l : List (Option G.Sight)}
    (hl : ∀ u, some u ∈ l → Small u) (j u) (hu : some u ∈ update (T au) i l j) : Small u := by
  by_cases e : j = i
  · rw [e, update_self] at hu; exact hl u hu
  · rw [update_of_ne e] at hu; exact h au j u hu
theorem Brief.set {T : Bool → G.H → List (Option G.Sight)} (h : Brief T) (au i) {l : List (Option G.Sight)}
    (hl : ∀ u, some u ∈ l → Small u) : Brief (update T au (update (T au) i l)) := fun b => by
  by_cases e : b = au
  · rw [e, update_self]; exact h.row au i hl
  · rw [update_of_ne e]; exact h b
theorem Brief.put {m : G.Mem ρ} (h : Brief m.tasks) (au i n) {x : Option G.Sight} (hx : ∀ u, some u = x → Small u) :
    Brief (m.put au i n x).tasks := h.set au i fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h au i u) (hx u)
theorem Brief.shut {m : G.Mem ρ} (h : Brief m.tasks) (au i n) : Brief (m.put au i n none).tasks := h.put au i n fun _ e => nomatch e
theorem Brief.add {m : G.Mem ρ} (h : Brief m.tasks) (au i) : Brief (m.add au i).tasks :=
  h.set au i fun u hu => (List.mem_append.1 hu).elim (h au i u) fun e => nomatch List.mem_singleton.1 e

variable (o a) in
/-- The rules cost `a` marked calls on an ask that names no long request, and a message costs `a` for each position. -/
structure Cheap (side : G.Side ρ Q R τ) : Prop where
  rules : ∀ y x, long G.most y = false → (side.rules y x).Calls o a
  sends : ∀ m i u l x, Small u → (side.sends m i u l x).Calls o (G.most * a)
  commits : ∀ m i u y x, (side.commits m i u y x).Calls o 0
  reveals : ∀ i g root x, (side.reveals i g root x).Calls o 0
  passes : ∀ i g E x, (side.passes i g E x).Calls o 0
  proves : ∀ m i st S x, (side.proves m i st S x).Calls o 0
  answers : ∀ m l y sm x, (side.answers m l y sm x).Calls o 0

section Front
variable {up : (y : Q₀) → Prog Q R (R₀ y)} {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out}
  {pk : Online.Key} {side : G.Side ρ Q R τ} {m : G.Mem ρ}
theorem Cheap.closes (hs : Cheap o a side) (hm : Brief m.tasks) (i au n x) :
    Pays o a (fun y => Brief y.2.1.tasks) (closes side m i au n x) :=
  .map (.ite trivial (hs.rules _ _ rfl).map) fun _ => hm.shut _ _ _
theorem Cheap.speaks (hs : Cheap o a side) (hm : Brief m.tasks) (i n) {u : G.Sight} (hu : Small u) (l root x) :
    Pays o (G.most * a + a) (fun y => Brief y.2.1.tasks) (speaks pk side m i n u l root x) := by
  have put (c : Prop) (_ : Decidable c) : Brief (m.put u.au i n (if c then some u else none)).tasks := hm.put _ _ _ fun _ e => by
    split at e
    · cases e; exact hu
    · cases e
  refine .bind (hs.sends _ _ _ _ _ hu) fun y => .ite (.free (hs.reveals ..) fun z => ?_) (.free ?_ fun _ => .pure (put _ _))
  · split
    · exact .pure (put _ _)
    · exact hs.closes hm ..
  · cases u.check pk.2
    exacts [trivial, hs.commits ..]
theorem Cheap.takes (hs : Cheap o a side) (ho : ∀ z, (oracle z).Calls o 0) (hh : ∀ x, (hash x).Calls o w) (hm : Brief m.tasks) (i n)
    {u : G.Sight} (hu : Small u) (e root x) : Pays o ((2 + 2 * G.most) * w + (2 * a + (G.most * a + a))) (fun y => Brief y.2.1.tasks)
      (takes oracle hash pk side m i n u e root x) := by
  refine .free (ho _) fun y => .ite ((hs.closes hm ..).mono (by omega)) ?_
  split
  · exact .ite ((hs.closes hm ..).mono (by omega)) ((hs.speaks hm _ _ (by exact hu) ..).mono (by omega))
  · rename_i r l q
    refine .bind (challenges_calls hh pk (hu r l q) _) fun _ => .ite ((hs.closes hm ..).mono (by omega)) ?_
    exact .bind ((fold_calls (fun _ _ => hs.rules _ _ rfl) _ _).mono (Nat.mul_le_mul_right _ (replies_le_two ..))) fun _ =>
      .ite (.pure (Brief.shut (by exact hm) _ _ _)) (hs.speaks (by exact hm) _ _ (by exact hu) ..)
theorem front_pays (ho : ∀ z, (oracle z).Calls o 0) (hh : ∀ x, (hash x).Calls o w) (hs : Cheap o a side) (x : G.Ask ρ)
    (hm : Brief m.tasks) (s : τ) : Pays o ((2 + 2 * G.most) * w + (2 * a + (G.most * a + a))) (fun y => Brief y.2.1.tasks)
      (front up oracle hash pk side (.inr x) (m, s)) := by
  cases x
  case fix => exact .ite (.pure hm) (.pure hm)
  case plain x =>
    refine Pays.mono (a := a) ?_ (by omega)
    cases x
    case closeRun => exact .map (hs.rules _ _ rfl) fun _ => hm.shut _ _ _
    case restart => exact .map (hs.rules _ _ rfl) fun _ au => hm.row au _ fun _ e => by simp at e
    all_goals first | exact .map (hs.rules _ _ rfl) fun _ => hm | exact .pure hm
  case offer => exact .ite (.pure hm) (.map (fun _ => trivial) fun _ => hm)
  case go =>
    unfold front; dsimp only
    split
    · exact (Pays.bind (b := 0) (hs.rules _ _ rfl) fun _ => by split <;> exact .pure hm).mono (by omega)
    · exact .pure hm
  case verdict =>
    refine (Pays.bind (b := 0) (hs.rules _ _ rfl) fun _ => ?_).mono (by omega)
    split
    · refine .pure ?_
      dsimp only
      split <;> exact hm
    · exact .pure hm
  case start i r pl =>
    refine pays_when (fun c => (Pays.bind (b := G.most * a + a) (hs.rules _ _ (by simpa [long] using c.1)) fun _ => ?_).mono (by omega))
      (.pure hm)
    split
    · exact .free (ho _) fun g => hs.speaks (hm.add _ _) _ _ (fun _ _ e => by cases e; exact c.1) ..
    · exact .pure hm
  case audit =>
    unfold front; dsimp only
    split
    · refine (Pays.bind (b := G.most * a + a) (hs.rules _ _ rfl) fun _ => ?_).mono (by omega)
      split
      · exact .free (ho _) fun g => hs.speaks (hm.add _ _) _ _ (fun _ _ e => by cases e) ..
      · exact .pure hm
    · exact .pure hm
  case reply i au n e root list =>
    unfold front; dsimp only
    split
    · rename_i u q
      have l := hm _ _ _ (List.mem_of_getElem? q)
      refine .ite (.free ?_ fun _ => .ite ((hs.closes hm ..).mono (by omega))
        (.ite (.pure (hm.shut _ _ _)) (hs.takes ho hh hm _ _ l ..))) (hs.takes ho hh hm _ _ l ..)
      cases list
      exacts [trivial, hs.passes ..]
    · exact .pure hm
  case account =>
    unfold front; dsimp only
    refine .ite (.free (ho _) fun st => ?_) (.pure hm)
    split
    · exact .pure hm
    · refine .free (hs.proves ..) fun _ => ?_
      split
      · exact .free (ho _) fun _ => .pure hm
      · exact .pure hm
  case answer => exact .ite (.free (ho _) fun _ => .ite (.map ((hs.answers ..).mono (Nat.zero_le _)) fun _ => hm) (.pure hm)) (.pure hm)
end Front

theorem cheap_simulator {A : Mat} {t : Vec 6 Fq} {ask : Robust.Ask Γ ρ → Prog Q R (Robust.Answer ρ)}
    {oracle : (z : G.Hash) → Prog Q R z.Ans} (h : ∀ y, long G.most y = false → (ask y).Calls o a) (ho : ∀ z, (oracle z).Calls o 0) :
    Cheap o a (simulator A t ask oracle) where
  rules y _ e := (h y e).map
  sends m j u l x hu := by
    have e {r l} (q : u.task = .run r l) (v b δ) : long G.most (.look r v b δ : Robust.Ask Γ ρ) = false := by simpa [long] using hu r l q
    refine Prog.Calls.bind (b := 0) (.each fun b => ?_) fun _ _ _ => trivial
    unfold Log.shows
    split
    exacts [.ite (h _ rfl) trivial, .ite (h _ (e ‹_› ..)) trivial, .ite (h _ (e ‹_› ..)) trivial, trivial]
  commits _ _ _ _ _ := .ite (via_quiet (fun _ => ho _) _).map trivial
  reveals _ _ _ _ := trivial
  passes _ _ _ _ := (via_quiet (fun _ => ho _) _).map
  proves _ _ _ S _ := ((talk_calls S (fun _ _ _ => ho _) (fun _ => .sample _ 0) _ _ _).mono (Nat.zero_mul _).le).map
  answers _ _ _ _ _ _ := trivial
end ExactSeeds.Robust.Proof
