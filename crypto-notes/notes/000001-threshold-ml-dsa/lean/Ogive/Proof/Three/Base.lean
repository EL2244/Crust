import Ogive.Proof.Three.BaseMixed
/-! # Settled points: what honest code reads again with the same value -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type} {β : Books Γ} {A : Mat} {pid d₁ toss : Hash} {S : Seats Γ} {c : Fin 3} {j : ℕ}

theorem settled_nonce (h : (β.pools pid).isSome) : Streams (Settled β) pid S c (.nonce toss j) := ⟨trivial, fun _ => h⟩
theorem settled_noise (h : (β.pools pid).isSome) : Streams (Settled β) pid S c (.noise toss j) := ⟨trivial, fun _ => h⟩
/-- Streams for uses other than nonce and noise are never written. -/
theorem settled_stream {x : Use Γ} (a : ∀ t j, x ≠ .nonce t j) (b : ∀ t j, x ≠ .noise t j) : Streams (Settled β) pid S c x :=
  ⟨trivial, fun _ => by cases x <;> first | trivial | exact absurd rfl (a _ _) | exact absurd rfl (b _ _)⟩
theorem settled_kitted : Kitted (Settled β) pid := fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
theorem settled_draws {places : List (ℕ × Attempt × Pick)} (h : ∀ y ∈ places, (β.pools y.2.1.pid).isSome) : Draws' (Settled β) S places c :=
  fun y hy => ⟨settled_nonce (h y hy), settled_noise (h y hy)⟩
theorem settled_drawn (h : (β.pools pid).isSome) : Only (Settled β) (drawn A pid S toss j c).run := only_drawn (settled_nonce h) (settled_noise h)
theorem settled_count {s} {x : Attempt} {k} (h : (β.pools x.pid).isSome) : Only (Settled β) (count A s S x k c) := only_count (settled_nonce h) (settled_noise h)
theorem settled_halves : Only (Settled β) (halves pid S d₁ c) := only_halves fun _ => ⟨trivial, fun _ => trivial⟩
theorem settled_picks {Y : Type} {t} {l : Listed Y} {coin start n} (h : (β.live d₁).isSome) : Only (Settled β) (picks A t d₁ l coin start n) :=
  only_picks (fun _ => trivial) fun _ => h
theorem settled_pieces {P : Pool Γ} {st} : Only (Settled β) (pieces pid P st) := only_pieces settled_kitted
theorem settled_sealOf {lb} : Only (Settled β) (sealOf S c lb) := only_sealOf fun _ => trivial
theorem settled_covered {lb} : Only (Settled β) (covered pid S c lb) := only_covered (fun _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩
theorem settled_sdOf {i a K} : Only (Settled β) (sdOf i pid a K : Three.Code Γ _) := only_sdOf trivial fun _ => trivial
/-- Picks read the hash of FIPS 204 and shifts alone, so honest and public calls agree on them. -/
theorem plain_picks {Y : Type} {t} {l : Listed Y} {coin start n} : Only Plain (picks (Γ := Γ) (f := .three) A t d₁ l coin start n) :=
  only_picks (fun _ => ⟨fun _ _ _ _ => nofun, fun _ _ => nofun⟩) fun _ => ⟨fun _ _ _ _ => nofun, fun _ _ => nofun⟩
/-- The state s' follows s with the same first draws, and keeps what is written at the settled points of s. -/
def Keeps (s s' : All Γ) : Prop :=
  s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ ∀ z, Settled s.2.2.1 (pt z) → s'.2.2.2.2 z = s.2.2.2.2 z ∧ Settled s'.2.2.1 (pt z)
theorem keeps_host (h : Settles) {v : Way} (l : 1 ≤ v.level) (x : Op Γ) {s : All Γ} (t : Tidy v s.2.2.1 s.2.2.2.1) : Leaves (fun y => Keeps s y.2) (host v x s) :=
  h Γ v x s l t
theorem Keeps.seen {s s' : All Γ} (k : Keeps s s') {p : Three.Code Γ α} (h : Only (Settled s.2.2.1) p) (m A) (g : Table Γ) :
    Hop.eval (seen m A g s'.2.2.2.2) p = Hop.eval (seen m A g s.2.2.2.2) p := h.seen_eq m A g fun x e => (k.2.2 x e).1
theorem Keeps.seenPub {s s' : All Γ} (k : Keeps s s') {p : Three.Code Γ α} (h : Only (Settled s.2.2.1) p) (g : Table Γ) :
    Hop.eval (seenPub g s'.2.2.2.2) p = Hop.eval (seenPub g s.2.2.2.2) p := h.seenPub_eq g fun x e => (k.2.2 x e).1
/-- What is written by a list of entries. -/
theorem put_off {w : Written Γ} {l : Entries Γ} {x : Point .three Γ} (h : ∀ y ∈ l, y.1 ≠ x) : put w l x = w x := by
  induction l with
  | nil => rfl
  | cons y l ih => exact (update_of_ne (h y (by simp)).symm ..).trans (ih fun z hz => h z (by simp [hz]))
theorem put_on {w : Written Γ} {l : Entries Γ} {x : Point .three Γ} {a : x.Ans} (m : ⟨x, a⟩ ∈ l) (one : ∀ b, (⟨x, b⟩ : (x : Point .three Γ) × x.Ans) ∈ l → b = a) :
    put w l x = some a := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨z, b⟩ := y
    by_cases e : z = x
    · subst e; rw [one b (by simp)]; simp only [Front.put, List.foldr_cons, update_self]
    · refine (update_of_ne (Ne.symm e) ..).trans (ih ((List.mem_cons.1 m).resolve_left fun c => e (congrArg (·.1) c).symm) fun b hb => one b (by simp [hb]))
end Ogive.Three.Proof
