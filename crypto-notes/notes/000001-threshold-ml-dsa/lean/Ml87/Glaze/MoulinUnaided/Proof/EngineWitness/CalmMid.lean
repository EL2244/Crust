import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmProg
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmShow
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmTests
-- A copy of `MoulinUnaided.Proof.EngineWitness.CalmMid`, for programs of at most 21 rounds.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} {α : Type}

abbrev send (m : Sent G) : Steps G (Got G) := OptionT.lift (Coin.call (Port.send m) : PartyProg G (Got G))
def newMid (j : Party G) (ρ : ℕ) (given : Dealt) (g : Coin) : Steps G (Party G → Fin 6 → Moulin.Engine.Fq) :=
  send { body.y := Pi.single j (said g given) } >>= fun r4 =>
    (guard (r4.body.y j = said g given ∧ OnePolynomial ρ (vec r4.body.vals) r4.body.y) : Steps G Unit) >>= fun _ =>
      send {} >>= fun _ => pure r4.body.y
theorem newcomer_eq (j : Party G) (ρ : ℕ) : newcomer j ρ = send {} >>= fun _ => send { echo := some .one } >>= fun r2 =>
    send { echo := some .four } >>= fun r3 => newMid j ρ r2.given r3.g >>= fun y => send {} >>= fun _ => send {} >>= fun _ =>
      send {} >>= fun _ => send {} >>= fun _ => pure ⟨0, r2.given, none, ⟨r3.g, y, []⟩, 0, [], 0⟩ := by
  simp only [newcomer, newMid, liftM_eq, each, bind_assoc, pure_bind]
attribute [local irreducible] Form.on said OnePolynomial vec in
theorem Ends.hand {A : Scene G} {t : Moulin.Engine.Task G} {L : Layout G} {g : Coin} {σ : Party G → Var → Moulin.Engine.Fq}
    {given : Party G → Dealt} {val : Var → Moulin.Engine.Fq} {ok : Form → Prop} {n : ℕ} {K : Party G → Option α} {β : Type}
    {f : Party G → Option β × Heard G × List (Form × Moulin.Engine.Fq) → Steps G α} (ht : A.t = t) (hS : t.old.Nonempty)
    (hσ : ∀ x, ok x → x.on (∑ j ∈ t.old, σ j) = x.on val) {ρ : ℕ} {F : Rounds G (Option β)} {h : Heard G} (hg : h.g = g)
    (hF : All ok F) (hR : Runs F 2) (hL : F.Lists true) (h10 : ∀ a b v k, F = .step a b v k →
      OnePolynomial ρ (vec (v.map fun f => f.on val + f.2)) (saidBy t g given))
    {k : Party G → (Party G → Fin 6 → Moulin.Engine.Fq) → Steps G α} (hk : ∀ j y, Busy (k j y))
    (hf : ∀ j h s, (f j (none, h, s)).run = pure none)
    (hK : (truly val g (saidBy t g given) F h).1 = none → K = fun _ => none)
    (H : Ends t (relay t L g) n (fun j => f j (truly val g (saidBy t g given) F h)) (fun j => k j (saidBy t g given)) K) :
    Ends t (relay t L g) (n + 2) (fun j => A.shows j (σ j) (given j) F h [] >>= f j)
      (fun j => newMid j ρ (given j) g >>= k j) K := by
  have stop {m h s} {B : Party G → Steps G α} (hB : ∀ j, Busy (B j)) : Ends t (relay t L g) (m + 1)
      (fun j => A.shows j (σ j) (given j) (.done none) h s >>= f j) B fun _ => none := by
    have e (j) : (A.shows j (σ j) (given j) (.done none) h s >>= f j).run = pure none := by
      rw [Scene.shows, pure_bind, hf]
    exact Ends.stop ⟨_, hS.choose_spec, e _⟩ (fun j _ => .inl (e j)) fun j _ _ => hB j
  simp only [newMid, bind_assoc, pure_bind]
  rcases F with b | ⟨a, b, v, k₁⟩
  · obtain rfl : b = none := by cases b; exacts [rfl, absurd (hR rfl) (by decide)]
    rw [hK rfl]
    exact stop fun _ => Busy.lift ..
  obtain ⟨rfl, rfl, hL⟩ := hL
  have h10 := h10 _ _ _ _ rfl
  refine Ends.show ht hS hσ (n := n + 1) hF.1 (fun _ => hg) (fun _ i hi ho => rfl) fun R4 H4 => ?_
  rw [truly_step] at hK H
  dsimp only at hK H
  generalize hh : next val g (saidBy t g given) false true v h = h4 at *
  have hy : h4.y = saidBy t g given := by rw [← hh]; rfl
  have hv : h4.v = v.map fun f => f.on val + f.2 := by rw [← hh]; rfl
  refine Ends.congr (A' := fun j => A.shows j (σ j) (given j) (k₁ h4) h4 ([] ++ v.zip h4.v) >>= f j)
    (B' := fun j => send {} >>= fun _ => k j (saidBy t g given)) ?_ (fun _ _ => rfl) fun j hj ho => ?_
  swap
  · have e5 : (R4 j).body.y = saidBy t g given := ((H4 j hj ho).2.1 rfl).trans hy
    rw [run_guard_pos, e5]
    rw [e5, (H4 j hj ho).1, hv]
    exact ⟨if_pos hj, h10⟩
  have hF := hF.2 h4; have hR := hR.2 h4; have hL := hL h4
  rcases e : k₁ h4 with b | ⟨a, b, v', k₂⟩ <;> rw [e] at hF hR hL hK H
  · obtain rfl : b = none := by cases b; exacts [rfl, absurd (hR rfl) (by decide)]
    rw [hK rfl]
    exact stop fun _ => Busy.lift ..
  obtain ⟨rfl, rfl, -⟩ := hL
  refine Ends.show ht hS hσ hF.1 (by simp) (by simp) fun R5 _ => H.congr (fun j _ => ?_) fun _ _ _ => rfl
  rw [truly_step]
  dsimp only
  generalize next val g (saidBy t g given) false false v' h4 = h5
  have hR := hR.2 h5
  rcases e' : k₂ h5 with b | ⟨a, b, v'', k₃⟩ <;> rw [e'] at hR
  · simp only [Scene.shows, pure_bind, truly, List.nil_append, List.append_nil]
  · exact absurd hR.1 (by norm_num)
variable {X : Crew G} {D : Scene G} (h : Even X D) {n : ℕ} {K : Party G → Option α}
include h
theorem Even.sends {A : Scene G} (hs : A.s = D.s) (ht : A.t = D.t) {s : ℕ} {γ : O} (hγ : s = 8 → γ = chal X D)
    {mA mB : Party G → Sent G} {f : Party G → Got G × Scene G → Steps G α} {g : Party G → Got G → Steps G α}
    (hm : ∀ j x, (mA j).body.ring x = if x.step = s then (X.τ j).sent A j γ x else 0) (R : Party G → Got G)
    (hR : ∀ j ∈ D.t.old ∪ D.t.new, relay D.t D.L X.g (merge D.t mA mB) j = R j)
    (H : Ends D.t (relay D.t D.L X.g) n (fun j => f j (R j, X.after A γ s)) (fun j => g j (R j)) K) :
    Ends D.t (relay D.t D.L X.g) (n + 1) (fun j => A.exchange j s (mA j) >>= f j) (fun j => send (mB j) >>= g j) K := by
  have hr {j} (hj : j ∈ D.t.old) {x : Moulin.Engine.Field G} (hx : x.step = s) :
      (R j).body.ring x = ∑ i ∈ D.t.old, (X.τ i).sent A i γ x := by
    rw [← hR j (mem_union_left _ hj)]
    show (∑ i ∈ D.t.old, (merge D.t mA mB i).body.ring) x = _
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i hi => by rw [merge_old _ _ _ hi, hm, if_pos hx]
  refine Ends.flight R hR (fun j hj x hx => ?_) (fun j hj => ?_) H
  · rw [hr hj hx, hm, if_pos hx]
    exact ⟨(h.shaped hs ht hγ hx).1, (h.shaped hs ht hγ hx).2 j hj⟩
  · unfold Crew.after
    congr 1
    funext x
    split_ifs with hx
    · rw [hr hj hx, ht]
    · rfl
theorem Even.keys {A : Scene G} (hs : A.s = D.s) (ht : A.t = D.t) {p : Party G → O}
    (hp : ∀ j ∈ D.t.old, Cong QK (p j) (X.τ j).pad)
    {mA mB : Party G → Sent G} {f : Party G → Got G × Scene G → Steps G α} {g : Party G → Got G → Steps G α}
    (hm : ∀ j, (mA j).body.ring = (X.τ j).key A (p j))
    (φ ψ : Party G → Got G → Got G) (hφ : let R := relay D.t D.L X.g (merge D.t mA mB)
      (∀ j ∈ D.t.old, φ j (R j) = R j) ∧ ∀ j ∈ D.t.new, j ∉ D.t.old → ψ j (R j) = R j)
    (H : ∀ R : Party G → Got G, Ends D.t (relay D.t D.L X.g) n (fun j => f j (φ j (R j), X.after A 0 2))
      (fun j => g j (ψ j (R j))) K) :
    Ends D.t (relay D.t D.L X.g) (n + 1) (fun j => A.exchange j 2 (mA j) >>= f j) (fun j => send (mB j) >>= g j) K := by
  have hr (j) {x : Moulin.Engine.Field G} (hx : x.step = 2) :
      (relay D.t D.L X.g (merge D.t mA mB) j).body.ring x = ∑ i ∈ D.t.old, (X.τ i).sent A i 0 x := by
    show (∑ i ∈ D.t.old, (merge D.t mA mB i).body.ring) x = _
    rw [Finset.sum_apply, sum_congr rfl fun i hi => by rw [merge_old _ _ _ hi, hm, key_eq _ i A 0 (hp i hi), if_pos hx],
      sum_add_distrib, h.pads, add_zero]
  refine Ends.flight _ (fun _ _ => rfl) (fun j _ x hx => ⟨?_, fun ho => ?_⟩) (fun j _ => ?_)
    ((H _).congr (fun j hj => by rw [hφ.1 j hj]) fun j hj ho => by rw [hφ.2 j hj ho])
  · rw [hr j hx]
    exact (h.shaped hs ht (by omega) hx).1
  · rcases x with ((_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _) <;> simp [Field.step, Field.Of] at hx ho
  · unfold Crew.after
    congr 1
    funext x
    split_ifs with hx
    · rw [hr j hx, ht]
    · rfl
theorem Even.middle {A : Scene G} (hA : A.t = D.t) {σ : Party G → Var → Moulin.Engine.Fq} (e : ∀ j, σ j = shares X D j)
    {f : Party G → Option Results × Heard G × List (Form × Moulin.Engine.Fq) → Steps G α} {g : Party G → (Party G → Fin 6 → Moulin.Engine.Fq) → Steps G α}
    (hg : ∀ j y, Busy (g j y)) (hf : ∀ j h s, (f j (none, h, s)).run = pure none) (hK : (X.ran D).1 = none → K = fun _ => none)
    (H : ∀ i, Ends D.t (relay D.t D.L X.g) (n + i) (fun j => f j (X.ran D)) (fun j => g j (saidBy D.t X.g (X.given D))) K) :
    Ends D.t (relay D.t D.L X.g) (n + 21) (fun j => A.shows j (σ j) (X.given D j) (program D.L (X.shown D) (X.g0 D))
        ⟨X.g0 D, 0, []⟩ [] >>= f j) (fun j => newMid j (D.t.to.getD 0) (X.given D j) X.g >>= g j) K := by
  obtain rfl : σ = shares X D := funext e
  have hσ (x) (hx : Fine D x) := h.on_shares hx
  have hF := h.fine (X.shown D) (X.g0 D)
  obtain ⟨m, hP⟩ := h.start.2.2.1.2
  have hL := h.fits.lists (X.shown D) (X.g0 D)
  have h0 : D.t.to.isSome = true → X.g0 D = X.g := fun e => if_pos e
  by_cases hN : D.t.new ⊆ D.t.old
  · exact Ends.shows hA h.old hσ hN _ _ _ _ hF (tossed_of_lists _ _ _ _ hL h0)
      ((depth_of_runs (hP.runs.2 _ _)).mono hP.runs.1) H
  obtain ⟨ρ, hρ⟩ : ∃ ρ, D.t.to = some ρ := by
    cases e : D.t.to with
    | none => exact (hN (by simp [Task.new, e])).elim
    | some ρ => exact ⟨ρ, rfl⟩
  obtain ⟨rfl, hY⟩ := hP.hand hN
  rw [hρ] at hL h0 ⊢
  refine Ends.hand (n := n + 19) hA h.old hσ (h0 rfl) hF (hP.runs.2 _ _) hL (fun a b v k e => ?_) hg hf hK (H 19)
  rw [funext (hY _ _ a b v k e _), h0 rfl]
  exact one_poly X h.start hρ
end MoulinUnaided.Engine.Witness.Calm
