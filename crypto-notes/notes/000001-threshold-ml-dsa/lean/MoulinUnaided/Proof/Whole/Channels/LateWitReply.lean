import MoulinUnaided.Proof.Whole.Channels.LateWitStep
open MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high Run walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {X : Board k} {z : (W G).K.σ}
  {c : ℕ} {j : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

theorem all_old (e : Echo) : senders (task (G := G) ρ₀) (.inl e) = (task ρ₀).old ∪ (task ρ₀).new ∧
    testers (task (G := G) ρ₀) (.inl e) = (task ρ₀).old ∪ (task ρ₀).new ∧ e.pieces (task (G := G) ρ₀) = (task ρ₀).old := by
  cases e <;> simp [senders, testers, Echo.senders, Echo.pieces, old_new]
theorem filter_self {β : Type} {p : β → Bool} {o : Option β} (h : ∀ a ∈ o, p a) : o.filter p = o := by
  cases o; exacts [rfl, if_pos (h _ rfl)]
theorem echoed_eq [Pick] (hj : j ∈ (task (G := G) ρ₀).old) (r : Halt G) :
    echoed (stack k idle) (began k ρ₀ j) (task ρ₀, cs) (waits r) = sends cs.length r := by
  refine filter_self fun e _ => decide_eq_true ?_
  exact (show e.senders (task (G := G) ρ₀) = _ from (all_old e).1) ▸ mem_all.2 hj
theorem relayed {ds} (B : Glob k ρ₀ K dr sl X ds) (sf : cs <:+ ds) (M : ∀ i ∈ (task (G := G) ρ₀).old, Mark k ρ₀ X cs i (r i) ∧ Told k ρ₀ K dr sl cs i (r i) (y i))
    (hj : j ∈ (task (G := G) ρ₀).old) {e} (he : ∀ i ∈ (task (G := G) ρ₀).old, sends cs.length (r i) = some e) {x : MoulinUnaided.Box.Party G → List ℕ}
    (hx : ∀ i ∈ (task (G := G) ρ₀).old, x i = opened (r i)) (ne : cs ≠ []) (h1 : e = .one → cs.length ≠ 21) :
    (∀ i ∈ (senders (task (G := G) ρ₀) (.inl e)).erase j, (passed y j).tags i =
        k.A.through k.f (key k ρ₀ dr sl i j) (.echo ⟨.inl e, i, j, chain k ρ₀ cs, x i⟩) ∧
      (MoulinUnaided.Whole.DigestLayer.sight (I := Start G) k.A (stack k idle)).logged ((), X.b, st s K X.c X.w z) i (.inl e) (chain k ρ₀ cs) (x i)) ∧
    ((.inl e : Title) = .inl .one → ∀ i ∈ (task (G := G) ρ₀).old.erase j, (passed y j).seals i =
      (MoulinUnaided.Whole.DigestLayer.sight (I := Start G) k.A (stack k idle)).sealed (X.b, st s K X.c X.w z) (chain k ρ₀ cs) i j +
        k.A.through k.f (key k ρ₀ dr sl i j) (.encryption (rid k ρ₀) i j)) := by
  have other {i} (h : i ≠ j) : j ∈ Others ρ₀ i := mem_erase.2 ⟨h.symm, mem_all.2 hj⟩
  refine ⟨fun i hi => ?_, fun e1 i hi => ?_⟩
  · rw [(all_old e).1] at hi
    have ho := mem_all.1 (mem_erase.1 hi).2
    rw [hx i ho]
    exact ⟨(M i ho).2.tags e (he i ho) j (other (mem_erase.1 hi).1) (by cases e <;> simp),
      _, (M i ho).1.book e (he i ho), rfl, rfl, rfl, rfl⟩
  · cases e1
    have ho := (mem_erase.1 hi).2
    rw [B.sealed sf (M i ho).1 (he i ho)]
    exact (M i ho).2.seals (by simpa [sends, h1 rfl] using he i ho) ne j (other (mem_erase.1 hi).1)
variable {giv giv' : Engine.Dealt} {r' : Halt G} {b : Common (E G)}
  {held : Fin 192 → Cell → Fp} {a : Engine.Run (E G)} {uc : MoulinUnaided.Whole.LatticeCommit.Notes (E G)} {w : World (E G)}
variable (K OK OG s z X c j cs b held giv' r' a uc w) in
def Acted : Prop := Does (ρ k) OK OG ((stack k idle).act (.reply c b held 0)) (st s K X.c X.w z)
    (some (.inl (((sentOf r').body, fun i => if i ∈ (task (G := G) ρ₀).new ∩ G.C then (sentOf r').dealing (some i) else 0), opened r')))
    (st s K uc w z) ∧ a.party = j ∧ a.dg = (task ρ₀, b :: cs) ∧ a.rest = none ∧ a.given = giv' ∧
  w.runs = X.w.runs.set c (landed a r') ∧ w.passed = [] ∧ (∀ x ∈ uc.kept, x ∈ X.c.kept) ∧ uc.made = X.c.made ∧
  (∀ e ds i σ, i ≠ j ∨ ds.length ≠ cs.length + 1 → At X.w e (task ρ₀, ds) i σ → At w e (task ρ₀, ds) i σ) ∧
  (∀ e, (r'.isLeft ∧ e = .final) ∨ waits r' = some e → At w e (task ρ₀, b :: cs) j (sentOf r').dealing) ∧
  uc.sent = (waits r').toList.map (fun e => ((j, e, (task ρ₀, b :: cs)), op)) ++ X.c.sent
variable (ρ₀ K dr sl X c j giv' r') in
def Moved (d : List (Common (E G))) (y' : Said k) (X' : Board k) : Prop := Glob k ρ₀ K dr sl X' d ∧ Frame ρ₀ X X' c j d.length ∧
  Pos k ρ₀ sl X' d giv' j r' c ∧ Mark k ρ₀ X' d j r' ∧ Told k ρ₀ K dr sl d j r' y'
end Moulin.Proof.Late.Wit
