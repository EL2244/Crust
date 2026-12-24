import Gyre.Reshare.Witness.Winnable
import Gyre.Band.Engine.Strong.Witness.Given
import Gyre.Band.Reshare.Strong.Statement
/-! # Witness: a key moved to another committee signs there, with wide masks -/
noncomputable section
namespace Gyre.Band.Reshare.Witness
open Common Classical Finset Polynomial Gyre.Reshare Gyre.Reshare.Witness
open Gyre.Circuit (KeyDraw keyPrepare keyFinish nth nth_val)
open Gyre.Engine (Setup Party Event Plan View Members Statement Coins together Valid muOf)
open Gyre.Engine.Witness (together_one)
open Gyre.Band.Engine (band good atLeast atLeast_run)
open Gyre.Band.Engine.Witness (set_path3 openings_four opened_of)
variable {p : Setup}

attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish Band.Circuit.outcome in
/-- Witness. For every hash, ExpandA, key and message, honest members of a fit committee make that key and move it to another fit committee.
Its honest members prepare and check an attempt under the moved name, open its view on the message and send shares of the mask.
The opened vectors are those of an accepted attempt, the stock verifier accepts its signature, the signature counts as given,
and the key is still protected. -/
theorem signs (H : Bytes → Out) (E : Rho → Mat) (c₁ c₂ : Committee p) (r₁ r₂ r₃ : ℕ) (hp₁ : Roomy c₁ r₁ 14488)
    (hp₂ : Roomy c₁ r₂ (1280 * c₂.f)) (hp₃ : Roomy c₂ r₃ 158703) (f₁ : c₁.Fit) (f₂ : c₂.Fit)
    (hl : 2 * #(honest c₁) + #(honest c₂) ≤ p.procs) (k : KeyDraw) (m : Bytes) :
    ∃ (ω : Coins p) (s : State p) (name : Name p) (M : Members p) (V : View p) (r : Band.Circuit.Ready Fq)
      (o₁ o₂ o₃ : List Fq) (P : List Fq[X]) (σ : Sig), Reached band H E ω s ∧ name.root.com = c₁ ∧ name.com = c₂ ∧
      name.Fit ∧ s.Protects name.root ∧ (∃ old r M V, name = .moved old c₂ r M V) ∧ name.key = (k.2.2, image (E k.2.2) k.key) ∧
      (band.finish H (E name.key.1) name.key.2 (modq k.key.1) r (muOf H (.of (name.key.1, E name.key.1) name.key.2) m)).run =
        ([o₁, o₂, o₃, P.map (eval 0)], some σ) ∧
      Valid H (name.key.1, E name.key.1) name.key.2 m σ ∧ BandStrong.Given H E ω s name.root m σ ∧
      (∀ x ∈ P, x.natDegree ≤ c₂.f) ∧ ∀ j ∈ honest c₂, (s.stored j name).isSome ∧
        (j, ((⟨.sign name 0 1, r₃⟩ : Task p), M), Statement.shares (V ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])
          (P.map (eval (c₂.point j)))) ∈ s.said := by
  obtain ⟨d, κ, hκ, hd⟩ := key_coins (H := H) (E := E) good c₁ r₁ hp₁ (by omega) k
  obtain ⟨Φ, hΦ⟩ := Band.Circuit.Main.prepares (E k.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := Band.Engine.Witness.tape_fits (E k.2.2)
  let mu := muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m
  obtain ⟨x, σ, hx⟩ := Band.accepted H (E k.2.2) k.key r₀.d mu (Gyre.Circuit.size_key k).1 (Gyre.Circuit.size_key k).2
  rw [Band.Circuit.attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Gyre.Circuit.Witness.low) δ
  rw [hr₀] at hτ
  obtain ⟨d', hd'⟩ := realize c₂ hp₃.ok fun y => nth (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 (y - 2944)
  obtain ⟨ω, hω, hω'⟩ := two_batches c₁ c₂ (#(honest c₁) + #(honest c₁)) (by omega) (by omega) d d'
  obtain ⟨s₀, root, h₀, n₀, e, rfl, hr, fit, z, -⟩ := hd ω hω
  obtain ⟨s₁, M₁, V₁, h₁, n₁, z'⟩ := h₀.moves good c₂ r₂ hp₂ hp₃.ok (by omega)
  rw [n₀] at n₁
  set name : Name p := .moved root c₂ r₂ M₁ V₁
  replace e : name.key = (k.2.2, image (E k.2.2) k.key) := e
  have hf := Band.Circuit.finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  have hxy := hδ
  unfold Band.Circuit.outcome at hxy
  dsimp only at hxy
  obtain ⟨hy1, hy2⟩ := Prod.mk.inj hxy
  have hacc : x.2.2 ≠ none := fun hn => by
    rw [hy1, signature, hn] at hy2
    exact absurd hy2 (by simp)
  have h4 : (Band.Circuit.openings r₀.d x).length = 4 := openings_four hacc (by
    rw [← hy1] at hacc ⊢
    exact opened_of hacc)
  obtain ⟨o₁, o₂, o₃, last, hos⟩ : ∃ a b c d, Band.Circuit.openings r₀.d x = [a, b, c, d] := by
    match Band.Circuit.openings r₀.d x, h4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have opens : (band.finish H (E name.key.1) name.key.2 k.material.s1 (δ.ready (E k.2.2) r₀.d)
      (muOf H (.of (name.key.1, E name.key.1) name.key.2) m)).run = ([o₁, o₂, o₃, last], some σ) := by
    rw [e, ← hos]; show (atLeast 3 (Band.Circuit.finish H (E k.2.2) (image (E k.2.2) k.key) (modq k.key.1)
      (δ.ready (E k.2.2) r₀.d) mu)).run = _
    rw [atLeast_run, hf, h4]; simp
  obtain ⟨s, U, y, P, h, eP, low, h0, hd, a', q⟩ := h₁.signs good r₃ hp₃ (by decide) (by rw [n₁]; show _ + #(honest c₂) ≤ _; omega)
    (o := o') (r := δ.ready (E k.2.2) r₀.d) (by
      rw [n₁]
      refine (congrArg (fun τ => (together true 10 [Band.Circuit.prepare (E name.key.1) τ]).run)
        (funext fun i : Fin 155759 => (hd' ω ⟨.sign name 0 1, r₃⟩ _ rfl hω' (2944 + 155759 * 0 + i) (lt_of_lt_of_le
          (show _ < 158703 by have := i.2; omega) (hp₃.values _ _))).trans (show nth _ _ = (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 i by
            rw [show 2944 + 155759 * 0 + i.val - 2944 = i.val by omega, nth_val]))).trans ?_
      rw [e, together_one _ (by rw [hτ]; exact h10.le), hτ]
      rfl) ho' (funext fun i => (z' i).trans (congrFun z i)) fun key l => set_path3 H good rfl _ _ _ m _ key l (congrArg Prod.fst opens)
  refine ⟨ω, s, name, _, _ :: U, _, o₁, o₂, o₃, P, σ, h.reached, congrArg Name.com hr, rfl, ⟨fit f₁, f₂⟩,
    h.runs.protects good h.reached (Name.Fit.root (n := root) (fit f₁)) ?_, ⟨_, _, _, _, rfl⟩, e, eP ▸ opens, ?_, ?_, low,
    fun j hj => ⟨by rw [h.stored j hj]; rfl, (q j hj).1⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) _ _ ⟨⟩
    exact f₂
  · have := Band.Circuit.Main.signs H E κ (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ hκ
    rw [Gyre.Circuit.Main.generates.2] at this
    rw [e]
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  · set b := whole ω ⟨.sign name 0 1, r₃⟩ (listing name.com s₁.procs.length)
    have k' : Keyed band H E ω b.task (honest c₂) s := h.keyed rfl
    have hq := hp₃.ok.2.1.trans hp₃.quorum
    obtain ⟨j₀, hj₀⟩ : (honest c₂).Nonempty := card_pos.1 (by omega)
    have g1 := (clear_append (Γ := band) (H := H) (E := E) (ω := ω) b U [.message m, .echoed]).1
    rw [h0, Gyre.Engine.spend_none _ _ _ _ _ _ 1 (by simp)] at g1
    replace g1 := g1.trans (congrArg Prod.fst (Gyre.Engine.spend_settle (Γ := band) H _ _ _ 0 1 (some m) [δ.ready (E k.2.2) r₀.d]))
    obtain ⟨f1, f2⟩ := Gyre.Engine.spend_front good H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 k.material.s1 0 0 m
      (rs := [δ.ready (E k.2.2) r₀.d]) (by simp)
    replace f1 := (congrArg (·.front.1) g1).trans f1
    replace f2 := (congrArg (·.front.2.2) g1).trans f2
    rw [Gyre.Engine.Plan.front_map] at f1 f2
    have n1 := congrArg Prod.fst (node_at b good k' hj₀ (U ++ [.message m, .echoed])).1
    generalize (sharing band H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed]))).1 = c at f1 f2 n1
    obtain ⟨v, note, c, rfl⟩ : ∃ v n c', c = .show v n c' := by cases c <;> first | exact ⟨_, _, _, rfl⟩ | cases f1
    obtain rfl : note = _ := f2
    obtain ⟨e2, e4, e5⟩ := Gyre.Engine.BandStrong.Witness.one_set H E (Strong.keyOnly name) k.material.s1 (δ.ready (E k.2.2) r₀.d) m opens
    have val : BandStrong.value H E ω s b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed]) ++ [.shown o₁, .shown o₂, .shown o₃]) = last := by
      have eG : ({a | a ∉ p.C ∧ ∃ n ∈ b.sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some b.sid.2 ∧ y.view.head? =
          (Event.dealt b.D b.h :: (U ++ [Event.message m, Event.echoed]) ++ [Event.shown o₁, Event.shown o₂, Event.shown o₃]).head?} : Finset (Party p)) = honest c₂ := by
        ext j
        rw [mem_filter]
        refine ⟨fun x => ?_, fun hj => ⟨mem_univ _, (mem_honest.1 hj).2, ?_⟩⟩
        · obtain ⟨n, hn, -⟩ := x.2.2; exact listing_some.1 (Option.isSome_iff_exists.2 ⟨n, hn⟩)
        · obtain ⟨n, e, hn, -⟩ := a' j hj; exact ⟨n, e, _, hn, rfl, rfl⟩
      unfold BandStrong.value
      rw [eG]
      refine List.ext_getElem (by simp [e2]) fun i h₁ h₂ => ?_
      have hi : i < P.length := by rw [← eP, List.length_map] at h₂; exact h₂
      rw [List.getElem_map, List.getElem_range, sum_congr rfl fun j hj => by
        rw [sharesAt, List.cons_append, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
          (node_at b good k' hj _).1, hd, Plan.map, Plan.sent, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]]
      simp only [← eP, List.getElem_map]
      exact Committee.sum_weight_eval hp₃.ok (fun j hj => (mem_honest.1 hj).1) ((low _ (List.getElem_mem hi)).trans_lt
        (show c₂.f < _ by omega))
    refine ⟨name, 0, 1, r₃, b.M, j₀, .dealt b.D b.h :: (U ++ [.message m, .echoed]), v.map (eval (c₂.point j₀)),
      (List.take (0 + 1) [δ.ready (E k.2.2) r₀.d]).map (fun r => (band.pub r, m)), fun o => (c o).map (eval (c₂.point j₀)), o₁, o₂, o₃, 0, ?_⟩
    intro sid V'
    have en : (List.take (0 + 1) [δ.ready (E k.2.2) r₀.d]).map (fun r => (band.pub r, m)) =
        [(List.ofFn (δ.ready (E k.2.2) r₀.d).d, m)] := by
      have y (r : Band.Circuit.Ready Fq) : band.pub r = List.ofFn r.d := by unfold band; dsimp only
      rw [← y]
      exact (fun (f : band.Ready Fq → List Fq) (r : band.Ready Fq) =>
        (rfl : List.map (fun r => (f r, m)) (List.take (0 + 1) [r]) = [(f r, m)])) band.pub _
    refine ⟨rfl, ⟨fit f₁, f₂⟩, n1, en ▸ e4, (q j₀ hj₀).2.imp fun n hn => ?_, by rw [en]; rfl, ?_⟩
    · simp only [V', List.cons_append, List.append_assoc, List.nil_append]; exact hn
    rw [show BandStrong.value H E ω s sid V' = last from val, en]
    exact e5
/-- The premises of the witness hold at the nine parties, with dealings long enough for an attempt with wide masks. -/
theorem roomy : Roomy (first (n := 52901)) 7244 14488 ∧ Roomy (first (n := 52901)) 1280 (1280 * (second (n := 52901)).f) ∧
    Roomy (second (n := 52901)) 52901 158703 ∧ (first (n := 52901)).Fit ∧ (second (n := 52901)).Fit ∧
    2 * #(honest (first (n := 52901))) + #(honest (second (n := 52901))) ≤ (nine 52901).procs := roomy_nine (by omega) (by omega)
/-- Control: a forger that plays one key generation and names a signature wins with a positive chance. -/
theorem winnable_nine (H E) (m : Bytes) : ∃ (𝒜 : Adversary (nine 7244)) (NG N : ℕ),
    0 < (World.plain H E).Pr (Gyre.Reshare.game band H E NG N 𝒜) :=
  let ⟨_, _, NG, N, _, h⟩ := Gyre.Reshare.Witness.winnable good H E first 7244 (roomy_first (n := 7244) le_rfl le_rfl) first_fit
    (by rw [honest_first]; decide) m
  ⟨_, NG, N, h⟩
end Gyre.Band.Reshare.Witness
