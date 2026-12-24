import Gyre.Reshare.Witness.Armed
import Gyre.Engine.Witness.Armed
import Gyre.Engine.Proof.ProgressSets
import Gyre.Reshare.Strong
/-! # Witness: a key moved to another committee signs there -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Event Plan View Members Statement Coins gyre gyreGood together Valid muOf)
open Gyre.Engine.Witness (tape_fits together_one set_path)
variable {p : Setup}

theorem one_note (r : Ready Fq) (m : Bytes) : (List.take (0 + 1) [r]).map (fun r => (gyre.pub r, m)) = [(List.ofFn r.d, m)] :=
  (List.map_singleton (f := fun r => (gyre.pub r, m))).trans (congrArg (fun x => [(x, m)]) (Engine.gyre_pub r))
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
/-- Witness. For every hash, ExpandA, key and message, honest members of a fit committee make that key and move it to another fit committee.
Its honest members prepare and check an attempt under the moved name, open its view on the message and send shares of the mask.
The opened vectors are those of an accepted attempt, the stock verifier accepts its signature, and the key is still protected.
That signature counts as given in the strong game. -/
theorem signs (H : Bytes → Out) (E : Rho → Mat) (c₁ c₂ : Committee p) (r₁ r₂ r₃ : ℕ) (hp₁ : Roomy c₁ r₁ 14488)
    (hp₂ : Roomy c₁ r₂ (1280 * c₂.f)) (hp₃ : Roomy c₂ r₃ 140021) (f₁ : c₁.Fit) (f₂ : c₂.Fit)
    (hl : 2 * #(honest c₁) + #(honest c₂) ≤ p.procs) (k : KeyDraw) (m : Bytes) :
    ∃ (ω : Coins p) (s : State p) (name : Name p) (M : Members p) (V : View p) (r : Ready Fq)
      (o₁ o₂ : List Fq) (P : List Fq[X]) (σ : Sig), Reached gyre H E ω s ∧ name.root.com = c₁ ∧ name.com = c₂ ∧
      name.Fit ∧ s.Protects name.root ∧ (∃ old r M V, name = .moved old c₂ r M V) ∧ name.key = (k.2.2, image (E k.2.2) k.key) ∧
      (gyre.finish H (E name.key.1) name.key.2 (modq k.key.1) r (muOf H (.of (name.key.1, E name.key.1) name.key.2) m)).run =
        ([o₁, o₂, P.map (eval 0)], some σ) ∧
      Valid H (name.key.1, E name.key.1) name.key.2 m σ ∧ Strong.Given H E ω s name.root m σ ∧
      (∀ x ∈ P, x.natDegree ≤ c₂.f) ∧ ∀ j ∈ honest c₂, (s.stored j name).isSome ∧
        (j, ((⟨.sign name 0 1, r₃⟩ : Task p), M), Statement.shares (V ++ [.message m, .echoed, .shown o₁, .shown o₂])
          (P.map (eval (c₂.point j)))) ∈ s.said := by
  obtain ⟨d, κ, hκ, hd⟩ := key_coins (H := H) (E := E) gyreGood c₁ r₁ hp₁ (by omega) k
  obtain ⟨Φ, hΦ⟩ := Main.prepares (E k.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := tape_fits (E k.2.2)
  let mu := muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m
  obtain ⟨x, σ, hx⟩ := Online.accepted H (E k.2.2) k.key r₀.d mu (Gyre.Circuit.size_key k).1 (Gyre.Circuit.size_key k).2
  rw [attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Engine.Witness.low) δ
  rw [hr₀] at hτ
  obtain ⟨d', hd'⟩ := realize c₂ hp₃.ok fun y => nth (Φ (fun _ => Engine.Witness.low, δ)).1 (y - 2944)
  obtain ⟨ω, hω, hω'⟩ := two_batches c₁ c₂ (#(honest c₁) + #(honest c₁)) (by omega) (by omega) d d'
  obtain ⟨s₀, root, h₀, n₀, e, rfl, hr, fit, z, -⟩ := hd ω hω
  obtain ⟨s₁, M₁, V₁, h₁, n₁, z'⟩ := h₀.moves gyreGood c₂ r₂ hp₂ hp₃.ok (by omega)
  rw [n₀] at n₁
  set name : Name p := .moved root c₂ r₂ M₁ V₁
  replace e : name.key = (k.2.2, image (E k.2.2) k.key) := e
  have hf := finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  obtain ⟨o₁, o₂, last, hos⟩ := List.length_eq_three.1 (show (openings r₀.d x).length = 3 by
    unfold outcome at hδ
    dsimp only at hδ
    split at hδ
    · rw [← (Prod.mk.inj hδ).1]; rfl
    · cases (Prod.mk.inj hδ).2)
  have opens : (gyre.finish H (E name.key.1) name.key.2 k.material.s1 (δ.ready (E k.2.2) r₀.d)
      (muOf H (.of (name.key.1, E name.key.1) name.key.2) m)).run = ([o₁, o₂, last], some σ) := by
    rw [e, ← hos]; exact hf
  obtain ⟨s, U, y, P, h, eP, low, h0, hd, a', q⟩ := h₁.signs gyreGood r₃ hp₃ (by decide) (by rw [n₁]; show _ + #(honest c₂) ≤ _; omega)
    (o := o') (r := δ.ready (E k.2.2) r₀.d) (by
      rw [n₁]
      refine (congrArg (fun τ => (together true 10 [prepare (E name.key.1) τ]).run)
        (funext fun i : Fin 137077 => (hd' ω ⟨.sign name 0 1, r₃⟩ _ rfl hω' (2944 + 137077 * 0 + i) (lt_of_lt_of_le
          (show _ < 140021 by have := i.2; omega) (hp₃.values _ _))).trans (show nth _ _ = (Φ (fun _ => Engine.Witness.low, δ)).1 i by
            rw [show 2944 + 137077 * 0 + i.val - 2944 = i.val by omega, nth_val]))).trans ?_
      rw [e, together_one _ (by rw [hτ]; exact h10.le), hτ]
      rfl) ho' (funext fun i => (z' i).trans (congrFun z i)) fun key l => set_path H gyreGood rfl _ _ _ m _ key l (congrArg Prod.fst opens)
  refine ⟨ω, s, name, _, _ :: U, _, o₁, o₂, P, σ, h.reached, congrArg Name.com hr, rfl, ⟨fit f₁, f₂⟩,
    h.runs.protects gyreGood h.reached (Name.Fit.root (n := root) (fit f₁)) ?_, ⟨_, _, _, _, rfl⟩, e, eP ▸ opens, ?_, ?_, low,
    fun j hj => ⟨by rw [h.stored j hj]; rfl, (q j hj).1⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) _ _ ⟨⟩
    exact f₂
  · have := Main.signs H E κ (Φ (fun _ => Engine.Witness.low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ hκ
    rw [Gyre.Circuit.Main.generates.2] at this
    rw [e]
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  · set b := whole ω ⟨.sign name 0 1, r₃⟩ (listing name.com s₁.procs.length)
    have k' : Keyed gyre H E ω b.task (honest c₂) s := h.keyed rfl
    have hq := hp₃.ok.2.1.trans hp₃.quorum
    replace opens : (finish H (E name.key.1) name.key.2 k.material.s1 (δ.ready (E k.2.2) r₀.d)
      (muOf H (.of (name.key.1, E name.key.1) name.key.2) m)).run = ([o₁, o₂, last], some σ) := opens
    obtain ⟨j₀, hj₀⟩ : (honest c₂).Nonempty := card_pos.1 (by omega)
    have g1 := (clear_append (Γ := gyre) (H := H) (E := E) (ω := ω) b U [.message m, .echoed]).1
    rw [h0, Engine.spend_none _ _ _ _ _ _ 1 (by simp)] at g1
    replace g1 := g1.trans (congrArg Prod.fst (Engine.spend_settle (Γ := gyre) H _ _ _ 0 1 (some m) [δ.ready (E k.2.2) r₀.d]))
    obtain ⟨f1, f2⟩ := Engine.spend_front gyreGood H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 k.material.s1 0 0 m
      (rs := [δ.ready (E k.2.2) r₀.d]) (by simp)
    replace f1 := (congrArg (·.front.1) g1).trans f1
    replace f2 := (congrArg (·.front.2.2) g1).trans f2
    rw [Engine.Plan.front_map] at f1 f2
    have n1 := congrArg Prod.fst (node_at b gyreGood k' hj₀ (U ++ [.message m, .echoed])).1
    generalize (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed]))).1 = c at f1 f2 n1
    obtain ⟨v, note, c, rfl⟩ : ∃ v n c', c = .show v n c' := by cases c <;> first | exact ⟨_, _, _, rfl⟩ | cases f1
    obtain rfl : note = _ := f2
    have sg := Engine.Progress.set_sig (H := H) (E := E) (Strong.keyOnly name) k.material.s1 [δ.ready (E k.2.2) r₀.d] m
    simp only [Strong.keyOnly, List.map_cons, List.map_nil, opens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.getD_cons_zero, List.getD_cons_succ] at sg
    obtain ⟨no, -⟩ | ⟨i, r, o, σ', hi, e1, e2, e3, e4, e5⟩ := sg
    · simp at no
    obtain rfl : i = 0 := by
      cases i with
      | zero => rfl
      | succ i => cases hi
    obtain rfl : δ.ready (E k.2.2) r₀.d = r := Option.some.inj hi
    rw [opens] at e1
    obtain rfl : σ = σ' := Option.some.inj e1
    obtain rfl : last = o := by simpa using e3
    have val : Strong.value H E ω s b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed]) ++ [.shown o₁, .shown o₂]) = last := by
      have eG : ({a | a ∉ p.C ∧ ∃ n ∈ b.sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some b.sid.2 ∧ y.view.head? =
          (Event.dealt b.D b.h :: (U ++ [Event.message m, Event.echoed]) ++ [Event.shown o₁, Event.shown o₂]).head?} : Finset (Party p)) = honest c₂ := by
        ext j
        rw [mem_filter]
        refine ⟨fun x => ?_, fun hj => ⟨mem_univ _, (mem_honest.1 hj).2, ?_⟩⟩
        · obtain ⟨n, hn, -⟩ := x.2.2; exact listing_some.1 (Option.isSome_iff_exists.2 ⟨n, hn⟩)
        · obtain ⟨n, e, hn, -⟩ := a' j hj; exact ⟨n, e, _, hn, rfl, rfl⟩
      unfold Strong.value
      rw [eG]
      refine List.ext_getElem (by simp [e2]) fun i h₁ h₂ => ?_
      have hi : i < P.length := by rw [← eP, List.length_map] at h₂; exact h₂
      rw [List.getElem_map, List.getElem_range, sum_congr rfl fun j hj => by
        rw [sharesAt, List.cons_append, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
          (node_at b gyreGood k' hj _).1, hd, Plan.map, Plan.sent, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]]
      simp only [← eP, List.getElem_map]
      exact Committee.sum_weight_eval hp₃.ok (fun j hj => (mem_honest.1 hj).1) ((low _ (List.getElem_mem hi)).trans_lt
        (show c₂.f < _ by omega))
    refine ⟨name, 0, 1, r₃, b.M, j₀, .dealt b.D b.h :: (U ++ [.message m, .echoed]), v.map (eval (c₂.point j₀)),
      (List.take (0 + 1) [δ.ready (E k.2.2) r₀.d]).map (fun r => (gyre.pub r, m)), fun o => (c o).map (eval (c₂.point j₀)), o₁, o₂, 0, ?_⟩
    intro sid V'
    have en : (List.take (0 + 1) [δ.ready (E k.2.2) r₀.d]).map (fun r => (gyre.pub r, m)) =
        [(List.ofFn (δ.ready (E k.2.2) r₀.d).d, m)] := one_note _ m
    refine ⟨rfl, ⟨fit f₁, f₂⟩, n1, en ▸ e4, (q j₀ hj₀).2.imp fun n hn => ?_, by rw [en]; rfl, ?_⟩
    · simp only [V', List.cons_append, List.append_assoc, List.nil_append]; exact hn
    rw [show Strong.value H E ω s sid V' = last from val, en]
    exact e5
/-- Witness: at nine parties, under each key, a signature under the moved name is valid and counts as given. -/
theorem given_nine (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw) (m : Bytes) : ∃ (ω : Coins (nine 46674)) (s : State (nine 46674))
    (name : Name (nine 46674)) (σ : Sig), Reached gyre H E ω s ∧ name.com = second ∧ name.root.com = first ∧
    name.key = (k.2.2, image (E k.2.2) k.key) ∧ Valid H (name.key.1, E name.key.1) name.key.2 m σ ∧ Strong.Given H E ω s name.root m σ := by
  obtain ⟨a, b, c, d, e, f⟩ := roomy_nine (n := 46674) (v := 140021) (by omega) (by omega)
  obtain ⟨ω, s, name, -, -, -, -, -, -, σ, h, c₁, c₂, -, -, -, key, -, v, g, -⟩ := signs H E first second _ _ _ a b c d e f k m
  exact ⟨ω, s, name, σ, h, c₂, c₁, key, v, g⟩
end Gyre.Reshare.Witness
