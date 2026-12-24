import Gyre.Records.Witness.Move
import Gyre.Engine.Witness.Armed
/-! # The holders of a key sign -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party View Event Plan gyre gyreGood together Valid muOf prepareAll readyIn spend)
open Gyre.Engine.Witness (Path tape_fits together_one set_path)
open Gyre.Reshare (Committee program)
open Gyre.Reshare.Witness (honest)
variable {p : Setup} {π : Primitives} {w : Scene p π} {H : Bytes → Out} {E : Rho → Mat}

/-- The key whose coefficients are all 0, with the seed 0. -/
def plainKey : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
/-- A tape on which key generation gives this key. -/
theorem key_tape : ∃ (τ : ℕ → Fq) (o : List (List Fq)), (keyPrepare fun i => τ (2944 + i)).run = (o, some plainKey.material) ∧
    (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10 := by
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  have hκ := hΨ (fun _ => Engine.Witness.low) plainKey
  rw [hk₀] at hκ
  refine ⟨fun y => nth (Ψ (fun _ => Engine.Witness.low, plainKey)).1 (y - 2944), o, Eq.trans ?_ hκ, ho⟩
  exact congrArg (fun κ => (keyPrepare κ).run) (funext fun i => by simp only [Nat.add_sub_cancel_left, nth_val])
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
/-- A tape on which one attempt is prepared that the message `m` makes an accepted one. -/
theorem sign_tape (H : Bytes → Out) (E : Rho → Mat) (m : Bytes) : let ρ := plainKey.2.2; let t := image (E ρ) plainKey.key
    ∃ (τ : Fin 137077 → Fq) (o : List (List Fq)) (r : Ready Fq) (o₁ o₂ o₃ : List Fq) (σ : Sig), (prepare (E ρ) τ).run = (o, some r) ∧
      (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10 ∧
      (gyre.finish H (E ρ) t plainKey.material.s1 r (muOf H (.of (ρ, E ρ) t) m)).run = ([o₁, o₂, o₃], some σ) ∧ Valid H (ρ, E ρ) t m σ := by
  intro ρ t
  obtain ⟨τ, o, hκ, -⟩ := key_tape
  obtain ⟨Φ, hΦ⟩ := Main.prepares (E ρ)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := tape_fits (E ρ)
  obtain ⟨x, σ, hx⟩ := Online.accepted H (E ρ) plainKey.key r₀.d (muOf H (.of (ρ, E ρ) t) m) (by simp [plainKey, KeyDraw.key, Common.size])
    (by simp [plainKey, KeyDraw.key, Common.size])
  rw [attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Engine.Witness.low) δ
  rw [hr₀] at hτ
  have hf := finish_run H (E ρ) plainKey.key r₀.d (muOf H (.of (ρ, E ρ) t) m) δ
  rw [hδ] at hf
  obtain ⟨o₁, o₂, last, hos⟩ := List.length_eq_three.1 (show (openings r₀.d x).length = 3 by
    unfold outcome at hδ
    dsimp only at hδ
    split at hδ
    · rw [← (Prod.mk.inj hδ).1]; rfl
    · cases (Prod.mk.inj hδ).2)
  refine ⟨_, o', _, o₁, o₂, last, σ, hτ, ho', h10.le, by rw [← hos]; exact hf, ?_⟩
  have := Main.signs H E _ (Φ (fun _ => Engine.Witness.low, δ)).1 _ (δ.ready (E ρ) r₀.d) m σ (congrArg Prod.snd hκ)
  rw [Main.generates.2] at this
  exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
/-- The honest holders prepare and check one attempt, open its view on the message, and send their shares of its last vector. -/
theorem Holds.signs {c : Cfg w gyre H E} {name K} (h : Holds c name K) (r : ℕ) {X} (q : Quorum name.record.com X)
    (room : Room name.record.com r 140021) (hl : c.s.procs.length + #(honest name.record.com) ≤ p.procs) {J τ}
    (hJ : J (.sign name 0 1 r)) (tapes : Tapes w J name.record.com fun y => nth τ (y - 2944)) {o rd s1 m o₁ o₂ o₃ σ}
    (hτ : (prepare (E name.bare.key.1) τ).run = (o, some rd)) (ho : (o.map List.length).sum ≤ 16 ^ 6) (h10 : o.length ≤ 10)
    (hs1 : (fun i => (K i).eval 0) = s1) (opens : (gyre.finish H (E name.bare.key.1) name.bare.key.2 s1 rd
      (muOf H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m)).run = ([o₁, o₂, o₃], some σ)) :
    ∃ c' D heads U, ∃ P : List Fq[X], After (66 * #(honest name.record.com)) {.sign name 0 1 r} c c' ∧ c'.s.seeds = c.s.seeds ∧
      P.map (eval 0) = o₃ ∧ (∀ x ∈ P, x.natDegree ≤ name.record.com.f) ∧ ∀ j ∈ honest name.record.com, ∃ n o x,
        (.release n, o) ∈ c'.log ∧ o.values = P.map (eval (name.record.com.point j)) ∧ c'.s.procs[n]? = some x ∧ x.party = j ∧
        x.job = .sign name 0 1 r ∧ x.members.map (·.1) = some (listing name.record.com c.s.procs.length X) ∧
        .shares ⟨D, heads, U ++ [.message m, .echoed, .shown o₁, .shown o₂]⟩ o.values ∈ x.said := by
  obtain ⟨slot, c₀, a₀, ok, s₀, -, -, at₀⟩ := begin c (.sign name 0 1 r) q K h.seeded h.listed nofun hl
    fun n hn i hi => by cases hn; rw [h.stored i hi]; rfl
  set B := whole (.sign name 0 1 r) c.s X slot K
  have kk : B.Keyed c₀.s := (h.keyed rfl X slot).mono a₀
  obtain ⟨ht, hg⟩ := tapes B _ hJ rfl rfl ok
  have hs : 140021 ≤ Reshare.size (B.job.task, B.M) B.D := Room.size (job := .sign name 0 1 r) room ⟨_, rfl⟩
  have hall : (prepareAll gyre (E name.bare.key.1) 1 fun x => (B.tape w x).eval 0).run = (o, [.ret (some rd)]) := by
    refine (congrArg (fun τ => (together true 10 [prepare (E name.bare.key.1) τ]).run) (funext fun i : Fin 137077 =>
      (ht (2944 + 137077 * 0 + i) (lt_of_lt_of_le (show _ < 140021 by have := i.2; omega) (hs.trans_eq (size_eq B)))).trans
        (show nth _ _ = τ i by rw [show 2944 + 137077 * 0 + i.val - 2944 = i.val by omega, nth_val]))).trans ?_
    rw [together_one _ (by rw [hτ]; exact h10), hτ]
    rfl
  have hB : min 1 ((Reshare.size (B.job.task, B.M) B.D - 2944) / gyre.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 137077 ≤ _ by omega))
  obtain ⟨c₁, U, sd₁, y₁, -, h1, h2⟩ := to_lock gyreGood hg ok kk at₀ (d := prepareAll gyre (E name.bare.key.1) 1 fun x => (B.tape w x).eval 0)
    (rest := fun left => spend gyre H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ Reshare.size (B.job.task, B.M) B.D by omega)).trans ?_
      rw [hB, Engine.sign_eq, ← hs1]) (by rw [hall]; exact ho) (by rw [hall]; exact h10)
  rw [hall] at h1
  replace h1 : (B.plan w gyre H E U).1.map (eval 0) =
    spend gyre H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 0 2 none [rd] := h1
  obtain ⟨pth, y, f⟩ := set_path (p := p) H gyreGood rfl (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 m rd
    (o₁ := o₁) (o₂ := o₂) (o₃ := o₃) False (B.plan w gyre H E U).2 (congrArg Prod.fst opens)
  rw [← h1] at pth f
  have e1 := (plan_append (w := w) (Γ := gyre) (H := H) (E := E) (B := B) U [.message m, .echoed, .shown o₁, .shown o₂]).1.trans f
  have low := plan_low (w := w) (H := H) (E := E) gyreGood kk (U ++ [.message m, .echoed, .shown o₁, .shown o₂])
  generalize hd : (B.plan w gyre H E (U ++ [.message m, .echoed, .shown o₁, .shown o₂])).1 = d at e1 low
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases e1
  obtain ⟨c₂, sd₂, y₂, -⟩ := follow gyreGood hg _ (ok.mono y₁.after.book) (kk.mono y₁.after) y₁.here pth (by simp) (by simp)
  have y := y₁.trans y₂
  obtain ⟨c₃, y₃, -, q₃⟩ := group (fun _ => rfl) (fun j => .release (B.num j)) nofun (fun _ => [])
    (fun j o _ _ => o.values = P.map (eval (B.job.com.point j))) (fun _ _ _ _ _ _ z => z) y₂.here fun j hj _ c' x _ e =>
      step_tell e (place_is gyreGood kk (y.after.trans x) hj hd _) (fun i => P.map (eval (B.job.com.point i))) rfl nofun
  refine ⟨c₃, B.D, B.heads w, U, P, (a₀.trans (y.trans y₃).after).mono
    (by change 3 * #B.D + (2 * #B.D * 27 + 2 * #B.D * 4 + #B.D) ≤ 66 * #B.D; omega), (y.trans y₃).seeds.trans s₀, (Plan.tell.inj e1).1, low.1,
    fun j hj => ?_⟩
  obtain ⟨o, lg, e⟩ := q₃ j hj
  exact ⟨_, o, _, lg, e, y₃.here j hj, rfl, rfl, rfl, e ▸ List.mem_cons_self⟩
end Gyre.Records.Witness
