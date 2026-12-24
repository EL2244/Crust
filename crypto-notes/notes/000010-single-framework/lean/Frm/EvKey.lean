import Frm.EvPaillier
import Frm.EvVer
import Frm.EvLatBad
import Frm.EvLatEx
import Frm.StdKeyAt
namespace Frm.Ev
open Skel Skel.Dist Comp Classical Frm.Std Lean.Grind
open Frm.Mod (smul)
variable {Pt Pb In Nm X T O Out HX HY : Type}

section key
variable (once : Bool) (P : Pol Pt) {uY : List HY} (hY : uY ≠ [])
include hY
/-- **The evaluation class, key by key**, with one simulator. -/
theorem Lev.realizes_key (L : Lev X Pb In O Out HX HY) (o0 x0 D) (mk : List Pt → Pb) {k} (hk : L.gen.Supp k) :
    Realizes 0 (ideal (L.prg (Nm := Nm) once o0) P x0 uY (stdSrc (.pure k) L.pub D mk 0))
      (simStd (L.prg once o0) P mk (fun _ => none) 0 L.sim) ((L.alg.at k).res P once uY) :=
  (sim_realizes_key (F := L.alg) P x0 0 hY Rat.le_refl (L.shape once o0) (L.outSim once o0 D mk uY) hk).mono (by simp)
theorem Fev.realizes_key (L : Fev X Pb In T O Out HX HY) (h : L.Back) (o0 x0 D) (mk : List Pt → Pb) {k} (hk : L.gen.Supp k) :
    Realizes 0 (ideal (L.prg (Nm := Nm) once o0) P x0 uY (stdSrc (.pure k) L.pub D mk 0))
      (simStd (L.prg once o0) P mk (fun _ => none) 0 L.sim) ((L.alg.at k).res P once uY) :=
  (sim_realizes_key (F := L.alg) P x0 0 hY Rat.le_refl (L.shape once o0) (L.outSim h once o0 D mk uY) hk).mono (by simp)
/-- Paillier decryption, key by key. -/
theorem pai_realizes_key {gen} (hg : ∀ k, gen.Supp k → PaiKey k) (mk : List Pt → Nat) {k} (hk : gen.Supp k) :
    let L := paillier (HX := HX) (HY := HY) gen
    Realizes 0 (ideal (L.prg (Nm := Nm) once 0) P (0, 0, 0, 0) uY (stdSrc (.pure k) L.pub (fun _ => .pure (0, 0, 0, 0)) mk 0))
      (simStd (L.prg once 0) P mk (fun _ => none) 0 L.sim) ((L.alg.at k).res P once uY) :=
  (paillier gen).realizes_key once P hY (pai_back hg) 0 _ _ mk hk
/-- Noisy evaluation with a sound guard, key by key. -/
theorem Gev.realizes_key (N : Gev X Pb In O Out HX HY) (who o0) (mk : List Pt → Pb) (n : Nat) {ε : Rat} (hε : 0 ≤ ε)
    (h : N.Flood ε) (hs : N.Sound) (x0) {k} (hk : N.gen.Supp k) :
    Realizes (n * ε) (ideal (N.prg who o0) P x0 uY ((N.at k).src mk n)) (simStd (N.prg who o0) P mk some n N.sim)
      ((N.at k).alg.res P true uY) :=
  sim_realizes_key (Γ := N.prg who o0) (F := N.alg) P x0 n hY hε (N.shape who o0) (N.outSim hε h hs who o0 mk uY) hk
end key
/-- The signer of RSA-FDH, key by key. -/
theorem rsa_realizes_key {gen} (enc : Nat × Nat → In → HX) (hg : ∀ k, gen.Supp k → RsaKey k) (once : Bool) (P : Pol Pt)
    (mk : List Pt → Nat × Nat) {uY : List Nat} (hY : uY ≠ []) {k} (hk : gen.Supp k) :
    Realizes 0 (ideal ((rsa gen enc).prg (Nm := Nm) once 0) P (0, 0, 0) uY
        (stdSrc (.pure k) (fdh gen enc).pub (fun _ => .pure (0, 0, 0)) mk 0))
      (simStd ((rsa gen enc).prg once 0) P mk (fun _ => none) 0 (rsaSim enc)) (((fdh gen enc).at k).res P once uY) :=
  (sim_realizes_key (F := fdh gen enc) P _ 0 hY Rat.le_refl ((rsa gen enc).shape once 0) (rsa_sim enc hg once _ mk uY) hk).mono (by simp)

/-- The program that opens the key, beside an algorithm with no output. back inverts the public key. -/
noncomputable def Fev.leak (gen : Dist X) (pub : X → Pb) (x0 : X) : Fev X Pb In Unit X Unit HX HY where
  gen := gen
  pub := pub
  test _ _ := .ret (some ())
  ev _ _ := ()
  opn _ _ k := k
  back p _ _ := if h : ∃ k, gen.Supp k ∧ pub k = p then choose h else x0
/-- **back has to be efficient**: if the public key fixes the key among those that key generation gives, the program that opens the
key meets the condition. -/
theorem Fev.leak_back (gen : Dist X) {pub : X → Pb} (h : ∀ k k', gen.Supp k → gen.Supp k' → pub k = pub k' → k = k') (x0 : X) :
    (Fev.leak (In := In) (HX := HX) (HY := HY) gen pub x0).Back := fun k hk _ _ _ =>
  have e := choose_spec (⟨k, hk, rfl⟩ : ∃ k', gen.Supp k' ∧ pub k' = pub k)
  (dif_pos ⟨k, hk, rfl⟩).trans (h _ _ e.1 hk e.2)

section lin
/-- **The requests of RSA-FDH and of Paillier decryption are linear over the integers**, so the layers for linear maps accept them. -/
theorem rsa_lin (gen) (enc : Nat × Nat → In → HX) (once : Bool) (a : Nm × List Pt) (p m vs) :
    All (fun o => ∀ φ, o = some φ → Lin Int [0] φ) (((rsa gen enc).prg once 0).next a p m vs) :=
  (rsa gen enc).maps (fun p t => ⟨fun u v r => smul_lin (unitAt p.1 t) (u 0).1 (v 0).1 r,
    fun _ _ e => by rw [e 0 (List.mem_singleton.2 rfl)]⟩) once 0 a p m vs
theorem pai_lin (gen) (once : Bool) (a : Nm × List Pt) (p m vs) :
    All (fun o => ∀ φ, o = some φ → Lin Int [0] φ) (((paillier (HX := HX) (HY := HY) gen).prg once 0).next a p m vs) :=
  (paillier gen).maps (fun p t => ⟨fun u v r => smul_lin (unitAt (p * p) t) (u 0).1 (v 0).1 r,
    fun _ _ e => by rw [e 0 (List.mem_singleton.2 rfl)]⟩) once 0 a p m vs
variable {K G G₂ M Pr : Type} [CommRing K] [Mod K G] [Mod K G₂]
/-- The requests of BLS, ElGamal decryption and lattice decryption are linear over the scalar ring K. -/
theorem bls_linear (gen : Dist K) (g₂ : G₂) (enc : G₂ → In → HX) : (Ev.bls (G₁ := G) gen g₂ enc).Linear K :=
  fun _ _ h _ e a b r => by cases e; exact smul_lin h a b r
theorem elgamal_linear (gen : Dist K) (g : G) (valid : G → G × G × Pr → HP HX HY Bool) : (elgamal gen g valid).Linear K :=
  fun _ c => all_bind (all_true _) fun b _ φ e x y r => by
    cases b
    · cases e
    · cases e; exact smul_lin c.1 x y r
theorem inner_lin {l w : Nat} (a : Fin l → K) (s t : Fin (l + w) → K) (r : K) :
    inner a (fun i => s i + r * t i) = inner a s + r * inner a t := by
  unfold inner
  induction List.finRange l with
  | nil => show (0 : K) = 0 + r * 0; grind
  | cons j u ih =>
    show a j * (s _ + r * t _) + Lss.ksum u _ = a j * s _ + Lss.ksum u _ + r * (a j * t _ + Lss.ksum u _); rw [ih]; grind
theorem rows_linear {q t Δ l w k B b : Nat} [NeZero q] [NeZero t] {lo gen} {pub : _ → Pb} {guard : Pb → _ × _ × Pr → HP HX HY Bool} :
    (rows q t Δ l w k B b lo gen pub guard).Linear (Fin q) := fun A s u r => funext fun i => inner_lin (A i) s u r
theorem ring_linear {x : K} {N l w B b : Nat} {lo gen} {pub : _ → Pb} {enc : M → K} {dec} {guard : Pb → _ × _ × Pr → HP HX HY Bool} :
    (ring x N l w B b lo gen pub enc dec guard).Linear K := fun a s u r => inner_lin a s u r
end lin

/-- A Paillier key: n = 15, λ = μ = 4, x = 16. -/
theorem pai_example : PaiKey (16, 15, 4, 4) :=
  ⟨16, 15, 4, 4, rfl, by decide, kills_small (by decide) (by decide), rfl, rfl, by decide⟩
/-- **The value C^λ for an encryption C of 1 decrypts everything**: for λ < n it gives λ, and with an inverse μ of this value
modulo n every ciphertext decrypts. -/
theorem pai_leak_decrypts {n l r μ m s : Nat} (h : 1 < n) (kl : Kills n l) (hl : l < n) (hr : Nat.gcd r n = 1) (hm : m < n)
    (hs : Nat.gcd s n = 1) : let l' := (paiEnc n 1 r ^ l % (n * n) - 1) / n
    l' * μ % n = 1 → paiDec n l' μ (paiEnc n m s) = m := fun e => by
  rw [pai_leak h kl hr, Nat.mod_eq_of_lt hl] at e ⊢
  rw [dec_of h (enc_pow kl hs m), Nat.mul_assoc, ← Nat.mul_mod_mod, e, Nat.mul_one, Nat.mod_eq_of_lt hm]

/-- **The verifier of BLS accepts one value**, the output of the signer, if g₂ ≠ 0. -/
theorem bls_unique {K G₁ G₂ Gt : Type} [CommRing K] [Mod K G₁] [Mod K G₂] [Mod K Gt] (E : Pairing K G₁ G₂ Gt) {g₂ : G₂} (hg : g₂ ≠ 0)
    (enc : G₂ → In → HX) (x : K) (m : In) (σ : G₁) :
    blsVf₂ E g₂ enc (smul x g₂) m (some σ) = .ask (enc (smul x g₂) m) fun h => .ret (decide (σ = smul x h)) :=
  congrArg (Prog.ask _) (funext fun h => congrArg Prog.ret (decide_eq_decide.2
    ⟨fun e => E.inj hg (e.trans (E.move h g₂ x)), fun e => by rw [e, E.move]⟩))

theorem supp_image {α β : Type} (f : α → β) {d : Dist α} {x : α} (h : d.Supp x) : (d.map f).Supp (f x) :=
  have ⟨w, a, b⟩ := h
  ⟨w * 1, List.mem_flatMap.2 ⟨_, a, List.mem_singleton.2 rfl⟩, by rwa [Rat.mul_one]⟩
section lat
variable {S Ct M Pr : Type} (K : Type) [CommRing K] [Mod K O] [Mod K S] (L : Lat S O Ct M Pr Pb HX HY)
/-- **Lattice decryption with a sound guard, key by key.** -/
theorem Lat.realizes_key (who) (P : Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY} (hs : (L.gev K).Sound) (hY : uY ≠ [])
    (o0 x0) {s} (h : L.gen.Supp s) : let N := L.gev K
    Realizes (n * (L.bs.length * (L.b / L.B))) (ideal (N.prg who o0) P x0 uY ((N.at (s, 0)).src mk n))
      (simStd (N.prg who o0) P mk some n N.sim) ((N.at (s, 0)).alg.res P true uY) :=
  (L.gev K).realizes_key P hY who o0 mk n L.err_nn (L.flood K) hs x0 (supp_image (·, 0) h)
end lat

section edge
attribute [local instance] Ring.intCast
variable {q t Δ B b : Nat} [NeZero q] [NeZero t]
/-- The guard of the example for flood_needed is sound, so b / B is also an upper bound there. -/
theorem edge_sound (hq : t * Δ ≤ q) (hr : 2 * b < Δ) : ((edge q t Δ B b Pt HX HY).gev (Fin q)).Sound := fun k c hk v => by
  obtain ⟨s, hs, rfl⟩ := supp_map hk
  obtain ⟨a, c, _⟩ := c
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ c = 0 := _root_.of_decide_eq_true v
  obtain ⟨z, hz, rfl⟩ : ∃ z : Int, z.natAbs ≤ b ∧ s = (z : Fin q) := by
    obtain ⟨_, hs, _⟩ := hs
    simp only [edge, unif, List.map, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨e, -⟩ | ⟨e, -⟩ <;> exact ⟨_, by omega, e⟩
  refine ⟨_, ⟨-z, 0, show (-z).natAbs ≤ b by omega, rfl, rfl⟩, ?_⟩
  show 0 + -1 * (1 * (z : Fin q)) = scale q Δ (round t Δ (0 + -1 * (1 * (z : Fin q)))) + (((-z : Int) : Fin q) * 1 + 0)
  rw [edge_dec hq hr hz, show scale q Δ (0 : Fin t) = 0 from Ring.intCast_zero, Ring.intCast_neg]; grind
/-- **Honest ciphertexts are good, under any guard**: Regev's encryption of μ with at most m samples of error at most η has
an error of size at most m η, and the exact output is μ. -/
theorem regev_good {l k m η : Nat} {lo gen} {Pr : Type} {pub : _ → Pb} {guard : Pb → _ × _ × Pr → HP HX HY Bool}
    (hq : t * Δ ≤ q) (hr : 2 * (m * η) < Δ) (A : Fin m → Fin l → Fin q) {s : Fin (l + m) → Fin q}
    (hs : ∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = z) (I : Fin k → List (Fin m)) (hI : ∀ r, (I r).length ≤ m)
    (μ : Fin k → Fin t) (π : Pr) (o) : let N := (rows q t Δ l m k B (m * η) lo gen pub guard).gev (Fin q)
    let c := (fun r j => Lss.ksum (I r) (A · j), fun r => Lss.ksum (I r) (fun i => inner (A i) s + s (i.natAdd l)) + scale q Δ (μ r), π)
    N.good (s, o) c ∧ N.val c (s, o) = μ := by
  have e : ∀ r, ∃ z : Int, z.natAbs ≤ m * η ∧ Lss.ksum (I r) (fun i => inner (A i) s + s (i.natAdd l)) + scale q Δ (μ r) -
      inner (fun j => Lss.ksum (I r) (A · j)) s = scale q Δ (μ r) + z := fun r => by
    obtain ⟨z, a, b⟩ := ksum_small (I r) hs
    exact ⟨z, Nat.le_trans a (Nat.mul_le_mul_right _ (hI r)), by rw [inner_ksum, ksum_add', ← b]; exact ar_regev _ _ _⟩
  refine ⟨rows_good hq hr fun r => ⟨μ r, e r⟩, funext fun r => ?_⟩
  obtain ⟨z, a, b⟩ := e r
  refine Eq.trans (congrArg (round t Δ) (Eq.trans ?_ b)) (round_scale hq hr _ a)
  show _ + -1 * inner _ s = _
  grind
end edge

end Frm.Ev
