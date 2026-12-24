import Sylvanite.Proof.Math.Cost.StrictIop
import Sylvanite.Proof.Math.Cost.StrictDefs
/-! The first-entry extractor and the two stages for the client proof. -/
open ENNReal
namespace Sylvanite
open Nizk Suite Privacy

namespace Nizk
variable {St Msg Leaf D X : Type} [DecidableEq D] {Λ L : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)}
  (h : ∀ {β : Type} (f : (Σ q, Ans St Msg Leaf D X q) → Option β),
    (∀ e, (f e).isSome → isTree e.1 = true) → Λ.reverse.findSome? f = L.reverse.findSome? f)
include h

theorem digestAt_congr (rt : D) {j} (hj : j < 2 ^ 32) : digestAt Λ rt j = digestAt L rt j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [digestAt, digestAt.eq_def L]
    split_ifs with c
    · rfl
    all_goals
      rw [ih (j / 2) (by omega) (by omega), show firstNode Λ (j / 2) = firstNode L (j / 2) from
        funext fun d => h _ (by
          rintro ⟨(_ | _ | _ | _ | _) | _, d'⟩ <;> simp [isTree]
          intros; omega)]

theorem committedFirst_congr {logN} (rt : D) {i} (hi : 2 ^ logN + i < 2 ^ 32) :
    committedFirst Λ logN rt i = committedFirst L logN rt i := by
  rw [committedFirst, committedFirst, digestAt_congr h rt hi,
    show firstLeaf Λ (2 ^ logN + i) = firstLeaf L (2 ^ logN + i) from funext fun d => h _ (by
      rintro ⟨(_ | _ | _ | _ | _) | _, d'⟩ <;> simp [isTree]
      intros; omega)]

omit h in
theorem extRows_congr {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {η d N : ℕ} (pt : ℕ → F)
    {f f' : ℕ → Option (Nizk.Leaf F ι η)} (e : ∀ i < N, f i = f' i) (Γ) (Cm : Polys F η d) :
    extRows N pt f Γ Cm = extRows N pt f' Γ Cm := by
  classical
  have g : goodSet N pt f Γ Cm = goodSet N pt f' Γ Cm :=
    Finset.filter_congr fun i hi => by rw [e i (Finset.mem_range.1 hi)]
  funext r
  rw [extRows, extRows, g]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => ?_
  have : i ∈ goodSet N pt f' Γ Cm :=
    (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi))
  rw [rowVal, rowVal, e i (Finset.mem_range.1 (Finset.mem_filter.1 this).1)]
end Nizk

namespace Nizk
section
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq D]
  (P : Iop St Wit Coins Msg Part Leaf X)

def preG (n : ℕ) (st : St) (π : Proof Msg Part D) :
    Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) (Option (List X × X)) :=
  if π.msgs.length = n then some <$> preI romOracle st π else .pure none

def walkG (st : St) (π : Proof Msg Part D) :
    Option (List X × X) → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) Bool
  | none => .pure false
  | some w => walkI P romOracle st π w

def verifyG (st : St) (π : Proof Msg Part D) : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) Bool :=
  if π.msgs.length = P.n then P.verify romOracle st π else pure false

theorem walkG_congr (P' : Iop St Wit Coins Msg Part Leaf X) (st : St) (hp : P.pos = P'.pos)
    (hl : P.logN = P'.logN) (hd : P.derive st = P'.derive st) (π : Proof Msg Part D) :
    walkG P st π = walkG P' st π := by
  funext m
  cases m <;> simp only [walkG, walkI, hp, hl, hd]

theorem walkG_comap {St' : Type} (P : Iop St' Wit Coins Msg Part Leaf X) (f g : St → St') (st : St)
    (h : P.derive (f st) = P.derive (g st)) (π : Proof Msg Part D) :
    walkG (P.comap f) st π = walkG (P.comap g) st π :=
  walkG_congr (P.comap f) (P.comap g) st rfl rfl h π

theorem det_preG (n) (st : St) (π : Proof Msg Part D) : (preG (Leaf := Leaf) (X := X) n st π).Det := by
  classical
  unfold preG; split_ifs
  exacts [Comp.Det.map (rel_det.preI st π) _, .pure _]

theorem cost_preG {w : Q St Msg Leaf D → ℕ} {k} (hx : ∀ q, w (.inr q) ≤ k)
    (ha : ∀ i h m, w (.inl (.absorb i h m)) ≤ k) (hi : ∀ s, w (.inl (.init s)) ≤ k)
    (hr : ∀ a b, w (.inl (.root a b)) ≤ k) (n st) (π : Proof Msg Part D) :
    (preG (X := X) n st π).Cost w ((2 * n + 3) * k) := by
  classical
  unfold preG; split_ifs with h
  exacts [h ▸ (cost_preI hx ha hi hr st π).map _, .pure _ _]

variable (dq : DecidableEq (Q St Msg Leaf D)) {Λ L : NLog St Msg Leaf D X} {st : St}
  {π : Proof Msg Part D} {m}

theorem cachedG (h1 : L.evalLog (preG P.n st π) = some m)
    (h2 : L.evalLog (walkG P st π m) = some true) : ∃ b, L.evalLog (verifyG P st π) = some b := by
  unfold preG at h1; unfold verifyG
  split_ifs at h1 ⊢ with h
  · obtain ⟨rest, e⟩ := verify_stages P (romOracle (D := D)) st π
    rw [Comp.map_def, evalLog_bind] at h1
    obtain ⟨w, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    cases h4
    refine ⟨true && rest w, ?_⟩
    rw [e, evalLog_bind, h3]
    change Log.evalLog L (_ >>= _) = _
    rw [evalLog_bind]
    exact Option.bind_eq_some_iff.2 ⟨true, h2, rfl⟩
  · exact ⟨_, rfl⟩

theorem chalG (hn : 0 < P.n) (hS : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN)
    (hv : L.evalLog (verifyG P st π) = some true) : ∃ h₀ h₁ x, L.get (.inl (.init st)) = some h₀ ∧
      L.get (.inl (.root h₀ π.rt)) = some h₁ ∧ L.get (.inr (.chal 0 h₁)) = some x ∧
      (loggedChallenges L st π).take 1 = [x] := by
  unfold verifyG at hv
  split_ifs at hv with h
  swap
  · cases hv
  rw [evalLog_verify] at hv
  obtain ⟨h₀, h₁, h', xs, -, -, e0, e1, e2, -⟩ :=
    verify_opened P (H := hashes L) (Xt := streams L) hS hv
  have hx : loggedChallenges L st π = xs := by simp [loggedChallenges, e0, e1, e2]
  have pre : ∀ (ms : List Msg) hh ys (o : D × List X),
      Iop.replay (m := Option) ⟨hashes L, streams L⟩ hh ys ms = some o → ys <+: o.2 := by
    intro ms
    induction ms with
    | nil => rintro hh ys _ ⟨⟩; exact List.prefix_refl _
    | cons a ms ih =>
      intro hh ys o e
      simp only [Iop.replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨x, -, _, -, e⟩ := e
      exact (List.prefix_append _ _).trans (ih _ _ _ e)
  obtain ⟨a, ms, em⟩ := List.exists_cons_of_length_pos (h ▸ hn)
  rw [em] at e2
  simp only [Iop.replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e2
  obtain ⟨x, e3, _, -, e⟩ := e2
  obtain ⟨t, e4⟩ := pre _ _ _ _ e
  exact ⟨h₀, h₁, x, e0, e1, e3, by rw [hx, ← show _ = xs from e4]; rfl⟩

theorem missG [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] {l g : ℕ}
    (hp : PosOk P.grind P.pos P.logN l g) (hN : P.logN < 32)
    (hk : ∀ q, Λ.get q = if isTree q then L.get q else none)
    (h1 : L.evalLog (preG P.n st π) = some m) (h2 : Λ.evalLog (walkG P st π m) ≠ some true) :
    Pr ((verifyG P st π).run (ro (unif (Ans St Msg Leaf D X))) L) (·.1 = true)
      ≤ (l * (P.logN + 1) * (2 * Λ.length + 1) : ℕ) / (Fintype.card D : ℝ≥0∞) := by
  unfold preG at h1; unfold verifyG
  split_ifs at h1 ⊢ with h
  · rw [Comp.map_def, evalLog_bind] at h1
    obtain ⟨w, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    cases h4
    exact miss_le P hp hN hk h3 h2
  · rw [pr_eq_zero (by simp)]
    exact zero_le
end

section
variable {St Ctx Tab Coins Msg Part Leaf X Wit Mask : Type} [Fintype X] [Nonempty X]
  {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {D : Type} [Fintype D] [Inhabited D]
  [DecidableEq D] [Fintype Coins] [Nonempty Coins] {tab : St → Ctx → Wit → Mask → Tab}
  {Rel : St × Ctx → Tab → Prop} {l g : ℕ}

theorem Iop.toSys_extracts_first {ε a εm} (r : Rbr P Rel ε a)
    (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    {wit : St → Ctx → Tab → Wit} {RelW : St → Ctx → Wit → Prop}
    (hw : ∀ st ctx W, Rel (st, ctx) W → RelW st ctx (wit st ctx W)) :
    (P.toSys D tab).Extracts RelW (fun L st ctx π => wit st ctx (r.ext (st, ctx)
        (committedFirst L P.logN π.rt) π.msgs
        (@loggedChallenges _ _ _ _ _ _ (P.toSys D tab).decQ L st π)))
      fun T => T * εm + 3 * T ^ 2 / (Fintype.card D : ℝ≥0∞) := by
  intro ctx α c T hc
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  refine le_trans (Privacy.Pr_mono _ fun o _ ⟨L, hL, st, π, hv, hr⟩ => ⟨L, hL, st, π, ?_, ?_⟩)
    (sound_first (r.comap fun s => (s, ctx s)) hp hε hq hc)
  · by_cases h : π.msgs.length = P.n
    · exact (congrArg (Log.evalLog L) (if_pos h)).symm.trans hv
    · cases (congrArg (Log.evalLog L) (if_neg h)).symm.trans hv
  · exact fun h => hr (hw _ _ _ h)
end
end Nizk

theorem Nizk.TailA.walkG_ctx {F K St Ctx X D : Type} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] [DecidableEq K] [Inhabited X] [DecidableEq D] {m k l η e nz : ℕ}
    (T : TailA F K (St × Ctx) X m k l η e nz) (a b : Ctx) (st : St) (π : Proof _ _ D) :
    walkG (T.iop.comap (·, a)) st π = walkG (T.iop.comap (·, b)) st π :=
  walkG_comap T.iop (·, a) (·, b) st rfl π

namespace Nizk.ClientCfg
variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  {H : Hashes P}

open Classical in
/-- Extraction: `εm` bounds the errors of the degree test (threshold `a`), the projections, the
sumcheck and the queries. -/
theorem Ok.extracts_first (ok : c.Ok) {lam a} (hn : c.Norms lam) (ha : c.k + c.l ≤ a) {εm : ℝ≥0∞}
    (h₀ : epsDeg (2 ^ c.logN) (c.k + c.l) a P.q c.η ≤ εm) (h₁ : ((2 : ℝ≥0∞) ^ lam)⁻¹ ≤ εm)
    (h₂ : 2 / (Fintype.card K : ℝ≥0∞) ≤ εm) (h₃ : epsQuery (2 ^ c.logN) c.l a c.g ≤ εm) :
    (c.sys H).Extracts (fun st K w => w.Short K st.h st.ct) c.extFirst
      fun T => T * εm + 3 * T ^ 2 / 2 ^ num(digestBits) := by
  rw [← card_digest]
  refine Iop.toSys_extracts_first (P := (c.tail H).iop) (TailA.rbr _ ok.wf (ok.sound hn) ha)
    (ok.wf (H := H)).pos (fun i _ => ?_) h₃ (wit := fun _ _ W => Client.toWit (c.read W))
    fun _ _ _ h => h
  rcases i with _ | _ | _ | i
  · rw [TailA.eps, ZMod.card]; exact h₀
  · exact h₁
  · refine le_trans ?_ h₂
    rw [TailA.eps, ← one_div]; gcongr; norm_num
  · exact h₂

theorem Ok.extracts_first_num {lam a zk ψ} (ok : c.Ok) (hn : c.Norms lam)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk) :
    (c.sys H).Extracts (fun st K w => w.Short K st.h st.ct) c.extFirst
      fun T => T * ((2 : ℝ≥0∞) ^ lam)⁻¹ + 3 * T ^ 2 / 2 ^ num(digestBits) :=
  ok.extracts_first hn h.thr h.epsDeg_le le_rfl
    (by rw [NumA.card_K c.basis]; simpa using div_le_inv_of_nat h.ext) h.epsQuery_le

end Nizk.ClientCfg

namespace Consts
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} (k : KeyCfg P)

omit [Fintype K] in
open Classical in
theorem walk_key (K' : P.FullKey) (st) (π : Proof _ _ Digest) :
    walkG ((c.tail C.hashes).iop.comap (·, ⟨⟨0, 0, 0⟩, 0⟩)) st π =
      walkG ((c.tail C.hashes).iop.comap (·, K')) st π :=
  TailA.walkG_ctx _ _ _ st π

open Classical in
noncomputable def staged (ok : c.Ok) (hN : c.logN < 32) :
    Cost.Staged (C.extractor c k) c.extFirst (2 * (c.μ + 3) + 3)
      fun n => (c.l * (c.logN + 1) * (2 * n + 1) : ℕ) / 2 ^ num(digestBits) where
  M := Option (List (Raw c.B) × Raw c.B)
  pre st π := preG (c.μ + 3) st π
  walk st π := walkG ((c.tail C.hashes).iop.comap (·, ⟨⟨0, 0, 0⟩, 0⟩)) st π
  mono a b h := by dsimp only; gcongr
  det st π := det_preG ..
  cost st π := (cost_preG (k := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ => le_rfl) _ st π).mono (by omega)
  free st π := cost_preG (k := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ => le_rfl) _ st π
  cached L st K' π m h1 h2 :=
    cachedG ((c.tail C.hashes).iop.comap (·, K')) (c.sys C.hashes).decQ h1
      (walk_key C K' st π ▸ h2)
  ext_eq Λ L st K' π hk hv := by
    obtain ⟨h₀, h₁, x, e0, e1, e3, e4⟩ := chalG ((c.tail C.hashes).iop.comap (·, K'))
      (c.sys C.hashes).decQ (Nat.succ_pos _)
      (fun x S e => ((ok.wf (H := C.hashes)).pos.shape x S e).2.2) hv
    refine Option.bind_eq_some_iff.2 ⟨h₀, e0, Option.bind_eq_some_iff.2 ⟨h₁, e1,
      Option.bind_eq_some_iff.2 ⟨x, e3, congrArg (fun W => some (Client.toWit (c.read W))) ?_⟩⟩⟩
    funext i j
    have hΓ := (congrArg (c.tail C.hashes).chalΓ e4).symm.trans (TailA.chalΓ_take _ _ one_pos)
    have hf := fun Γ Cm => extRows_congr (N := 2 ^ c.logN) (d := c.k + c.l) (c.tail C.hashes).pt
      (fun i hi => committedFirst_congr (logN := c.logN) hk.first π.rt (i := i) (by
        have : 2 ^ (c.logN + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hN
        omega)) Γ Cm
    unfold TailA.extW TailA.extP
    rw [hΓ]
    exact congrArg (fun p => Polynomial.coeff (p (.inl (.inl i))) j) (hf _ _)
  miss Λ L st K' π m hk h1 h2 := by
    have := missG ((c.tail C.hashes).iop.comap (·, K')) (c.sys C.hashes).decQ
      (ok.wf (H := C.hashes)).pos hN hk.get h1 (walk_key C K' st π ▸ h2)
    rw [ClientCfg.card_digest] at this
    exact this

end Consts
end Sylvanite
