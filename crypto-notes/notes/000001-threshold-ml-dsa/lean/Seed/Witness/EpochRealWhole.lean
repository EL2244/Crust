import Seed.Witness.EpochRealPlays
import Seed.Witness.PhaseDigests
import Seed.Proof.EpochGone
/-! # A batch with signed posts, a final root of keys and the challenge -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.KeysSim
open Seed.Epoch.Frame (Only)
open Seed.Phase (Step Scene Post Inbox Member)
open Seed.Phase.Host (give Board rank)
open Seed.Session.Real (expand)
open Seed.Phase Seed.Phase.Real in
theorem live_at {F : Type} [Field F] {K G Col I V Dg Tl Root Bs EK Ct Hs Sd Cn DK : Type} {k f : ℕ} [Fintype Bs]
    [Fintype EK] [Fintype Ct] [Fintype F] [Fintype Col] [Fintype I] [Fintype Hs] [Nonempty Hs] [Nonempty Ct] [Fintype V]
    [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
    [Nonempty Cn] {kem : Kem Sd Cn EK DK Ct K} {c : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
    {a A H : Finset F} {T tl} (hm : Phase.Moves kem ⟨c, a, 0, A⟩) (lo : Low f tl)
    (hh : ∀ i ∈ c.base.committee \ a, i ∈ H ∧ T i = tl i) (y : Secrets F Bs Sd Cn EK f × Dealt c × Hashes c Hs) :
    (dHost (w := ⟨c, a, T, H⟩) kem y.1 y.2.1 y.2.2).Live tl :=
  have l := Phase.live_digests (w := ⟨c, a, tl, A⟩)
    ⟨hm.timely, hm.sizes, hm.streamed, hm.kem, hm.digits, hm.cols, lo, hm.tails.2⟩ y
  ⟨l.timely, l.sizes, l.me, l.seeds, l.streamed, l.kem, l.digits, l.cols,
    ⟨lo, fun i hi => (if_pos (hh i hi).1).trans (congrArg some (hh i hi).2)⟩, l.parses⟩
variable {w : Seed.EpochReal.World} {seeds : Bool} {ψ : w.Pr → w.Ss} {d : w.SeedDraws} {e : w.KeysDraws}
  {proc : Zp → w.Pr} {s : w.S} {N B : ℕ} {ε η : ℝ} {σ : w.State} {u : w.R} {j : Zp} (s₀ : w.Sg) (c₀ : w.Rn)

def stage (x : Zp → Inbox Zp w.τ) (g : Zp → w.Sg) : List Zp → Board Zp w.τ → (Zp → w.Sg) →
    (Board Zp w.τ → (Zp → w.Sg) → w.Adversary) → w.Adversary
  | [], Bd, Sn, k => k Bd Sn
  | j :: L, Bd, Sn, k => .ask (.round j (x j) (fun _ _ => g) c₀) fun r =>
      stage x g L (Function.update Bd j (Option.join r.1)) (Function.update Sn j (r.2.getD s₀)) k
/-- The parties of A take the signed posts of each step in turn. -/
def chain (A : Finset Zp) : List Step → Board Zp w.τ → (Zp → w.Sg) → (Board Zp w.τ → (Zp → w.Sg) → w.Adversary) →
    w.Adversary
  | [], Bd, Sn, k => k Bd Sn
  | t :: ts, Bd, Sn, k => stage s₀ c₀ (give t Bd) Sn A.toList (fun _ => none) Sn fun Bd' Sn' => chain A ts Bd' Sn' k
variable (ψ d proc s) in
def sigFor (j : Zp) (y : Post Zp w.τ) : w.Sg := match y.2.1 with
  | .show t => (w.sig true).sign ((w.sig true).keygen ((expand d).2 (.inr (w.p.party s j)))).2
      (.inl (w.hash (.inr (s, j, t)))) c₀
  | _ => w.key.sign (w.key.keygen (ψ (proc j))).2 (j, y.1, y.2.1) c₀

variable {s₀ c₀} {θ : Left w.R}
theorem round_whole {x : Inbox Zp w.τ} {g : Zp → w.Sg} {y Ks n} (hn : σ.2.named = some (θ, u))
    (hj : j ∈ w.p.committee s) (h1 : ∀ t i a, x.1 t i = some a → i ∈ w.p.committee s ∧
      w.key.verify (phaseKeys ψ (proc i)) (i, a.1, a.2.1) (g i)) (h2 : x.2 = fun _ _ => none)
    (h3 : act (KeysOpen.hostAt w.kem e.1 θ) σ.2.keys (.round j x) = (some (some y), Ks)) :
    ∃ xs, whole seeds (phaseKeys ψ) ψ d e (.round j x (fun _ _ => g) c₀) ((some (runAt d proc s), n), σ) =
      ((some (some y), some (sigFor ψ d proc s c₀ j y)), (some (runAt d proc s), n), xs, { σ.2 with keys := Ks }) := by
  obtain ⟨a, b⟩ := ends_gather (h := inside seeds (phaseKeys ψ) ψ d e) (I := fun t => t.2 = σ.2)
    (T := parties (runAt d proc s)) (v := fun i => some (phaseKeys ψ (proc i))) none
    (g := fun i => match (runAt d proc s).2 i with
      | some (_, .inl π) => (fun v : w.VK × w.VK => some v.2) <$> ask (.seed (.signed (.verifyKey (.inl π))))
      | some (_, .inr v) => pure (some v.2) | none => pure none) (fun i hi t c => by
      rw [show (runAt d proc s).2 i = some ((fr d).keys (proc i)) from if_pos hi]
      exact ⟨rfl, c⟩) σ rfl
  change ∀ i ∈ _, (ends _ (listed _) σ).1 i = _ at a
  change (ends _ (listed _) σ).2.2 = _ at b
  generalize e1 : ends (inside seeds (phaseKeys ψ) ψ d e) (listed (runAt d proc s)) σ = o at a b
  have v : verified o.1 x (fun _ _ => g) = x := by
    refine Prod.ext (funext₂ fun t i => ?_) (by rw [verified, h2]; rfl)
    rcases c : x.1 t i with _ | z
    · simp [verified, c]
    · simp only [verified, c]
      exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true ⟨_, a i (h1 t i z c).1, (h1 t i z c).2⟩⟩
  have e2 : ends (inside seeds (phaseKeys ψ) ψ d e) (ask (.keys (.act (.round j x)))) o.2 =
      (some (some (some y)), o.2.1, { σ.2 with keys := Ks }) := by
    simp only [ask, ends_call, inside, World.host, b, hn, h3]
  have e3 : ((runAt d proc s).2 j).bind (·.2.getLeft?) = some (proc j) := by
    rw [show (runAt d proc s).2 j = some ((fr d).keys (proc j)) from if_pos hj]; rfl
  simp only [whole, joined, front]
  rw [ends_bind, e1, v, ends_bind, e2, ends_bind]
  simp only [Option.join_some, Option.map_some, Option.getD_some, signPost, sigFor, e3]
  obtain ⟨c, y, z⟩ := y
  cases y <;> exact ⟨_, rfl⟩

variable {g : Phase.Host Zp w.τ} {tl : Tails w.R}
/-- Nobody is corrupt, left out or has erased, the phase has not stopped, and no root is final. -/
def Calm (Ks : Scene Zp w.τ) : Prop := Ks.corrupt = ∅ ∧ Ks.wiped = ∅ ∧ Ks.exposed = ∅ ∧ Ks.secret ≠ some none ∧
  (∀ j, (Ks.mem j).out = ∅) ∧ Ks.fixed = []
theorem act_round {Ks : Scene Zp w.τ} {t Bd M y} (hc : Calm Ks) (hj : j ∈ g.act)
    (h1 : ∀ i y, Bd i = some y → y.2.1.step = t ∧ g.parses y.2.1) (h2 : M.out = ∅)
    (h3 : Phase.round g.plan (g.tablesOf (Ks.mem j) (give t Bd j)) (g.env j) (Ks.mem j) (give t Bd j) = some (M, y)) :
    ∃ Ks', act g Ks (.round j (give t Bd j)) = (some y, Ks') ∧ Calm Ks' ∧ Ks'.mem = Function.update Ks.mem j M ∧
      (Ks.secret ≠ none ∨ M.went → Ks'.secret ≠ none) := by
  have f : g.filtered { Ks with exposed := univ } (give t Bd j) = give t Bd j := by
    refine Prod.ext (funext₂ fun t' i => ?_) rfl
    simp only [Phase.Host.filtered, give]
    split_ifs with c
    · subst c
      rcases c : Bd i with _ | z
      · rfl
      · exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (p := g.Counts _ z.1 t' i z.2.1)
          ⟨(h1 i z c).1, (h1 i z c).2, .inl (mem_univ _)⟩⟩
    · rfl
  have o : g.out { Ks with exposed := univ } j (give t Bd j) = some (M, y) := by
    rw [Phase.Host.out, if_pos ⟨hj, by simp [hc.1], .inl (by simp [hc.2.1])⟩, f, h3]
  simp only [act, if_neg hc.2.2.2.1, o]
  refine ⟨_, rfl, ⟨hc.1, hc.2.1, hc.2.2.1, ?_, fun i => ?_, hc.2.2.2.2.2⟩, by congr, fun a => ?_⟩
  · dsimp only
    split_ifs with a b
    · simp [h2, hc.2.2.1] at b
    · nofun
    · exact hc.2.2.2.1
  · by_cases c : i = j
    · simp [c, h2]
    · simpa [c] using hc.2.2.2.2.1 i
  · dsimp only
    split_ifs with b
    · nofun
    · nofun
    · exact fun c => a.elim (· c) fun m => b ⟨m, c⟩

variable (hg : g = KeysOpen.hostAt w.kem e.1 θ) (ha : g.act = w.p.committee s)
include hg ha
theorem stage_runs {t Bd Sn n} (E : Zp → Member Zp w.τ → Prop) (O : Zp → Post Zp w.τ)
    (h1 : ∀ i y, Bd i = some y → y.2.1.step = t ∧ g.parses y.2.1 ∧ i ∈ g.act ∧
      w.key.verify (phaseKeys ψ (proc i)) (i, y.1, y.2.1) (Sn i)) (L : List Zp) (σ : w.State) (hn : L.Nodup)
    (h2 : σ.2.named = some (θ, u)) (hc : Calm σ.2.keys) (h3 : ∀ j ∈ L, j ∈ g.act ∧ ∃ M, Phase.round g.plan
      (g.tablesOf (σ.2.keys.mem j) (give t Bd j)) (g.env j) (σ.2.keys.mem j) (give t Bd j) = some (M, some (O j)) ∧
        M.out = ∅ ∧ E j M) : ∃ σ' : w.State, σ'.2.named = some (θ, u) ∧ σ'.2.held = σ.2.held ∧ Calm σ'.2.keys ∧
      (∀ j ∉ L, σ'.2.keys.mem j = σ.2.keys.mem j) ∧ (σ.2.keys.secret ≠ none → σ'.2.keys.secret ≠ none) ∧
      (∀ j ∈ L, E j (σ'.2.keys.mem j) ∧ ((σ'.2.keys.mem j).went → σ'.2.keys.secret ≠ none)) ∧ ∀ Bd' Sn' k o,
        Runs (whole seeds (phaseKeys ψ) ψ d e) (k (fun i => if i ∈ L then some (O i) else Bd' i)
          fun i => if i ∈ L then sigFor ψ d proc s c₀ i (O i) else Sn' i) ((some (runAt d proc s), n), σ') o →
        Runs (whole seeds (phaseKeys ψ) ψ d e) (stage s₀ c₀ (give t Bd) Sn L Bd' Sn' k)
          ((some (runAt d proc s), n), σ) o := by
  induction L generalizing σ with
  | nil => exact ⟨σ, h2, rfl, hc, fun _ _ => rfl, id, nofun, fun _ _ _ _ a => by simpa [stage] using a⟩
  | cons j L ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨a1, M, a2, a3, a4⟩ := h3 j List.mem_cons_self
    obtain ⟨Ks, b1, b2, b3, b4⟩ := act_round hc a1 (fun i y c => ⟨(h1 i y c).1, (h1 i y c).2.1⟩) a3 a2
    obtain ⟨xs, c1⟩ := round_whole (seeds := seeds) (ψ := ψ) (d := d) (proc := proc) (c₀ := c₀) (g := Sn) (n := n) h2
      (ha ▸ a1) (fun t' i a c => by
        simp only [give] at c
        split_ifs at c
        obtain ⟨y, c', rfl⟩ := Option.map_eq_some_iff.1 c
        exact ⟨ha ▸ (h1 i y c').2.2.1, (h1 i y c').2.2.2⟩) rfl (hg ▸ b1)
    have hm : ∀ i ≠ j, Ks.mem i = σ.2.keys.mem i := fun i a => by rw [b3, Function.update_of_ne a]
    obtain ⟨σ', d1, d2, d3, d4, d5, d6, run⟩ := ih (xs, { σ.2 with keys := Ks }) hn h2 b2 fun i hi => by
      have := h3 i (List.mem_cons_of_mem _ hi)
      rwa [← hm i fun a => hj (a ▸ hi)] at this
    refine ⟨σ', d1, d2, d3, fun i hi => (d4 i fun a => hi (List.mem_cons_of_mem _ a)).trans
      (hm i fun a => hi (a ▸ List.mem_cons_self)), fun a => d5 (b4 (.inl a)), fun i hi => ?_,
      fun Bd' Sn' k o a => Runs.ask ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · have : σ'.2.keys.mem i = M := (d4 i hj).trans (by rw [b3, Function.update_self])
        exact this ▸ ⟨a4, fun a => d5 (b4 (.inr a))⟩
      · exact d6 i hi
    · rw [c1]
      refine run _ _ k o ?_
      convert a using 2 <;> funext i <;> by_cases b : i ∈ L <;> by_cases c : i = j <;> simp [b, c]
omit hg ha in
variable (g θ u) in
/-- All active parties have made their posts of the step t. -/
def Stand (t : Step) (σ : w.State) : Prop := σ.2.named = some (θ, u) ∧ σ.2.held = none ∧ Calm σ.2.keys ∧
  (∀ j ∈ g.act, g.Has t j (σ.2.keys.mem j)) ∧ (7 ≤ rank t → σ.2.keys.secret ≠ none)
variable (hl : g.Live tl) (h0 : g.first = ∅)
  (ok : ∀ a m c, w.key.verify (w.key.keygen a).1 m (w.key.sign (w.key.keygen a).2 m c))
include hl h0 ok
theorem step_runs {t t' : Step} (ht : rank t' = rank t + 1) (h10 : t' ≠ .reveal) {Sn n} (st : Stand u θ g t σ)
    (hS : ∀ i ∈ g.act, Sn i = sigFor ψ d proc s c₀ i (g.posts tl t i)) : ∃ σ' Sn', Stand u θ g t' σ' ∧
      (∀ i ∈ g.act, Sn' i = sigFor ψ d proc s c₀ i (g.posts tl t' i)) ∧ ∀ ts k o,
        Runs (whole seeds (phaseKeys ψ) ψ d e) (chain s₀ c₀ g.act ts (g.on (g.posts tl t')) Sn' k)
          ((some (runAt d proc s), n), σ') o →
        Runs (whole seeds (phaseKeys ψ) ψ d e) (chain s₀ c₀ g.act (t :: ts) (g.on (g.posts tl t)) Sn k)
          ((some (runAt d proc s), n), σ) o := by
  obtain ⟨σ', a1, a2, a3, -, a4, a5, run⟩ := stage_runs (seeds := seeds) (ψ := ψ) (d := d) (proc := proc) (s₀ := s₀)
    (c₀ := c₀) (t := t) (Bd := g.on (g.posts tl t)) (Sn := Sn) (n := n) hg ha
    (fun j M => g.Has t' j M ∧ (t' = .digits → M.went)) (g.posts tl t') (fun i y c => by
      obtain ⟨hi, c⟩ := Option.ite_none_right_eq_some.1 c
      cases c
      rw [hS i hi]
      refine ⟨?_, hl.parses t i, hi, ?_⟩ <;> cases t <;>
        first | rfl | exact ok .. | (cases t' <;> simp [rank] at ht h10))
    g.act.toList σ (nodup_toList _) st.1 st.2.2.1 fun j a => by
      obtain ⟨M, b1, b2⟩ := Phase.Host.goes hl ht h10 (mem_toList.1 a) (st.2.2.2.1 j (mem_toList.1 a))
      exact ⟨mem_toList.1 a, M, b1, b2.out.trans h0, b2, fun c => (Phase.Game.round_digits b1).2.1 (c ▸ b2.last)⟩
  refine ⟨σ', fun i => if i ∈ g.act.toList then sigFor ψ d proc s c₀ i (g.posts tl t' i) else Sn i,
    ⟨a1, a2.trans st.2.1, a3, fun j a => (a5 j (mem_toList.2 a)).1.1, fun a => ?_⟩,
    fun i a => if_pos (mem_toList.2 a), fun ts k o a => run _ _ _ o (by
      convert a using 2; funext i; simp [Phase.Host.on])⟩
  by_cases c : t' = .digits
  · obtain ⟨j, hj⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hl.sizes.1)
    exact (a5 j (mem_toList.2 hj)).2 ((a5 j (mem_toList.2 hj)).1.2 c)
  · exact a4 (st.2.2.2.2 (by
      have : rank t' ≠ 7 := fun x => c (by cases t' <;> first | rfl | cases x)
      omega))
omit ok in
theorem joins_run {Sn n} (h1 : σ.2 = ⟨some (θ, u), .start ∅, none⟩) : ∃ σ' Sn', Stand u θ g .join σ' ∧
    (∀ i ∈ g.act, Sn' i = sigFor ψ d proc s c₀ i (g.posts tl .join i)) ∧ ∀ ts k o,
      Runs (whole seeds (phaseKeys ψ) ψ d e) (chain s₀ c₀ g.act ts (g.on (g.posts tl .join)) Sn' k)
        ((some (runAt d proc s), n), σ') o →
      Runs (whole seeds (phaseKeys ψ) ψ d e) (chain s₀ c₀ g.act (.join :: ts) (fun _ => none) Sn k)
        ((some (runAt d proc s), n), σ) o := by
  obtain ⟨σ', a1, a2, a3, -, -, a5, run⟩ := stage_runs (seeds := seeds) (ψ := ψ) (d := d) (proc := proc) (s₀ := s₀)
    (c₀ := c₀) (t := .join) (Bd := fun _ => none) (Sn := Sn) (n := n) hg ha (g.Has .join) (g.posts tl .join) nofun
    g.act.toList σ (nodup_toList _) (by rw [h1]) (by rw [h1]; exact ⟨rfl, rfl, rfl, nofun, fun _ => rfl, rfl⟩)
    fun j a => by
      rw [h1, ← h0]
      exact ⟨mem_toList.1 a, { out := g.first, last := some .join }, (if_pos ⟨Nat.zero_le _, hl.sizes.2.1,
        (hl.me j).symm ▸ mem_toList.1 a⟩ : Phase.join _ _ _ _ = _).trans (by rw [hl.me]; rfl), rfl,
        rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩
  exact ⟨σ', fun i => if i ∈ g.act.toList then sigFor ψ d proc s c₀ i (g.posts tl .join i) else Sn i,
    ⟨a1, by rw [a2, h1], a3, fun j a => (a5 j (mem_toList.2 a)).1, nofun⟩, fun i a => if_pos (mem_toList.2 a),
    fun ts k o a => run _ _ _ o (by
      convert a using 2; funext i; simp [Phase.Host.on])⟩

omit hg ha hl h0 ok
theorem fix_whole {r : w.Run} {t Sn n} (hn : σ.2.named = some (θ, u)) (hT : w.keys.keys.base.T ≤ #(parties r))
    (h1 : ∀ j ∈ parties r, (w.sig true).verify ((w.sig true).keygen ((expand d).2 (.inr (w.p.party r.1 j)))).1
      (.inl (w.hash (.inr (r.1, j, t)))) (Sn j)) : ∃ n' xs, whole seeds (phaseKeys ψ) ψ d e (.fix t Sn)
      ((some r, n), σ) = ((), (some r, n'), xs,
        { σ.2 with keys := (act (KeysOpen.hostAt w.kem e.1 θ) σ.2.keys (.fix t)).2 }) := by
  obtain ⟨a, b⟩ := ends_gather (h := inside seeds (phaseKeys ψ) ψ d e) (I := fun t => t.2 = σ.2) (T := parties r)
    (v := fun j => (((w.sig true).keygen ((expand d).2 (.inr (w.p.party r.1 j)))).1, w.blank)) (w.blank, w.blank)
    (g := fun j => ask (.seed (.signed (.verifyKey (.inr (w.p.party r.1 j)))))) (fun _ _ _ c => ⟨rfl, c⟩) σ rfl
  simp only [whole, joined, front]
  rw [ends_bind]
  generalize ends (inside seeds (phaseKeys ψ) ψ d e) (gather (parties r) (w.blank, w.blank) _) σ = o at a b
  have c : ∀ (L : List Zp) (x : w.State), (ends (inside seeds (phaseKeys ψ) ψ d e) (L.mapM fun j => (j, ·) <$>
      ask (.seed (.signed (.vouch (w.p.party r.1 j) (.inl (r.1, j, t)) (Sn j))))) x).2.2 = x.2 := fun L => by
    induction L with
    | nil => exact fun _ => rfl
    | cons j L ih => intro x; rw [List.mapM_cons, ends_bind, ends_bind, ends_pure, ih]; rfl
  rw [ends_bind, if_pos (by rwa [filter_true_of_mem fun j hj => by rw [a j hj]; exact h1 j hj]), ends_bind, ends_map,
    gather, ends_map]
  simp only [ask, ends_call, inside, World.host] at c ⊢
  simp only [c, b, hn]
  exact ⟨_, _, rfl⟩

theorem seal_whole {a n l} (h1 : σ.2.named = some (θ, u)) (h2 : σ.2.held = none)
    (h3 : σ.2.keys.secret = some (some a)) : let o := whole seeds (phaseKeys ψ) ψ d e (.seal (.challenge l 0 0)) (n, σ)
      (Option.isSome o.1 ↔ (secret (Phase.valsOf a u).1).isSome) ∧ o.2.2.2.keys = σ.2.keys := by
  simp only [whole, joined, front, ends_map, ask, ends_call, inside, World.host, KeysOpen.serve, h1, h2, h3, sealAt,
    Timelock.answer, Option.bind_some, Option.join_some, Option.map_some, Option.getD_some, and_true]
  split_ifs with c <;> simp only [c, Option.isSome_some, Option.isSome_none]
variable (s₀ c₀ j) in
/-- The batch runs on signed posts, the root that j shows is handed in with its signatures, and k goes on. -/
def rooted (A : Finset Zp) (k : w.Adversary) : w.Adversary :=
  chain s₀ c₀ A [.join, .join, .deal, .state, .spread, .gather, .decide, .digits, .spreadKeys, .gatherKeys]
    (fun _ => none) (fun _ => s₀) fun Bd Sn => match Bd j with
    | some (_, .show t, _) => .ask (.fix t Sn) fun _ => k
    | _ => .ret false
variable (s₀ c₀ j) in
/-- Then the adversary asks for the challenge, and says whether it got one. -/
def batch (A : Finset Zp) (l : w.Lb) : w.Adversary :=
  rooted j s₀ c₀ A (.ask (.seal (.challenge l 0 0)) fun y => .ret y.isSome)
variable (θ u) in
/-- The phase went on with the values a, the root t alone is final, with the flag true, and no challenge was asked. -/
def Final (t : w.Root) (a : Phase.KeyV w.R → Zp) (σ : w.State) : Prop :=
  σ.2.named = some (θ, u) ∧ σ.2.held = none ∧ σ.2.keys.fixed = [(t, true)] ∧ σ.2.keys.secret = some (some a)
include hg ha hl h0 ok in
theorem rooted_runs (h1 : σ.2 = ⟨some (θ, u), .start ∅, none⟩) (hj : j ∈ g.act) (hT : w.keys.keys.base.T ≤ #g.act)
    (sg : ∀ a m c, (w.sig true).verify ((w.sig true).keygen a).1 m ((w.sig true).sign ((w.sig true).keygen a).2 m c)) :
    ∃ σ' n t a, Final u θ t a σ' ∧ ∀ k o, Runs (whole seeds (phaseKeys ψ) ψ d e) k ((some (runAt d proc s), n), σ') o →
      Runs (whole seeds (phaseKeys ψ) ψ d e) (rooted j s₀ c₀ g.act k) ((some (runAt d proc s), false), σ) o := by
  have step := fun {t t' σ Sn} a b c x => step_runs (seeds := seeds) (ψ := ψ) (d := d) (proc := proc) (s₀ := s₀)
    (c₀ := c₀) (u := u) (σ := σ) (t := t) (t' := t') (Sn := Sn) (n := false) hg ha hl h0 ok a b c x
  obtain ⟨_, _, s1, g1, r1⟩ := joins_run (seeds := seeds) (ψ := ψ) (d := d) (proc := proc) (s₀ := s₀) (c₀ := c₀)
    (Sn := fun _ => s₀) (n := false) hg ha hl h0 h1
  obtain ⟨_, _, s2, g2, r2⟩ := step (t' := .deal) rfl nofun s1 g1
  obtain ⟨_, _, s3, g3, r3⟩ := step (t' := .state) rfl nofun s2 g2
  obtain ⟨_, _, s4, g4, r4⟩ := step (t' := .spread) rfl nofun s3 g3
  obtain ⟨_, _, s5, g5, r5⟩ := step (t' := .gather) rfl nofun s4 g4
  obtain ⟨_, _, s6, g6, r6⟩ := step (t' := .decide) rfl nofun s5 g5
  obtain ⟨_, _, s7, g7, r7⟩ := step (t' := .digits) rfl nofun s6 g6
  obtain ⟨_, _, s8, g8, r8⟩ := step (t' := .spreadKeys) rfl nofun s7 g7
  obtain ⟨_, _, s9, g9, r9⟩ := step (t' := .gatherKeys) rfl nofun s8 g8
  obtain ⟨σ', Sn, st, g10, r10⟩ := step (t' := .show) rfl nofun s9 g9
  obtain ⟨t, ht⟩ : ∃ t, ∀ i, g.posts tl .show i = (.sid, .show t, fun _ => none, fun _ => none) := ⟨_, fun _ => rfl⟩
  obtain ⟨n', xs, fx⟩ := fix_whole (seeds := seeds) (ψ := ψ) (d := d) (e := e) (r := runAt d proc s) (Sn := Sn)
    (n := false) (t := t) st.1 (by rwa [ha] at hT) fun i hi => by rw [g10 i (ha ▸ hi), ht]; exact sg ..
  obtain ⟨a, e1⟩ : ∃ a, σ'.2.keys.secret = some (some a) := by
    rcases c : σ'.2.keys.secret with _ | _ | a
    exacts [absurd c (st.2.2.2.2 (by decide)), absurd c st.2.2.1.2.2.2.1, ⟨a, rfl⟩]
  refine ⟨(xs, { σ'.2 with keys := (act (KeysOpen.hostAt w.kem e.1 θ) σ'.2.keys (.fix t)).2 }), n', t, a,
    ⟨st.1, st.2.1, ?_, e1⟩, fun k o b => r1 _ _ _ (r2 _ _ _ (r3 _ _ _ (r4 _ _ _ (r5 _ _ _ (r6 _ _ _ (r7 _ _ _ (r8 _ _ _
      (r9 _ _ _ (r10 _ _ _ (by
        simp only [chain, Phase.Host.on_pos _ hj, ht]
        exact Runs.ask (by rw [fx]; exact b)))))))))))⟩
  simp [act, st.2.2.1.1, st.2.2.1.2.2.2.2]

variable (h : Able proc s N B ε η)
include h
theorem starts_clean {pk} : ∃ (σ : w.State) (θ : Left w.R) (tl : Tails w.R), σ.2 = ⟨some (θ, u), .start ∅, none⟩ ∧
    θ.1 = ∅ ∧ Phase.Low w.f tl ∧ (∀ j ∈ w.p.committee s, j ∈ θ.2.2 ∧ θ.2.1 j = tl j) ∧
    ∀ (k : Bool → w.Adversary) o,
      Runs (whole seeds pk ψ d e) (k true) ((some (runAt d proc s), false), σ) o →
        Runs (whole seeds pk ψ d e) (opening proc s s₀ c₀ fun r => .ask (.start r u) k) ((none, false), [], {}) o := by
  obtain ⟨σ, tl, h0, hb, rc, lo, kp, run⟩ := opening_runs (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) s₀ c₀ h
  have x : (fr d).exposedIn ∅ (runAt d proc s) = ∅ := exposed_at h (empty_subset _) fun _ _ => by simp
  obtain ⟨t, θ, a1, -, a3, a4, a5⟩ := starts (seeds := seeds) (ψ := ψ) (e := e) (u := u) h h0 (b := {})
    (X := ∅) (Y := ∅) (Z := ∅) (by rw [← hb]) rc kp ⟨rfl, rfl, rfl⟩
    ⟨by simp [x], by have := (h.seed.quorum s).1; simp [x]; omega⟩ ⟨x, by simp, by simp⟩
  exact ⟨t, θ, tl, by simpa [acts] using a3, a4, lo, a5, fun k o a => run _ _ (Runs.ask (by rw [a1]; exact a))⟩
variable (hm : Phase.Moves w.kem (w.keys.game (∅, 0, w.p.committee s))) (hj : j ∈ w.p.committee s)
  (hc : ∀ a m c, w.core.verify (w.core.keygen a).1 m (w.core.sign (w.core.keygen a).2 m c))
include hm hj hc
/-- From a start on tails of degree f that all parties hold, the batch reaches a final root. -/
theorem reaches (h1 : σ.2 = ⟨some (θ, u), .start ∅, none⟩) (h0 : θ.1 = ∅) (lo : Phase.Low w.f tl)
    (hh : ∀ j ∈ w.p.committee s, j ∈ θ.2.2 ∧ θ.2.1 j = tl j) : ∃ σ' n t a, Final u θ t a σ' ∧ ∀ k o,
      Runs (whole seeds (phaseKeys ψ) ψ d e) k ((some (runAt d proc s), n), σ') o →
        Runs (whole seeds (phaseKeys ψ) ψ d e) (rooted j s₀ c₀ (w.p.committee s) k)
          ((some (runAt d proc s), false), σ) o := by
  obtain ⟨a, T, H⟩ := θ
  obtain rfl : a = ∅ := h0
  have ha : (KeysOpen.hostAt w.kem e.1 (∅, T, H)).act = w.p.committee s := by
    rw [h.same.1]; exact @sdiff_empty _ (_) _
  have : Nonempty w.Ct := ⟨(w.kem.encaps (w.kem.keygen (choice w.nSd)).1 (choice w.nCn)).1⟩
  have hl : (KeysOpen.hostAt w.kem e.1 (∅, T, H)).Live tl := live_at hm lo (fun i hi => hh i (ha ▸ hi)) e.1
  exact ha ▸ rooted_runs rfl ha hl rfl (fun _ _ _ => hc ..) h1 (ha ▸ hj) hl.sizes.2.2.2.1 (h.sig true)
/-- In any world whose signatures verify and whose KEM never fails, the session runs, the phase starts and goes on, a
root of keys becomes final with the flag true, and the challenge is answered exactly if the values give a key, on every
draw. No clause ties the root to the values. -/
theorem whole_run (l : w.Lb) :
    play seeds (opening proc s s₀ c₀ fun r => .ask (.start r u) fun _ => batch j s₀ c₀ (w.p.committee s) l)
      (fun b _ σ => (∃ t, (t, true) ∈ σ.2.keys.fixed) ∧
        ∃ a, σ.2.keys.secret = some (some a) ∧ (b = true ↔ (secret (Phase.valsOf a u).1).isSome)) = 1 :=
  play_sure fun ψ d e => by
  obtain ⟨σ, θ, tl, h1, h0, lo, hh, run⟩ := starts_clean (seeds := seeds) (ψ := ψ) (d := d) (e := e) (u := u)
    (s₀ := s₀) (c₀ := c₀) (pk := phaseKeys ψ) h
  obtain ⟨σ', n, t, a, fin, go⟩ := reaches (seeds := seeds) (ψ := ψ) (d := d) (e := e) (s₀ := s₀) (c₀ := c₀) h hm hj hc
    h1 h0 lo hh
  obtain ⟨b1, b2⟩ := seal_whole (seeds := seeds) (ψ := ψ) (d := d) (e := e) (n := (some (runAt d proc s), n)) (l := l)
    fin.1 fin.2.1 fin.2.2.2
  generalize ho : whole seeds (phaseKeys ψ) ψ d e (.seal (.challenge l 0 0)) _ = o at b1 b2
  exact ⟨(Option.isSome o.1, o.2), run (fun _ => batch j s₀ c₀ _ l) _
    (go _ _ (Runs.ask (by rw [ho]; exact Runs.ret ..))), ⟨t, by rw [b2, fin.2.2.1]; exact List.mem_cons_self⟩, a,
    (congrArg Scene.secret b2).trans fin.2.2.2, b1⟩

/-! ## A control for secrecy -/
omit h hm hj hc
/-- Asks for the challenge on 0 and 1, and removes the mask under the key that D reads from the ciphertext. -/
def unmask (D : w.C → Timelock.Word) (l : w.Lb) : w.Adversary := .ask (.seal (.challenge l 0 1)) fun
  | some b => .ask (.seal (.mask (D b.1, b.2.1))) fun μ => .ret (decide (b.2.2 - μ = 1))
  | none => .ret false
theorem unmask_runs {D a n l} (hD : ∀ ek x, D (w.keys.kem.encaps ek x).2 = (w.keys.kem.encaps ek x).1) {t}
    (fin : Final u θ t a σ) : ∃ o, Runs (whole seeds (phaseKeys ψ) ψ d e) (unmask D l) (n, σ) o ∧
      o.2.2.2.keys = σ.2.keys ∧ ((secret (Phase.valsOf a u).1).isSome → o.1 = e.2.2.1) := by
  obtain ⟨h1, h2, -, h3⟩ := fin
  by_cases c : (secret (Phase.valsOf a u).1).isSome
  · refine ⟨_, Runs.ask (by
      simp only [whole, joined, front, ends_map, ask, ends_call, inside, World.host, KeysOpen.serve, h1, h2, h3, sealAt,
        Timelock.answer, Option.bind_some, Option.join_some, Option.map_some, Option.getD_some, and_true, c, if_true]
      exact Runs.ask (Runs.ret ..)), rfl, fun _ => ?_⟩
    simp only [joined, front, ends_map, ask, ends_call, World.host, KeysOpen.serve, sealAt, Timelock.answer,
      Timelock.sealMsg, hD, add_sub_cancel_right]
    cases e.2.2.1 <;> simp
  · refine ⟨_, Runs.ask (by
      simp only [whole, joined, front, ends_map, ask, ends_call, inside, World.host, KeysOpen.serve, h1, h2, h3, sealAt,
        Timelock.answer, Option.bind_some, Option.join_some, Option.map_some, Option.getD_some, and_true, c]
      exact Runs.ret ..), rfl, fun x => absurd x c⟩
include h hm hj hc
/-- Control: if a ciphertext for a view's key shows its shared key, the adversary reads the bit on each draw on which
the values give a key. -/
theorem reads_bit {D} (hD : ∀ ek x, D (w.keys.kem.encaps ek x).2 = (w.keys.kem.encaps ek x).1) (l : w.Lb) :
    play seeds (opening proc s s₀ c₀ fun r => .ask (.start r u) fun _ =>
      rooted j s₀ c₀ (w.p.committee s) (unmask D l)) (fun b e σ => ∃ a, σ.2.keys.secret = some (some a) ∧
        ((secret (Phase.valsOf a u).1).isSome → b = e.2.2.1)) = 1 := play_sure fun ψ d e => by
  obtain ⟨σ, θ, tl, h1, h0, lo, hh, run⟩ := starts_clean (seeds := seeds) (ψ := ψ) (d := d) (e := e) (u := u)
    (s₀ := s₀) (c₀ := c₀) (pk := phaseKeys ψ) h
  obtain ⟨σ', n, t, a, fin, go⟩ := reaches (seeds := seeds) (ψ := ψ) (d := d) (e := e) (s₀ := s₀) (c₀ := c₀) h hm hj hc
    h1 h0 lo hh
  obtain ⟨o, b1, b2, b3⟩ := unmask_runs (seeds := seeds) (ψ := ψ) (d := d) (e := e) (l := l)
    (n := (some (runAt d proc s), n)) hD fin
  exact ⟨o, run (fun _ => _) _ (go _ _ b1), a, (congrArg Scene.secret b2).trans fin.2.2.2, b3⟩
end Seed.Witness.EpochReal
