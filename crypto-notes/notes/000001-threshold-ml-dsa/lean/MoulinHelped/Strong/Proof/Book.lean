import MoulinMajority.Strong.Reduction
import MoulinHelped.Proof.Simulation.LinkRetry
import MoulinHelped.Proof.Simulation.LinkFirst
import MoulinMajority.Proof.KeyOnly.Tidy
import Moulin.Proof.Gauss.Core.SisKeep
/-! # The ideal signer with its list of releases, at fixed oracles -/
open Common Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority.Strong (Many outnumber shown idealGame oneKey twin keyLoss)
open Classical Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Stage)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure serve_bind)
open Common.Hop (leaves_map leaves_bind leaves_true)
open Shared.Gauss (Chal)
open scoped ENNReal
variable {α β : Type}

abbrev Kept := List KeyState × List (ℕ × Bytes)
abbrev Fixed := (z : Ora) → z.Ans
abbrev Over := Prog MoulinMajority.IdealSigner.Call MoulinMajority.IdealSigner.Call.Reply
variable (C : Caps) (g : Fixed)
def bookAnswer (x : MoulinMajority.IdealSigner.Call) (σ : Kept) : Box.X (x.Reply × Kept) :=
  (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> MoulinMajority.IdealSigner.answer C (MoulinMajority.IdealSigner.step C) x σ.1
def onBook (p : Over α) (σ : Kept) : PMF (α × Kept) := fixed g (p.serve (bookAnswer C) σ)
theorem onBook_pure (a : α) (σ) : onBook C g (pure a) σ = PMF.pure (a, σ) := rfl
theorem onBook_bind (p : Over α) (f : α → Over β) (σ) : onBook C g (p >>= f) σ = (onBook C g p σ).bind fun r => onBook C g (f r.1) r.2 := by
  unfold onBook; rw [serve_bind, fixed_bind]
theorem onBook_map (f : α → β) (p : Over α) (σ) : onBook C g (f <$> p) σ = (onBook C g p σ).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, onBook_bind]; rfl
theorem onBook_call (x : MoulinMajority.IdealSigner.Call) (σ) : onBook C g (call x) σ = fixed g (bookAnswer C x σ) :=
  congrArg (fixed g) (bind_pure (bookAnswer C x σ))
/-- Without the list, this is the ideal signer. -/
theorem onBook_drop (p : Over α) (σ : Kept) : (onBook C g p σ).map (fun r => (r.1, r.2.1)) =
    fixed g (p.serve (MoulinMajority.IdealSigner.answer C (MoulinMajority.IdealSigner.step C)) σ.1) := by
  induction p generalizing σ with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext fun b => ih b σ))
  | ask x k ih =>
    refine (congrArg _ (fixed_bind ..)).trans ((PMF.map_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm))
    rw [bookAnswer, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun y => ih _ _)
/-- A bound against the ideal signer holds with the list, for payoffs that may read what is known of the list. -/
theorem lift_le {X : Type} {x : PMF X} {p : Over α} {σ : Kept} {F : X → ℝ≥0∞} {F' : α × Kept → ℝ≥0∞} {Q : α × Kept → Prop}
    (hQ : ∀ r ∈ (onBook C g p σ).support, Q r)
    (h : avg x F ≤ avg (fixed g (p.serve (MoulinMajority.IdealSigner.answer C (MoulinMajority.IdealSigner.step C)) σ.1)) fun r => ⨅ B, ⨅ _ : Q (r.1, r.2, B), F' (r.1, r.2, B)) :
    avg x F ≤ avg (onBook C g p σ) F' := by
  rw [← onBook_drop, Up.mean_map] at h
  exact h.trans (Up.mean_mono _ fun r hr => iInf₂_le r.2.2 (hQ r hr))
theorem each_keeps : ∀ (n : ℕ) (f : Fin n → Over β) (P : ℕ → Kept → Prop) (σ : Kept), P 0 σ →
    (∀ (i : Fin n) σ, P i σ → ∀ r ∈ (onBook C g (f i) σ).support, P (i + 1) r.2) → ∀ r ∈ (onBook C g (each n f) σ).support, P n r.2
  | 0, _, _, _, h, _ => fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  | n + 1, f, P, σ, h, s => fun r hr => by
    simp only [each, onBook_bind, PMF.mem_support_bind_iff, onBook_pure, PMF.mem_support_pure_iff] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    exact each_keeps n (fun i => f i.succ) (fun m => P (m + 1)) a.2 (s 0 σ h a ha) (fun i => s i.succ) b hb


/-! ## What the list and the stages stand for -/
/-- Key number `of` holds the key `s` with the parameters `r`, and the attempt `T` at place `i` of block `b`. -/
def At (l : List KeyState) (of b : ℕ) (i : Fin 4) (r : Row) (s : Pair) (T : Attempt) : Prop :=
  ∃ k, l[of]? = some k ∧ k.cls.row = r ∧ k.s = s ∧ k.tries.get b i = some T
def value (r : Row) (s : Pair) (T : Attempt) (c : Chal) : Moulin.Fp := logRatio r T.x s c + T.gn + T.gr
def Meets (M : Bytes → Option Chal → Prop) (r : Row) (s : Pair) (T : Attempt) : Stage → Prop
  | .opened mu .. => M mu none | .gated mu _ _ c y => M mu (some c) ∧ y = value r s T c | _ => True
/-- Attempt x.2 of batch x.1 has ended, and passed the test on a challenge that meets R with its test value. -/
def Passed (l : List KeyState) (of : ℕ) (x : ℕ × ℕ) (R : Chal → Moulin.Fp → Prop) : Prop := ∃ r s T c,
  At l of (8 * x.1 + x.2 / 4) (.ofNat 4 x.2) r s T ∧ T.stage = .done ∧ Accepts r (value r s T c) T.gr ∧ R c (value r s T c)
/-- Each open attempt meets M with its μ and challenge, and the releases are distinct attempts that meet R. -/
structure Noted (M : ℕ → ℕ → Fin 4 → Bytes → Option Chal → Prop) (R : ℕ → Bytes → ℕ × ℕ → Chal → Moulin.Fp → Prop) (σ : Kept) : Prop where
  mus : ∀ of b i r s T, At σ.1 of b i r s T → Meets (M of b i) r s T T.stage
  book : ∃ O : List ((ℕ × Bytes) × ℕ × ℕ), σ.2 = O.map (·.1) ∧ (O.map fun o => (o.1.1, o.2)).Nodup ∧
    ∀ o ∈ O, Passed σ.1 o.1.1 o.2 (R o.1.1 o.1.2 o.2)
variable {C g} {M M' : ℕ → ℕ → Fin 4 → Bytes → Option Chal → Prop} {R R' : ℕ → Bytes → ℕ × ℕ → Chal → Moulin.Fp → Prop} {σ : Kept}
  {l l' : List KeyState}
theorem At.eq {of b i r s T r' s' T'} (h : At l of b i r s T) (h' : At l of b i r' s' T') : T = T' := by
  obtain ⟨k, a, -, -, c⟩ := h; obtain ⟨k', a', -, -, c'⟩ := h'
  cases a.symm.trans a'; exact Option.some.inj (c.symm.trans c')
theorem noted_nil : Noted M R ([], []) := ⟨fun _ _ _ _ _ _ ⟨_, h, _⟩ => (nomatch h), [], rfl, List.nodup_nil, nofun⟩
theorem Noted.mono (h : Noted M R σ) (m : ∀ of b i mu c, M of b i mu c → M' of b i mu c) (r : ∀ of mu x c v, R of mu x c v → R' of mu x c v) :
    Noted M' R' σ := by
  obtain ⟨O, a, b, c⟩ := h.book
  refine ⟨fun of b i r s T x => ?_, O, a, b, fun o ho => let ⟨r', s, T, c', h1, h2, h3, h4⟩ := c o ho; ⟨r', s, T, c', h1, h2, h3, r _ _ _ _ _ h4⟩⟩
  have := h.mus of b i r s T x
  generalize T.stage = y at this ⊢
  cases y
  exacts [trivial, m _ _ _ _ _ this, ⟨m _ _ _ _ _ this.1, this.2⟩, trivial]
theorem Noted.count_le (h : Noted M R σ) (of : ℕ) (mu : Bytes) : (σ.2.count (of, mu) : ℕ∞) ≤ {x | Passed σ.1 of x (R of mu x)}.encard := by
  obtain ⟨O, a, b, c⟩ := h.book
  let L := (O.filter (·.1 = (of, mu))).map (·.2)
  have nd : L.Nodup := by
    refine (List.nodup_map_iff_inj_on ((b.of_map _).filter _)).2 fun x hx y hy e => ?_
    have p := of_decide_eq_true (List.mem_filter.1 hx).2; have q := of_decide_eq_true (List.mem_filter.1 hy).2
    exact Prod.ext (p.trans q.symm) e
  have len : σ.2.count (of, mu) = L.length := by
    rw [a, List.length_map, ← List.countP_eq_length_filter, List.count_eq_countP, List.countP_map]
    exact List.countP_congr fun x _ => by simp
  rw [len, ← List.toFinset_card_of_nodup nd, ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard fun x hx => ?_
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  have := c o (List.mem_filter.1 ho).1
  rwa [of_decide_eq_true (List.mem_filter.1 ho).2] at this

/-! ## Calls that touch no attempt -/
def Calm : MoulinMajority.IdealSigner.Call → Prop
  | .under _ (.use (.commit ..)) | .under _ (.use (.test ..)) | .under _ (.use (.release ..)) => False
  | _ => True
/-- Old attempts stay, and new ones have not been opened. -/
def Same (l l' : List KeyState) : Prop :=
  (∀ of b i r s T, At l' of b i r s T → T.stage = .made ∨ At l of b i r s T) ∧ ∀ of b i r s T, At l of b i r s T → At l' of b i r s T
theorem Same.refl (l) : Same l l := ⟨fun _ _ _ _ _ _ => .inr, fun _ _ _ _ _ _ => id⟩
theorem Noted.same (h : Noted M R σ) (s : Same σ.1 l') : Noted M R (l', σ.2) :=
  let ⟨O, a, b, c⟩ := h.book
  ⟨fun of b i r k T x => (s.1 _ _ _ _ _ _ x).elim (fun e => e ▸ trivial) (h.mus of b i r k T), O, a, b,
    fun o ho => let ⟨r, k, T, c', x, y⟩ := c o ho; ⟨r, k, T, c', s.2 _ _ _ _ _ _ x, y⟩⟩
def Keeps (k k' : KeyState) : Prop := k'.cls = k.cls ∧ k'.s = k.s ∧
  (∀ b i T, k'.tries.get b i = some T → T.stage = .made ∨ k.tries.get b i = some T) ∧ ∀ b i T, k.tries.get b i = some T → k'.tries.get b i = some T
theorem same_set {of : ℕ} {k k' : KeyState} (hk : l[of]? = some k) (h : Keeps k k') : Same l (l.set of k') := by
  refine ⟨fun n b' i r s T ⟨x, hx, e1, e2, e⟩ => ?_, fun n b' i r s T ⟨x, hx, e1, e2, e⟩ => ?_⟩
  · rcases set_cases hk _ hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
    exacts [(h.2.2.1 _ _ _ e).imp_right fun e => ⟨k, hk, h.1 ▸ e1, h.2.1 ▸ e2, e⟩, .inr ⟨x, hx, e1, e2, e⟩]
  · by_cases c : of = n
    · subst c; cases hk.symm.trans hx
      exact ⟨k', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, h.1 ▸ e1, h.2.1 ▸ e2, h.2.2.2 _ _ _ e⟩
    · exact ⟨x, (List.getElem?_set_ne c).trans hx, e1, e2, e⟩
theorem calm_step (x : MoulinMajority.IdealSigner.Step) (of : ℕ) (hx : Calm (.under of x)) (k : KeyState) :
    Leaves (fun y => ∀ r ∈ y, Keeps k r.2) (MoulinMajority.IdealSigner.step C x k) := by
  have same : Keeps k k := ⟨rfl, rfl, fun _ _ _ => .inr, fun _ _ _ => id⟩
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> (try cases hx) <;> simp only [MoulinMajority.IdealSigner.step]
  · split_ifs; exacts [leaves_bind (leaves_true _) fun _ _ r hr => Option.some.inj hr ▸ same, nofun]
  · split; exacts [leaves_map _ fun _ => by rintro _ ⟨⟩; exact same, nofun]
  · split; exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ r hr => Option.some.inj hr ▸ same, nofun]
  · split; exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ r hr => Option.some.inj hr ▸ same, nofun]
  · split
    swap; · exact nofun
    simp only [MoulinMajority.IdealSigner.use]; split_ifs with c
    swap; · exact nofun
    rintro ⟨u, u'⟩ d _ ⟨⟩
    refine ⟨rfl, rfl, fun b i T e => ?_, fun b i T => get_append k _⟩
    simp only [Attempts.get, List.lookup_append] at e ⊢
    rcases h : k.tries.blocks.lookup b with _ | f <;> rw [h] at e
    · simp only [Option.none_or, List.lookup_cons, List.lookup_nil] at e
      split at e
      · cases e; exact .inl rfl
      · cases e
    · exact .inr e
theorem calm_call {x : MoulinMajority.IdealSigner.Call} (hx : Calm x) (σ : Kept) :
    Leaves (fun r => Same σ.1 r.2.1 ∧ r.2.2 = σ.2) (bookAnswer C x σ) := by
  have e (r) : shown σ.1 x r = [] := by rcases x with _ | _ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> first | rfl | cases hx
  refine leaves_bind (P := fun r => Same σ.1 r.2) ?_ fun r h => ⟨h, by simp only [e, List.nil_append]⟩
  rcases x with z | cls | ⟨of, x⟩ <;> simp only [MoulinMajority.IdealSigner.answer]
  · exact leaves_map _ fun _ => .refl _
  · split_ifs
    swap; · exact Same.refl _
    refine fun s => ⟨fun of b i r s T ⟨k, hk, e⟩ => .inr ?_, fun of b i r s T ⟨k, hk, e⟩ =>
      ⟨k, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1).trans hk, e⟩⟩
    by_cases c : of < σ.1.length
    · exact ⟨k, (List.getElem?_append_left c).symm.trans hk, e⟩
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hk); cases e.2.2
  · split
    swap; · exact Same.refl _
    rename_i k hk
    refine leaves_bind (calm_step x of hx k) fun
      | none, _ => Same.refl _
      | some r, h => same_set hk (h r rfl)
theorem calm_keeps {p : Over α} (hp : Tidy' Calm (fun _ => True) p) (h : Noted M R σ) : ∀ r ∈ (onBook C g p σ).support, Noted M R r.2 :=
  fun r hr => (ends_serve'' (g := g) (Inv := Noted M R) (fun _ s hx i y hy =>
    let ⟨a, b⟩ := Shared.Gauss.Core.support_fixed g (calm_call (C := C) hx s) y hy
    show Noted M R (y.2.1, y.2.2) from b ▸ i.same a) hp σ h r hr).2
theorem calm_via (p : Box.X α) : Tidy' Calm (fun _ => True) (p.via fun z => (call (MoulinMajority.IdealSigner.Call.ora z) : Over _)) := by
  induction p with
  | ret => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem calm_each : ∀ (n : ℕ) (f : Fin n → Over β), (∀ i, Tidy' Calm (fun _ => True) (f i)) → Tidy' Calm (fun _ => True) (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => tidy_bind' (h 0) fun _ _ => tidy_bind' (calm_each n _ fun i => h i.succ) fun _ _ => trivial


/-! ## Calls on one attempt -/
/-- All keys keep their parameters, and all attempts but one stay. -/
def Others (of b : ℕ) (i : Fin 4) (l l' : List KeyState) : Prop := ∀ n k', l'[n]? = some k' → ∃ k, l[n]? = some k ∧ k.cls = k'.cls ∧
  k.s = k'.s ∧ k.live = k'.live ∧ ∀ b' i', ¬ (n = of ∧ b' = b ∧ i' = i) → k'.tries.get b' i' = k.tries.get b' i'
theorem Others.refl (of b i l) : Others of b i l l := fun _ k h => ⟨k, h, rfl, rfl, rfl, fun _ _ _ => rfl⟩
variable {of b : ℕ} {i : Fin 4} {k : KeyState} {T : Attempt}
theorem others_staged (hk : l[of]? = some k) (hT : k.tries.get b i = some T) (y mus) : Others of b i l (l.set of (staged k b i T y mus)) :=
  fun n k' h => by
    rcases set_cases hk _ h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    exacts [⟨k, hk, rfl, rfl, rfl, fun b' i' c => (staged_get hT ..).trans (if_neg fun e => c ⟨rfl, e⟩)⟩, ⟨k', h, rfl, rfl, rfl, fun _ _ _ => rfl⟩]
theorem at_staged (hk : l[of]? = some k) (hT : k.tries.get b i = some T) (y mus) {n b' i' r s T'} :
    At (l.set of (staged k b i T y mus)) n b' i' r s T' ↔
      if n = of ∧ b' = b ∧ i' = i then k.cls.row = r ∧ k.s = s ∧ T' = { T with stage := y } else At l n b' i' r s T' := by
  have hl := List.getElem?_set_self (a := staged k b i T y mus) (List.getElem?_eq_some_iff.1 hk).1
  by_cases c : n = of
  · subst c
    simp only [At, hl, hk, Option.some.injEq, exists_eq_left', staged_get hT, true_and]
    split_ifs; exacts [and_congr_right' (and_congr_right' (by simp [eq_comm])), Iff.rfl]
  · simp only [At, List.getElem?_set_ne (Ne.symm c), c, false_and, if_false]
theorem done_stays (hk : l[of]? = some k) (hT : k.tries.get b i = some T) (open' : T.stage ≠ .done) (y mus) {n x P} (h : Passed l n x P) :
    ¬ (n = of ∧ 8 * x.1 + x.2 / 4 = b ∧ Fin.ofNat 4 x.2 = i) ∧ Passed (l.set of (staged k b i T y mus)) n x P := by
  obtain ⟨r, s, T', c, z, e, rest⟩ := h
  have d : ¬ (n = of ∧ 8 * x.1 + x.2 / 4 = b ∧ Fin.ofNat 4 x.2 = i) := fun d =>
    open' (by rw [d.1, d.2.1, d.2.2] at z; exact z.eq ⟨k, hk, rfl, rfl, hT⟩ ▸ e)
  exact ⟨d, r, s, T', c, (at_staged hk hT ..).2 (by rwa [if_neg d]), e, rest⟩
theorem Noted.staged (h : Noted M R σ) (hk : σ.1[of]? = some k) (hT : k.tries.get b i = some T) (open' : T.stage ≠ .done) (y mus)
    (m : Meets (M of b i) k.cls.row k.s { T with stage := y } y) : Noted M R (σ.1.set of (staged k b i T y mus), σ.2) := by
  obtain ⟨O, a, n, c⟩ := h.book
  refine ⟨fun n b' i' r s T' x => ?_, O, a, n, fun o ho => (done_stays hk hT open' y mus (c o ho)).2⟩
  rw [at_staged hk hT] at x
  split_ifs at x with d
  · obtain ⟨rfl, rfl, rfl⟩ := d; obtain ⟨rfl, rfl, rfl⟩ := x; exact m
  · exact h.mus _ _ _ _ _ _ x
theorem use_cases (u : MoulinMajority.IdealSigner.Use) (σ : Kept) {E : Option u.Value × Kept → Prop} (none' : E (none, σ))
    (some' : ∀ k pk t, σ.1[of]? = some k → k.live = some (pk, t) → ∀ y ∈ (fixed g (MoulinMajority.IdealSigner.use C (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries)).support,
      ∀ r ∈ y, E (some r.1, σ.1.set of { k with tries := r.2 }, shown σ.1 (.under of (.use u)) (some r.1) ++ σ.2)) :
    ∀ r ∈ (onBook C g (call (MoulinMajority.IdealSigner.Call.under of (.use u))) σ).support, E r := by
  intro r hr
  have e : shown σ.1 (.under of (.use u)) none = [] := by cases u <;> rfl
  rw [onBook_call, bookAnswer, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  simp only [MoulinMajority.IdealSigner.answer] at hy
  split at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; exact (congrArg (fun B => E (none, σ.1, B ++ σ.2)) e).mpr none'
  rename_i k hk
  simp only [MoulinMajority.IdealSigner.step] at hy
  split at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; exact (congrArg (fun B => E (none, σ.1, B ++ σ.2)) e).mpr none'
  rename_i pk t hl
  rw [fixed_map, fixed_map, PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨_ | z, hz, rfl⟩ := hy
  exacts [by exact (congrArg (fun B => E (none, σ.1, B ++ σ.2)) e).mpr none', some' k pk t hk hl _ hz z rfl]
theorem commit_call (h : Noted M R σ) {m W} (new : ∀ k pk t, σ.1[of]? = some k → k.live = some (pk, t) → M of b i (Up.Table.mu g pk m) none) :
    ∀ r ∈ (onBook C g (call (MoulinMajority.IdealSigner.Call.under of (.use (.commit b i m W)))) σ).support, Noted M R r.2 ∧ Others of b i σ.1 r.2.1 := by
  refine use_cases _ σ ⟨h, .refl _ _ _ _⟩ fun k pk t hk hl y hy r hr => ?_
  simp only [MoulinMajority.IdealSigner.use] at hy
  split at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; cases hr
  rename_i x gn gr a e y₀ hT
  split_ifs at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; cases hr
  rw [fixed_bind, show fixed g (digest _ pk m) = PMF.pure (Up.Table.mu g pk m) from rfl, PMF.pure_bind, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨p, -, hy⟩ := hy
  cases (PMF.mem_support_pure_iff ..).1 hy; cases hr
  exact ⟨h.staged hk hT nofun (.opened _ _ p) _ (new k pk t hk hl), others_staged hk hT _ _⟩
theorem test_call (h : Noted M R σ) {c} (new : ∀ mu, M of b i mu none → M of b i mu (some c)) :
    ∀ r ∈ (onBook C g (call (MoulinMajority.IdealSigner.Call.under of (.use (.test b i c)))) σ).support, Noted M R r.2 ∧ Others of b i σ.1 r.2.1 := by
  refine use_cases _ σ ⟨h, .refl _ _ _ _⟩ fun k pk t hk hl y hy r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  split at hr
  swap; · cases hr
  rename_i x gn gr a e y₀ mu w p hT
  cases hr
  exact ⟨h.staged hk hT nofun (.gated mu w p c _) k.tries.mus ⟨new mu (h.mus _ _ _ _ _ _ ⟨k, hk, rfl, rfl, hT⟩), rfl⟩,
    others_staged hk hT _ k.tries.mus⟩
theorem release_call (h : Noted M R σ) {no τ : ℕ} (new : ∀ k T mu w p c, σ.1[of]? = some k → k.tries.get (8 * no + τ / 4) (.ofNat 4 τ) = some T →
      T.stage = .gated mu w p c (value k.cls.row k.s T c) → M of (8 * no + τ / 4) (.ofNat 4 τ) mu (some c) →
      R of mu (no, τ) c (value k.cls.row k.s T c)) :
    ∀ r ∈ (onBook C g (call (MoulinMajority.IdealSigner.Call.under of (.use (.release (8 * no + τ / 4) (.ofNat 4 τ))))) σ).support,
      Noted M R r.2 ∧ Others of (8 * no + τ / 4) (.ofNat 4 τ) σ.1 r.2.1 := by
  refine use_cases _ σ ⟨h, .refl _ _ _ _⟩ fun k pk t hk hl y hy r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  split at hr
  swap; · cases hr
  rename_i x gn gr a e y₀ mu w p c v hT
  split_ifs at hr with d acc
  all_goals cases hr
  all_goals refine ⟨?_, others_staged hk hT _ k.tries.mus⟩
  swap; · exact h.staged hk hT nofun .done k.tries.mus trivial
  have s := h.staged hk hT nofun .done k.tries.mus trivial
  obtain ⟨m, hv⟩ := h.mus _ _ _ _ _ _ ⟨k, hk, rfl, rfl, hT⟩
  obtain rfl : v = logRatio k.cls.row x k.s c + gn + gr := hv
  obtain ⟨O, e1, n, c'⟩ := h.book
  have st (o ho) := done_stays hk hT nofun .done k.tries.mus (c' o ho)
  refine ⟨s.mus, ((of, mu), no, τ) :: O, ?_, List.nodup_cons.2 ⟨fun m => ?_, n⟩, List.forall_mem_cons.2 ⟨⟨_, _, _, c,
    (at_staged hk hT ..).2 ((if_pos ⟨rfl, rfl, rfl⟩).mpr ⟨rfl, rfl, rfl⟩), rfl, acc, by have := new k _ mu w _ c hk hT rfl m; exact this⟩, fun o ho => (st o ho).2⟩⟩
  · simp only [MoulinMajority.Strong.shown, hk, Option.bind_some, hT, Option.map_some, List.map_cons, ← e1]; rfl
  · obtain ⟨o, ho, e⟩ := List.mem_map.1 m
    exact (st o ho).1 (by obtain ⟨⟨_, _⟩, _, _⟩ := o; cases e; exact ⟨rfl, rfl, rfl⟩)
end MoulinHelped.Strong
