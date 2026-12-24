import Gyre.Keyed.Quantum.Proof.RedrawMove
import Gyre.Keyed.Quantum.Proof.KeptDeal
import Gyre.Keyed.Proof.RedrawOnce
/-! # Uniform streams give uniform polynomials and items

Each polynomial of game 3 is read by one dealing at most, so it may be drawn when it is read. Then games 2 and 3 run alike until a
clash, after which game 2 is lost. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {g : Stage} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-! ## A polynomial is read once -/
def placeOf : In p π ⊕ Move p π → Option (Fin p.procs)
  | .inr (.deal n ..) => if h : n < p.procs then some ⟨n, h⟩ else none
  | _ => none
theorem host_coins (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) {ω₁ ω₁' : Coins p} (ω₂ : Fin p.procs → Digest)
    (h : ∀ n ∈ placeOf x, ω₁ n = ω₁' n) : host g z (ω₁, ω₂) enc mat Γ H E x s = host g z (ω₁', ω₂) enc mat Γ H E x s := by
  cases x with
  | inl x => rw [host_read, host_read]
  | inr mv =>
    have : moveAt g z (ω₁, ω₂) enc mat Γ H E mv s.1 s.2 = moveAt g z (ω₁', ω₂) enc mat Γ H E mv s.1 s.2 := by
      rcases moveAt_cases z enc mat Γ H E mv s.1 with ⟨n, M, a, o, c, x, rfl, -, -, eq⟩ | ⟨-, eq⟩
      · have : ω₁.of n = ω₁'.of n := by
          unfold Coins.of nth; split
          · next c => exact h _ (by simp [placeOf, c])
          · rfl
        rw [eq, eq, dealAt_parts, dealAt_parts]; simp only [this]
      · rw [eq, eq]
    simp only [host, this]
abbrev Whole (p : Setup) (π : Primitives) := (Mem p π × Log p π) × Part p π
/-- Game 3, where the move reads the polynomial `c`. -/
abbrev lateAt (z : Seeds p.N π) (ω₂ : Fin p.procs → Digest) (enc : Use × Digest → Bytes) (mat Γ H E) (x : In p π ⊕ Move p π)
    (s : Whole p π) (c : Rows p (Poly p)) := under (ro law₂) (host 3 z (fun _ => c, ω₂) enc mat Γ H E) x s
/-- Process `n` deals no more. -/
def Spent (s : Mem p π × Log p π) (n : ℕ) : Prop := Clash s.2 ∨ ∃ y, s.1.state.procs[n]? = some y ∧ y.batch.isSome
theorem checked_idle {c : Record p π} {x : Proc p π} {M a o} {ν inlaid} {m : Mem p π} {l : Log p π} {U : Part p π} :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged (checkList enc c x M a o) l)) U).support, ∀ sid, r.1.1.1 = some sid → x.batch = none :=
  inside_post (leaves_of_path (pn_checkList' enc c x M a o))
theorem late_unused {ω₂ : Fin p.procs → Digest} (x : In p π ⊕ Move p π) (s : Whole p π) (n : Fin p.procs) (hn : placeOf x = some n) (r)
    (hr : Spent s.1 n ∨ ¬ Spent r.2.1 n) (c c') : lateAt z ω₂ enc mat Γ H E x s c r = lateAt z ω₂ enc mat Γ H E x s c' r := by
  obtain ⟨⟨m, l⟩, U⟩ := s
  obtain _ | mv := x
  · cases hn
  by_cases hc : Clash l
  · simp only [lateAt, under, host, if_pos hc]
  rcases moveAt_cases z enc mat Γ H E mv m with ⟨k, M, a, o, c₀, x, rfl, -, hx, eq⟩ | ⟨-, eq⟩
  swap; · simp only [lateAt, under, host, eq]
  obtain rfl : k = n := by simp only [placeOf] at hn; split at hn <;> cases hn; rfl
  simp only [lateAt, under, host, if_neg hc, eq, dealAt_tail, lawWith_map, lawWith_seq, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (lawWith (ro law₂) (inside z (nth ω₂) True m (logged (checkList enc c₀ x M a o) l)) U).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 hy, zero_mul, zero_mul]
  have h1 := checked_idle y hy
  obtain ⟨⟨⟨res, l₁⟩, b⟩, V⟩ := y
  cases res with
  | none => rfl
  | some sid =>
    rcases hr with (hr | ⟨y, h2, h3⟩) | hr
    · exact (hc hr).elim
    · rw [hx] at h2; cases h2; simp [h1 sid rfl] at h3
    refine congrArg _ (((PMF.apply_eq_zero_iff _ _).2 ?_).trans ((PMF.apply_eq_zero_iff _ _).2 ?_).symm)
    all_goals
      intro h
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      obtain ⟨y, hy, e⟩ := tail_support w hw
      apply hr
      dsimp only
      split
      · next h => exact .inl h
      · exact .inr ⟨y, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, by rw [hy.2]; rfl⟩
theorem spent_stays (x : In p π ⊕ Move p π) (s : Whole p π) :
    ∀ r ∈ (under (ro law₂) (host g z ω enc mat Γ H E) x s).support, ∀ n, Spent s.1 n → Spent r.2.1 n := by
  obtain ⟨⟨m, l⟩, U⟩ := s
  intro r hr n hs
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | inl x => rw [host_read] at hy; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hy); exact hs
  | inr mv =>
    by_cases hc : Clash l
    · simp only [host, if_pos hc] at hy; rw [mem_lawWith_pure.1 hy]; exact hs
    simp only [host, if_neg hc, lawWith_map] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    dsimp only
    split
    · next h => exact .inl h
    obtain ⟨y, h1, h2⟩ := hs.resolve_left hc
    rcases moveAt_cases z enc mat Γ H E mv m with ⟨k, M, a, o, c₀, x, rfl, -, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq, dealAt_tail] at hw
      obtain ⟨⟨⟨⟨res, l₁⟩, b⟩, V⟩, -, hw⟩ := mem_lawWith_seq.1 hw
      cases res with
      | none => rw [mem_lawWith_pure.1 hw]; exact .inr ⟨y, h1, h2⟩
      | some sid =>
        obtain ⟨v, hv, e⟩ := tail_support w hw
        by_cases hk : k = n
        · subst hk; exact .inr ⟨v, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, by rw [hv.2]; rfl⟩
        · exact .inr ⟨y, by rw [e]; exact (List.getElem?_set_ne hk).trans h1, h2⟩
    · rw [eq, otherAt, lawWith_map] at hw
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      obtain ⟨y', e₁, -, e₂⟩ := (inside_post (same_other g z enc mat Γ H E hm) v hv).keep n y h1
      exact .inr ⟨y', e₁, by rw [e₂]; exact h2⟩
theorem late_eq {α : Type} (ω₂ : Fin p.procs → Digest) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α)
    (φ : α × Whole p π → ℝ≥0∞) (s : Whole p π) :
    mean (unif (Coins p)) (fun ω₁ => mean (lawWith (under (ro law₂) (host 3 z (ω₁, ω₂) enc mat Γ H E)) A s) φ) =
      mean (lawWith (fun x s => (unif _).bind (lateAt z ω₂ enc mat Γ H E x s)) A s) φ := by
  rw [← Shape.once (lateAt z ω₂ enc mat Γ H E) placeOf 0 (fun _ => True) (fun s n => Spent s.1 n) (fun x s e c c' => ?_)
    (fun x s n e u c c' => PMF.ext fun r => late_unused x s n e r (.inl u) c c') (fun x s n e r u => late_unused x s n e r (.inr u))
    (fun x s c _ r hr => ⟨trivial, fun n => spent_stays x s r hr n⟩) A _ trivial]
  · refine congrArg _ (funext fun ω₁ => ?_)
    have : under (ro law₂) (host 3 z (ω₁, ω₂) enc mat Γ H E) = fun x s => lateAt z ω₂ enc mat Γ H E x s ((placeOf x).elim 0 ω₁) := by
      funext x s
      unfold lateAt under
      rw [host_coins (ω₁ := ω₁) (ω₁' := fun _ => (placeOf x).elim 0 ω₁) x _ ω₂ fun n e => by rw [Option.mem_def.1 e]; rfl]
    rw [this]
  · unfold lateAt under; rw [host_coins (ω₁ := fun _ => c) (ω₁' := fun _ => c') x _ ω₂ fun n e' => by rw [e] at e'; cases e']

/-! ## Games 2 and 3 side by side -/
structure Twin (u u' : Whole p π) : Prop where
  log : u.1.2 = u'.1.2
  state : u.1.1.state = u'.1.1.state
  book : u.1.1.book = u'.1.1.book
  opened : u.1.1.opened = u'.1.1.opened
  tab : Match (Dealt u.1.1.state) u'.1.1.streams u.2 u'.2
theorem Good.sound {s : Mem p π × Log p π} {U : Part p π} (h : Good g z ω enc s U) (hc : ¬ Clash s.2) :
    ∃ T : Table p π, Extends T U ∧ Sound T z (nth ω.2) (g = 3) enc s.1 s.2 :=
  let ⟨T, hT⟩ := exists_extends law₂ U; ⟨T, hT, h.resolve_left hc T hT⟩
theorem Sound.sigOk {T ν inlaid} {m : Mem p π} {l : Log p π} (S : Sound T z ν inlaid enc m l) (inj : Injective enc) :
    SigOk enc m.state l m.book := fun a ha _ d e => by
  obtain ⟨-, u, d', e', hs⟩ := S.signed a ha
  cases inj (e'.symm.trans e); exact hs
theorem other_eq {m m' : Mem p π} (hs : m.state = m'.state) (ho : m.opened = m'.opened) (mv : Move p π) :
    otherCode 3 z enc mat Γ H E mv m' = otherCode 2 z enc mat Γ H E mv m := by
  have : sieve Γ H E m' mv = sieve Γ H E m mv := by unfold sieve; rw [hs, ho]
  unfold otherCode; rw [if_neg (by decide), if_neg (by decide), this, hs]
theorem other_couples (inj : Injective enc) {ν} {m m' : Mem p π} {l : Log p π} {U U' : Part p π} (h : Twin ((m, l), U) ((m', l), U'))
    (hsig : SigOk enc m.state l m.book) {mv : Move p π} (hm : NoDeal mv m.state) :
    Coupled (fun r r' => DealAlike r r' ∨ Clash r.1.2.2) 1 0 (lawWith (ro law₂) (otherAt 2 z ν enc mat Γ H E mv m l) U)
      (lawWith (ro law₂) (otherAt 3 z ν enc mat Γ H E mv m' l) U') := by
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  have path : PathQ enc m.state l (fun _ => True) (otherCode 2 z enc mat Γ H E mv m) := by
    unfold otherCode; rw [if_neg (by decide)]
    exact (pq_sieve Γ H E m mv).bind fun mv' h' => pq_drive mat Γ H E inj _ mv' _ fun n M a o e => hm n M a o (h' n M a o e)
  simp only [otherAt, lawWith_map, other_eq hs ho, show ((2 : Stage) = 3) = False from eq_false (by decide), eq_self]
  refine Coupled.map ((inside_couples z ν rfl hs.symm ho h.book (fun _ _ h => h) l
    (Path.and_leaves path (same_other 2 z enc mat Γ H E hm)) (List.suffix_refl l) hsig h.tab).mono ?_ le_rfl le_rfl)
  rintro ⟨y, V⟩ ⟨_, V'⟩ (⟨rfl, ⟨-, sm⟩, -, -, hV⟩ | hc)
  · refine .inl ⟨rfl, rfl, rfl, rfl, ?_, hV.congr fun sid i => (sm.dealt sid i).symm⟩
    show openedAfter mv m _ = openedAfter mv m' _
    unfold openedAfter; rw [hs, ho]
  · exact .inr hc
theorem twin_step (ok : p.Ok) (hr : p.rows ≤ 2 ^ 24) (inj : Injective enc) (ω₁ : Coins p) {ω₂ : Fin p.procs → Digest}
    (x : In p π ⊕ Move p π) (s t : Whole p π) (h : Twin s t) (hg : Good 2 z (ω₁, ω₂) enc s.1 s.2) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Twin r.2 r'.2) ∨ Clash r.2.1.2 ∨ Dup r.2.1.1.state) 1 0
      (under (ro law₂) (host 2 z (ω₁, ω₂) enc mat Γ H E) x s) ((unif _).bind (lateAt z ω₂ enc mat Γ H E x t)) := by
  obtain ⟨⟨m, l⟩, U⟩ := s; obtain ⟨⟨m', l'⟩, U'⟩ := t
  obtain rfl : l = l' := h.log
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  unfold lateAt under
  rw [← PMF.map_bind]
  refine Coupled.map ?_
  cases x with
  | inl x =>
    simp only [host_read, PMF.bind_const, lawWith_map, show ((2 : Stage) = 3) = False from eq_false (by decide), eq_self,
      show ((2 : Stage) = 0) = False from eq_false (by decide), show ((3 : Stage) = 0) = False from eq_false (by decide)]
    exact Coupled.map ((look_couples z 0 rfl hs.symm ho (fun _ _ h => h) False x (fun _ _ _ _ _ => False.elim) h.tab).mono
      (fun _ _ e => .inl ⟨e.1, rfl, hs, h.book, ho, e.2⟩) le_rfl le_rfl)
  | inr mv =>
    by_cases hc : Clash l
    · simp only [host, if_pos hc, PMF.bind_const, lawWith_pure]
      exact Coupled.pure (.inr (.inl hc))
    obtain ⟨T, -, S⟩ := hg.sound hc
    simp only [host, if_neg hc, lawWith_map]
    rw [← PMF.map_bind]
    refine Coupled.map (Coupled.mono (Rel := fun r r' => DealAlike r r' ∨ Clash r.1.2.2 ∨ Dup r.1.2.1.state) ?_ ?_ le_rfl le_rfl)
    · rcases moveAt_cases z enc mat Γ H E mv m with ⟨n, M, a, o, c, x, rfl, hrec, hx, eq⟩ | ⟨hm, eq⟩
      · have eq' (ω) : moveAt 3 z ω enc mat Γ H E (.deal n M a o) m' l = dealAt 3 z ω enc c n x M a o m' l := by
          unfold moveAt; simp only [Move.proc, ← hs, hrec, hx]
        simp only [eq, eq']
        have F := (S.procs n x hx).honest
        exact (deal_couples enc z ok hr ω₁ ω₂ l hs ho h.book h.tab c hx F.1 F.2.1 M a o).mono
          (fun _ _ e => e.imp id .inr) le_rfl le_rfl
      · rcases moveAt_cases z enc mat Γ H E mv m' with ⟨n, M, a, o, c, x, rfl, hrec, hx, -⟩ | ⟨-, eq'⟩
        · rcases hm n M a o rfl with e | e <;> rw [hs] at e
          · rw [e] at hrec; cases hrec
          · rw [e] at hx; cases hx
        simp only [eq, eq', PMF.bind_const]
        exact (other_couples inj h (S.sigOk inj) hm).mono (fun _ _ e => e.imp id .inl) le_rfl le_rfl
    · rintro r r' e
      by_cases hc' : Clash r.1.2.2
      · simp only [if_pos hc']; exact .inr (.inl hc')
      rcases e with e | e | e
      · simp only [if_neg hc', if_neg (e.log ▸ hc')]
        exact .inl ⟨e.sent, e.log, e.state, e.book, e.opened, e.tab⟩
      · exact (hc' e).elim
      · simp only [if_neg hc']; exact .inr (.inr e)
theorem clash_stays (x : In p π ⊕ Move p π) (s : Whole p π) (hs : Clash s.1.2) :
    ∀ r ∈ (under (ro law₂) (host g z ω enc mat Γ H E) x s).support, Clash r.2.1.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | inl x => rw [host_read] at hy; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hy); exact hs
  | inr mv => simp only [host, if_pos hs] at hy; rw [mem_lawWith_pure.1 hy]; exact hs
theorem winsAt_under {H : Bytes → Out} (NG N : ℕ) (𝒜 : Adversary p π) : winsAt g z ω enc mat Γ H E NG N 𝒜 =
    mean (lawWith (under (ro law₂) (host g z ω enc mat Γ H E)) (𝒜 z.public) ((.empty, []), fun _ => none)) fun r =>
      Common.ind (Wins H E NG N r.1 r.2.1) := by
  rw [winsAt, lazy_eq_lawWith, mean_map]
  exact mean_lawWith_serve (ro law₂) _ _ _ _ _
theorem winsAt_le_one {H : Bytes → Out} (NG N : ℕ) (𝒜 : Adversary p π) : winsAt g z ω enc mat Γ H E NG N 𝒜 ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _
theorem redraws : Redraws := fun p π enc mat Γ _ H E 𝒜 NG N a ok _ hr inj _ => by
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (winsAt_le_one ..))
    (mean_mono _ fun z _ => ?_)
  rw [mean_unif_prod, mean_unif_prod, mean_comm, mean_comm (unif (Coins p))]
  refine mean_mono _ fun ω₂ _ => ?_
  dsimp only
  by_cases hω : Injective ω₂
  swap; · simp [ind_neg hω]
  simp only [ind_pos hω, one_mul, winsAt_under]
  rw [late_eq]
  refine mean_le _ fun ω₁ _ => ?_
  have key := coupled_till_bad (Rel := fun s t => Twin s t ∧ Good 2 z (ω₁, ω₂) enc s.1 s.2) (Bad := fun s => Clash s.1.2)
    (h := under (ro law₂) (host 2 z (ω₁, ω₂) enc mat Γ H E)) (h' := fun x s => (unif _).bind (lateAt z ω₂ enc mat Γ H E x s))
    (fun x s t h => (Coupled.supp (twin_step ok hr inj ω₁ x s t h.1 h.2)).mono (fun r r' ⟨e, hr, _⟩ => ?_) le_rfl le_rfl)
    clash_stays (𝒜 z.public) (s := ((.empty, []), fun _ => none)) (t := ((.empty, []), fun _ => none))
    (.inl ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ h => by simp at h, fun _ _ _ ⟨_, h, _⟩ => by simp [Mem.empty] at h⟩,
      good_empty ..⟩)
  · refine (key _ _ (fun _ => ind_le_one _) fun r r' e => ?_).trans (by rw [one_mul, add_zero])
    rcases e with ⟨e, t, -⟩ | e
    · refine ind_mono fun w => ?_
      unfold Wins at w ⊢
      rwa [← e, ← t.log, ← t.state]
    · rw [ind_neg fun w => w.1 e]; exact bot_le
  · have hg := good_under kept inj hω x s h.2 r hr
    by_cases hc : Clash r.2.1.2
    · exact .inr hc
    rcases e with e | e | ⟨n, n', x, y, a, b, ne, hx, hy, ha, hb, e₁, e₂⟩
    · exact .inl ⟨e.1, e.2, hg⟩
    · exact .inr e
    · obtain ⟨T, -, S⟩ := hg.sound hc
      exact (ne (S.one (apart_of hω) hc hx hy ha hb e₁ e₂)).elim
end Gyre.Keyed.Typed.Lifted
