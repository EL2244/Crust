import Gyre.Records.Quantum.Proof.RedrawGift
import Gyre.Records.Quantum.Proof.KeptDeal
import Gyre.Keyed.Proof.RedrawOnce
/-! # Uniform streams give uniform polynomials, items and parcels

Each polynomial of game 3 is read by one dealing at most, so it may be drawn when it is read. Then games 2 and 3 run alike until a
clash or a touch, after which game 2 is lost. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {g : Stage} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-! ## A polynomial is read once -/
def placeOf : In p π ⊕ Move p π → Option (Fin p.procs)
  | .inr (.deal n ..) => if h : n < p.procs then some ⟨n, h⟩ else none
  | _ => none
/-- A clash or a touch has come. -/
abbrev Stop (z : Seeds p.N π) (s : Mem p π × Log p π) : Prop := Clash s.2 ∨ Touch z s.1.book
/-- Process `n` deals no more. -/
def Spent (z : Seeds p.N π) (s : Mem p π × Log p π) (n : ℕ) : Prop := Stop z s ∨ ∃ y, s.1.state.procs[n]? = some y ∧ y.batch.isSome
abbrev Whole (p : Setup) (π : Primitives) := (Mem p π × Log p π) × Part p π
theorem checked_idle {σ} {x : Proc p π} {M a o} {ν inlaid} {m : Mem p π} {l : Log p π} {U : Part p π} :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged (checkList enc σ x M a o) l)) U).support,
      (r.1.1.1.isSome → x.batch = none ∧ ∀ i, (M i).isSome → i ∈ x.duty.who.com.members) ∧ l <:+ r.1.1.2 :=
  inside_post (leaves_of_path (pq_checkList σ x M a o))
theorem Becomes.batch {x y : Proc p π} {sid} (h : Becomes x sid y) : y.batch.isSome := by
  obtain ⟨b, e, -⟩ := Option.map_eq_some_iff.1 h.2.2; rw [e]; rfl
variable [Inhabited π.kem.EK]
theorem host_coins (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) {ω₁ ω₁' : Coins p} (ω₂ : Fin p.procs → Digest)
    (h : ∀ n ∈ placeOf x, ω₁ n = ω₁' n) : host 3 z (ω₁, ω₂) enc mat Γ H E x s = host 3 z (ω₁', ω₂) enc mat Γ H E x s := by
  cases x with
  | inl x => rw [host_read, host_read]
  | inr mv =>
    have : moveAt 3 z (ω₁, ω₂) enc mat Γ H E mv s.1 s.2 = moveAt 3 z (ω₁', ω₂) enc mat Γ H E mv s.1 s.2 := by
      rcases moveAt_cases z enc mat Γ H E mv s.1.state with ⟨n, M, a, o, x, rfl, -, eq⟩ | ⟨-, eq⟩
      · have : ω₁.of n = ω₁'.of n := by
          unfold Coins.of nth; split
          · next c => exact h _ (by simp [placeOf, c])
          · rfl
        rw [eq _ _ _ _ rfl, eq _ _ _ _ rfl, dealAt_tail, dealAt_tail]; simp only [this]
      · rw [eq _ _ _ _ rfl (by decide), eq _ _ _ _ rfl (by decide)]
    simp only [host, this]
/-- Game 3, where the move reads the polynomial `c`. -/
abbrev lateAt (z : Seeds p.N π) (ω₂ : Fin p.procs → Digest) (enc : Use × Digest → Bytes) (mat Γ H E) (x : In p π ⊕ Move p π)
    (s : Whole p π) (c : Rows p (Poly p)) := under (ro law₂) (host 3 z (fun _ => c, ω₂) enc mat Γ H E) x s
theorem late_unused {ω₂ : Fin p.procs → Digest} (x : In p π ⊕ Move p π) (s : Whole p π) (n : Fin p.procs) (hn : placeOf x = some n) (r)
    (hr : Spent z s.1 n ∨ ¬ Spent z r.2.1 n) (c c') : lateAt z ω₂ enc mat Γ H E x s c r = lateAt z ω₂ enc mat Γ H E x s c' r := by
  obtain ⟨⟨m, l⟩, U⟩ := s
  obtain _ | mv := x
  · cases hn
  by_cases hc : Clash l ∨ Touch z m.book
  · simp only [lateAt, under, host, if_pos hc]
  rcases moveAt_cases z enc mat Γ H E mv m.state with ⟨k, M, a, o, x, rfl, hx, eq⟩ | ⟨-, eq⟩
  swap; · simp only [lateAt, under, host, eq 3 _ m _ rfl (by decide)]
  obtain rfl : k = n := by simp only [placeOf] at hn; split at hn <;> cases hn; rfl
  simp only [lateAt, under, host, if_neg hc, eq _ _ m _ rfl, dealAt_tail, lawWith_map, lawWith_seq, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (lawWith (ro law₂) (inside z (nth ω₂) True m (logged (checkList enc m.state.seeds x M a o) l)) U).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 hy, zero_mul, zero_mul]
  have h1 := (checked_idle y hy).1
  obtain ⟨⟨⟨res, l₁⟩, b⟩, V⟩ := y
  cases res with
  | none => rfl
  | some sid =>
    rcases hr with (hr | ⟨y, h2, h3⟩) | hr
    · exact (hc hr).elim
    · rw [hx] at h2; cases h2; simp [(h1 rfl).1] at h3
    refine congrArg _ (((PMF.apply_eq_zero_iff _ _).2 ?_).trans ((PMF.apply_eq_zero_iff _ _).2 ?_).symm)
    all_goals
      intro h
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      obtain ⟨⟨y, hy, e⟩, -⟩ := tail_support w hw
      apply hr
      dsimp only
      split
      · next h => exact .inl h
      · exact .inr ⟨y, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, hy.batch⟩
theorem spent_stays (x : In p π ⊕ Move p π) (s : Whole p π) :
    ∀ r ∈ (under (ro law₂) (host 3 z ω enc mat Γ H E) x s).support, ∀ n, Spent z s.1 n → Spent z r.2.1 n := by
  obtain ⟨⟨m, l⟩, U⟩ := s
  intro r hr n hs
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | inl x => rw [host_read] at hy; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hy); exact hs
  | inr mv =>
    by_cases hc : Clash l ∨ Touch z m.book
    · simp only [host, if_pos hc] at hy; rw [mem_lawWith_pure.1 hy]; exact hs
    simp only [host, if_neg hc, lawWith_map] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    dsimp only
    split
    · next h => exact .inl h
    obtain ⟨y, h1, h2⟩ := hs.resolve_left hc
    rcases moveAt_cases z enc mat Γ H E mv m.state with ⟨k, M, a, o, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq _ _ _ _ rfl, dealAt_tail] at hw
      obtain ⟨⟨⟨⟨res, l₁⟩, b⟩, V⟩, -, hw⟩ := mem_lawWith_seq.1 hw
      cases res with
      | none => rw [mem_lawWith_pure.1 hw]; exact .inr ⟨y, h1, h2⟩
      | some sid =>
        obtain ⟨⟨v, hv, e⟩, -⟩ := tail_support w hw
        by_cases hk : k = n
        · subst hk; exact .inr ⟨v, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, hv.batch⟩
        · exact .inr ⟨y, by rw [e]; exact (List.getElem?_set_ne hk).trans h1, h2⟩
    · rw [eq _ _ _ _ rfl (by decide), otherAt, lawWith_map] at hw
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      obtain ⟨y', e₁, -, e₂, -⟩ := (inside_post (same_other z enc mat Γ H E (m := { m with gifts := _ }) hm) v hv).1.keep n y h1
      exact .inr ⟨y', e₁, by rw [e₂]; exact h2⟩
theorem late_eq {α : Type} (ω₂ : Fin p.procs → Digest) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α)
    (φ : α × Whole p π → ℝ≥0∞) (s : Whole p π) :
    mean (unif (Coins p)) (fun ω₁ => mean (lawWith (under (ro law₂) (host 3 z (ω₁, ω₂) enc mat Γ H E)) A s) φ) =
      mean (lawWith (fun x s => (unif _).bind (lateAt z ω₂ enc mat Γ H E x s)) A s) φ := by
  rw [← Keyed.Shape.once (lateAt z ω₂ enc mat Γ H E) placeOf 0 (fun _ => True) (fun s n => Spent z s.1 n) (fun x s e c c' => ?_)
    (fun x s n e u c c' => PMF.ext fun r => late_unused x s n e r (.inl u) c c') (fun x s n e r u => late_unused x s n e r (.inr u))
    (fun x s c _ r hr => ⟨trivial, fun n => spent_stays x s r hr n⟩) A _ trivial]
  · refine congrArg _ (funext fun ω₁ => ?_)
    have : under (ro law₂) (host 3 z (ω₁, ω₂) enc mat Γ H E) = fun x s => lateAt z ω₂ enc mat Γ H E x s ((placeOf x).elim 0 ω₁) := by
      funext x s
      unfold lateAt under
      rw [host_coins (ω₁ := ω₁) (ω₁' := fun _ => (placeOf x).elim 0 ω₁) x _ ω₂ fun n e => by rw [Option.mem_def.1 e]; rfl]
    rw [this]
  · unfold lateAt under; rw [host_coins (ω₁ := fun _ => c) (ω₁' := fun _ => c') x _ ω₂ fun n e' => by rw [e] at e'; cases e']

/-! ## The gifts that game 2 has drawn -/
theorem sound_of {s : Mem p π × Log p π} {U : Part p π} (h : Good g z ω enc s U) (hc : ¬ Stop z s) :
    ∃ T : Table p π, Sound T z (nth ω.2) (g = 3) enc s.1 s.2 :=
  let ⟨T, hT⟩ := exists_extends law₂ U; ⟨T, h.resolve_left hc T hT⟩
theorem past_step (inj : Injective enc) (hω : Injective ω.2) (hz : Apart z) (x : In p π ⊕ Move p π) (s : Whole p π)
    (hg : Good 2 z ω enc s.1 s.2) (h : Past z s.1.1.state s.1.1.gifts s.1.2 s.2) :
    ∀ r ∈ (under (ro law₂) (host 2 z ω enc mat Γ H E) x s).support, Stop z r.2.1 ∨ Past z r.2.1.1.state r.2.1.1.gifts r.2.1.2 r.2.2 := by
  obtain ⟨⟨m, l⟩, U⟩ := s
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | inl x =>
    rw [host_read, show ((2 : Stage) = 0) = False from eq_false (by decide)] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hy)
    exact .inr (h.on (Same.refl _).onward (fun _ => id) fun K ct sid V i j e =>
      (Path.fills law₂ (look_gives z 0 False _ m x) _ w hw _ e).imp id fun q => (q _ _ _ _ _ _ rfl).2.1.elim)
  | inr mv =>
    by_cases hc : Clash l ∨ Touch z m.book
    · simp only [host, if_pos hc] at hy; rw [mem_lawWith_pure.1 hy]; exact .inl hc
    simp only [host, if_neg hc, lawWith_map] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    dsimp only
    split
    · next h => exact .inl h
    rename_i hc'
    refine .inr ?_
    rcases moveAt_cases z enc mat Γ H E mv m.state with ⟨k, M, a, o, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq _ _ _ _ rfl, dealAt_tail] at hw
      obtain ⟨⟨⟨⟨res, l₁⟩, b⟩, V⟩, hv, hw⟩ := mem_lawWith_seq.1 hw
      have c₁ := checked_idle _ hv
      have c₂ := once_inside (post := fun _ _ => False) (.plain ((pq_checkList ..).imp fun _ _ => trivial)) _ _ _ hv
      cases res with
      | none =>
        rw [mem_lawWith_pure.1 hw]
        exact h.on (Same.refl _).onward c₁.2.subset fun _ _ _ _ _ _ e => (c₂ _ _ _ _ _ _ e).imp id False.elim
      | some sid =>
        obtain ⟨⟨v, -, e₁⟩, e₂, e₃, e₄⟩ := tail_support w hw
        rw [e₁, e₂]
        exact h.on (onward_deal hx (c₁.1 rfl).1) (c₁.2.trans e₃).subset fun _ _ _ _ _ _ e => (c₂ _ _ _ _ _ _ (e₄ _ _ _ _ _ _ e)).imp id False.elim
    · rw [eq _ _ _ _ rfl (by decide), otherAt, lawWith_map] at hw
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      obtain ⟨T, S⟩ := sound_of hg hc
      have c := inside_post (same_other z enc mat Γ H E (m := { m with gifts := _ }) hm) v hv
      exact (h.note S (apart_of hω) (fun q => hc (.inl q)) hz mv).1.on c.1.onward c.2.subset
        (other_run inj hz (fun q => hc (.inr q)) (hg.resolve_left hc) hm v hv fun q => hc' (.inl q))

/-! ## Games 2 and 3 side by side -/
structure Twin (u u' : Whole p π) : Prop where
  log : u.1.2 = u'.1.2
  mem : Alike u.1.1 u'.1.1
  tab : Matches u'.1.1 u.2 u'.2
/-- Two processes have dealt at one address. -/
def Dup (t : State p π) : Prop := ∃ (n n' : ℕ) (x y : Proc p π) (a b : Batch p π), n ≠ n' ∧ t.procs[n]? = some x ∧
  t.procs[n']? = some y ∧ x.batch = some a ∧ y.batch = some b ∧ a.sid = b.sid ∧ x.num x.party = y.num y.party
omit [Inhabited π.kem.EK] in
theorem dup_of {s : State p π} {n : ℕ} {x y w : Proc p π} (hx : s.procs[n]? = some x) (hxb : x.batch = none) {sid : Digest}
    (hy : Becomes x sid y) (hd : DealerAt s (sid, x.num x.party) w) : Dup { s with procs := s.procs.set n y } := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hd.1.1
  obtain ⟨b, hb, e⟩ := hd.1.batch
  obtain ⟨a, ha, e'⟩ := Option.map_eq_some_iff.1 hy.2.2
  have ne : n ≠ k := fun e' => by subst e'; rw [hx] at hk; cases hk; rw [hxb] at hb; cases hb
  exact ⟨n, k, y, w, a, b, ne, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1,
    (List.getElem?_set_ne ne).trans hk, ha, hb, e'.trans e.symm, by rw [Proc.num, hy.1, hy.2.1]; exact hd.2.symm⟩
theorem deal_couples (hr : p.rows ≤ 2 ^ 24) (ω₁ : Coins p) (ω₂ : Fin p.procs → Digest) {m m' : Mem p π} {l : Log p π}
    {U U' : Part p π} (A : Alike m m') (h : Matches m' U U') {T inlaid} (S : Sound T z (nth ω₂) inlaid enc m l) {n : ℕ} {x : Proc p π}
    (hx : m.state.procs[n]? = some x) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) :
    Coupled (fun r r' => DealAlike r r' ∨ Dup r.1.2.1.state) 1 0 (lawWith (ro law₂) (dealAt 2 z (ω₁, ω₂) enc n x M a o m l) U)
      ((unif (Rows p (Poly p))).bind fun c => lawWith (ro law₂) (dealAt 3 z ((fun _ => c), ω₂) enc n x M a o m' l) U') := by
  have F := S.procs n x hx
  have ofc (c : Rows p (Poly p)) : Coins.of (p := p) (fun _ => c) n = c := by simp [Coins.of, nth, F.honest.2.1]
  simp only [dealAt_tail, ofc, show ((2 : Stage) = 3) = False from eq_false (by decide), lawWith_seq, ← A.state]
  rw [PMF.bind_comm (unif (Rows p (Poly p)))]
  refine Coupled.then' (Coupled.supp (inside_couples z _ A.dealt A.opened A.book _ l h)) ?_
  rintro ⟨⟨⟨res, l₁⟩, bk⟩, V⟩ ⟨_, V'⟩ ⟨⟨rfl, hV⟩, hs, -⟩
  have A' : Alike { m with book := bk } { m' with book := bk } := ⟨A.state, rfl, A.dealt, A.opened, A.gifts⟩
  rcases res with _ | ⟨sid, links⟩
  · simp only [Option.elim_none, lawWith_pure, PMF.bind_const]
    exact Coupled.pure (.inl ⟨rfl, rfl, ⟨rfl, rfl, A.dealt, A.opened, A.gifts⟩, hV⟩)
  obtain ⟨hxb, hM⟩ := (checked_idle _ hs).1 rfl
  simp only [Option.elim_some]
  by_cases hd : m'.Dealt sid (x.num x.party)
  · refine Coupled.of_left _ fun r hr _ => .inr ?_
    obtain ⟨⟨y, hy, e⟩, -⟩ := tail_support r hr
    obtain ⟨w, hw⟩ := S.dealt_at.1 (show m.Dealt sid (x.num x.party) by unfold Mem.Dealt; rw [A.dealt]; exact hd)
    rw [e]; exact dup_of hx hxb hy hw
  · exact (tail_couples enc z _ hr ⟨F.ok, hM, fun l hl => F.num_le (hM l hl)⟩ _ l₁ (m := { m with book := bk })
      (m' := { m' with state := m.state, book := bk }) ⟨rfl, rfl, A.dealt, A.opened, A.gifts⟩ hV n o hd links).mono (fun _ _ => .inl) le_rfl le_rfl
theorem other_couples {ν} {m m' : Mem p π} (l : Log p π) {U U' : Part p π} (A : Alike m m') (h : Matches m' U U') (mv : Move p π) :
    Coupled DealAlike 1 0 (lawWith (ro law₂) (otherAt z ν enc mat Γ H E False mv m l) U)
      (lawWith (ro law₂) (otherAt z ν enc mat Γ H E True mv m' l) U') := by
  have e : otherCode z enc mat Γ H E mv m' = otherCode z enc mat Γ H E mv m := by
    unfold otherCode sieve; rw [A.state, A.opened]
  simp only [otherAt, lawWith_map, e]
  refine Coupled.map ((inside_couples z ν A.dealt A.opened A.book _ l h).mono ?_ le_rfl le_rfl)
  rintro ⟨y, V⟩ ⟨_, V'⟩ ⟨rfl, hV⟩
  refine ⟨rfl, rfl, ⟨rfl, rfl, A.dealt, ?_, A.gifts⟩, hV⟩
  show openedAfter mv m _ = openedAfter mv m' _
  unfold openedAfter; rw [A.state, A.opened]
theorem twin_step (hr : p.rows ≤ 2 ^ 24) (hz : Apart z) (ω₁ : Coins p) {ω₂ : Fin p.procs → Digest} (hω : Injective ω₂)
    (x : In p π ⊕ Move p π) (s t : Whole p π) (h : Twin s t) (hg : Good 2 z (ω₁, ω₂) enc s.1 s.2) (hp : Past z s.1.1.state s.1.1.gifts s.1.2 s.2) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Twin r.2 r'.2) ∨ Stop z r.2.1 ∨ Dup r.2.1.1.state) 1 0
      (under (ro law₂) (host 2 z (ω₁, ω₂) enc mat Γ H E) x s) ((unif _).bind (lateAt z ω₂ enc mat Γ H E x t)) := by
  obtain ⟨⟨m, l⟩, U⟩ := s; obtain ⟨⟨m', l'⟩, U'⟩ := t
  obtain rfl : l = l' := h.log
  have A : Alike m m' := h.mem
  unfold lateAt under
  rw [← PMF.map_bind]
  refine Coupled.map ?_
  cases x with
  | inl x =>
    simp only [host_read, PMF.bind_const, lawWith_map, show ((2 : Stage) = 3) = False from eq_false (by decide), eq_self,
      show ((2 : Stage) = 0) = False from eq_false (by decide), show ((3 : Stage) = 0) = False from eq_false (by decide)]
    exact Coupled.map ((look_couples z 0 A.dealt A.opened False x h.tab).mono (fun _ _ e => .inl ⟨e.1, rfl, A, e.2⟩) le_rfl le_rfl)
  | inr mv =>
    by_cases hc : Clash l ∨ Touch z m.book
    · simp only [host, if_pos hc, lawWith_pure]
      exact Coupled.of_left _ fun r hr _ => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inr (.inl hc)
    obtain ⟨T, S⟩ := sound_of hg hc
    simp only [host, if_neg hc, if_neg (A.book ▸ hc), lawWith_map]
    rw [← PMF.map_bind]
    refine Coupled.map (Coupled.mono (Rel := fun r r' => DealAlike r r' ∨ Dup r.1.2.1.state) ?_ ?_ le_rfl le_rfl)
    · rcases moveAt_cases z enc mat Γ H E mv m.state with ⟨n, M, a, o, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
      · simp only [eq _ _ m _ rfl, eq _ _ m' _ A.state.symm]
        exact deal_couples hr ω₁ ω₂ A h.tab S hx M a o
      · simp only [eq 2 _ m _ rfl (by decide), eq 3 _ m' _ A.state.symm (by decide), PMF.bind_const,
          show ((2 : Stage) = 3) = False from eq_false (by decide), eq_self, ← A.gifts]
        have k := (hp.note (Γ := Γ) (H := H) (E := E) S (apart_of hω) (fun q => hc (.inl q)) hz mv).2
        generalize noteOf z Γ H E m.state m.gifts mv = gf at k ⊢
        refine (other_couples l (m := { m with gifts := gf }) (m' := { m' with gifts := gf }) ⟨A.state, A.book, A.dealt, A.opened, rfl⟩
          ⟨h.tab.same, h.tab.free, h.tab.stream, h.tab.full, fun K ct sid V i j => ?_⟩ mv).mono (fun _ _ => .inl) le_rfl le_rfl
        have q := h.tab.give K ct sid V i j
        dsimp only at q k ⊢
        cases e : U' (PG K ct sid V i j) with
        | none => rw [q, e]; rfl
        | some w => rw [k K ct sid V i j (by rw [q, e]; simp), q, e, A.gifts]
    · rintro r r' e
      by_cases hc' : Clash r.1.2.2 ∨ Touch z r.1.2.1.book
      · simp only [if_pos hc']; exact .inr (.inl hc')
      rcases e with e | e
      · simp only [if_neg hc', if_neg (e.log ▸ e.mem.book ▸ hc')]
        exact .inl ⟨e.sent, e.log, e.mem, e.tab⟩
      · simp only [if_neg hc']; exact .inr (.inr e)
theorem stop_stays (x : In p π ⊕ Move p π) (s : Whole p π) (hs : Stop z s.1) :
    ∀ r ∈ (under (ro law₂) (host g z ω enc mat Γ H E) x s).support, Stop z r.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | inl x => rw [host_read] at hy; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hy); exact hs
  | inr mv => simp only [host, if_pos hs] at hy; rw [mem_lawWith_pure.1 hy]; exact hs
theorem winsAt_under {H : Bytes → Out} (NG N : ℕ) (𝒜 : Adversary p π) : winsAt g z ω enc mat Γ H E NG N 𝒜 =
    mean (lawWith (under (ro law₂) (host g z ω enc mat Γ H E)) (𝒜 z.public) ((.empty, []), fun _ => none)) fun r =>
      Common.ind (Wins g z H E NG N r.1 r.2.1) := by
  rw [winsAt, lazy_eq_lawWith, mean_map]
  exact mean_lawWith_serve (ro law₂) _ _ _ _ _
theorem winsAt_le_one {H : Bytes → Out} (NG N : ℕ) (𝒜 : Adversary p π) : winsAt g z ω enc mat Γ H E NG N 𝒜 ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _
end Gyre.Records.Typed.Lifted.Redraw
namespace Gyre.Records.Typed.Lifted
open Common Classical Function Redraw
open Gyre.Engine (Coins)
theorem redraws_of (kept : Kept) : Redraws := fun p π _ enc mat Γ _ H E 𝒜 NG N a ⟨_, hr, _, inj⟩ _ => by
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (winsAt_le_one ..))
    (mean_mono _ fun z _ => ?_)
  rw [mean_unif_prod, mean_unif_prod, mean_comm, mean_comm (unif (Coins p))]
  refine mean_mono _ fun ω₂ _ => ?_
  dsimp only
  by_cases h₀ : Apart z ∧ Injective ω₂
  swap; · simp [ind_neg h₀]
  simp only [ind_pos h₀, one_mul, winsAt_under]
  obtain ⟨hz, hω⟩ := h₀
  rw [late_eq]
  refine mean_le _ fun ω₁ _ => ?_
  have key := coupled_till_bad (Rel := fun s t => Twin s t ∧ Good 2 z (ω₁, ω₂) enc s.1 s.2 ∧ Past z s.1.1.state s.1.1.gifts s.1.2 s.2)
    (Bad := fun s => Stop z s.1)
    (h := under (ro law₂) (host 2 z (ω₁, ω₂) enc mat Γ H E)) (h' := fun x s => (unif _).bind (lateAt z ω₂ enc mat Γ H E x s))
    (fun x s t h => (Coupled.supp (twin_step hr hz ω₁ hω x s t h.1 h.2.1 h.2.2)).mono (fun r r' ⟨e, hr, _⟩ => ?_) le_rfl le_rfl)
    stop_stays (𝒜 z.public) (s := ((.empty, []), fun _ => none)) (t := ((.empty, []), fun _ => none))
    (.inl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ ⟨_, h, _⟩ => (List.not_mem_nil h).elim,
      fun _ _ _ _ _ _ => rfl⟩, good_empty .., fun _ _ _ _ _ _ h => (h rfl).elim, fun _ _ _ h => (h rfl).elim⟩)
  · refine (key _ _ (fun _ => ind_le_one _) fun r r' e => ?_).trans (by rw [one_mul, add_zero])
    rcases e with ⟨e, t, -⟩ | e
    · refine ind_mono fun w => ?_
      unfold Wins Split at w ⊢
      rw [← e, ← t.log, ← t.mem.state, ← t.mem.book, ← t.mem.gifts]
      refine ⟨w.1, ?_⟩
      have := w.2
      split at this
      · exact absurd this (by decide)
      · rwa [if_neg ‹_›]
    · rw [ind_neg fun w => e.elim w.1 fun q => absurd (if_pos q ▸ w.2) (by decide)]; exact bot_le
  · have hg := good_under kept inj hω hz x s h.2.1 r hr
    by_cases hc : Stop z r.2.1
    · exact .inr hc
    rcases e with e | e | ⟨n, n', x, y, a, b, ne, hx, hy, ha, hb, e₁, e₂⟩
    · exact .inl ⟨e.1, e.2, hg, (past_step inj hω hz x s h.2.1 h.2.2 r hr).resolve_left hc⟩
    · exact .inr e
    · obtain ⟨T, S⟩ := sound_of hg hc
      exact (ne (S.one_at (apart_of hω) (fun q => hc (.inl q)) hx hy ha hb e₁ e₂)).elim
theorem redraws : Redraws := redraws_of kept
end Gyre.Records.Typed.Lifted
