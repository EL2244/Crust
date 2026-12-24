import Refine.Nilas.Witness.Seeded
import Refine.Nilas.Witness.HostProof
import Refine.Nilas.Witness.Stock
import Refine.Nilas.Proof.Seeded.Offer
import Refine.Nilas.Proof.Seeded.Twin
/-! # The proofs of the witnesses on the streams -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open Refine.Nilas.Code

theorem lax_streams (row) : Streams (apartCalls row).toOutside := fun g a _ => Witness.calls_run _ (by
  have := Witness.max_ge
  refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩
  · obtain rfl := Option.some.inj h; simp only [seedKey_length, List.length_nil]; omega
  · obtain rfl := Option.some.inj h; simp only [List.length_replicate]; omega)
open Fips204 Fips204.Derived in
theorem streamsLive : StreamsLive := fun Y G Λ => by
  refine ⟨⟨outsideWith _ (fun g a => standardAnswers (xofOf (Λ.long fun x => g (.h x)) (setG G a)))
    (fun g a x hx => out_long _ (setG G a) hx) (fun g a => ?_) (fun g a => standard_short _ g a _), setG G, setAt_setG G,
    fun g a => standard_is _ g a _⟩, fun g a _ => Witness.calls_run _ (standard_short _ g a _)⟩
  obtain ⟨A, hA, e⟩ := (setAt_setG G a).1
  show matrixOf (setG G a) _ _ = _
  rw [matrixOf, Option.mem_def.1 hA]; exact e

variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party) (weak : Bool) (u : (c : Cell) → c.Ans) (v : Dig)
/-- Two states of the code that hold one state of the model. -/
def Both (s s' : Code.State) : Prop := ∃ t m, Code.Rel (Y := Y) (C.O g a) ps s t m ∧ Code.Rel (Y := Y) (C.O g a) ps s' t m
/-- No party offers twice, and none in `l` offers. -/
def Once {α : Type} : Prog (Code.Move Y) Code.Move.Reply α → List ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, l => ∀ b, Once (k b) l
  | .ask x k, l => match x with
    | .offer p _ _ => p ∉ l ∧ ∀ r, Once (k r) (p :: l)
    | _ => ∀ r, Once (k r) l
def after : Code.Move Y → List ℕ → List ℕ | .offer p _ _, l => p :: l | _, l => l
abbrev named' (x : Code.Move Y) (s : State) := (naming v x).serve (host weak C.X (C.O g a) u) s
variable (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) (good : Good C g a ps)
include H ok good
theorem both_step (x : Code.Move Y) {s s'} (h : Both C g a ps s s') {y} (hy : y ∈ (onCode C g a x s).support) :
    ∃ y' ∈ (onCode C g a x s').support, y.1 = y'.1 ∧ Both C g a ps y.2 y'.2 := by
  obtain ⟨t, m, r, r'⟩ := h
  obtain ⟨z, hz, e, k⟩ := mem_of_coupled (follows H Y C g a ps x ok good s t m r) hy
  obtain ⟨y', hy', e', k'⟩ := mem_of_coupled (coupled_symm (follows H Y C g a ps x ok good s' t m r')) hz
  exact ⟨y', hy', e.trans e'.symm, _, _, k, k'⟩
omit H ok good in
theorem drawn_mem {α : Type} (f : Dig → Fresh → α) (seed D) :
    f seed D ∈ ((unif Dig).bind fun seed => (unif Fresh).bind fun D => PMF.pure (f seed D)).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2
    ⟨D, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
include hS
theorem offer_both {p x i} {s : State} {s'} (h : Both C g a ps s.code s') (new : ∀ e ∈ s.offered, e.1 ≠ p) {y}
    (hy : y ∈ (Common.fixed g (host weak C.X (C.O g a) u (.offer p x i v) s)).support) :
    ∃ y' ∈ (onCode C g a (.offer p x i) s').support, y.1 = y'.1 ∧ Both C g a ps y.2.code y'.2 ∧
      ∀ e ∈ y.2.offered, e.1 = p ∨ e ∈ s.offered := by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  have idle {z : Said × Code.State} (hz : z ∈ (onCode C g a (.offer p x i) s.code).support) :
      ∃ y' ∈ (onCode C g a (.offer p x i) s').support, z.1 = y'.1 ∧ Both C g a ps z.2 y'.2 ∧
        ∀ e ∈ s.offered, e.1 = p ∨ e ∈ s.offered := by
    obtain ⟨y', h1, h2, h3⟩ := both_step C g a ps H ok good _ h hz
    exact ⟨y', h1, h2, h3, fun _ => .inr⟩
  obtain ⟨t, m, r, r'⟩ := h
  rcases hx : s.code.parties[p]? with _ | ⟨seed₀, lasting, _ | id⟩
  · exact idle (z := (none, s.code)) (by simp only [onCode, Code.host, hx]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  · exact idle (z := (none, s.code)) (by simp only [onCode, Code.host, hx]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  dsimp only
  by_cases c : p ∉ s.code.corrupt ∧ Listed Y (bytes x.val) i.val (bytes id.public.val)
  swap
  · rw [if_neg fun k => c ⟨k.1, k.2.1⟩]
    exact idle (z := (none, _)) (by simp only [onCode, Code.host, hx, if_neg c]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  rw [if_pos ⟨c.1, c.2, fun _ k => new _ k rfl⟩]
  have hid : ∃ u ∈ ps[p]?, u.id = some id := ⟨_, r.parties ▸ hx, rfl⟩
  generalize hh : ans (C.O g a) Y.set Y.row.b (.list (listOf (bytes x.val)).1) = hash
  have hin : (if weak then put 64 lasting (rest v hash (Nilas.le 1 i.val)) else
      put 0 (if weak then v else u (.inr s.code.next)) (rest v hash (Nilas.le 1 i.val))) =
      List.ofFn (if weak then v else u (.inr s.code.next) : Dig) ++ List.ofFn (if weak then lasting else v) ++ List.ofFn hash ++
        Nilas.le 1 i.val := by
    cases weak
    exacts [put_rest0 .., put_rest64 ..]
  rw [hin]
  generalize (if weak then v else u (.inr s.code.next) : Dig) = seed
  generalize hD : u (.inl (false, _)) = D
  obtain ⟨r₁, v₁, e1, e2, -, -, k1⟩ := offer_step_streams C g a ps H ok hS c.2 hid (fun z => u (.inl z)) seed
    (if weak then lasting else v) D (congrArg Y.shareFrom (hD.symm.trans (by rw [hh])))
  obtain ⟨r₂, v₂, e3, e4, -, k2⟩ := offer_step C g a ps H ok c.2 hid seed lasting D
  obtain rfl : v₁ = v₂ := Option.some.inj (e2.symm.trans e4)
  have hπ := Equiv.swap_apply_left (invFun Y.shareFrom (Y.shareFrom D)) D
  have up {s : Code.State} (r : Code.Rel (Y := Y) (C.O g a) ps s t m) {w} (k : RunRel (C.O g a) ps w
      ⟨p, 0, 0, fun _ => none, (seed, Equiv.swap (invFun Y.shareFrom (Y.shareFrom D)) D), fun _ => none, []⟩ v₁.1) :
      Code.Rel (Y := Y) (C.O g a) ps { s with runs := update s.runs s.next (some w), next := s.next + 1 }
        { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none,
          (seed, Equiv.swap (invFun Y.shareFrom (Y.shareFrom D)) D), fun _ => none, []⟩), next := t.next + 1 }
        { m with runs := update m.runs m.next (some v₁.1), next := m.next + 1 } :=
    ⟨r.sound, r.keys, r.corrupt, r.noted, congrArg (· + 1) r.next, congrArg (· + 1) r.counted, r.log,
      by simpa only [r.next, r.counted] using (r.update m.next k).runs, r.parties, r.coins⟩
  rw [e1]
  refine ⟨(_, { s' with runs := update s'.runs s'.next (some r₂), next := s'.next + 1 }), ?_, rfl,
    ⟨_, _, up r (k1 _ hπ), up r' (k2 _ hπ)⟩, fun e he => (List.mem_cons.1 he).imp_left fun k => congrArg Prod.fst k⟩
  simp only [onCode, Code.host, r'.parties, ← r.parties, hx]
  rw [if_pos ⟨(r'.corrupt.trans r.corrupt.symm) ▸ c.1, c.2⟩]
  show _ ∈ ((unif Dig).bind fun seed => (unif Fresh).bind fun D => PMF.pure _).support
  refine (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2
    ⟨D, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 ?_⟩⟩
  simp only [e3]
theorem commit_both {ℓ} {s : State} {s'} (h : Both C g a ps s.code s') {y}
    (hy : y ∈ (Common.fixed g (host weak C.X (C.O g a) u (.commit ℓ v) s)).support) :
    ∃ y' ∈ (onCode C g a (.commit ℓ) s').support, y.1 = y'.1 ∧ Both C g a ps y.2.code y'.2 ∧ y.2.offered = s.offered := by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  generalize hD : Option.elim _ (0 : Fresh) _ = D
  have mem (s : Code.State) : onRun ℓ s (@commit (C.X (drawing (C.O g a) v D)) (v, D)) ∈ (onCode C g a (.commit ℓ) s).support :=
    drawn_mem (fun seed D => onRun ℓ s (@commit (C.X (drawing (C.O g a) seed D)) (seed, D))) v D
  by_cases live : ∃ w ∈ s.code.runs ℓ, w.p ∉ s.code.corrupt ∧ ∃ sh, shareOf w.stage = some sh
  swap
  · have e : onRun ℓ s.code (@commit (C.X (streams (C.O g a) fun z => u (.inl z))) (v, D)) =
        onRun ℓ s.code (@commit (C.X (drawing (C.O g a) v D)) (v, D)) := by
      unfold onRun
      split
      · next w hw =>
        split
        · rfl
        · next hc =>
          cases e : w.stage <;> first
            | exact (live ⟨w, hw, hc, _, by rw [e]; rfl⟩).elim
            | simp only [commit, e]
      · rfl
    obtain ⟨y', h1, h2, h3⟩ := both_step C g a ps H ok good _ h (mem s.code)
    dsimp only
    rw [e]
    exact ⟨y', h1, h2, h3, rfl⟩
  obtain ⟨w, hw, hc, sh, hsh⟩ := live
  obtain ⟨t, m, r, r'⟩ := h
  have k := r.runs ℓ
  have k' := r'.runs ℓ
  rw [Option.mem_def.1 hw] at k hD
  rcases e3 : t.runs ℓ with _ | tn <;> rcases e4 : m.runs ℓ with _ | z <;> rw [e3, e4] at k k' <;> try exact k.elim
  rcases e2 : s'.runs ℓ with _ | w' <;> rw [e2] at k' <;> try exact k'.elim
  have st : tn.stage = 1 ∨ tn.stage = 2 := by
    have := k.2.2.2.2.2.1
    cases e : w.stage <;> rw [e] at this hsh <;> first | exact .inl this.1 | exact .inr this.1 | cases hsh
  obtain ⟨u₁, v₁, e5, e6, -, k1⟩ := commit_step_streams C g a ps H ok hS k (fun z => u (.inl z)) v D hsh (by
    rw [← hD, Option.bind_some, hsh, Option.elim_some, put_rest64])
  obtain ⟨u₂, v₂, e7, e8, k2⟩ := commit_step C g a ps H ok k' st v D
  obtain rfl : v₁ = v₂ := Option.some.inj (e6.symm.trans e8)
  have hπ := Equiv.swap_apply_left (invFun Y.nonceFrom (Y.nonceFrom D)) D
  have k1 := k1 _ hπ
  have k2 := k2 _ hπ
  have hc' : w'.p ∉ s'.corrupt := by rw [r'.corrupt, ← r.corrupt, ← k'.1, k.1]; exact hc
  refine ⟨_, mem s', ?_⟩
  simp only [onRun, Option.mem_def.1 hw, e2, if_neg hc, if_neg hc', e5, e7]
  rcases v₁ with ⟨_ | _, z'⟩
  all_goals exact ⟨k1.1.trans k2.1.symm, ⟨_, _, r.update ℓ k1.2, r'.update ℓ k2.2⟩, trivial⟩
theorem step_both (x : Code.Move Y) {s : State} {s'} (h : Both C g a ps s.code s') {l : List ℕ} (hl : ∀ e ∈ s.offered, e.1 ∈ l)
    (new : ∀ p y i, x = .offer p y i → p ∉ l) {y} (hy : y ∈ (Common.fixed g (named' C g a weak u v x s)).support) :
    ∃ y' ∈ (onCode C g a x s').support, y.1 = y'.1 ∧ Both C g a ps y.2.code y'.2 ∧ ∀ e ∈ y.2.offered, e.1 ∈ after x l := by
  have quiet (e : named' C g a weak u v x s = (fun r => (r.1, ⟨r.2, s.offered⟩)) <$> Code.host C.X (C.O g a) x s.code)
      (e' : after x l = l) :
      ∃ y' ∈ (onCode C g a x s').support, y.1 = y'.1 ∧ Both C g a ps y.2.code y'.2 ∧ ∀ e ∈ y.2.offered, e.1 ∈ after x l := by
    rw [e] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_bind g _ _).symm ▸ hy :)
    obtain ⟨y', h1, h2, h3⟩ := both_step C g a ps H ok good x h hz
    exact ⟨y', h1, h2, h3, e'.symm ▸ hl⟩
  cases x with
  | offer p x i =>
    obtain ⟨y', h1, h2, h3, h4⟩ := offer_both C g a ps weak u v H ok hS good h (fun e he (k : e.1 = p) => new _ _ _ rfl (k ▸ hl e he)) hy
    exact ⟨y', h1, h2, h3, fun e he => (h4 e he).elim (fun k => k ▸ List.mem_cons_self) fun k => List.mem_cons_of_mem _ (hl e k)⟩
  | commit ℓ =>
    obtain ⟨y', h1, h2, h3, h4⟩ := commit_both C g a ps weak u v H ok hS good h hy
    exact ⟨y', h1, h2, h3, h4 ▸ hl⟩
  | _ => exact quiet (serve_call ..) rfl
theorem run_both {α : Type} (p : Prog (Code.Move Y) Code.Move.Reply α) : ∀ l (s : State) s', Once p l →
    Both C g a ps s.code s' → (∀ e ∈ s.offered, e.1 ∈ l) → ∀ y ∈ (Common.fixed g (p.serve (named' C g a weak u v) s)).support,
    ∃ y' ∈ (Common.fixed g (p.serve (Code.host C.X (C.O g a)) s')).support, y.1 = y'.1 ∧ Both C g a ps y.2.code y'.2 := by
  induction p with
  | ret x => exact fun l s s' _ h _ y hy => ⟨(x, s'), (PMF.mem_support_pure_iff ..).2 rfl, by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, h⟩⟩
  | draw d k ih =>
    intro l s s' o h hl y hy
    obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨y', h1, h2⟩ := ih b l s s' (o b) h hl y hy
    exact ⟨y', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h1⟩, h2⟩
  | ask x k ih =>
    intro l s s' o h hl y hy
    simp only [Prog.serve, fixed_bind] at hy ⊢
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨z', h1, h2, h3, h4⟩ := step_both C g a ps weak u v H ok hS good x h hl (by rintro p y i rfl; exact o.1) hz
    obtain ⟨y', h5, h6⟩ := ih z.1 (after x l) z.2 z'.2 (by cases x <;> first | exact o _ | exact o.2 _) h3 h4 y hy
    exact ⟨y', (PMF.mem_support_bind_iff ..).2 ⟨z', h1, h2 ▸ h5⟩, h6⟩
omit H ok good hS in
theorem once_honest (i) : Once (honest Y i) [] := by
  refine ⟨nofun, fun _ => ⟨by simp, fun _ => ?_⟩⟩
  repeat first | trivial | intro _
omit H ok good hS in
theorem seededRuns : SeededRuns := fun row ok => by
  refine ⟨⟨apartCalls row, lax_streams row⟩, fun C weak g u a v c₀ c₁ hS ha ne => ?_⟩
  have made (seed) : madeOf C g seed = some (seedKey seed, []) := by
    have e : PMF.pure (some (seedKey seed, [])) = PMF.pure (madeOf C g seed) :=
      (C.keys g seed).choose_spec.choose_spec.1
    have := congrArg PMF.support e
    rw [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at this
    exact this.symm
  have apart (seed) : rhoOf C g seed ≠ a.1 := fun e => ha (by
    have := (((C.keys g seed).choose_spec.choose_spec.2 (0, 0) fun c => ha (e.symm.trans c)).2 _ (made seed)).1
    rw [← e, rhoOf, ← this]
    exact fix_append _ _)
  obtain ⟨ps, e, -, good⟩ := enrol_all C g a claim [c₀, c₁] fun c _ => apart c.1
  obtain ⟨ps', e', k⟩ := (hostRuns row ok).2 C g a c₀ c₁ ha ne
  obtain rfl : ps = ps' := Option.some.inj (e.symm.trans e')
  refine ⟨ps, e, fun r hr => ?_⟩
  rw [serve_via] at hr
  have start : Code.Rel (Y := ⟨2, row, laxApart, .MlDsa87⟩) (C.O g a) ps ⟨ps, [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩
    (⟨keysOf ps, [], fun _ => none, 0, []⟩ : Nilas.State _ _) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩
  obtain ⟨r', hr', e1, t, m, k1, k2⟩ := run_both C g a ps weak u v claim ok hS good _ [] _ _ (once_honest _)
    ⟨_, _, start, start⟩ (fun _ he => absurd he List.not_mem_nil) r hr
  obtain ⟨h1, -, h2, h3⟩ := k r' hr'
  exact ⟨e1 ▸ h1, k1.sound, by rw [k1.log, ← k2.log, h2], e1 ▸ h3⟩
omit H ok good hS in
open ShortLived.Witness MeasureTheory in
theorem seededWin : SeededWin := fun T row weak h2 h128 => by
  let A : Adversary (laxly T row) := fun i => do
    pure (claimed T i.1 (← zeroSig (fun x => call (R := Move.Reply) (Move.code (.point (.h x)))) i.1 (Nilas.formatted [] [])))
  refine ⟨laxCalls T row, A, fun g a _ => Witness.calls_run _ (by
    have := Witness.max_ge
    refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩ <;> obtain rfl := Option.some.inj h <;>
      simp only [List.length_replicate, List.length_nil] <;> omega), fun i => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩,
    fun i => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩, ?_,
    fun g u a => ⟨fun c => (lax_enrol g a c).elim fun _ e => e.1 ▸ rfl, fun keys s r hr => ?_⟩⟩
  swap
  · obtain rfl : r = (claimed T a (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])), s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, (lax_verdict h2 h128 g a).elim fun _ e => ⟨_, e⟩⟩
  have sure (g : (laxly T row).Table) (u : (c : Cell) → c.Ans) :
      Common.fixed g (game weak u (laxCalls T row).toOutside g 1 A) = PMF.pure True := by
    have all {α : Type} (p : Nilas.Code Bytes row.b α) (k : α → Nilas.Code Bytes row.b Prop)
        (h : ∀ x, Common.fixed g (k x) = PMF.pure True) : Common.fixed g (p >>= k) = PMF.pure True := by
      rw [ShortLived.Witness.fixed_bind, funext h, PMF.bind_const]
    refine all _ _ fun a => all _ _ fun seeds => ?_
    obtain ⟨x, ex, hx⟩ := lax_enrol g a (seeds 0, if weak then u (.inr (0 : Fin 1).val) else 0)
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    exact congrArg PMF.pure (eq_true (lax_wins h2 h128 g a x hx))
  let _ : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
  let _ : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  rw [chance]
  simp only [sure, PMF.pure_apply_self, lintegral_const, measure_univ, mul_one]
end Refine.Nilas.Seeded
