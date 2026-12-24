import MoulinCores.Witness.Engine.Signs.FirstBeforeLift
import MoulinCores.Proof.Engine.Rules

/-! # First kind: one batch, and the results of helpers

The host of the moves is any that acts as `step` on a part of its memory, and that may read the pool at a pass. Both games of the first kind have such a host. -/
noncomputable section
namespace MoulinCores.Run.Signs.First
open Common Common.KeyOnly Finset Function Classical SeedEngine Run.First
open SeedEngine.Setting hiding w B A E K F top deep star θ
open SeedEngine.Specified.Witness (typed values parties' acts_of)
open SeedEngine.Keyed.Proof (dressed)
open Run.Honest (Meet order reqOf JoinedOn)
open Run.First.Honest (dealt)
open Run.First.Honest.Batches (spare join_facts)
open MoulinCores.Honest (split_toList)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B : Type}
  {RB : B → Type} {chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ} {pre : Prog B RB Unit} {run : K.setup.H → K.setup.Id} {h : (z : K.hash.Raw) → K.hash.Ans z}
  {val : K.streams.short.Streams} (Z : Hosted K X chance pre run h val) (ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB))
  {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {key : Key} {M : Type}

variable (K) in
/-- The ports of the first kind, with `ps` for the calls of the adversary. -/
def portsOf : Ports F ∅ C' (K.Port B) (Port.Ans RB) (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB :=
  { Supplied.ports K B RB with toPorts := portsWith K ps }
/-- The honest parties are in order. -/
abbrev Tidy (X : F.Rules ∅ C') (x : (F.setting ∅ C').Real) : Prop := SeedEngine.Keyed.Proof.Inv X.profile x ∧ x.known.isSome
/-- The two states differ in their tables alone. -/
def Like (x x' : (F.setting ∅ C').Real) : Prop := ∃ t k, x' = dressed x t (some k)
theorem Like.trans {x x' x'' : (F.setting ∅ C').Real} (a : Like x x') (b : Like x' x'') : Like x x'' := by
  obtain ⟨_, _, rfl⟩ := a; obtain ⟨t, k, rfl⟩ := b; exact ⟨t, k, rfl⟩
theorem Tidy.like {x : (F.setting ∅ C').Real} (a : Tidy X x) : Like x x := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 a.2
  exact ⟨x.hid, k, by rw [dressed, ← e]⟩
theorem Tidy.dress {x x' : (F.setting ∅ C').Real} (a : Tidy X x) (b : Like x x') : Tidy X x' := by
  obtain ⟨t, k, rfl⟩ := b; exact ⟨a.1.dressed t fun _ => rfl, rfl⟩
theorem law_result {x} (a : Tidy X x) (j n) : lawWith Z.host ((portsOf K ps).result j n) (Z.at' x) = .pure ((x.runs j n).result, Z.at' x) :=
  (Z.acts (.result j n) x a).trans (PMF.pure_map (fun r : Option (F.setting ∅ C').Result × (F.setting ∅ C').Real => (r.1, Z.at' r.2)) ((x.runs j n).result, x))
variable (h val) in
/-- The pieces of the pool that `j` reads under a name. -/
def poolAt (P : (F.setting ∅ C').Program) (rid : F.Dg) (j : p.Party) : Sets p.Party p.f → Option F.Pool :=
  P.late j (Program.held (G := F.setting ∅ C') j fun U => (values h val P (.seed rid U)).1)

variable (panel ν N H T key) in
/-- A host `S` on the memory `M` acts as `step` on the part `get`, and it keeps `Keep`. If `W` holds, a pass also reads the pool. -/
structure Over (S : (x : Bytes ⊕ Turn F (K.Post B)) → M × Z.σ →
      PMF (Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) x × M × Z.σ))
    (get : M → Home F ∅ C') (set : M → Home F ∅ C' → M) (pool : M → p.Party → ℕ → Sets p.Party p.f → Option F.Pool) (Keep : M → Prop) (W : Prop) : Prop where
  moves : ∀ x : Turn F (K.Post B), (x matches .draw _ | .start .. | .engine _ | .key _) → ∀ m u, S (.inr x) (m, u) =
    (step panel ν N H T (portsOf K ps) Z.host key (.inr x) (get m, u)).map fun r => (r.1, set m r.2.1, r.2.2)
  sets : ∀ m s, get (set m s) = s ∧ pool (set m s) = pool m ∧ (Keep m → Keep (set m s))
  collect : ∀ j n m x (y : Prop) s' P rid out, Tidy X x → P.Shape X.profile → x.runs j n = .passed rid out → x.joined j n = some (P, rid) →
    step panel ν N H T (portsOf K ps) Z.host key (.inr (.collect j n fun _ => {})) (get m, Z.at' x) = .pure (y, s', Z.at' x) →
    let i := (((get m).more.helping (get m).base.toFront j n).or ((get m).base.runs j n)).getD 0
    ∃ m' x', (y, m', Z.at' x') ∈ (S (.inr (.collect j n fun _ => {})) (m, Z.at' x)).support ∧ Like x x' ∧ get m' = s' ∧ (Keep m → Keep m') ∧
      (∀ l b, ¬ (y ∧ l = j ∧ b = i) → pool m' l b = pool m l b) ∧ (W → y → pool m' j i = poolAt h val P rid j)

variable (c) in
/-- Before deposits and tests: signers help in no run, and passed batches are named. -/
structure Calm (χ : F.Weights) (s : Home F ∅ C') : Prop where
  same : s.more.key = (dealt χ).named ∧ s.more.checked = ∅ ∧ s.more.answered = ∅ ∧ s.more.deposited = ∅ ∧ s.kept = 0
  signers : ∀ j ∈ p.signers c, s.more.helps j = fun _ => none
  named : ∀ n, (s.more.named n = none ∨ s.more.named n = some fun _ => {}) ∧ ((∃ j, s.base.desk.book.status j n = .passed) → s.more.named n = some fun _ => {})

variable {Z ps} {S get set pool Keep W} (O : Over panel Z ps ν N H T key (M := M) S get set pool Keep W) {χ : F.Weights} {k : Program} {n : ℕ} {g rid : F.Dg}
  {st : (F.setting ∅ C').Store} {m₀ : M}
variable (c χ get pool Keep m₀) in
/-- What the moves of a batch leave of the memory `m₀`. -/
def Rest (m : M) : Prop := Calm c χ (get m) ∧ Keep m ∧ (get m).helped = (get m₀).helped ∧ (get m).more.taken = (get m₀).more.taken ∧ pool m = pool m₀
theorem mem_lift {x s r} (e : r ∈ (S x s).support) : r ∈ (lawWith S (ask _ _ x) s).support := by rwa [ask, lawWith_call]
include O
theorem Over.rest {m s} (i : Rest c get pool Keep χ m₀ m) (a : Calm c χ s) (b : s.helped = (get m).helped) (d : s.more.taken = (get m).more.taken) :
    Rest c get pool Keep χ m₀ (set m s) := by
  obtain ⟨e₁, e₂, e₃⟩ := O.sets m s
  exact ⟨e₁.symm ▸ a, e₃ i.2.1, by rw [e₁, b, i.2.2.1], by rw [e₁, d, i.2.2.2.1], e₂.trans i.2.2.2.2⟩
/-- A salt, or a call of the engine. -/
theorem Over.quiet {hp} {x : F.Turn (K.Post B)} (hx : x matches .draw _ | .engine _) :
    Follows (base ν N H key (portsOf K ps) Z.host) S get (fun u m u' => u' = u ∧ Rest c get pool Keep χ m₀ m ∧ (get m).more.helps = hp)
      (fun u m u' => u' = u ∧ Rest c get pool Keep χ m₀ m ∧ (get m).more.helps = hp) (act K (.inr x)) := by
  refine .call fun m u u' ⟨e, i, i'⟩ r hr => ?_
  subst e
  have e := (O.sets m { get m with base := r.2.1 }).1
  rcases x with _ | _ | j | _ | _ | _ | _ | z <;> try cases hx
  · refine ⟨set m { get m with base := r.2.1 }, _, ⟨rfl, O.rest i ⟨i.1.same, i.1.signers, by dsimp only; rw [base_draw hr]; exact i.1.named⟩ rfl rfl,
      by rw [e]; exact i'⟩, by rw [e], mem_lift ?_⟩
    rw [O.moves _ rfl, step_draw, PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · refine ⟨set m { get m with base := r.2.1 }, _, ⟨rfl, O.rest i ⟨i.1.same, i.1.signers, by dsimp only; rw [base_engine hr]; exact i.1.named⟩ rfl rfl,
      by rw [e]; exact i'⟩, by rw [e], mem_lift ?_⟩
    rw [O.moves _ rfl, step_engine, PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
theorem Over.toPost {hp} (z) : Follows (base ν N H key (portsOf K ps) Z.host) S get (fun u m u' => u' = u ∧ Rest c get pool Keep χ m₀ m ∧ (get m).more.helps = hp)
    (fun u m u' => u' = u ∧ Rest c get pool Keep χ m₀ m ∧ (get m).more.helps = hp) (toPost K z) := by
  cases z <;> first | exact .pure _ | exact O.quiet rfl | exact .via (fun _ => O.quiet rfl) _

omit O in
/-- A start leaves the salts of other parties, and a preparer with its salt takes the request. -/
theorem start_facts {m : ℕ} (J : Joined X m) (most : 0 < F.most) (sk : Stock key st)
    {x} (a : Tidy X x) {salt j w r} (hr : r ∈ (lawWith Z.host ((portsOf K ps).start j (.inl (order c k g salt)) w) (Z.at' x)).support) :
    ∃ x', r.2 = Z.at' x' ∧ Tidy X x' ∧ (∀ l, l ≠ j → x'.salt l = x.salt l ∧ x'.stood l = x.stood l) ∧
      (j ∈ F.preparers c → x.salt j = some (salt j) → x.stood j = st → r.1.isSome) := by
  have gd := ((programsGood p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1.good (.inl (order c k g salt)) _ (if_pos most)).1
  have pa : X.profile.parse (.inl (order c k g salt)) = some ((order c k g salt).request (X.layout (order c k g salt))) := if_pos most
  erw [Z.acts (.start j (.inl (order c k g salt)) w) x a, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have A := acts_of (X := X.profile) (I := K.intake) h val gd.shape Z.beside (H := parties' X.profile K.intake h val Z.beside) id id (fun _ => rfl)
    fun _ _ _ => (PMF.map_id _).symm
  obtain ⟨_, i, rfl⟩ := A.keep _ x ⟨x, a, rfl⟩ y hy
  have sim := A.sim _ x ⟨x, a, rfl⟩ (fun ⟨_, e⟩ => nomatch e) (fun Q e => by simp only [Call.program, pa] at e; exact (Option.some.inj e).symm) y hy
  simp only [Specified.Witness.taken, engine, pa] at sim
  refine ⟨y.2, rfl, i, ?_⟩
  split_ifs at sim with ft
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 sim)
    exact ⟨fun l ne => ⟨(congrFun (congrArg Real.salt e₂) l).trans (update_of_ne ne ..), congrFun (congrArg Real.stood e₂) l⟩, fun _ _ _ => by rw [e₁]; rfl⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 sim)
    refine ⟨fun l _ => ⟨congrFun (congrArg Real.salt e₂) l, congrFun (congrArg Real.stood e₂) l⟩, fun hj s₁ s₂ => (ft ?_).elim⟩
    have none' (k' z) : ((order c k g salt).request (X.layout (order c k g salt))).prog.reads k' z = none := by
      cases k' <;> first | exact z.elim | exact ite_self _
    refine ⟨hj, s₁, trivial, fun k' l e => ?_, fun k' z b e => (nomatch (none' k' z).symm.trans e), fun k' z _ e => by rw [none'] at e; cases e⟩
    change (x.stood j k' l).isSome = true
    rw [s₂]
    cases k' with
    | short n => obtain ⟨n, _⟩ := n; obtain rfl : n = 16 := e.2; exact sk.1.1.1 l
    | low => exact (sk.1.2 e.1).1 l
    | high => exact (sk.1.2 e.1).2 l
    | _ => exact l.elim
variable (Z X c χ get pool Keep m₀ k n g st) in
/-- While the parties outside `d` wait for the request. -/
def Joins (salt : p.Party → F.Dg) (d : List p.Party) (u : Z.σ) (m : M) (u' : Z.σ) : Prop := u' = u ∧ Rest c get pool Keep χ m₀ m ∧
  (∀ j, Pooled (get m).base.toFront j (order c k g salt)) ∧ (∀ j ∈ F.preparers c, (get m).base.salts j = n + 1) ∧
  (∀ j i, i ≠ n + 1 → (get m).more.helps j i = (get m₀).more.helps j i) ∧ (∀ j ∈ d, j ∉ p.signers c → (get m).more.helps j (n + 1) = some (order c k g salt)) ∧
  ∃ x, u = Z.at' x ∧ Tidy X x ∧ ∀ j ∈ F.preparers c, j ∉ d → x.salt j = some (salt j) ∧ x.stood j = st
theorem Over.start {m : ℕ} (J : Joined X m) (most : 0 < F.most) (sk : Stock key st)
    {salt d j} (hj : j ∈ F.preparers c) (hd : j ∉ d) : Follows (base ν N H key (portsOf K ps) Z.host) S get (Joins X c Z get pool Keep χ k n g st m₀ salt d)
      (Joins X c Z get pool Keep χ k n g st m₀ salt (d ++ [j])) (act K (.inr (.start j (.inl (order c k g salt))))) := by
  refine .call fun m u u' ⟨e, i, pl, sa, old, new, x, ex, td, wait⟩ r hr => ?_
  subst e ex
  let o : F.Order := order c k g salt
  let s' : Home F ∅ C' := { get m with base := r.2.1, more := if Option.isSome r.1 then (get m).more.start (get m).base.toFront j (.inl o) else (get m).more }
  have e := (O.sets m s').1
  obtain ⟨fr, has⟩ := base_start hr
  have eng : ∃ x', r.2.2 = Z.at' x' ∧ Tidy X x' ∧ (∀ l, l ≠ j → x'.salt l = x.salt l ∧ x'.stood l = x.stood l) ∧ (j ∉ p.signers c → Option.isSome r.1) := by
    rcases has with ⟨sg, z⟩ | ⟨w, z⟩
    · exact ⟨x, z, td, fun _ _ => ⟨rfl, rfl⟩, fun y => (y sg).elim⟩
    · obtain ⟨x', a₁, a₂, a₃, a₄⟩ := start_facts J most sk td z
      exact ⟨x', a₁, a₂, a₃, fun _ => a₄ hj (wait j hj hd).1 (wait j hj hd).2⟩
  obtain ⟨x', ex', td', fr', got⟩ := eng
  have front : (∀ i, (∃ l, r.2.1.desk.book.status l i = .passed) → ∃ l, (get m).base.desk.book.status l i = .passed) ∧ (∀ l, Pooled r.2.1.toFront l o) ∧
      r.2.1.salts = (get m).base.salts := by
    rcases fr with z | ⟨sg, z⟩
    · rw [show r.2.1.desk = (get m).base.desk from congrArg (·.desk) z, z]; exact ⟨fun _ => id, pl, rfl⟩
    obtain ⟨e₁, e₂, idle, stt, l', rq⟩ := join_facts z
    have keep (l i) : r.2.1.desk.book.status l i = .passed ↔ (get m).base.desk.book.status l i = .passed := by
      rw [stt]
      by_cases y : l = j
      · subst y
        by_cases z : i = (get m).base.number (order c k g salt)
        · subst z; simp [idle]
        · simp [z]
      · simp [y]
    refine ⟨fun i => Exists.imp fun l => (keep l i).1, fun l a a' => ?_, e₁⟩
    obtain ⟨i, q, q₁, q₂, q₃, q₄, q₅⟩ := pl l a a'
    exact ⟨i, q, by rw [poolOf, e₂]; exact q₁, by rw [rq, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q₂).1]; exact q₂, q₃, q₄, (keep l i).2 q₅⟩
  obtain ⟨hs, em, hs₁, hs₂⟩ : ∃ hs, s'.more = { (get m).more with helps := hs } ∧ (j ∈ p.signers c → hs = (get m).more.helps) ∧
      (j ∉ p.signers c → hs = update (get m).more.helps j (update ((get m).more.helps j) (n + 1) (some o))) := by
    by_cases sg : j ∈ p.signers c
    · exact ⟨_, by simp only [s']; split_ifs; exacts [if_pos sg, rfl], fun _ => rfl, fun y => (y sg).elim⟩
    · exact ⟨_, by simp only [s', if_pos (got sg)]; rw [More.start, if_neg (show j ∉ p.signers o.crew from sg), show (get m).base.toFront.salts j = _ from sa j hj], fun y => (sg y).elim, fun _ => rfl⟩
  have hl (l i) (z : l ≠ j ∨ l ∈ p.signers c ∨ i ≠ n + 1) : hs l i = (get m).more.helps l i := by
    by_cases sg : j ∈ p.signers c
    · rw [hs₁ sg]
    · rw [hs₂ sg]
      by_cases y : l = j
      · subst y; simp [(z.resolve_left fun a => a rfl).resolve_left sg]
      · simp [y]
  refine ⟨set m s', _, ⟨rfl, O.rest i ⟨by rw [em]; exact i.1.same, fun l z => ?_, fun i' => ?_⟩ rfl (by rw [em]), by rw [e]; exact front.2.1,
    by rw [e]; exact front.2.2 ▸ sa, fun l i' z => ?_, fun l z z' => ?_, x', ex', td', fun l z z' => ?_⟩, by rw [e], mem_lift ?_⟩
  · rw [em]; exact funext fun i' => (hl l i' (.inr (.inl z))).trans (congrFun (i.1.signers l z) i')
  · rw [em]; exact ⟨(i.1.named i').1, fun z => (i.1.named i').2 (front.1 i' z)⟩
  · rw [e, em]; exact (hl l i' (.inr (.inr z))).trans (old l i' z)
  · rw [e, em]
    by_cases y : l = j
    · subst y; simp [hs₂ z', o]
    · exact (hl l _ (.inl y)).trans (new l (by simpa [y] using z) z')
  · simp only [List.mem_append, List.mem_singleton, not_or] at z'
    rw [(fr' l z'.2).1, (fr' l z'.2).2]; exact wait l z z'.1
  · rw [O.moves _ rfl, step_start (pl j), PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩

variable (Z c χ get pool Keep W m₀ n) in
/-- While the signers take their results from the state `x₃`. -/
def Taking (x₃ : (F.setting ∅ C').Real) (v : p.Party → Sets p.Party p.f → Option F.Pool) (u : Z.σ) (m : M) (u' : Z.σ) : Prop :=
  u = Z.at' x₃ ∧ (∃ x', u' = Z.at' x' ∧ Like x₃ x') ∧ Calm c χ (get m) ∧ Keep m ∧ (get m).helped = (get m₀).helped ∧ (get m).more.taken = (get m₀).more.taken ∧
  (get m).more.helps = (get m₀).more.helps ∧ ((∀ j ∈ p.signers c, (get m).base.runs j (n + 1) = some n) ∧ (get m).base.orders = (get m₀).base.orders) ∧
  (∀ l b, b ≠ n → pool m l b = pool m₀ l b) ∧
  (W → ∀ j ∈ p.signers c, (get m).base.desk.book.status j n = .passed → pool m j n = v j)
theorem Over.take {res x₃ j} (sh : (prog X c k g).Shape X.profile) (pa : Passed X c st k n g rid res x₃) (hj : j ∈ p.signers c) (hj' : j ∈ F.preparers c) :
    Follows (base ν N H key (portsOf K ps) Z.host) S get (Taking c Z get pool Keep W χ n m₀ x₃ (poolAt h val (prog X c k g) rid))
      (Taking c Z get pool Keep W χ n m₀ x₃ (poolAt h val (prog X c k g) rid)) (act K (.inr (.collect j (n + 1)))) := by
  refine .call fun m u u' ⟨e, ⟨x', e', lk⟩, cm, kp, a₁, a₂, a₃, ⟨ru, os⟩, pf, pv⟩ r hr => ?_
  subst e e'
  have td : Tidy X x' := Tidy.dress pa.1.1 lk
  have same : x'.runs = x₃.runs ∧ x'.joined = x₃.joined := by obtain ⟨_, _, rfl⟩ := lk; exact ⟨rfl, rfl⟩
  obtain ⟨y, b', e₁, e₂, ch⟩ := base_collect (ν := ν) (N := N) (H := H) (key := key) (b := (get m).base) (law_result Z ps pa.1.1 j (n + 1))
    (same.1 ▸ law_result Z ps td j (n + 1))
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e₁ ▸ hr)
  have hh : (get m).more.helping (get m).base.toFront j (n + 1) = none := by simp [More.helping, cm.signers j hj]
  obtain ⟨m', x'', mem, lk', gm, kp', f₁, f₂⟩ := O.collect j (n + 1) m x' y _ _ rid (res j) td sh (same.1 ▸ (pa.2 j hj').2.1) (same.2 ▸ (pa.2 j hj').2.2)
    ((step_collect hh).trans ((congrArg (PMF.map _) e₂).trans (PMF.pure_map ..)))
  rw [hh, ru j hj, Option.none_or, Option.getD_some] at f₁ f₂
  refine ⟨m', _, ⟨rfl, ⟨x'', rfl, lk.trans lk'⟩, ?_, kp' kp, by rw [gm]; exact a₁, ?_⟩, by rw [gm], mem_lift mem⟩
  · rw [gm]
    rcases ch with ⟨a, z⟩ | ⟨a, -, n', z, stt⟩
    · simp only [if_neg a, z]; exact cm
    simp only [if_pos a, z, Option.elim]
    refine ⟨cm.same, cm.signers, fun i => ?_⟩
    have old := cm.named i
    by_cases q : i = n'
    · subst q
      have : ((get m).more.name i fun _ => {}).named i = some fun _ => {} := by rcases old.1 with y | y <;> simp [More.name, y]
      exact ⟨.inr this, fun _ => this⟩
    · simp only [More.name, update_of_ne q, stt]
      refine ⟨old.1, fun ⟨l, hl⟩ => old.2 ⟨l, ?_⟩⟩
      by_cases y : l = j
      · subst y; simpa [q] using hl
      · simpa [y] using hl
  rw [gm]
  refine ⟨?_, ?_, ?_, fun l b z => (f₁ l b fun q => z q.2.2).trans (pf l b z), fun w l hl z => ?_⟩
  · rw [← a₂, ru j hj]; dsimp only; split_ifs <;> rfl
  · rw [← a₃, ru j hj]; dsimp only; split_ifs <;> rfl
  · rcases ch with ⟨-, z⟩ | ⟨-, z, -⟩ <;> simp only [z] <;> exact ⟨ru, os⟩
  · by_cases q : y ∧ l = j
    · obtain ⟨q, rfl⟩ := q; exact f₂ w q
    refine (f₁ l n fun a => q ⟨a.1, a.2.1⟩).trans (pv w l hl ?_)
    rcases ch with ⟨-, a⟩ | ⟨a, -, n', -, stt⟩
    · exact a ▸ z
    · have ne : l ≠ j := fun e => q ⟨a, e⟩
      simpa only [stt, update_of_ne ne] using z

end MoulinCores.Run.Signs.First
