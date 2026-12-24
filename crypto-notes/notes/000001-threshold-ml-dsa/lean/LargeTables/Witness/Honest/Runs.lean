import LargeTables.Witness.Honest.Game
import MoulinCores.Witness.Oracle
import Common.OracleGames.Proof.WholeTop

/-! # The functionality at one point of its oracle -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
variable {p : Profile} {F : Frame p} (X : F.Rules) (C' : Finset p.Party) (d : Fin 4 → F.Dg)

/-- The name of a request reads the kind of its order. -/
def naming : (z : F.setting.Hash) → Hash.Ans _ z
  | .name (.inl x) => d (kindOf x.1) | .name (.inr _) => d 0 | .chain _ g _ => (g, 0) | .form _ => (0 : F.setting.Coins)
def served : (c : F.setting.Both) → F.setting.Func → F.setting.Code (Both.Ans _ c × F.setting.Func) := fun | .inl c => user ∅ X.profile c | .inr c => adversary ∅ C' c
def runHost (c : F.setting.Both) (s : F.setting.Func) : PMF (Both.Ans _ c × F.setting.Func) := fixed (naming d) (served X C' c s)
/-- Between batches. All hold what was made, and nothing stands under the names of kinds that have not run. -/
structure Between (s : F.setting.Func) (n : ℕ) (D : Finset (Fin 4)) (t : F.setting.Store) (mem : Memory F) : Prop where
  ready : s.ready
  store : s.store = t
  count : ∀ j, s.salts.count j = n
  later : ∀ j m, n < m → s.passed j m = none
  held : ∀ j, s.held j = mem j ∧ s.outs j = mem j
  free : ∀ i ∉ D, s.records (d i) = none ∧ s.made (d i) = none ∧ ∀ j m, s.passed j m ≠ some (d i)
variable {X C' d} {s : F.setting.Func}
theorem mem_fixed_pure {α : Type} {a b : α} : b ∈ (fixed (naming d) (pure a : F.setting.Code α)).support ↔ b = a := PMF.mem_support_pure_iff ..
theorem host_draw (h : s.ready) (j a) : (some a, { s with salts := s.salts.draw j a }) ∈ (lawWith (runHost X C' d) (F.runPorts.draw j) s).support := by
  rw [show F.runPorts.draw j = call (R := Both.Ans F.setting) (.inl (.draw j)) from rfl, lawWith_call]
  simp only [runHost, served, user, notMem_empty, not_false_eq_true, h, and_self, if_true]
  exact (PMF.mem_support_bind_iff ..).2 ⟨a, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem host_start {o P σ j} (hP : X.program o = some P) (new : s.salts.newest j = some (σ j)) (giv : ∀ ρ x, (P.given j s.store (s.held j) ρ x).isSome) {B}
    (hB : (s.records (d (kindOf o))).getD { x := .inl (o, σ), prog := P } = B) (ex : B.x = .inl (o, σ)) (ep : B.priv j = none) :
    lawWith (runHost X C' d) (F.runPorts.start j (o, σ) 0) s = .pure (some (d (kindOf o), s.salts.count j), { s with
      salts := s.salts.spend j, joined := Setting.put (G := F.setting) s.joined j (s.salts.count j) (some (d (kindOf o)))
      records := update s.records (d (kindOf o)) (some { B with priv := update B.priv j (some 0) }) }) := by
  rw [show F.runPorts.start j (o, σ) 0 = call (R := Both.Ans F.setting) (.inl (.start j (.inl (o, σ)) 0)) from rfl, lawWith_call]
  have e : X.profile (.inl (o, σ)) = some ⟨P, σ⟩ := by simp only [Rules.profile, hP, Option.map_some]
  simp only [runHost, served, user, e, new, giv, implies_true, and_self, if_true]
  show PMF.pure _ = _
  simp only [naming, hB, ex, ep, and_self, if_true]
theorem host_pass (j n) : lawWith (runHost X C' d) (F.runPorts.pass (.pass j n [] 0 0)) s = fixed (naming d) (adversary ∅ C' (.pass j n [] 0 0) s) := lawWith_call ..
theorem via_every_call {I Q Q' β : Type} {A : Q → Type} {A' : Q' → Type} [Fintype I] [Inhabited β] (f : I → Prog Q A β) (k : (z : Q) → Prog Q' A' (A z)) :
    (every f).via k = every fun j => (f j).via k := by
  unfold every
  generalize (default : I → β) = y
  induction (univ : Finset I).toList generalizing y with
  | nil => rfl
  | cons i L ih => simp only [List.foldlM_cons, via_bind, via_map, ih]
/-- The functionality can draw each start. -/
theorem exists_piece {G : Setting} {P : G.Program} {t mem w} (B : Finset G.H) (h : Starts P t mem 0 w) :
    ∃ x ∈ P.pieces.support, P.start B (fun ρ z j => (P.given j t (mem j) ρ z).getD 0) 0 x 0 = w := by
  refine ⟨(fun ρ z => if w.1 ρ z ∈ (P.shape ρ z).domain then w.1 ρ z else 0, w.2), ?_, Prod.ext (funext₂ fun ρ z => ?_) (add_zero _)⟩
  · refine (PMF.mem_support_bind_iff ..).2 ⟨fun ρ z => ⟨if w.1 ρ z ∈ (P.shape ρ z).domain then w.1 ρ z else 0, by split_ifs with c; exacts [c, zero_mem _]⟩,
      PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨w.2, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  · have := h ρ z
    simp only [Program.start]
    cases e : P.role ρ z <;> simp only [e] at this ⊢ <;> simp [this]
theorem draws (h : s.ready) {n} (hc : ∀ j, s.salts.count j = n) (a : F.Dg) : ∃ sa : F.setting.Salts, (∀ j, sa.count j = n + 1 ∧ sa.newest j = some a) ∧
    ((fun _ => some a), { s with salts := sa }) ∈ (lawWith (runHost X C' d) (every F.runPorts.draw) s).support := by
  obtain ⟨⟨x, u⟩, hr, e, sa, e', i⟩ := every_some (h := runHost X C' d) (f := F.runPorts.draw) (b := fun _ => some a)
    (Inv := fun S u => ∃ sa : F.setting.Salts, u = { s with salts := sa } ∧ ∀ j, sa.count j = (if j ∈ S then n + 1 else n) ∧ (j ∈ S → sa.newest j = some a))
    (u := s) (by
      rintro S j _ hj ⟨sa, rfl, i⟩
      refine ⟨_, host_draw (s := { s with salts := sa }) h j a, rfl, sa.draw j a, rfl, fun l => ?_⟩
      by_cases c : l = j
      · subst c; simp [Salts.draw, (i l).1, hj]
      · simpa [Salts.draw, c] using i l) ⟨s.salts, rfl, fun j => ⟨by simpa using hc j, by simp⟩⟩
  dsimp only at e e'; subst e e'
  exact ⟨sa, by simpa using i, hr⟩
/-- The record after the holders in S have joined. -/
def joinedBy (o : F.Order) (a : F.Dg) (P : F.setting.Program) (S : Finset p.Party) : F.setting.Record :=
  { x := .inl (o, fun _ => a), prog := P, priv := fun j => if j ∈ S then some 0 else none }
theorem starts [Nonempty p.Party] {o P a n} (hP : X.program o = some P) (hs : ∀ j, s.salts.count j = n ∧ s.salts.newest j = some a)
    (giv : ∀ j ρ x, (P.given j s.store (s.held j) ρ x).isSome) (fr : s.records (d (kindOf o)) = none) :
    ∃ sa jo, (∀ j, Salts.count sa j = n ∧ jo j n = some (d (kindOf o))) ∧ ((fun _ => some (d (kindOf o), n)),
      { s with salts := sa, joined := jo, records := update s.records (d (kindOf o)) (some (joinedBy o a P univ)) }) ∈
      (lawWith (runHost X C' d) (every fun j => F.runPorts.start j (o, fun _ => a) 0) s).support := by
  obtain ⟨⟨x, u⟩, hr, e, sa, jo, e', i⟩ := every_some (h := runHost X C' d) (f := fun j => F.runPorts.start j (o, fun _ => a) 0) (b := fun _ => some (d (kindOf o), n))
    (Inv := fun S u => ∃ sa jo, u = { s with
        salts := sa, joined := jo, records := update s.records (d (kindOf o)) (if S = ∅ then none else some (joinedBy o a P S)) } ∧
      ∀ j, sa.count j = n ∧ (j ∉ S → sa.newest j = some a) ∧ (j ∈ S → jo j n = some (d (kindOf o)))) (u := s) (by
      rintro S j _ hj ⟨sa, jo, rfl, i⟩
      rw [host_start (s := { s with
          salts := sa, joined := jo, records := update s.records (d (kindOf o)) (if S = ∅ then none else some (joinedBy o a P S)) }) hP ((i j).2.1 hj) (giv j) (B := joinedBy o a P S) (by
        simp only [update_self]; split_ifs with c
        · subst c; simp only [joinedBy, notMem_empty, if_false]; rfl
        · rfl) rfl (if_neg hj)]
      refine ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, by simp only [(i j).1], sa.spend j, Setting.put (G := F.setting) jo j n (some (d (kindOf o))), ?_, fun l => ?_⟩
      · simp only [(i j).1, update_idem, insert_ne_empty, if_false, joinedBy]
        congr 4; funext l; by_cases c : l = j <;> simp [c, update_apply]
      · by_cases c : l = j
        · subst c; simp [Salts.spend, Setting.put, (i l).1]
        · simpa [Salts.spend, Setting.put, c] using i l) ⟨s.salts, s.joined, by rw [if_pos rfl, ← fr, update_eq_self], fun j => ⟨(hs j).1, fun _ => (hs j).2, by simp⟩⟩
  dsimp only at e e'; subst e e'
  rw [if_neg univ_nonempty.ne_empty] at hr
  exact ⟨sa, jo, fun j => ⟨(i j).1, (i j).2.2 (mem_univ j)⟩, hr⟩
theorem passes [Nonempty p.Party] {rid n w t mem} {B : F.setting.Record} (hj : ∀ j, s.joined j n = some rid ∧ s.passed j n = none) (hB : s.records rid = some B)
    (hp : B.priv = fun _ => some 0) (hf : B.first = none) (fm : s.made rid = none) (ht : s.store = t) (hm : ∀ j, s.outs j = mem j) (st : Starts B.prog t mem 0 w) :
    ((fun _ => ()), { s with
      passed := fun j => update (s.passed j) n (some rid), records := update s.records rid (some { B with first := some rid })
      made := update s.made rid (some (B.prog.outs C' (B.prog.run w B.prog.depth) 0)) }) ∈
      (lawWith (runHost X C' d) (every fun j => F.runPorts.pass (.pass j n [] 0 0)) s).support := by
  obtain ⟨⟨x, u⟩, hr, e, e'⟩ := every_some (h := runHost X C' d) (f := fun j => F.runPorts.pass (.pass j n [] 0 0)) (b := fun _ => ())
    (Inv := fun S u => u = { s with
      passed := fun j => if j ∈ S then update (s.passed j) n (some rid) else s.passed j
      records := if S = ∅ then s.records else update s.records rid (some { B with first := some rid })
      made := if S = ∅ then s.made else update s.made rid (some (B.prog.outs C' (B.prog.run w B.prog.depth) 0)) }) (u := s) (by
      rintro S j _ hS rfl
      have pa : Setting.put (G := F.setting) (fun l => if l ∈ S then update (s.passed l) n (some rid) else s.passed l) j n (some rid) =
          fun l => if l = j ∨ l ∈ S then update (s.passed l) n (some rid) else s.passed l := by
        funext l; by_cases c : l = j <;> simp [Setting.put, c, hS, update_apply]
      rw [host_pass]
      by_cases c : S = ∅
      · obtain ⟨x, hx, ex⟩ := exists_piece C' st
        have within : B.prog.Within 0 := fun _ _ _ => zero_mem _
        simp only [adversary, if_pos c, (hj j).1, Option.bind_some, hB, if_neg hS, (hj j).2, hp, Option.isSome_some, implies_true, and_self, if_true, descend,
          pure_bind, hf, reduceCtorEq, if_false, fm, within, pa, insert_ne_empty, mem_insert, Option.getD_some]
        refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_pure_iff ..).2 rfl⟩, trivial, ?_⟩
        rw [← ex, ← ht, ← funext hm]
        dsimp only
        congr
      · simp only [adversary, if_neg c, (hj j).1, Option.bind_some, update_self, if_neg hS, (hj j).2, hp, Option.isSome_some, implies_true, and_self, if_true, descend,
          pure_bind, pa, insert_ne_empty, mem_insert, if_false]
        exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, trivial, by dsimp only⟩) (by simp)
  dsimp only at e e'; subst e e'
  simpa only [mem_univ, if_true, if_neg univ_nonempty.ne_empty] using hr
theorem runs_batch [Nonempty p.Party] (inj : Injective d) {o P w D t mem n} (hP : X.program o = some P) (new : kindOf o ∉ D) (gv : Given P t mem)
    (st : Starts P t mem 0 w) (b : Between d s n D t mem) : ∃ r ∈ (lawWith (runHost X C' d) (plain F.runPorts (runClerk F) o (n + 1)) s).support,
      let out := P.outs C' (P.run w P.depth) 0
      (∀ j, (r.1.1 j).isSome ∧ (r.1.2.1 j).isSome) ∧ r.1.2.2 = d (kindOf o) ∧
      Between d r.2 (n + 1) (insert (kindOf o) D) t (fun j => update (mem j) (d (kindOf o)) (out j)) ∧
      ∀ j, lawWith (runHost X C' d) (F.runPorts.result j (n + 1)) r.2 = PMF.pure (some (d (kindOf o), out j), r.2) := by
  obtain ⟨fr, fm, fp⟩ := b.free _ new
  obtain ⟨sa, i₁, h₁⟩ := draws (X := X) (C' := C') (d := d) b.ready b.count (d 0)
  obtain ⟨sb, jo, i₂, h₂⟩ := starts (C' := C') (s := { s with salts := sa }) hP i₁
    (fun j => by have := gv.1 j; rwa [← b.store, ← (b.held j).1] at this) fr
  have h₃ := passes (X := X) (C' := C') (d := d) (n := n + 1) (B := joinedBy o (d 0) P univ)
    (s := { s with salts := sb, joined := jo, records := update s.records (d (kindOf o)) (some (joinedBy o (d 0) P univ)) })
    (fun j => ⟨(i₂ j).2, b.later j _ n.lt_succ_self⟩) (by simp) (by simp [joinedBy]) rfl fm b.store (fun j => (b.held j).2) st
  obtain ⟨j₀, hj₀⟩ : ∃ j, (univ : Finset p.Party).toList.head? = some j := by
    rcases e : (univ : Finset p.Party).toList with _ | ⟨j, L⟩
    exacts [absurd (toList_eq_nil.1 e) univ_nonempty.ne_empty, ⟨j, rfl⟩]
  have h₄ := (mem_lawWith_seq (f := fun _ => pure (d (kindOf o)))).2 ⟨_, h₃, mem_lawWith_pure.2 (rfl : _ = (d (kindOf o), _))⟩
  have mid : ((runClerk F).mid o (n + 1) fun _ => some (d (kindOf o), n + 1)).via F.runPorts.pass =
      (every fun j => F.runPorts.pass (.pass j (n + 1) [] 0 0)) >>= fun _ => pure (d (kindOf o)) := by
    simp only [runClerk, via_bind, via_every_call, via_call, via_pure, hj₀, Option.bind_some, Option.map_some, Option.getD_some]
  rw [← mid] at h₄
  refine ⟨_, mem_lawWith_seq.2 ⟨_, h₁, mem_lawWith_seq.2 ⟨_, h₂, mem_lawWith_seq.2 ⟨_, h₄, mem_lawWith_pure.2 rfl⟩⟩⟩, fun _ => ⟨rfl, rfl⟩, rfl, ?_, fun j => ?_⟩
  · have outs (j g) (c : g ≠ d (kindOf o)) (y) : ((update s.made (d (kindOf o)) y g).map (· j)).getD (fun _ _ => none) = mem j g := by
      rw [update_of_ne c, ← (b.held j).2]; rfl
    refine ⟨b.ready, b.store, fun j => (i₂ j).1, fun j m hm => (update_of_ne hm.ne' ..).trans (b.later j m (by omega)), fun j => ⟨funext fun g => ?_, funext fun g => ?_⟩,
      fun i hi => ?_⟩
    · by_cases c : g = d (kindOf o)
      · subst c; simp only [Func.held, Func.outs, update_self, Option.map_some, Option.getD_some]; exact if_pos ⟨n + 1, update_self ..⟩
      · rw [update_of_ne c, ← (b.held j).1]
        simp only [Func.held, Func.outs, update_of_ne c]
        refine if_congr (exists_congr fun m => ?_) rfl rfl
        by_cases e : m = n + 1
        · subst e; simp [b.later j _ n.lt_succ_self, Ne.symm c]
        · rw [update_of_ne e]
    · by_cases c : g = d (kindOf o)
      · subst c; simp only [Func.outs, update_self, Option.map_some, Option.getD_some]; rfl
      · rw [update_of_ne c]; exact outs j g c _
    · have c : d i ≠ d (kindOf o) := fun e => hi (inj e ▸ mem_insert_self ..)
      obtain ⟨x, y, z⟩ := b.free i fun e => hi (mem_insert_of_mem e)
      refine ⟨by simp only [update_of_ne c, x], by simp only [update_of_ne c, y], fun j m => ?_⟩
      by_cases e : m = n + 1
      · subst e; simpa using c.symm
      · simpa only [update_of_ne e] using z j m
  · rw [show F.runPorts.result j (n + 1) = call (R := Both.Ans F.setting) (.inl (.result j (n + 1))) from rfl, lawWith_call]
    simp only [runHost, served, user, update_self, Option.map_some, Func.outs, Option.getD_some]
    rfl

theorem partRuns : PartRuns := by
  intro p F X C' ok sz
  haveI : Nonempty p.Party := Fintype.card_pos_iff.1 (by have h : 2 * F.setting.f' + 1 ≤ Fintype.card p.Party := ok.frame.engine.holders; omega)
  obtain ⟨d⟩ : Nonempty (Fin 4 ↪ F.Dg) := Function.Embedding.nonempty_of_card_le (by
    rw [sz.1, Fintype.card_fin]; exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  refine ⟨⟨F.setting.Func, Unit, runHost X C' d, (), fun _ => {}, d, fun _ s n D t mem => Between d s n D t mem, fun _ => ?_, fun _ u n D t mem e y b => ?_,
    fun o P w D t mem hP _ new gv st => ⟨(), fun _ u n _ b => runs_batch d.injective hP new gv st b⟩⟩, fun e => absurd (d.injective e) (by decide), fun _ m u hu => ?_⟩
  · refine ⟨((), { ready := True }), ?_, trivial, rfl, fun _ => rfl, fun _ _ _ => rfl, fun j => ⟨funext fun g => if_neg (by simp), rfl⟩, fun _ _ => ⟨rfl, rfl, fun _ _ => nofun⟩⟩
    rw [show (runClerk F).init = Common.call (Adv.ready (G := F.setting)) from rfl, via_call, show F.runPorts.pass .ready = call (R := Both.Ans F.setting) (.inr .ready) from rfl,
      lawWith_call]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  · refine ⟨((), { u with store := u.store.put .short e y }), ?_, b.ready, by rw [b.store], b.count, b.later, b.held, b.free⟩
    rw [show F.runPorts.store e y = call (R := Both.Ans F.setting) (.inl (.store .short e y)) from rfl, lawWith_call]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  · have two : (True, u) ∈ (lazy (Hash.law F.setting) (m.serve (served X C') {}) fun _ => none).support := by
      refine MoulinCores.Witness.lazy_of_fixed _ (g := naming d) (fun z => ?_) (fun _ _ e => by simp at e) (by rw [Common.fixed_serve]; exact hu)
      cases z <;> (rw [Hash.law]; exact PMF.mem_support_uniformOfFintype _)
    refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
    rw [show func ∅ C' X.profile = F.setting.oracle.served (served X C') {} by
      unfold func; congr 1; funext c; cases c <;> rfl, ← Env.law_serve, Env.law_map, oracle, Env.law_random, PMF.mem_support_map_iff]
    exact ⟨_, two, rfl⟩

end LargeTables.Witness.Honest
