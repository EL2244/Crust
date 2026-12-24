import Gyre.Reshare.Witness.Tapes
import Gyre.Engine.Witness.Key
import Gyre.Reshare.Proof.Said
import Gyre.Reshare.Proof.Lift
/-! # An honest run makes a key -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
open Gyre.Engine.Witness (complete batch_ne_lock key_fits Path)
open Gyre.Engine (batch)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {α : Type}

/-- The honest members of a committee make a quorum that one batch may list, and dealings of r rows hold n values. -/
structure Roomy (c : Committee p) (r n : ℕ) : Prop where
  ok : c.Ok
  quorum : c.T ≤ #(honest c)
  cap : #(honest c) ≤ c.T + c.f
  values : ∀ kind base, n ≤ rowsOf ((⟨kind, r⟩ : Task p), listing c base) * (#(honest c) - c.f)
/-- All processes run tasks of the list. -/
def Runs (s : State p) (T : List (Task p)) : Prop := ∀ x ∈ s.procs, x.task ∈ T
theorem Runs.step {s s' : State p} {T c task a} (h : Runs s T) (l : Later Γ H E ω s s')
    (hn : s'.procs.length = s.procs.length + #(honest c)) (t : At (listing c s.procs.length) s' (honest c) a)
    (ha : ∀ j, (a j).task = task) : Runs s' (task :: T) := fun x hx => by
  obtain ⟨n, hn', rfl⟩ := List.getElem_of_mem hx
  by_cases hlt : n < s.procs.length
  · obtain ⟨y, hy, -, e, -⟩ := (Later.extends l).procs n _ (List.getElem?_eq_getElem hlt)
    rw [List.getElem?_eq_getElem hn', Option.some.injEq] at hy
    rw [hy, e]; exact List.mem_cons_of_mem _ (h _ (List.getElem_mem hlt))
  · have hi : n - s.procs.length < (honest c).toList.length := by simp; omega
    have hj := mem_toList.1 (List.getElem_mem hi)
    obtain ⟨m, e, hm, -⟩ := t _ hj
    simp only [listing, if_pos hj, (nodup_toList _).idxOf_getElem, Option.some.injEq] at e
    obtain rfl : n = m := by omega
    rw [List.getElem?_eq_getElem hn', Option.some.injEq] at hm
    rw [hm, ha]; exact List.mem_cons_self
theorem Runs.task (G : Γ.Good) {s : State p} {T} (h : Runs s T) (r : Reached Γ H E ω s) {j sid y} (hy : (j, sid, y) ∈ s.said) :
    sid.1 ∈ T := by
  obtain ⟨x, hx, -⟩ := ((reaches p Γ G H E ω).2 s r).said j sid y hy
  obtain ⟨n, -, hn, -, e, -⟩ := member_spec hx
  exact e ▸ h x (List.mem_of_getElem? hn)
/-- A key is protected if each resharing that runs goes to a fit committee. -/
theorem Runs.protects (G : Γ.Good) {s : State p} {T} (h : Runs s T) (r : Reached Γ H E ω s) {root : Name p} (fit : root.Fit)
    (hT : ∀ x ∈ T, ∀ old new, x.kind = .reshare old new → new.Fit) : s.Protects root := ⟨fit, fun x hx old new e _ _ => by
  obtain ⟨-, -, j, v, hv⟩ := ((reaches p Γ G H E ω).2 s r).first.2 x.1 x.2.1 x.2.2 hx
  exact hT _ (h.task G r hv) old new e⟩
/-- No message has an excuse while no signing task runs. -/
theorem Runs.not_excused (G : Γ.Good) {s : State p} {T} (h : Runs s T) (r : Reached Γ H E ω s)
    (hT : ∀ x ∈ T, ∀ n w B, x.kind ≠ .sign n w B) (root m) : ¬ s.Excused root m := by
  rintro ⟨name, w, B, r', M, V, -, ok, fit, hc⟩
  rw [filter_eq_empty_iff.2 fun j _ hj => hT _ (h.task G r hj) name w B rfl, card_empty] at hc
  have := fit.com
  have := ok.2.1
  unfold Committee.Fit at *
  omega
variable (Γ H E ω) in
/-- In a reachable state whose processes run tasks of `T`, the honest members of the name's committee hold true shares. -/
structure Holds (s : State p) (name : Name p) (T : List (Task p)) : Prop where
  reached : Reached Γ H E ω s
  mono : Mono Γ H E ω ⟨[], [], [], [], []⟩ s
  runs : Runs s T
  low : ∀ i, (keyPoly Γ H E ω name i).natDegree ≤ name.com.f
  stored : ∀ j ∈ honest name.com, s.stored j name = some fun i => (keyPoly Γ H E ω name i).eval (name.com.point j)
theorem Holds.keyed {s : State p} {name T} (h : Holds Γ H E ω s name T) {task : Task p} (e : task.name = some name) :
    Keyed Γ H E ω task (honest name.com) s := fun n hn => by
  obtain rfl : name = n := Option.some.inj (e.symm.trans hn)
  exact ⟨h.low, h.stored⟩
theorem stored_true {s : State p} (m : Mono Γ H E ω ⟨[], [], [], [], []⟩ s) {j n v} (h : (j, n, v) ∈ s.disk) :
    s.stored j n = some fun i => (keyPoly Γ H E ω n i).eval (n.com.point j) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_stored h)
  rw [hy]
  exact congrArg some ((m.right _ (stored_mem hy)).resolve_left nofun)
theorem side_le {b : Bat p} {s J a} (h : At b.M s J a) : #J ≤ #(b.side J) := card_le_card fun j hj => by
  obtain ⟨n, e, -⟩ := h j hj
  simp [Bat.side, e, hj]
theorem clear_at (G : Γ.Good) (b : Bat p) (U : View p) :
    ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0), (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2) =
      (program Γ H E (size b.sid b.D) (fun i => (b.task.name.elim 0 (keyPoly Γ H E ω) i).eval 0) (tapeClear ω b.sid b.D b.h)
        b.task.kind).run U :=
  (clear_run G H E ω b.sid b.D b.h U).symm
theorem clear_append (b : Bat p) (U V : View p) :
    (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ V))).1.map (eval 0) =
      (((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)).run V).1 ∧
    (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ V))).2 = ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 ||
      (((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)).run V).2) := by
  rw [Engine.Plan.run_map]
  exact ⟨congrArg (·.1.map (eval (0 : Fq))) (Engine.Plan.run_append _ U V), congrArg Prod.snd (Engine.Plan.run_append _ U V)⟩
theorem Moved.then {b : Bat p} {J s U U' Q Q'} (h : Moved Γ H E ω b J s U Q)
    (h' : ∀ s', Mono Γ H E ω s s' → At b.M s' J (b.proc U) → Moved Γ H E ω b J s' U' Q') : Moved Γ H E ω b J s U' Q' := by
  obtain ⟨s₁, l, m, f, t, -⟩ := h
  obtain ⟨s₂, l', m', f', t', q⟩ := h' s₁ m t
  exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, t', q⟩

/-- All honest members go from the test to the lock. -/
theorem to_lock (G : Γ.Good) (b : Bat p) (hT : b.task.com.T ≤ #(honest b.task.com)) (hf : 2 * b.task.com.f + 1 ≤ #(honest b.task.com))
    (hfp : b.task.com.f ≤ p.f) {s} (k : Keyed Γ H E ω b.task (honest b.task.com) s)
    (a : At b.M s (honest b.task.com) (b.proc [])) {c : Circ Fq α} {rest}
    (e : program Γ H E (size b.sid b.D) (fun i => (b.task.name.elim 0 (keyPoly Γ H E ω) i).eval 0)
      (tapeClear ω b.sid b.D b.h) b.task.kind = batch (tapeClear ω b.sid b.D b.h) c rest) (hc : (c.run.1.map List.length).sum ≤ 16 ^ 6) :
    ∃ U, (∀ r, .coin r ∈ U → r = .of 1) ∧ Moved Γ H E ω b (honest b.task.com) s U (fun _ => True) ∧
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = rest c.run.2 ∧
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 = true := by
  obtain ⟨U, h0, h1, h2, h3⟩ := Leads.path' (p := p) (key := ∃ c, b.task.kind = .keygen c)
    (complete (tapeClear ω b.sid b.D b.h) c rest hc) (batch_ne_lock _ _ _)
  have e0 := clear_at (H := H) (E := E) (ω := ω) G b []
  have eU := clear_at (H := H) (E := E) (ω := ω) G b U
  rw [e] at e0 eU
  refine ⟨U, h0, drive b G (hT.trans (side_le a)) hf hfp U k a ?_,
    (congrArg Prod.fst eU).trans h3, (congrArg Prod.snd eU).trans h2⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e0
  rw [e1, e2]
  exact h1

/-- Key generation in the committee c on a tape that gives k: every honest member stores its true share. -/
theorem makes_key (G : Γ.Good) (c : Committee p) (r : ℕ) (hp : Roomy c r 14488) (hl : #(honest c) ≤ p.procs) {o k}
    (ho : (o.map List.length).sum ≤ 16 ^ 6)
    (hκ : (keyPrepare fun i => tapeClear ω (⟨.keygen c, r⟩, listing c 0) (honest c)
      (whole ω ⟨.keygen c, r⟩ (listing c 0)).h (2944 + i)).run = (o, some k)) :
    ∃ s name, Holds Γ H E ω s name [⟨.keygen c, r⟩] ∧ s.procs.length = #(honest c) ∧ name.key = (keyFinish E k).run.2 ∧
      name.com = c ∧ name.root = name ∧ (c.Fit → name.Fit) ∧ (fun i => (keyPoly Γ H E ω name i).eval 0) = k.s1 ∧
      ∃ U, (∀ r, .coin r ∈ U → r = .of 1) ∧ At (listing c 0) s (honest c) ((whole ω ⟨.keygen c, r⟩ (listing c 0)).proc U) := by
  set task : Task p := ⟨.keygen c, r⟩
  have ok : task.Ok := ⟨hp.ok, trivial⟩
  have htc : task.com = c := rfl
  have hq : 2 * c.f + 1 ≤ #(honest c) := hp.ok.2.1.trans hp.quorum
  have hfp : c.f ≤ p.f := hp.ok.2.2.2.1
  obtain ⟨s₀, l₀, m₀, n₀, a₀⟩ := begin (Γ := Γ) (H := H) (E := E) (ω := ω) (s := ⟨[], [], [], [], []⟩) (fun _ _ h => h) task ok
    hp.quorum hp.cap (by simpa [htc] using hl) (fun n hn => by simp [task, Task.name] at hn)
  set b := whole ω task (listing c 0)
  replace hκ : (keyPrepare fun i => tapeClear ω b.sid b.D b.h (2944 + i)).run = (o, some k) := hκ
  have kk {s} : Keyed Γ H E ω b.task (honest c) s := fun n hn => by simp [b, whole, task, Task.name] at hn
  obtain ⟨U, u0, mv, h1, h2⟩ := to_lock (H := H) (E := E) G b hp.quorum hq hfp kk a₀ (c := keyPrepare fun i => tapeClear ω b.sid b.D b.h (2944 + i))
    (rest := Engine.keyRest E) (if_pos (hp.values _ _))
    (by rw [hκ]; exact ho)
  rw [hκ, Engine.keyRest_eq] at h1
  have pth : Path (∃ c, b.task.kind = .keygen c) ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0))
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 ([.echoed, .shown (Engine.rhoVec k)] : View p) := by
    rw [h1]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inl ⟨c, rfl⟩⟩, trivial⟩
  have h3 : (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [.echoed, .shown (Engine.rhoVec k)]))).1.map (eval 0) =
      .show (Engine.tVec E k (Engine.rhoVec k)) [] fun o' => .store (Engine.rhoOf (Engine.rhoVec k)) (Engine.tOf o') k.s1 := by
    rw [(clear_append b U _).1, h1]; rfl
  generalize hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [.echoed, .shown (Engine.rhoVec k)]))).1 = cc at h3
  obtain ⟨v, n, cc, rfl⟩ : ∃ v n c', cc = .show v n c' := by cases cc <;> first | exact ⟨_, _, _, rfl⟩ | cases h3
  simp only [Plan.map, Plan.show.injEq] at h3
  have h4 := congrFun h3.2.2 (v.map (eval 0))
  generalize hd : cc (v.map (eval 0)) = d at h4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases h4
  simp only [Plan.map, Plan.store.injEq] at h4
  obtain ⟨s, l, m, f, a, -, q⟩ := (mv.then fun s _ a => drive b G (hp.quorum.trans (side_le a)) hq hfp _ kk a pth).then
    fun s _ a => all_show b G kk a hc hq hfp (.inl ⟨c, rfl⟩)
  let name : Name p := .born c r (listing c 0) (.dealt b.D b.h :: (U ++ [.echoed, .shown (Engine.rhoVec k)] ++ [.shown (v.map (eval 0))])) rho t
  have e : (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [.echoed, .shown (Engine.rhoVec k)] ++ [.shown (v.map (eval 0))]))).1 =
      .store rho t s1 := by
    rw [sharing_snoc, hc, Engine.Plan.after_eq]; simp only [Engine.Plan.pre, hd]; rfl
  have ek : keyPoly Γ H E ω name = s1 := by
    have kb := keyPoly_born (Γ := Γ) (H := H) (E := E) ω c r (listing c 0) b.D b.h
      (U ++ [.echoed, .shown (Engine.rhoVec k)] ++ [.shown (v.map (eval 0))]) rho t
    rw [kb]
    show storedBy (sharing Γ H E ω b.sid _).1 = s1
    rw [e]; rfl
  obtain ⟨j₀, hj₀⟩ : (honest c).Nonempty := card_pos.1 (by omega)
  have low : ∀ i, (s1 i).natDegree ≤ c.f :=
    (e ▸ (node_at b G (s := s) kk hj₀ _).2 : (Plan.store rho t s1).Low c.f)
  have n : s.procs.length = 0 + #(honest c) := f.1.trans n₀
  refine ⟨s, name, ⟨l₀.trans l, m₀.trans m, Runs.step (s := ⟨[], [], [], [], []⟩) (T := []) nofun (l₀.trans l) n a fun _ => rfl,
    by rw [ek]; exact low, fun j hj => ?_⟩, by omega, ?_, rfl, rfl, id, by rw [ek]; exact h4.2.2,
    _, fun r x => u0 r (by simpa using x), a⟩
  · obtain ⟨x, hx⟩ := q rho t s1 hd j hj
    exact stored_true (m₀.trans m) hx
  · rw [Engine.keyFinish_eq]
    simp only [Circ.run, Round.value, List.map_nil, List.nil_append, name, Name.key, h4.1, h4.2.1, h3.1]
end Gyre.Reshare.Witness
