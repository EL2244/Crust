import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreNumbersC
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.Numbers
open Classical Finset Function Common Common.Hop
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}
open List (Forall₂)

/-! ## The numbers of the game and those of identifiers -/
theorem code_one {x y : Dig} (h : code x = code y) : x = y := by
  have lt (z : Dig) : ∀ d ∈ (List.ofFn z).map (·.1), d < 256 := fun d m => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 m; exact b.2
  have := Nat.ofDigits_inj_of_len_eq (by decide) (by simp) (lt x) (lt y) h
  exact List.ofFn_injective (List.map_injective_iff.2 Fin.val_injective this)
def made (C : List (SessionId G)) : List (SessionId G) := C.filter (·.1 matches .keygen _)
/-- The key k is k' with the numbers of the identifiers at its places in C. -/
def Kr (C : List (SessionId G)) : KeyRel := fun k k' => ∃ I ∈ C[k'.runNo]?, ∃ J ∈ (made C)[k'.keyNo]?, k = { k' with runNo := code I.2.2, keyNo := code J.2.2 }
def Dist (C : List (SessionId G)) : Prop := (C.map (·.2.2)).Nodup
variable {C : List (SessionId G)}
theorem Dist.index (h : Dist C) {n m : ℕ} {I J} (a : C[n]? = some I) (b : C[m]? = some J) : code I.2.2 = code J.2.2 ↔ n = m := by
  refine ⟨fun e => ?_, fun e => by subst e; rw [Option.some.inj (a.symm.trans b)]⟩
  have lt : n < (C.map (·.2.2)).length := by simpa using (List.getElem?_eq_some_iff.1 a).1
  exact (List.getElem?_inj lt h).1 (by rw [List.getElem?_map, List.getElem?_map, a, b, Option.map_some, Option.map_some, code_one e])
theorem Dist.made (h : Dist C) : Dist (made C) := h.sublist (List.filter_sublist.map _)
theorem Dist.fair (h : Dist C) : Fair (Kr C) := by
  refine ⟨fun k k' ⟨_, _, _, _, e⟩ => by rw [e]; exact ⟨rfl, rfl, rfl⟩, fun k k' l l' ⟨I, a, J, b, e⟩ ⟨I', a', J', b', e'⟩ => ?_⟩
  subst e e'; cases k'; cases l'
  simp only [KeyInfo.mk.injEq, h.index a a', h.made.index b b', and_self]
theorem Kr.grow (D) : Kr C ≤ Kr (C ++ D) := fun _ _ ⟨I, a, J, b, e⟩ => ⟨I, by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a,
  J, by rw [Option.mem_def, show made (C ++ D) = made C ++ made D from List.filter_append .., List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b, e⟩
theorem filter_at {A : Type} (p : A → Bool) {l : List A} {n x} (h : l[n]? = some x) (u : p x) : (l.filter p)[(l.take n).countP p]? = some x := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih =>
    cases n with
    | zero => cases h; simp [u]
    | succ n => by_cases c : p a <;> simp [c, ih (n := n) h]

/-! ## The state before the commit point -/
def Er (K : KeyRel) (a a' : PrepRun G) : Prop := a' = { a with transcript := a'.transcript } ∧ Dr K a.transcript a'.transcript
structure WR (K : KeyRel) (w w' : World G) : Prop where
  (runs : Forall₂ (Er K) w.runs w'.runs) (tags : Forall₂ (Gr K) w.tags w'.tags) (tables : Forall₂ (fun x y => Ir K x.1 y.1 ∧ x.2 = y.2) w.tables w'.tables)
  (passed : Forall₂ (fun x y => Ir K x.1 y.1 ∧ x.2 = y.2) w.committed w'.committed)
variable {K K' : KeyRel} {w w' : World G} {a a' : PrepRun G} {s s' : State G} {L L' : ℕ → Option (ℕ × ℕ)}
theorem WR.mono (h : WR K w w') (le : K ≤ K') : WR K' w w' :=
  ⟨h.1.imp fun _ _ u => ⟨u.1, u.2.mono le⟩, h.2.imp fun _ _ u => u.mono le, h.3.imp fun _ _ u => ⟨u.1.mono le, u.2⟩, h.4.imp fun _ _ u => ⟨u.1.mono le, u.2⟩⟩
theorem WR.set (h : WR K w w') (c) (u : Er K a a') : WR K { w with runs := w.runs.set c a } { w' with runs := w'.runs.set c a' } := ⟨rel_set h.1 u c, h.2, h.3, h.4⟩
theorem Er.halt (u : Er K a a') : Er K { a with wait := none } { a' with wait := none } := ⟨by rw [u.1], u.2⟩
def Mute (a : PrepRun G) : Prop := a.wait = none ∨ a.log = []
section
variable (F : Fair K) (h : WR K w w')
include F h
theorem WR.own (u : Er K a a') : w.own a = w'.own a' := by
  have e : a.transcript.sid.bind (w.tables.lookup ·) = a'.transcript.sid.bind (w'.tables.lookup ·) := by
    have := u.2.sid F; revert this; cases a.transcript.sid <;> cases a'.transcript.sid <;> rintro ⟨⟩
    exacts [rfl, rel_lookup h.tables fun _ _ v => Ir.iff F (by assumption) v]
  rw [World.own, World.own, e, u.1]
theorem WR.differ (u : Er K a a') (j) : w.KeysDiffer a j ↔ w'.KeysDiffer a' j := by
  have := rel_find (p := fun b => b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = a.transcript.sid)
    (q := fun b => b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = a'.transcript.sid) h.runs fun b b' v => by
      have p := v.2.sid F; have q := u.2.sid F
      rw [decide_eq_decide, show b'.party = b.party by rw [v.1]]
      revert p q; cases b.transcript.sid <;> cases b'.transcript.sid <;> cases a.transcript.sid <;> cases a'.transcript.sid <;> rintro ⟨⟩ ⟨⟩ <;> simp
      rename_i p q; exact fun _ => p.iff F q
  rw [World.KeysDiffer, World.KeysDiffer, World.peerRun, World.peerRun, show a'.own = a.own by rw [u.1], show a'.party = a.party by rw [u.1]]
  revert this; cases w.runs.find? _ <;> cases w'.runs.find? _ <;> rintro ⟨⟩
  · simp
  · rename_i v; simp only [Option.mem_def, Option.some.injEq, exists_eq_left']; rw [v.1]
theorem WR.hears {c r p} (e : w.runs[c]? = some a) (e' : w'.runs[c]? = some a') (u : Er K a a') :
    w.hears c r p = w'.hears c r p ∧ (w.hears c r p = none ↔ Mute a) := by
  obtain ⟨y, n, q, q'⟩ := take_rel F (a := a) (a' := a') (by rw [u.1]) u.2 (by rw [u.1]) h.tags (ap := fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j)
    (ap' := fun j => a'.transcript.past.length = 2 ∧ w'.KeysDiffer a' j) (fun j => by rw [h.differ F u, u.2.2]) r p
  refine ⟨?_, ?_⟩
  · simp only [World.hears, e, e', Option.bind_eq_bind, Option.bind_some, q, q']
    rw [show a'.wait = a.wait by rw [u.1], show a'.party = a.party by rw [u.1], u.2.2, h.runs.length_eq]
  · simp only [World.hears, e, Option.bind_eq_bind, Option.bind_some, take_verdict, verdict, Mute]
    cases a.wait <;> cases a.log <;> simp
theorem WR.late (x : Move G) : WR K (w.late Task.plan x) (w'.late Task.plan x) := by
  cases x with
  | reply c r p =>
    refine ⟨rel_modify h.1 (fun a a' u => ?_) c, h.2, h.3, h.4⟩
    have tw := u.2.1.twins F
    obtain ⟨j, ⟨t, past⟩, own, log, wt, res⟩ := a; obtain ⟨j', ⟨t', past'⟩, own', log', wt', res'⟩ := a'
    obtain ⟨⟨⟩, v, ⟨⟩⟩ := u
    unfold PrepRun.rename; dsimp only at *
    rw [← tw.dealOn]
    cases v <;> dsimp only <;> split_ifs <;> exact ⟨rfl, by constructor <;> assumption, rfl⟩
  | _ => exact h
end
theorem late_at {c r p} (e : ℕ) : (w.late Task.plan (.reply c r p)).runs[e]? = w.runs[e]?.map fun a => if c = e then a.rename Task.plan p.named else a :=
  List.getElem?_modify ..
theorem rename_keeps (x) : (a.rename Task.plan x).transcript = a.transcript ∧ (Mute (a.rename Task.plan x) ↔ Mute a) := by
  unfold PrepRun.rename Mute; dsimp only; split_ifs
  · exact ⟨rfl, by cases a.log <;> simp⟩
  · exact ⟨rfl, Iff.rfl⟩

/-- Streams from T, dithers from D and wide integers from wide. -/
def modeOf (T : Low G (Table G)) (D : Row → Low G (ℕ → Pair)) (wide : Low G Vals) : Mode G (StateT (State G) (Low G)) :=
  { mode (hooks wide) fun _ _ _ => pure 0 with table := fun _ z => (·, z) <$> T, dither := fun _ a z => (·, z) <$> D a.transcript.task.roundingRow }
theorem fed_eq (u : Shelf G × Used G) (o : Context G) : ∃ T D wide, fed false u o = modeOf T D wide := by
  refine ⟨Prod.fst <$> (fed false u o).table ⟨[], [], [], []⟩ GameState.init.2, fun r => (o.filter fun o => ¬ o.2.2 ∧ (u.1.sown.lookup o.1).isSome).elim
    (nth <$> down (sample (each 64 fun _ => dither r))) fun o => nth <$> up (each 64 fun c => (ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2.1 c).under false u.1),
    (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u.2).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1), ?_⟩
  unfold fed modeOf; dsimp only
  congr 1
  · funext w z; cases o.filter _ <;> simp only [Option.elim, mode, Functor.map_map]
  · funext w a z; cases o.filter _ <;> simp only [Option.elim, mode, Functor.map_map]
abbrev ids (w : World G) : List (SessionId G) := w.committed.map (·.1)
/-- What a reply to run c changes on the left. -/
structure Heard (w w₁ : World G) (c : ℕ) (r : Broadcast G) : Prop where
  (len : w₁.runs.length = w.runs.length) (rest : ∀ e ≠ c, w₁.runs[e]? = w.runs[e]?)
  run : ∀ a ∈ w.runs[c]?, ∃ b ∈ w₁.runs[c]?, b.transcript.task = a.transcript.task ∧
    (b.transcript.past = r :: a.transcript.past ∧ ¬ Mute a ∨ b.transcript.past = a.transcript.past ∧ Mute b)
  passed : ∀ I ∈ ids w₁, I ∈ ids w ∨ ∃ a ∈ w.runs[c]?, ¬ Mute a ∧ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
theorem Heard.set {c r} {w₀ : World G} (e : w.runs[c]? = some a) {b : PrepRun G} (t : b.transcript.task = a.transcript.task)
    (p : b.transcript.past = r :: a.transcript.past ∧ ¬ Mute a ∨ b.transcript.past = a.transcript.past ∧ Mute b) (rs : w₀.runs = w.runs.set c b)
    (q : ∀ I ∈ ids w₀, I ∈ ids w ∨ ¬ Mute a ∧ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) : Heard w w₀ c r :=
  ⟨by rw [rs, List.length_set], fun _ n => by rw [rs, List.getElem?_set_ne n.symm], fun a₁ m => by
    cases e.symm.trans m; exact ⟨b, by rw [rs]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, t, p⟩,
    fun I m => (q I m).imp_right fun v => ⟨a, e, v⟩⟩
/-- Both sides after a reply. -/
def Replied (w w' : World G) (s : State G) (L L' : ℕ → Option (ℕ × ℕ)) (c : ℕ) (r : Broadcast G) (y y' : (Response G × World G) × State G) : Prop :=
  y.1.1 = y'.1.1 ∧ Dist (ids y'.1.2) ∧ Kr (ids w') ≤ Kr (ids y'.1.2) ∧ (∃ D, ids y'.1.2 = ids w' ++ D) ∧ WR (Kr (ids y'.1.2)) y.1.2 y'.1.2 ∧ Heard w y.1.2 c r ∧
    (SR (Kr (ids y'.1.2)) L y.2 y'.2 ∧ y.2.runs.length = s.runs.length ∨ SR (Kr (ids y'.1.2)) L' y.2 y'.2 ∧ y.2.runs.length = s.runs.length + 1)
theorem after_first {d : Transcript G} {r} (h : d.past.getLast? = some r) : d.afterCommit.reply 1 = r ∧ keyIn d.afterCommit.task = keyIn d.task := by
  obtain ⟨t, past⟩ := d; obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h
  unfold Transcript.afterCommit; split_ifs
  · simp [Transcript.reply]
  refine ⟨by simp [Transcript.reply, List.take_cons], ?_⟩
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
variable {T : Low G (Table G)} {D : Row → Low G (ℕ → Pair)} {wide : Low G Vals}
theorem lock_commit (ds : Dist (ids w')) (h : WR (Kr (ids w')) w w') (u : SR (Kr (ids w')) L s s') (v : Er (Kr (ids w')) a a') {r₁} (g : a.transcript.past.getLast? = some r₁)
    (fresh : ∀ I ∈ a.transcript.sid, ∀ J ∈ ids w, J.2.2 = I.2.2 → J = I) (old : ∀ n < s.runs.length, L' n = L n)
    (new : L' s.runs.length = some (code r₁.sid, (keyIn a.transcript.task).elim (code r₁.sid) (·.keyNo))) (κ) :
    Lock (fun y y' => y.1.1 = y'.1.1 ∧ Dist (ids y'.1.2) ∧ (∃ D, ids y'.1.2 = ids w' ++ D) ∧ WR (Kr (ids y'.1.2)) y.1.2 y'.1.2 ∧ y.1.2.runs = w.runs ∧
        (∀ I ∈ ids y.1.2, I ∈ ids w ∨ a.transcript.sid = some I) ∧ SR (Kr (ids y'.1.2)) L' y.2 y'.2 ∧ y.2.runs.length = s.runs.length + 1)
      (w.commit (coded (modeOf T D wide)) a κ s) (w'.commit (modeOf T D wide) a' κ s') := by
  have F := ds.fair
  obtain ⟨I, hI, dI⟩ : ∃ I, a.transcript.sid = some I ∧ I.2.2 = r₁.sid := ⟨_, by rw [Transcript.sid, g]; rfl, rfl⟩
  obtain ⟨I', hI', ir⟩ : ∃ I', a'.transcript.sid = some I' ∧ Ir (Kr (ids w')) I I' := by
    have := v.2.sid F; rw [hI] at this; revert this; cases a'.transcript.sid <;> rintro ⟨⟩; exact ⟨_, rfl, by assumption⟩
  have tk : I'.1 = a'.transcript.task := by rw [Transcript.sid, ← v.2.2, g] at hI'; cases hI'; rfl
  have go {w₁ w₁' : World G} (ds : Dist (ids w₁')) (pre : ∃ D, ids w₁' = ids w' ++ D) (h : WR (Kr (ids w₁')) w₁ w₁') (m : I' ∈ ids w₁') (rs : w₁.runs = w.runs)
      (q : ∀ I ∈ ids w₁, I ∈ ids w ∨ a.transcript.sid = some I) :
      Lock (fun y y' => y.1.1 = y'.1.1 ∧ Dist (ids y'.1.2) ∧ (∃ D, ids y'.1.2 = ids w' ++ D) ∧ WR (Kr (ids y'.1.2)) y.1.2 y'.1.2 ∧ y.1.2.runs = w.runs ∧
        (∀ I ∈ ids y.1.2, I ∈ ids w ∨ a.transcript.sid = some I) ∧ SR (Kr (ids y'.1.2)) L' y.2 y'.2 ∧ y.2.runs.length = s.runs.length + 1)
      (((·, w₁) <$> (coded (modeOf T D wide)).enter (w₁.entryAt I a κ)) s) (((·, w₁') <$> (modeOf T D wide).enter (w₁'.entryAt I' a' κ)) s') := by
    have F := ds.fair; have le : Kr (ids w') ≤ Kr (ids w₁') := by obtain ⟨D, e⟩ := pre; rw [e]; exact Kr.grow D
    have v : Er (Kr (ids w₁')) a a' := ⟨v.1, v.2.mono le⟩
    have at' : (ids w₁')[(ids w₁').idxOf I']? = some I' := List.getElem?_idxOf m
    have dg : code I'.2.2 = code r₁.sid := by rw [← ir.2, dI]
    refine Lock.bind (lock_enter (n := code ((w₁.entryAt I a κ).transcript.reply 1).sid) (L' := L') F (u.mono le) (e := w₁.entryAt I a κ) (e' := w₁'.entryAt I' a' κ)
      (by rw [v.1]; rfl) (v.2.after F) rfl ?_ old ?_ ?_ ?_) fun y y' z => .ret ⟨z.1, ds, pre, h, rs, q, z.2⟩
    · simp only [World.entryAt]
      rw [h.own F v, (v.2.1.twins F).atParties, rel_lookup h.passed fun _ _ x => (ir.mono le).iff F x, show a.party = a'.party by rw [v.1]]
    · simp only [World.entryAt]; rw [(after_first g).1, (after_first g).2, new]
    · intro kg c r x
      refine ⟨I', at', I', ?_, by simp only [World.entryAt]; rw [(after_first g).1, dg]⟩
      have := filter_at (fun J : SessionId G => J.1 matches .keygen _) at' (by
        rw [tk]; simp only [World.entryAt, Transcript.afterCommit] at kg
        have tr := v.2.1; revert kg tr; generalize a'.transcript.task = t'
        rcases a.transcript with ⟨_ | ⟨_, _, _, _ | _, _⟩ | _, _⟩ <;> rintro kg ⟨⟩ <;> first | rfl | simp [Task.slots, Task.afterCommit] at kg)
      rw [← List.map_take, List.countP_map] at this; exact this
    · rintro k k' ρ ⟨_, -, J, b, rfl⟩
      exact ⟨I', at', J, b, by simp only [World.entryAt]; rw [(after_first g).1, dg]⟩
  rw [pass_eq (h := hI), pass_eq (h := hI')]
  have lk : w.committed.lookup I = w'.committed.lookup I' := rel_lookup h.passed fun _ _ x => ir.iff F x
  have mem (w : World G) (I) : (w.committed.lookup I).isSome ↔ I ∈ ids w := by
    rw [List.lookup_isSome_iff, List.mem_map]; exact exists_congr fun _ => and_congr_right fun _ => beq_iff_eq.trans eq_comm
  unfold World.firstAt; rw [lk]; split_ifs with c
  · exact go ds ⟨[], by simp⟩ h ((mem _ _).1 c) rfl fun _ => .inl
  · have e : ids { w' with committed := w'.committed ++ [(I', 0)] } = ids w' ++ [I'] := List.map_append
    refine go (w₁ := { w with committed := w.committed ++ [(I, 0)] }) (w₁' := { w' with committed := w'.committed ++ [(I', 0)] }) ?_ ⟨_, e⟩ ?_
      (by rw [e]; simp) rfl fun J m => by simpa [ids, hI, eq_comm] using m
    · rw [e, Dist, List.map_append, List.nodup_append]
      refine ⟨ds, by simp, fun x m y m' z => c ((mem _ _).2 ?_)⟩
      obtain ⟨J', m₀, rfl⟩ := List.mem_map.1 m; obtain ⟨J', m₁, rfl⟩ := List.mem_map.1 m₀
      obtain ⟨J, mJ, jr⟩ := rel_mem h.passed m₁
      have : J.1 = I := fresh I hI _ (List.mem_map_of_mem mJ) (by rw [jr.1.2, ir.2, z]; simpa using m')
      rw [← (jr.1.iff F ir).1 this]; exact m₀
    · rw [e]; have h := h.mono (Kr.grow [I']); exact ⟨h.1, h.2, h.3, rel_snoc h.4 ⟨ir.mono (Kr.grow _), rfl⟩⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.Numbers
