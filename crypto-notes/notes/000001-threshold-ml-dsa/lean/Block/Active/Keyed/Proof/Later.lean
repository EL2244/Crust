import MoulinUnaided.Refused.Keyed.Proof.Run
import Block.Active.Keyed.Statement
import MoulinUnaided.Proof.Pick
/-! # What a step of the later rounds reads -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Keyed
open MoulinUnaided.Active.Keyed (Fine any map_congr)
open MoulinUnaided (Octets Bits)
open Common Common.Threshold Common.Channels Moulin Classical Finset Function Suite
open Block Block.Joined
open MoulinUnaided (calls_pick)
open IdealSigner (Oracle)
variable [Block.Joined.Params] {β : Type} (N : Set (ℕ × Task))

/-! ## The party acts at places of named sessions -/
def At (a : Block.rounds.At) : Prop := (a.1.sid, a.1.task) ∈ N ∧ a = a.1.at
def actOk : (Oracle ⊕ Ask) ⊕ Act Block.rounds Val F → Prop | .inr (.send a _) | .inr (.commit a _) => At N a | _ => True
def fetched : (x : (Oracle ⊕ Ask) ⊕ Act Block.rounds Val F) → Two (Two Oracle.Answer Ask.Ans) (Act.Ans Block.rounds) x → Prop
  | .inl (.inr (.fetch sid t _)), r => r ≠ none → (sid, t) ∈ N
  | _, _ => True
structure Good (m : Machine) : Prop where
  runs : ∀ n, match m.runs n with | some (.keying sid t _) | some (.batch sid t ..) => (sid, t) ∈ N | _ => True
  loaded : ∀ sid b, m.loaded sid = some b → (sid, b.task) ∈ N
abbrev Acts (p : Machine.Result) : Prop := Fine (actOk N) (fetched N) (fun r => Good N r.2) p
variable {N} {m : Machine} {i n : ℕ} (g : Good N m)
include g
theorem Good.set {r : Option Run} (h : match r with | some (.keying sid t _) | some (.batch sid t ..) => (sid, t) ∈ N | _ => True) : Good N (m.set n r) :=
  ⟨fun k => by
    show match update m.runs n r k with | some (.keying sid t _) | some (.batch sid t ..) => (sid, t) ∈ N | _ => True
    by_cases e : k = n
    · subst e; rw [update_self]; exact h
    · rw [update_of_ne e]; exact g.runs k, g.loaded⟩
theorem Good.given {x : Act Block.rounds Val Prop} {a} {k : Machine.Result} (h : Acts N k) (p : Party Prop) (e : p = act (.release a) ∨ p = act (.passes a)) :
    Acts N (m.given p k) := by
  rcases e with rfl | rfl <;> exact ⟨trivial, fun _ _ => .ite (fun _ => h) fun _ => g⟩
omit g in
theorem free {p : Party β} (h : p.Calls Sum.isRight 0) : Fine (actOk N) (fetched N) (fun _ => True) p :=
  Fine.calls h fun x e => by rcases x with _ | _; exacts [trivial, nomatch e]
theorem Good.keying {sid t} (h : (sid, t) ∈ N) (L) : Acts N (m.keying i n sid t L) := by
  have nx (L) : Good N (m.set n (Run.keying sid t L)) := g.set h
  have gv {a k p} := g.given (x := .follow 0) (a := a) (k := k) (p := p)
  unfold Machine.keying
  dsimp only
  generalize (t matches .keygen _ : Bool) = gen
  split
  · exact ⟨⟨h, rfl⟩, fun _ _ => nx _⟩
  · exact ⟨⟨h, rfl⟩, fun _ _ => nx _⟩
  · exact ⟨⟨h, rfl⟩, fun _ _ => nx _⟩
  · exact gv (nx _) (.inl rfl)
  · exact gv ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨h, rfl⟩, fun _ _ => nx _⟩⟩⟩ (.inr rfl)
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨h, rfl⟩, fun _ _ => nx _⟩⟩⟩
  · split
    · exact gv ⟨trivial, fun _ _ => .ite (fun _ => ⟨(g.set (r := none) trivial).runs, g.loaded⟩) fun _ => g⟩ (.inr rfl)
    · exact gv (g.set (r := none) trivial) (.inr rfl)
  · exact g
theorem Good.fetch {sid t new} {k : Option Machine → Machine.Result} (no : Acts N (k none)) (yes : ∀ m', Good N m' → (sid, t) ∈ N → Acts N (k (some m'))) :
    Acts N (m.fetch sid t new >>= k) := ⟨trivial, fun r h => by
  cases r with
  | none => exact no
  | some f => exact yes _ ⟨g.runs, g.loaded⟩ (h nofun)⟩
theorem Good.join (sid t h b L) : Acts N (m.join n sid t h b L) := by
  have gv {a k p} := g.given (x := .follow 0) (a := a) (k := k) (p := p)
  unfold Machine.join
  split
  · exact gv (g.fetch g fun m' g' _ => ⟨trivial, fun _ _ => g'.set trivial⟩) (.inr rfl)
  · exact gv ⟨trivial, fun _ _ => .ite (fun _ => ⟨(g.set (r := none) trivial).runs, g.loaded⟩) fun _ => g⟩ (.inr rfl)
  · exact g
theorem Good.batch {sid t} (h : (sid, t) ∈ N) (old x L) : Acts N (m.batch i n sid t old x L) := by
  have nx (L) : Good N (m.set n (Run.batch sid t old x L)) := g.set h
  have gv {a k p} := g.given (x := .follow 0) (a := a) (k := k) (p := p)
  unfold Machine.batch
  split
  · exact ⟨trivial, fun _ _ => ⟨⟨h, rfl⟩, fun _ _ => nx _⟩⟩
  · exact ⟨⟨h, rfl⟩, fun _ _ => nx _⟩
  · exact gv (nx _) (.inl rfl)
  · refine gv ⟨(g.set (r := none) trivial).runs, fun s b e => ?_⟩ (.inr rfl)
    by_cases q : s = sid
    · subst q; cases (update_self ..).symm.trans e; exact h
    · exact g.loaded s b ((update_of_ne q ..).symm.trans e)
  · exact g
attribute [local irreducible] pick Common.digest in
theorem Good.online (sid a msg c L) : Acts N (m.online i n sid a msg c L) := by
  unfold Machine.online
  rcases e : m.loaded sid with _ | b
  · exact g
  have h := g.loaded sid b e
  refine ⟨trivial, fun A _ => ?_⟩
  dsimp only
  split
  · exact ⟨trivial, fun _ _ => ⟨⟨h, rfl⟩, fun _ _ => g.set trivial⟩⟩
  · refine (free (Prog.Calls.digest (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _)).bind fun mu _ => Fine.bind (P := fun _ => True) (free ?_) fun r _ => ?_
    · exact Prog.Calls.bind_le (calls_pick (a := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ _) (fun _ => .pure _ 0) le_rfl
    · rcases r with _ | ⟨p, v⟩
      exacts [g.set (r := none) trivial, ⟨⟨h, rfl⟩, fun _ _ => g.set trivial⟩]
  · exact ⟨⟨h, rfl⟩, fun _ _ => g.set trivial⟩
  · exact ⟨⟨h, rfl⟩, fun _ _ => g.set (r := none) trivial⟩
  · exact g
attribute [local irreducible] pick Common.digest accepts in
theorem Good.gather (key msg pub W' Z) : Acts N (m.gather n key msg pub W' Z) := by
  refine ⟨trivial, fun A _ => (free (Prog.Calls.digest (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _)).bind fun mu _ =>
    (free (calls_pick (a := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ _)).bind fun r _ => ?_⟩
  cases r with
  | none => exact g
  | some p => exact (free (Prog.Calls.bind_le (Prog.Calls.accepts (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ _ _)
      (fun _ => .pure _ 0) le_rfl)).bind fun _ _ => g.set (r := none) trivial
theorem Good.step (x) : Acts N (m.step i n x) := by
  rcases x with c | x
  · show Acts N (m.start i n c)
    unfold Block.Machine.start
    split
    · exact g.fetch g fun m' g' h => g'.keying h _
    · exact g.set trivial
    · exact .ite (fun _ => g.fetch g fun m' g' h => g'.keying h _) fun _ => g
    · exact .ite (fun _ => ⟨trivial, fun _ _ => g⟩) fun _ => g
    · rename_i sid old S k
      cases m.stored old with
      | none => exact g
      | some x => exact g.fetch g fun m' g' h => g'.batch h ..
    · exact .ite (fun _ => Good.online (by exact ⟨g.runs, g.loaded⟩) ..) fun _ => g
    · exact g.set trivial
    · exact g
  · have := g.runs n
    simp only [Block.Machine.step]
    split <;> rename_i e
    · rw [e] at this; exact g.keying this _
    · exact g.join ..
    · rw [e] at this; exact g.batch this ..
    · exact g.online ..
    · exact g.gather ..
    · exact g
omit g

/-! ## The channels read under the keys of these sessions -/
variable {G : Engine.Setup} {T : Tools G} {C : Finset ℕ} (Has : ℕ → T.suite.Handle → Prop)
def readOk (i : ℕ) : T.suite.Prim → Prop
  | .stream j x => T.suite.handle i j x = T.suite.handle x.2.1 x.2.2.1 x ∧ (j ∉ C → Has i (T.suite.handle i j x))
  | _ => True
def Mine (N : Set (ℕ × Task)) (i : ℕ) (l : T.suite.Local) : Prop := ∀ a, l.own a ≠ none → At N a ∧ i ∈ a.2
def placed (N : Set (ℕ × Task)) : Act Block.rounds Val F → Prop | .send a _ | .commit a _ | .passes a => At N a | _ => True
variable {Has} (H : ∀ x ∈ N, ∀ i ∈ members x.2, ∀ j ∈ members x.2, i ∉ C → j ∉ C → i ≠ j → Has i (x, min i j, max i j)) (hi : i ∉ C)
include H hi
section
variable {a : Block.rounds.At} (h : At N a) (ia : i ∈ members a.1.task) {past : T.suite.Hist}
include h ia
theorem reads_list {S : Finset ℕ} (sub : S ⊆ members a.1.task) {f : ℕ → T.suite.Stream → β} {l : ℕ → Label _ _ _} {u v : ℕ → ℕ}
    (e : ∀ j, min (u j) (v j) = min i j ∧ max (u j) (v j) = max i j) : Fine (readOk (C := C) Has i) any (fun _ => True)
      (((S.erase i).sort (· ≤ ·)).mapM fun j => f j <$> stream j (l j, u j, v j, a, past)) :=
  Fine.mapM fun j m => Fine.map ⟨⟨by simp only [Suite.handle, e], fun c => let m := mem_erase.1 ((mem_sort _).1 m)
    H _ h.1 i ia j (sub m.2) hi c m.1.symm⟩, fun _ _ => trivial⟩
omit H hi ia in
theorem At.sub : a.2 ⊆ members a.1.task := by rw [show a.2 = a.1.task.S from congrArg Prod.snd h.2]; exact subset_union_left
theorem reads_to {S} (sub : S ⊆ members a.1.task) (l) : Fine (readOk (C := C) Has i) any (fun _ => True) (tagsTo (Γ := T.suite) i l (a, past) S) :=
  reads_list H hi h ia sub (f := fun _ => (·.2.2)) (l := fun _ => l) (u := fun _ => i) (v := id) fun _ => ⟨rfl, rfl⟩
theorem reads_from (l t) : Fine (readOk (C := C) Has i) any (fun _ => True) (tagged (Γ := T.suite) i l (a, past) t) :=
  Fine.map (reads_list H hi h ia h.sub (f := fun _ => (·.2.2)) (l := l) (u := id) (v := fun _ => i) fun _ => ⟨min_comm .., max_comm ..⟩)
theorem reads_zero {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (l) :
    Fine (readOk (C := C) Has i) any (fun _ => True) (zeroShare (Γ := T.suite) i read l (a, past) a.2) :=
  Fine.map (reads_list H hi h ia h.sub (f := fun j y => if i < j then read y else -read y) (l := fun _ => l) (u := (min i ·)) (v := (max i ·))
    fun _ => ⟨min_eq_left min_le_max, max_eq_right min_le_max⟩)
end
theorem hear_fine {l : T.suite.Local} (M : Mine N i l) {e} (he : ∀ a t p, e = .passed a t p → At N a) :
    Fine (readOk (C := C) Has i) any (fun r => r.2.own = l.own ∧ (r.1 → ∀ a ∈ e.passes, At N a)) (hear i l e) := by
  rcases e with _ | ⟨a, L, t⟩ | ⟨a, r, t⟩ | ⟨a, t, p⟩ <;> simp only [hear]
  · exact ⟨rfl, nofun⟩
  · split
    · rename_i o
      have := M a (by rw [o]; nofun)
      exact .ite (fun _ => ⟨rfl, nofun⟩) fun _ => (reads_from H hi this.1 (this.1.sub this.2) ..).bind fun _ _ => ⟨rfl, fun _ => nofun⟩
    · exact ⟨rfl, nofun⟩
  · split
    · rename_i o
      have := M a fun q => by simp [Local.basis, q] at o
      refine .ite (fun _ => ⟨rfl, nofun⟩) fun _ => (reads_from H hi this.1 (this.1.sub this.2) ..).bind fun _ _ =>
        Fine.bind (P := fun _ => True) (Fine.mapM fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) fun _ _ => ⟨rfl, fun _ b q => ?_⟩
      cases q; exact this.1
    · exact ⟨rfl, nofun⟩
  · refine .ite (fun _ => ⟨rfl, nofun⟩) fun o => Fine.map ((reads_from H hi (he _ _ _ rfl) (mem_union_right _ ?_) ..).mono fun _ _ => ⟨rfl, fun _ b q => ?_⟩)
    · exact not_not.1 fun q => o (.inr (.inl q))
    · cases q; exact he _ _ _ rfl
omit H hi in
theorem after_own {V D : Type} (l : T.suite.Local) (e) (x : Act Block.rounds V D) : (l.after i n e x).own = l.own := by
  cases x <;> simp only [Local.after]
  · split <;> rfl
  · split <;> first | rfl | (split <;> rfl)
theorem emit_fine {l : T.suite.Local} (M : Mine N i l) (e) {x} (h : placed N x) :
    Fine (readOk (C := C) Has i) any (fun r => Mine N i r.2) (emit i n e l x) := by
  have af {V D : Type} (x : Act Block.rounds V D) : Mine N i (l.after i n e x) := fun a o => M a (after_own l e x ▸ o)
  rcases x with ⟨a, x⟩ | ⟨a, x⟩ | a | a | k <;> simp only [emit]
  · exact .ite (fun o => Fine.map ((reads_zero H hi h (At.sub h o.1.1) ..).mono fun _ _ => af (V := Val) (D := F) (.send a x))) fun _ => M
  · refine .ite (fun o => (reads_zero H hi h (At.sub h o.1.1) ..).bind fun _ _ _ => ⟨trivial, fun _ _ =>
      (reads_to H hi h (At.sub h o.1.1) (At.sub h) _).bind fun _ _ b q => ?_⟩) fun _ => M
    by_cases c : b = a
    exacts [c ▸ ⟨h, o.1.1⟩, M b fun z => q ((update_of_ne c ..).trans z)]
  · split
    · rename_i o
      have := M a (by rw [o]; nofun)
      exact Fine.map ((reads_to H hi this.1 (this.1.sub this.2) this.1.sub _).mono fun _ _ => af _)
    · exact M
  · exact .ite (fun o => Fine.map ((reads_to H hi h (At.sub h o) subset_union_right _).mono fun _ _ => af _)) fun _ => af _
  · exact af (V := Val) (D := F) (.follow k)
theorem emitAll_fine (e) : ∀ (t : List (Act Block.rounds Val F)) (l : T.suite.Local), (∀ x ∈ t, placed N x) → Mine N i l →
    Fine (readOk (C := C) Has i) any (fun r => Mine N i r.2) (emitAll (emit i n e) t l)
  | [], _, _, M => M
  | _ :: t, _, h, M => (emit_fine H hi M e (h _ (.head _))).bind fun _ M => (emitAll_fine e t _ (fun x m => h x (.tail _ m)) M).bind fun _ => id
omit H hi in
theorem answer_placed {ok : Prop} {e : T.suite.Proof} (he : ok → ∀ a ∈ e.passes, At N a) {x : Act Block.rounds Val F} (h : actOk N (.inr x))
    {t} (ht : ∀ y ∈ t, placed N y) : ∀ y ∈ (Suite.answer ok e x t).2, placed N y := by
  have add {x} (h : placed N x) : ∀ y ∈ t ++ [x], placed N y := fun y m => (List.mem_append.1 m).elim (ht y) fun m => List.mem_singleton.1 m ▸ h
  rcases x with ⟨a, x⟩ | ⟨a, x⟩ | a | a | k <;> simp only [Suite.answer]
  · exact add h
  · exact add h
  · split_ifs; exacts [add trivial, ht]
  · split_ifs with c; exacts [add (he c.1 a c.2), ht]
  · exact add trivial
end MoulinBlock.Active.Keyed
