import KeyMoves.Proof.BlameActedBase

/-! # The parts of the code of a coordinator are courses of acts -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {X α β : Type} {q q' : ℕ} {Pre : Stage T X → Prop} {A : Cheats T X} {v : Invite T} {good : Role → Bool}

theorem Acted.doAllIf {l x} (h : ∀ j, (x j).opensCoin.toNat ≤ q) : Acted D C ((l.filter good).length * q) Pre (KeyMoves.doAll D C A good l x) :=
  .memory fun _ => .mapM fun j => by
    split
    exacts [.pure _, ((Acted.doAct _).le (h j)).map _]
theorem Acted.doAll {l x} (h : ∀ j, (x j).opensCoin = false) : Acted D C 0 Pre (doAll D C A good l x) :=
  (Acted.doAllIf (q := 0) fun j => by simp [h j]).le (by simp)
theorem Acted.doAll' {l x} : Acted D C (l.filter good).length Pre (KeyMoves.doAll D C A good l x) :=
  (Acted.doAllIf (q := 1) fun _ => Bool.toNat_le _).le (by simp)
theorem Acted.other {x : Act T} (h : x.opensCoin = false) : Acted D C 0 Pre (KeyMoves.doAct D C x) := (Acted.doAct x).le (by simp [h])
theorem seen_runs (s : State T) (p n) : (s.seen.place p).runs n = ((s.place p).runs n).map Run.seen := rfl
theorem Acted.talk (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) : Acted D C (4 * q) Pre (talk D C A v good) := by
  refine Acted.le (q := q + (0 + (q + (0 + (q + (0 + (q + 0))))))) ?_ (by omega)
  unfold KeyMoves.talk
  refine (Acted.gap hA).bind fun _ => .memory fun x => .bind ((Acted.mapM (q := 0 + 0) fun j => .now (fun _ => rfl) fun s =>
    (Acted.other rfl).bind fun _ => .pure _).le (by simp)) fun opened => (Acted.gap hA).bind fun _ => .now (fun s => ?_) fun s => .memory fun x =>
    (Acted.doAll fun _ => rfl).bind fun r => (Acted.gap hA).bind fun _ => .now (fun s => ?_) fun s => .memory fun x =>
    .bind ((Acted.mapM (q := 0) fun z => (Acted.other rfl).map _).le (by simp)) fun r => (Acted.gap hA).bind fun _ => .now (fun s => rfl) fun s =>
    .memory fun x => .pure _
  all_goals simp -zeta only [seen_runs, Option.map_bind, Option.map_map, Function.comp_def]; rfl
theorem Goes.talk_cast {ok z y z'} (e : Goes ok (talk D C A v good) z y z') : y.cast.Sublist v.invited := by
  obtain ⟨_, _, -, e⟩ := e.bind
  obtain ⟨_, _, -, e⟩ := e.memory.bind
  obtain ⟨_, _, -, e⟩ := e.bind
  obtain ⟨_, _, -, e⟩ := e.now.memory.bind
  obtain ⟨_, _, -, e⟩ := e.bind
  obtain ⟨_, _, -, e⟩ := e.now.memory.bind
  obtain ⟨_, _, -, e⟩ := e.bind
  rw [e.now.memory.pure.1]; exact List.filter_sublist
theorem Acted.complaints {y ls bad} : Acted D C 0 Pre (complaints D C A v good y ls bad) :=
  (Acted.doAll fun _ => rfl).bind (q' := 0) fun _ => .memory fun _ => .now (fun _ => rfl) fun _ => .pure _
theorem Acted.disclosure (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {y} : Acted D C q Pre (disclosure D C A v good y) :=
  Acted.le ((Acted.doAll fun _ => rfl).bind fun _ => (Acted.gap hA).bind (q' := 0) fun _ => .now (fun _ => rfl) fun _ => .memory fun _ => .pure _) (by omega)
/-- After a disclosure with no finding all halves are known. -/
theorem Goes.disclosure_knows {ok y z z'} (e : Goes ok (disclosure D C A v good y) z [] z') :
    ∀ i ∈ y.cast, ∀ l ∈ y.cast, l ∈ v.peers i → z'.2.1.Knows D (y.leaf i l).half := by
  obtain ⟨_, _, -, e⟩ := e.bind
  obtain ⟨_, _, -, e⟩ := e.bind
  obtain ⟨e, rfl⟩ := e.now.memory.pure
  intro i hi l hl p
  obtain ⟨h, -, pass⟩ := (passes_judge hi).1 fun m => List.not_mem_nil (e ▸ m :)
  obtain ⟨a, b⟩ := of_decide_eq_true pass l hl p
  exact b ▸ a

/-- The code reads under known keys only. -/
def Looks (D : Design T) (s : State T) (c : Code T α) : Prop := Only (Open D s) c.run
namespace Looks
variable {s : State T}
theorem pure (a : α) : Looks D s (pure a : Code T α) := trivial
theorem bind {c : Code T α} {f : α → Code T β} (hc : Looks D s c) (hf : ∀ a, Looks D s (f a)) : Looks D s (c >>= f) := by
  unfold Looks; rw [run_bind]; exact Only.bind hc fun | none => trivial | some a => hf a
theorem map (f : α → β) {c : Code T α} (hc : Looks D s c) : Looks D s (f <$> c) := by rw [← bind_pure_comp]; exact hc.bind fun _ => pure _
theorem read {k : Key T} {w : Word T} (h : s.Knows D k) (hw : (w matches .weights _) = false) : Looks D s (read D k w) := ⟨⟨k, w, rfl, h, hw⟩, fun _ => trivial⟩
theorem mapM {Y : Type} (l : List Y) {g : Y → Code T α} (h : ∀ x, Looks D s (g x)) : Looks D s (l.mapM g) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
end Looks
theorem Acted.readings {ι : Type} {l : List ι} {c : ι → Code T α} {d} (h : ∀ z, Pre z → ∀ i ∈ l, Looks D z.2.1 (c i)) :
    Acted D C 0 Pre (l.mapM fun i => (i, ·) <$> KeyMoves.reading (X := X) (c i) d) :=
  (Acted.mapMIf (q := 0) (fun i hi => (Acted.reading fun z hz => h z hz i hi).map _) fun i _ z a z' hz e => by
    obtain ⟨_, e, -⟩ := e.map; exact e.reading ▸ hz).le (by simp)
/-- Reads of what known seeds give, of pads under known keys, and of the cells under known salts. -/
theorem Acted.dealt {ι : Type} {l : List ι} {R f f' d} {seed : ι → Key T} {role : ι → Role} (h : ∀ z, Pre z → ∀ i ∈ l, z.2.1.Knows D (seed i)) :
    Acted D C 0 Pre (l.mapM fun i => (i, ·) <$> KeyMoves.reading (X := X) (dealt D R (seed i) f f' (role i)) d) :=
  .readings fun z hz i hi => by
    have k := h z hz i hi
    unfold KeyMoves.dealt; dsimp only; split
    · exact (Looks.mapM _ fun _ => (Looks.mapM _ fun _ => (Looks.read k rfl).map _).map _).bind fun _ => .pure _
    · exact ((Looks.read k rfl).map _).bind fun _ => (Looks.mapM _ fun _ => (Looks.read k rfl).map _).bind fun _ =>
        (Looks.mapM _ fun _ => (Looks.read k rfl).map _).bind fun _ => .pure _
theorem Acted.pads {ι : Type} {l : List ι} {r : ι → Run T} {a b c : ι → Role} {n : ι → ℕ} {d} (h : ∀ z, Pre z → ∀ i ∈ l, z.2.1.Knows D ((r i).key D (a i))) :
    Acted D C 0 Pre (l.mapM fun i => (i, ·) <$> KeyMoves.reading (X := X) ((r i).pads D (a i) (b i) (c i) (n i)) d) :=
  .readings fun z hz i hi => (Looks.mapM _ fun _ => (Looks.read (h z hz i hi) rfl).map _).bind fun _ => (Looks.read (h z hz i hi) rfl).bind fun _ => .pure _
theorem doAct_openSeal {z : Stage T X} {k} (h : z.2.1.Knows D k) :
    doAct D C (.openSeal k) z = Pure.pure (some ((z.2.1.bound.filter (·.1 = k)).map (ofCell ·.2)), z) := by
  simp only [doAct, keyed, real, host, step]
  rw [guard, if_pos h]; rfl
theorem Acted.cells {ks : List (Key T)} {f : (Key T → Cell T → Prop) → α} (h : ∀ z, Pre z → ∀ k ∈ ks, z.2.1.Knows D k) :
    Acted D C 0 Pre (fun z => Pure.pure (f fun k c => k ∈ ks ∧ (k, c) ∈ z.2.1.bound, z)) := by
  have all (z : Stage T X) (l : List (Key T)) (h : ∀ k ∈ l, z.2.1.Knows D k) : (l.mapM fun k => (k, ·) <$> KeyMoves.doAct D C (.openSeal k)) z =
      Pure.pure (l.map fun k => (k, some ((z.2.1.bound.filter (·.1 = k)).map (ofCell ·.2))), z) := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.mapM_cons]
      show (KeyMoves.doAct D C (.openSeal k) z >>= _) >>= _ = _
      rw [doAct_openSeal (h k (.head _))]
      show (List.mapM (m := Led T X) _ l z >>= _) = _
      rw [ih fun k hk => h k (.tail _ hk)]; rfl
  refine Enacts.congr (((Acted.mapM (l := ks) (q := 0) fun k => (Acted.other (x := .openSeal k) rfl).map (k, ·)).le (q' := 0) (by simp)).map
    fun r => f fun k c => ∃ o, (k, some o) ∈ r ∧ ofCell c ∈ o) fun z hz => ?_
  show _ = List.mapM (m := Led T X) _ ks z >>= _
  rw [all z ks (h z hz)]
  refine congrArg (fun a => Prog.ret (f a, z)) (funext₂ fun k c => propext ?_)
  simp only [List.mem_map, Prod.mk.injEq, Option.some.injEq]
  constructor
  · exact fun ⟨a, b⟩ => ⟨_, ⟨k, a, rfl, rfl⟩, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨b, by simp⟩, rfl⟩⟩
  · rintro ⟨_, ⟨_, a, rfl, rfl⟩, b⟩
    obtain ⟨⟨k', c'⟩, m, e⟩ := List.mem_map.1 b
    obtain ⟨n, e'⟩ := List.mem_filter.1 m
    obtain rfl : k' = _ := of_decide_eq_true e'
    obtain rfl : c' = c := (Prod.mk.inj e).1
    exact ⟨a, n⟩

end KeyMoves
