import KeyMoves.Bytes.Proof.SetupFacts
import KeyMoves.Bytes.Proof.TrBytes

/-! # Keys of nodes, and keys under streams -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {S : Term T → Prop} {u : Store F} {b b₀ : Book F} {p n : ℕ} {r r' : Run (On T)} {k k' : Key (On T)}

theorem run_setStep {m g g'} (h : X.Run b p r r') (h2 : 2 ≤ r.step) (hm : 2 ≤ m)
    (nodes : ∀ K kind I, r.invite = .setup K kind I → m = 4 → X.Nodes b (F.design.forest K kind r.sets.1) r.me.index g g') :
    X.Run b p { r with step := m, node := g } { r' with step := m, node := g' } := ⟨fun b' l f => by
  have := h.all b' l f
  simp only [Book.run, if_neg (not_lt.2 h2), if_neg (not_lt.2 hm)] at this ⊢
  exact congrArg (fun z : KeyMoves.Run (On T) => { z with step := m }) this, nodes, h.out⟩
theorem nodeKey_gives [Easy S] {y : Layout} {came came'} (h : X.Run u.book p r r') (fine : r'.Fine X.G.D p n) (h2 : 2 ≤ r.step) (zero : 0 ∈ X.miss ∧ 0 ∈ X.lost)
    (hc : ∀ W, came W = .own (X.bits (came' W)) ∧ X.Key u.book (came W) (came' W)) (m W) :
    X.Gives S u (nodeKey r y came m W) (.own (X.bits (r'.nodeKey X.G.D y came' m W))) (X.Key · (.own (X.bits (r'.nodeKey X.G.D y came' m W))) (r'.nodeKey X.G.D y came' m W)) := by
  induction m generalizing W u with
  | zero => exact .pure (stays_zero zero.1)
  | succ m ih =>
    refine .intro fun _ f => ?_
    have fl := h.fields f
    have rid := fl.rid h2
    simp only [nodeKey, Run.nodeKey, fl.sets, fl.me]
    split
    · rw [← (hc W).1]; exact .pure (hc W).2
    rcases y.parent W with _ | W' <;> dsimp only
    swap
    · refine (ih h hc _).bind fun u₁ n₁ q => (prf_gives (w' := .down r'.rid W) (fun b' le g => ?_) (under_plain q ?_ ?_)).mono fun u₂ n₂ q => key_of q.1 n₂.wf.fit
      · simp only [Book.word, rid b' (n₁.le.trans le) g]
      all_goals simp [Scene.aim, Scene.paired]
    · refine (kappa_gives h fine h2 zero).bind fun u₁ n₁ q => (prf_gives (w' := .top r'.rid W) (fun b' le g => ?_) (under_plain (key_of q n₁.wf.fit) ?_ ?_)).mono
        fun u₂ n₂ q => key_of q.1 n₂.wf.fit
      · simp only [Book.word, rid b' (n₁.le.trans le) g]
      all_goals simp [Scene.aim, Scene.paired]
theorem sent_bits {y : Layout} {m W} : X.bits (r'.nodeKey X.G.D y (fun _ => .own 0) m W) < 2 ^ F.bits := by
  rcases nodeKey_form (D := X.G.D) r' y m W with e | ⟨_, e | e⟩ <;> rw [e]
  exacts [Nat.two_pow_pos _, (X.raw _).str.2, (X.raw _).str.2]

theorem cover_map (k : Key (On T)) (l : List (Key (On T))) (φ : Key (On T) → Key (On T)) :
    cover (F := F) k (l.map φ) = l.zipIdx.mapM fun y => (xor (φ y.1) <| .own ·) <$> str (.pad (bits k) y.2) := by
  simp only [cover, List.zipIdx_map, List.mapM_map]; rfl
/-- An honest place sends the keys `l` under the stream `k'`. -/
theorem cover_send {l : List (Key (On T))} (h : X.Key u.book k k') (pads : ∀ j, u.book.Has (.pad k' j) ↔ b₀.Has (.pad k' j)) (none : ∀ j, ¬ S (.pad k' j))
    (hl : ∀ y ∈ l.zipIdx, u.mode.plain k' y.2 = some y.1 ∧ X.Key u.book (.own (X.bits y.1)) y.1 ∧ X.bits y.1 < 2 ^ F.bits ∧ S (.cover k' y.2 y.1) ∧
      ∀ x, u.book.Has (.cover k' y.2 x) ∨ S (.cover k' y.2 x) → x = y.1) :
    X.Gives S u (cover k (l.map fun x => .own (X.bits x))) (l.zipIdx.map fun y => .own (X.sent b₀ k' y.1 y.2))
      fun b => ∀ y ∈ l.zipIdx, b₀.Has (.pad k' y.2) ∨ b.Has (.cover k' y.2 y.1) := by
  rw [cover_map]
  refine Gives.mapM (Q := fun (y : Key (On T) × ℕ) b => b₀.Has (.pad k' y.2) ∨ b.Has (.cover k' y.2 y.1)) (fun _ _ _ le q => q.imp_right (·.up le)) fun v nv y hy => ?_
  obtain ⟨a, c, d, e, g⟩ := hl y hy
  have same : v.book.Has (.pad k' y.2) ↔ b₀.Has (.pad k' y.2) := ⟨fun m => (pads _).1 ((nv.new _ m).resolve_right (none _)), fun m => ((pads _).2 m).up nv.le⟩
  refine (((pad_send (h.up nv.le) (nv.mode ▸ a) (c.up nv.le) d (fun x m => g x (nv.new _ m)) e).map _).eq ?_).mono fun _ _ q => q.imp_left same.1
  simp only [xor, bits, Case.sent, same]
  rw [Nat.xor_comm (_ : ℕ) (X.bits y.1), Nat.xor_xor_cancel_left]
/-- A place opens bytes under a stream whose pads are named. -/
theorem cover_open {l : List (Key (On T))} (h : X.Key u.book k k') (hl : ∀ y ∈ l.zipIdx, u.book.Has (.pad k' y.2)) :
    X.Gives S u (cover k l) (l.zipIdx.map fun y => .own (bits y.1 ^^^ X.str (.pad k' y.2))) fun _ => True :=
  (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun _ nv y hy => (pad_old (h.up nv.le) ((hl y hy).up nv.le)).map _).mono fun _ _ _ => trivial
/-- A place opens the bytes that an honest place sent. -/
theorem cover_back {w w' : Wrap (On T)} (h : X.Key u.book k w'.stream) (c : u.book.Covers X.G w w') :
    X.Gives S u (cover k w.keys) (w'.keys.map fun x => .own (X.bits x)) fun _ => True := .intro fun _ f => by
  refine ((Gives.mapM (j := fun y => Key.own (X.bits (w'.keys.getD y.2 (.own 0)))) (Q := fun _ _ => True) (fun _ => .true) fun v nv y hy => ?_).mono
    fun _ _ _ => trivial).eq ?_
  · have a := List.mem_zipIdx_iff_getElem?.1 hy
    have lt : y.2 < w'.keys.length := c.2.2.1 ▸ (List.getElem?_eq_some_iff.1 a).1
    obtain ⟨d, e, g⟩ := c.2.2.2 _ _ _ a (List.getElem?_eq_getElem lt)
    refine ((pad_covered (h.up nv.le) ((f.find_has g).up nv.le)).map _).eq ?_
    simp only [xor, bits, e, f.find_str g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some, Nat.xor_xor_cancel_left]
  · refine List.ext_getElem (by simp [c.2.2.1]) fun j a d => ?_
    simp only [List.length_map] at d
    simp [List.getElem?_eq_getElem d]
theorem covers_unique {G : Scene F} {w w' w'' : Wrap (On T)} (h : b.Covers G w w') (h' : b.Covers G w w'') : w' = w'' := by
  have one (j) (lt : j < w.keys.length) : w'.stream = w''.stream ∧ w'.keys[j]'(h.2.2.1 ▸ lt) = w''.keys[j]'(h'.2.2.1 ▸ lt) := by
    obtain ⟨c, a, d⟩ := h.2.2.2 j _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (h.2.2.1 ▸ lt))
    obtain ⟨c', a', d'⟩ := h'.2.2.2 j _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (h'.2.2.1 ▸ lt))
    cases a.symm.trans a'
    simpa using d.symm.trans d'
  cases w'; cases w''
  congr
  · exact (one 0 (List.length_pos_iff.2 h.2.1)).1
  · exact List.ext_getElem (h.2.2.1.symm.trans h'.2.2.1) fun j a _ => (one j (h.2.2.1 ▸ a)).2
theorem stays_wrap {w : Wrap (On T)} (ne : w.keys ≠ []) (h : ∀ y ∈ w.keys.zipIdx, b.Has (.cover w.stream y.2 y.1)) :
    X.Stays b (·.wrap X.G ⟨.own 0, w.keys.zipIdx.map fun y => .own (X.str (.cover w.stream y.2 y.1))⟩) w := fun b' le f => by
  have c : b'.Covers X.G ⟨.own 0, w.keys.zipIdx.map fun y => .own (X.str (.cover w.stream y.2 y.1))⟩ w := by
    refine ⟨rfl, by simpa using ne, by simp, fun j x x' a d => ⟨_, ?_, f.find_of ((h (x', j) (List.mem_zipIdx_iff_getElem?.2 d)).up le) rfl⟩⟩
    simpa [d] using a.symm
  simp only [Book.wrap]
  rw [dif_pos ⟨w, c⟩]
  exact covers_unique (Exists.choose_spec ⟨w, c⟩) c

end KeyMoves.Bytes.Setups
