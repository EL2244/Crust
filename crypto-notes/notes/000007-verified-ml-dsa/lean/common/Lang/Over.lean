import Lang.OverDef
import Lang.Link
import Lang.CTime
/-! Over an oracle, the linked program has the reveals and replies of the program. -/
namespace MlDsa.Lang
open Kp
variable {O : Oracle}

theorem absorbs_writes (d : Dom) (k : Nat) : ∀ n j, (absorbs d k n j).Writes (fun _ => True) (k ≤ ·)
  | 0, _ => ⟨fun _ _ => trivial, fun z hz _ => by
      have := (List.of_mem_zip hz).2
      simp only [List.map_cons, List.map_nil, whole, List.mem_cons, List.not_mem_nil, or_false] at this
      omega⟩
  | n + 1, j => ⟨⟨fun _ _ => trivial, fun z hz o => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Nat.le_succ k
      · cases List.mem_singleton.1 hz; cases o⟩, absorbs_writes d k n _⟩
theorem hasher_writes (d : Dom) (k : Nat) : (hasher d k).body.Writes (fun _ => True) (k ≤ ·) := ⟨trivial, absorbs_writes ..⟩
/-- The input of the question in state t. -/
def input (k : Nat) (t : St) : Bytes := (List.range k).flatMap fun j => (t.arr j).toList
theorem hasher_den (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) (tr : Events) :
    ∃ t, den O (hasher d bs.length).body ((hasher d bs.length).head.frame [] (bs ++ [y])) tr = (some t, tr) ∧
      input bs.length t = bs.flatMap (·.toList) ∧ bs.length < t.arrs.size ∧
      t.arr bs.length = (stream keccakOracle d (bs.flatMap (·.toList)) y.size).toArray := by
  have h := hasher_wp (O := O) (tr := tr) d bs y hy
  have e : St.of [0] (bs ++ [y, zeros 25]) = (hasher d bs.length).head.frame [] (bs ++ [y]) := by
    simp [St.of, Head.frame, hasher]
  have k := exec_same O _ (hasher_writes d bs.length) (St.of [0] (bs ++ [y, zeros 25])) tr
  unfold wp den at h
  unfold Wp at k
  rw [← e, den]
  rcases hx : (exec (askO O) keepMarks (hasher d bs.length).body (St.of [0] (bs ++ [y, zeros 25]))).run.run tr with ⟨_ | t, u⟩ <;> rw [hx] at h k
  · exact h.elim
  · refine ⟨t, by rw [h.1], ?_, by rw [k.na]; simp [St.of], by rw [← h.2]; simp [St.arr]⟩
    rw [input, List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.ext_getElem (by simp) fun j a b => ?_)
    have : j < bs.length := by simpa using a
    simp [k.arr j (by omega), of_arr, List.getElem?_append_left this, this]

theorem region_whole (t : St) (j : Nat) : region keepMarks t (whole j) = (pure ⟨j, 0, (t.arr j).size⟩ : Comp Region) := by
  show (check keepMarks (decide (0 + (t.arr j).size ≤ (t.arr j).size)) >>= _ : Comp Region) = _
  rw [decide_eq_true (by omega)]; rfl
theorem each_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} (h : ∀ a, R (f a) (g a)) : ∀ l : List α, C.Each R (l.map f) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (each_map h l)
theorem question_den (d : Dom) (k : Nat) (t : St) (tr : Events) : den O (question d k) t tr =
    (some (t.write ⟨k, 0, (t.arr k).size⟩ (stream O d (input k t) (t.arr k).size).toArray), tr) := by
  unfold den question exec
  rw [C.mapM_pure (each_map (g := fun j => (⟨j, 0, (t.arr j).size⟩ : Region)) (region_whole t) _), pure_bind, region_whole, pure_bind, List.flatMap_map]
  show (fun x : Bytes × Events => (some (t.write _ x.1.toArray), x.2)) ((xof (askO O) d _ _).run tr) = _
  rw [xof_askO]
  simp only [St.read, slice_all rfl, input]

theorem marks_region (s : St) (x : Slice) :
    Yields (region keepMarks s x) fun r => (s.read r).size = r.len ∧ x.len.eval s = some r.len := by
  have shown : ∀ e, Yields (shown keepMarks s e) fun v => e.eval s = some v := fun e => by
    refine Yields.bind (R := fun v => e.eval s = some v) ((Yields.any _).bind fun _ _ => ?_) fun v h => (Yields.any _).bind fun _ _ => .pure h
    cases e.eval s
    · intro _ _ _ e; cases e
    · exact .pure rfl
  have check : ∀ b, Yields (check keepMarks b) fun _ => b = true := fun b => by
    cases b
    · intro _ _ _ e; cases e
    · exact .pure rfl
  exact (Yields.any _).bind fun _ _ => (shown _).bind fun _ h => (check _).bind fun _ h' => .pure ⟨size_slice (of_decide_eq_true h'), h⟩
theorem marks_regions (s : St) : ∀ xs : List Slice,
    Yields (xs.mapM (region keepMarks s)) fun rs => rs.length = xs.length ∧ ∀ r ∈ rs, (s.read r).size = r.len
  | [] => .pure ⟨rfl, nofun⟩
  | x :: xs => by
    rw [List.mapM_cons]
    exact (marks_region s x).bind fun r hr => (marks_regions s xs).bind fun rs hrs =>
      .pure ⟨congrArg (· + 1) hrs.1, List.forall_mem_cons.2 ⟨hr.1, hrs.2⟩⟩

theorem over_xof (d : Dom) (dst : Slice) (parts : List Slice) (h : (Stmt.xof d dst parts).linkable = true) (s : St) :
    exec (askO O) keepMarks (Stmt.xof d dst parts).over s = exec (askO O) keepMarks (.xof d dst parts) s := by
  show (parts ++ [dst]).mapM (region keepMarks s) >>= _ = parts.mapM (region keepMarks s) >>= _
  rw [List.mapM_append, bind_assoc]
  refine (marks_regions s parts).congr fun rs hrs => ?_
  rw [List.mapM_cons, List.mapM_nil, bind_assoc, bind_assoc]
  refine (marks_region s dst).congr fun r hr => ?_
  have hn : (s.read r).size < 2 ^ 64 := by
    obtain ⟨a, off, len⟩ := dst
    cases len <;> simp only [Stmt.linkable, decide_eq_true_eq, Bool.false_eq_true] at h
    cases hr.2; rw [hr.1]; exact h
  have hk : (rs.map s.read).length = parts.length := by rw [List.length_map, hrs.1]
  have h5 := fun t => back_skip t ((List.range parts.length).map fun j => ⟨"m" ++ toString j, .u8, .any, none, false⟩) rs
    ⟨"out", .u8, .any, none, true⟩ r 0 s rfl (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl) (by simp [hrs.1])
  simp only [List.length_map, List.length_range, Nat.zero_add] at h5
  simp only [pure_bind, bind_assoc, List.reverse_nil, List.length_nil]
  rw [hasher_fits d parts.length _ (by simp [hrs.1]), List.map_append, List.map_singleton]
  funext tr
  obtain ⟨t, h1, h2, h3, h4⟩ := hasher_den (O := O) d (rs.map s.read) (s.read r) hn tr
  rw [hk] at h1 h2 h3 h4
  rw [List.flatMap_map] at h2
  have sz : (t.arr parts.length).size = r.len := by rw [h4, List.size_toArray, length_stream, hr.1]
  have q := question_den (O := O) d parts.length t tr
  rw [sz, h2] at q
  generalize (hasher d parts.length).head.frame [] (rs.map s.read ++ [s.read r]) = s0 at h1
  refine (bind_run (exec (askO O) keepMarks (.seq (hasher d parts.length).body (question d parts.length)) s0) _ tr).trans ?_
  have e := bind_run (exec (askO O) keepMarks (hasher d parts.length).body s0) (fun a => exec (askO O) keepMarks (question d parts.length) a) tr
  unfold den at h1
  rw [h1] at e
  rw [show (exec (askO O) keepMarks (.seq (hasher d parts.length).body (question d parts.length)) s0).run.run tr = _ from e.trans q]
  show (some (back _ 0 (hasher d parts.length).head.params (rs ++ [r]) s), tr) =
    (fun x : Bytes × Events => (some (s.write r x.1.toArray), x.2)) ((xof (askO O) d _ r.len).run tr)
  rw [xof_askO]
  refine congrArg (fun x => (some x, tr)) ((h5 _).trans (congrArg _ ?_))
  rw [St.write, arr_change, if_pos ⟨rfl, h3⟩, splice_all sz (by rw [List.size_toArray, length_stream])]
theorem over_exec (c : Stmt) (h : c.linkable = true) : exec (askO O) keepMarks c.over = exec (askO O) keepMarks c := by
  induction c with
  | seq a b iha ihb =>
    simp only [Stmt.linkable, Bool.and_eq_true] at h; funext s; simp only [Stmt.over, exec, iha h.1, ihb h.2]
  | ite c a b iha ihb =>
    simp only [Stmt.linkable, Bool.and_eq_true] at h; funext s; simp only [Stmt.over, exec, iha h.1, ihb h.2]
  | «for» i lo hi b ih => funext s; simp only [Stmt.over, exec, ih h]
  | call g b res x args arrs ih => funext s; simp only [Stmt.over, exec, ih h]
  | xof d dst parts => funext s; exact over_xof d dst parts h s
  | _ => rfl
theorem over_marks (O : Oracle) (p : Proc) (h : p.body.linkable = true) (ins : List Bytes) : marks O p.over ins = marks O p ins := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · unfold marks; rw [trace_of_not_fits O p ins hf, trace_of_not_fits O p.over ins hf]
  · rw [marks_of_fits O p ins hf, marks_of_fits O p.over ins hf]
    unfold den; rw [show p.over.body = p.body.over from rfl, over_exec _ h]; rfl

end MlDsa.Lang
