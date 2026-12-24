import Refine.StatelessKeygen.Proof.RoundTripForms
/-! # The reader of the disk takes back what was written, and the claim on round trips -/
noncomputable section
namespace Refine.StatelessKeygen.Trip
open Common Rust Classical

theorem fold_put {body : Bytes} {g : ℕ × ℕ → Bytes} (keys : List (ℕ × ℕ)) (n : ℕ) (h : Held)
    (hb : ∀ x ∈ keys.zipIdx n, block body x.2 = g x.1) (i l : ℕ) :
    (keys.zipIdx n).foldl (fun h x => h.put x.1 (block body x.2)) h i l = if (i, l) ∈ keys then some (g (i, l)) else h i l := by
  induction keys generalizing n h with
  | nil => simp
  | cons a keys ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih _ _ fun x hx => hb x (by simp [List.zipIdx_cons, hx])]
    have := hb (a, n) (by simp [List.zipIdx_cons])
    by_cases c : (i, l) ∈ keys
    · simp [c]
    · by_cases e : (i, l) = a
      · simp [Held.put, e, this]
      · simp [Held.put, c, e]
theorem held_ok {j : ℕ} {L : Listed} {b : Held} (h : HeldAt j L b) (x : Bytes) :
    readHeld j (heldBytes j L b ++ x) = some ((L, b), x) := by
  have len : ∀ k ∈ needed L j, (b.get k).length = 32 := fun k hk => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((h.2 k.1 k.2).1.2 hk)
    rw [Held.get, e]; exact (h.2 _ _).2 y e
  have e : Held.putAll (fun _ _ => none) (needed L j) ((needed L j).flatMap b.get) = b := by
    funext i l
    rw [Held.putAll, fold_put (g := b.get) _ _ _ fun y hy => ?_]
    · split_ifs with c
      · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((h.2 i l).1.2 c)
        simp [Held.get, e]
      · exact (Option.not_isSome_iff_eq_none.1 fun s => c ((h.2 i l).1.1 s)).symm
    · obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hy)
      rw [block, block_at _ len hi, e]
  rw [readHeld, heldBytes, List.append_assoc, bind_ok (list_back _ h.1 _), bind_ok (take_ok (blocks_length _ len) _), e]; rfl

theorem set_ok (lower s : Option (Bytes × Bytes)) (h : ∀ y ∈ s, IsSet y.1 ∧ y.2.length = 64) (x : Bytes) :
    readSet lower (flagged (fun y => y.1 ++ y.2) s ++ x) = some (s, x) := by
  rcases s with _ | s
  · exact bind_ok (byte_ok (n := 0) (by norm_num) x)
  · obtain ⟨a, b⟩ := h s rfl
    simp only [flagged, Option.elim_some, List.append_assoc]
    exact (bind_ok (byte_ok (n := 1) (by norm_num) _)).trans ((bind_ok (take_ok a.1 _)).trans
      ((bind_ok (must_ok a _)).trans (bind_ok (take_ok b _))))
theorem lookup_map {β : Type} (f : ℕ → β) (l : List ℕ) (k : ℕ) :
    (l.map fun i => (i, f i)).lookup k = if k ∈ l then some (f k) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases c : k = a
    · simp [c]
    · simp [List.lookup_cons, ih, c, beq_false_of_ne c]
theorem givers_cover {j W g : ℕ} (hj : j < 4) (hW : W ∈ others j j) (hg : g ∈ others j W) :
    g = (givers j W).1 ∨ g = (givers j W).2 := by
  have a : W < 4 := List.mem_range.1 (List.mem_of_mem_filter hW)
  have b : g < 4 := List.mem_range.1 (List.mem_of_mem_filter hg)
  revert hW hg
  interval_cases j <;> interval_cases W <;> interval_cases g <;> decide
theorem last_back {j : ℕ} (hj : j < 4) : Back (Last.read j) (Last.bytes j) (Last.Whole j) := fun l ⟨a, b, c, d⟩ x => by
  have r := times_ok vector_back l.replies a.2
  rw [a.1] at r
  simp only [Last.read, Last.bytes, List.append_assoc]
  rw [bind_ok (r _), bind_ok (sigs_back _ b _),
    bind_ok (mapM_ok (v := fun W => (W, l.sets W (givers j W).1, l.sets W (givers j W).2)) _ ?_ _), bind_ok (flag_ok _ _), pure_ok]
  · refine congrArg (fun s => some (Last.mk _ _ s _, x)) (funext₂ fun W g => ?_)
    rw [lookup_map fun W => (l.sets W (givers j W).1, l.sets W (givers j W).2)]
    by_cases hW : W ∈ others j j
    · rw [if_pos hW, Option.bind_some]
      split_ifs with e1 e2
      · rw [e1]
      · rw [e2]
      · exact (Option.eq_none_iff_forall_ne_some.2 fun y e => (givers_cover hj hW (c W g y e).2.1).elim e1 e2).symm
    · rw [if_neg hW]
      exact (Option.eq_none_iff_forall_ne_some.2 fun y e => hW (c W g y e).1).symm
  · intro W _ y
    rw [List.append_assoc, bind_ok (set_ok _ _ (fun z hz => (c _ _ z hz).2.2) _)]
    split_ifs with e
    · obtain ⟨u, hu, v, hv, e⟩ := e
      obtain rfl := d W u hu v hv e
      rw [Option.mem_def.1 hu, Option.mem_def.1 hv]
      exact bind_ok (p := readSet (some u)) ((bind_ok (byte_ok (n := 2) (by norm_num) _)).trans (bind_ok (must_ok rfl _)))
    · exact bind_ok (set_ok _ _ (fun z hz => (c _ _ z hz).2.2) _)

theorem part_back : Back (do let n ← byte; let p ← take 32; pure (Part.mk n p)) (fun y => n1 y.draw ++ y.p)
    fun y => y.draw < 256 ∧ y.p.length = 32 := fun y h x => by
  rw [List.append_assoc, bind_ok (byte_ok h.1 _), bind_ok (take_ok h.2 _)]; rfl
theorem beside_back {β : Type} {p : Reads β} {w P} (h : Back p w P) (j : ℕ) :
    Back (do let x ← readHeld j; let c ← p; pure (x.1, x.2, c)) (fun m => heldBytes j m.1 m.2.1 ++ w m.2.2)
      fun m => HeldAt j m.1 m.2.1 ∧ P m.2.2 := fun m hm x => by
  rw [List.append_assoc, bind_ok (held_ok hm.1 _), bind_ok (h _ hm.2 _)]; rfl
/-- The bytes after the head. -/
def body (d : Disk) : Bytes := counted id d.named ++
  ((others d.me d.me).flatMap (fun j => flagged (fun y => n1 y.draw ++ y.p) (d.parts j)) ++
  (flagged (fun m => heldBytes d.me m.1 m.2.1 ++ m.2.2.bytes) d.mark ++
  (flagged (fun m => heldBytes d.me m.1 m.2.1 ++ m.2.2.bytes) d.commits ++ flagged (Last.bytes d.me) d.last)))
theorem body_ok (d : Disk) (h : d.Whole) :
    (Disk.start d.rules d.π d.me d.draw d.lost d.σ).readBody.all (body d) = some d := by
  have e : (Disk.start d.rules d.π d.me d.draw d.lost d.σ).readBody (body d ++ []) = some (d, []) := by
    simp only [Disk.readBody, Disk.start, body, List.append_assoc]
    rw [bind_ok (upTo_back (take_back 64) (by norm_num) _ h.named _),
      bind_ok (mapM_ok (v := fun j => (j, d.parts j)) _ (fun j _ y =>
        map_ok (maybe_back part_back _ (fun z hz => (h.parts j z hz).2) y)) _),
      bind_ok (maybe_back (beside_back certificate_back _) _ h.mark _),
      bind_ok (maybe_back (beside_back sigs_back _) _ h.commits _),
      bind_ok (maybe_back (last_back h.head.2.2.1) _ h.last _), pure_ok]
    have p : (fun j => (((others d.me d.me).map fun j => (j, d.parts j)).lookup j).join) = d.parts := funext fun j => by
      rw [lookup_map d.parts]
      split_ifs with c
      · rfl
      · exact (Option.eq_none_iff_forall_ne_some.2 fun y e => c (h.parts j y e).1).symm
    rw [p]
  rw [List.append_nil] at e
  simp [Reads.all, e]
theorem head_ok (C : Calls) {r j n : ℕ} {π σ : Bytes} (b : Bool) (h : r < 2 ^ 32 ∧ π.length = 64 ∧ j < 4 ∧ n < 4 ∧ σ.length = 64)
    (z : Bytes) : let f := n4 r ++ π ++ n1 j ++ n1 n ++ bit b ++ σ
    C.readHead (f ++ C.Gat r "disk-head" f ++ z) = .ok (.start r π j n b σ) := by
  obtain ⟨hr, hπ, hj, hn, hσ⟩ := h
  intro f
  have lf : f.length = 135 := by simp [f, bit, hπ, hσ]
  have lg : (C.Gat r "disk-head" f).length = 64 := by simp [Calls.Gat]
  generalize hg : C.Gat r "disk-head" f = g at lg
  have e : f ++ g ++ z = n4 r ++ (π ++ (.ofNat 256 j :: .ofNat 256 n :: .ofNat 256 b.toNat :: (σ ++ (g ++ z)))) := by
    simp [f, bit, n1_eq]
  have a0 : (f ++ g ++ z).take 4 = n4 r := by rw [e]; exact List.take_left' (le_length ..)
  have a1 : (f ++ g ++ z).take 135 = f := by rw [List.append_assoc]; exact List.take_left' lf
  have a2 : ((f ++ g ++ z).drop 135).take 64 = g := by rw [List.append_assoc, List.drop_left' lf]; exact List.take_left' lg
  have a3 : ((f ++ g ++ z).drop 4).take 64 = π := by rw [e, List.drop_left' (le_length ..)]; exact List.take_left' hπ
  have d : (f ++ g ++ z).drop 68 = .ofNat 256 j :: .ofNat 256 n :: .ofNat 256 b.toNat :: (σ ++ (g ++ z)) := by
    rw [e, ← List.append_assoc]; exact List.drop_left' (by simp [hπ])
  have at' (k : ℕ) : (f ++ g ++ z)[68 + k]! = ((f ++ g ++ z).drop 68)[k]! := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  have a4 : (f ++ g ++ z)[68]! = .ofNat 256 j := (at' 0).trans (by rw [d]; rfl)
  have a5 : (f ++ g ++ z)[69]! = .ofNat 256 n := (at' 1).trans (by rw [d]; rfl)
  have a6 : (f ++ g ++ z)[70]! = .ofNat 256 b.toNat := (at' 2).trans (by rw [d]; rfl)
  have a7 : ((f ++ g ++ z).drop 71).take 64 = σ := by
    rw [show 71 = 68 + 3 from rfl, ← List.drop_drop, d]; exact List.take_left' hσ
  have vj : (Fin.ofNat 256 j).val = j := Nat.mod_eq_of_lt (by omega)
  have vn : (Fin.ofNat 256 n).val = n := Nat.mod_eq_of_lt (by omega)
  simp only [Calls.readHead]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, number_le' (by simpa), vj, vn,
    if_pos ⟨by simp only [List.length_append, lf, lg]; omega, hg, hj, hn, by cases b <;> decide⟩]
  cases b <;> rfl
theorem disk_back (C : Calls) (d : Disk) (h : d.Whole) : C.readDisk (C.diskBytes d) = .ok d := by
  let f := n4 d.rules ++ d.π ++ n1 d.me ++ n1 d.draw ++ bit d.lost ++ d.σ
  let x := f ++ C.Gat d.rules "disk-head" f ++ body d
  have e : C.diskBytes d = x ++ C.Gat d.rules "disk" x := by simp only [Calls.diskBytes, x, f, body, List.append_assoc]
  have lh : (f ++ C.Gat d.rules "disk-head" f).length = 199 := by simp [f, bit, Calls.Gat, h.head.2.1, h.head.2.2.2.2]
  have lg : (C.Gat d.rules "disk" x).length = 64 := by simp [Calls.Gat]
  have n : (x ++ C.Gat d.rules "disk" x).length - 64 = x.length := by rw [List.length_append, lg]; rfl
  have hd : C.readHead (x ++ C.Gat d.rules "disk" x) = _ :=
    (congrArg C.readHead (List.append_assoc ..)).trans (head_ok C d.lost h.head (body d ++ C.Gat d.rules "disk" x))
  have lx : 199 ≤ x.length := by rw [List.length_append, lh]; omega
  rw [e, Calls.readDisk, hd]
  show (if _ then _ else _) = _
  rw [n, List.take_left, List.drop_left, if_pos ⟨by rw [List.length_append, lg]; omega, rfl⟩, List.drop_left' lh, body_ok d h]
  rfl

end Refine.StatelessKeygen.Trip
namespace Refine.StatelessKeygen
open Trip
theorem roundTrips_hold : RoundTrips :=
  ⟨hello_back, item_back, header_back, list_back, forward_back, complaint_back, certificate_back, window_back, proof_back,
    given_back, step_back, request_back, reply_back, delivery_back,
    ⟨unstamped_stamped, request_unstamped, delivery_unstamped⟩, published_back, disk_back⟩
end Refine.StatelessKeygen
