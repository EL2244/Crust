import Moulin.JStepE
/-! What the game adds to a start, and the tests of the model on its task. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {Rep : Option SP → Lang.Store → Prop} {w : World Lang.Store}
  {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {p : Id} {e : Entry} {other : Num} {inp : Bytes}

theorem st_mapM_some {α β : Type} {f : α → Option β} (z : β) : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r = l.map (fun a => (f a).getD z) ∧ ∀ a ∈ l, (f a).isSome
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h3, h4⟩ := st_mapM_some z h2
    exact ⟨by rw [List.map_cons, h1, ← h3]; rfl, fun c hc => (List.mem_cons.1 hc).elim (fun q => by rw [q, h1]; rfl) (h4 c)⟩
/-- The keys of committee d, with z in place of a missing one. -/
def ekD {σ : Type} (w : World σ) (z : Bytes) (d : Num) (j : Nat) : Bytes := (w.ek (d, j)).getD z
def Whole {σ : Type} (W : Num → Com) (w : World σ) (d : Num) : Prop := ∀ j, j < (W d).N → (w.ek (d, j)).isSome
theorem st_comDescr_eq {d : Num} {r : Bytes} (z : Bytes) (h : w.comDescr W d = some r) : r = comDescrOf W d (ekD w z d) ∧ Whole W w d := by
  obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h2, h3⟩ := st_mapM_some z h1
  exact ⟨by rw [h2, comDescrOf, List.flatMap_def]; rfl, fun j hj => h3 j (List.mem_range.2 hj)⟩
theorem st_input_blank {w' : World (Bytes × Nat)} (h1 : w'.ek = w.ek) (h2 : w'.files = w.files.map blankF) :
    w'.input W p e other inp = (w.input W p e other inp).map fun x => (x.1, .replicate x.2.length 0) := by
  have r : ∀ d, w'.comDescr W d = w.comDescr W d := fun d => by unfold World.comDescr; rw [h1]
  have nm : (w.files.map blankF).filter (fun x => x.2.1.take 64 = inp.take 64) =
      (w.files.filter fun x => x.2.1.take 64 = inp.take 64).map blankF := by rw [List.filter_map]; rfl
  have fd : ∀ l : List (Id × Bytes × Bytes), (l.map blankF).find? (·.1 = p) = (l.find? (·.1 = p)).map blankF := fun l => by
    rw [List.find?_map]; rfl
  unfold World.input
  simp only [r, h2, nm, fd, List.map_eq_nil_iff]
  clear r h2 nm fd
  generalize List.filter _ w.files = nm
  generalize List.find? _ nm = o
  generalize w.comDescr W p.1 = r1
  generalize w.comDescr W other = r2
  cases e <;> cases o <;> cases r1 <;> cases r2 <;> first | rfl | (dsimp only; split <;> rfl)
theorem st_take_filePub {q : Party} (x : File) : (filePub W q x).take 64 = bytesOf x.name := by
  simp only [filePub, List.append_assoc]; exact List.take_left' (length_bytesOf _)
theorem st_input_given {x : Bytes × Bytes} (z : Bytes) (hW : ∀ d, (W d).Fit) (hon : Honest W p)
    (hf : w.files = fs.map fun x => (x.1, filePub W (party x.1) x.2, fileSec W (party x.1) x.2)) (h : w.input W p e other inp = some x) :
    ∃ file, given W (party p) e p.1 other (ekD w z p.1) (ekD w z other) file = some x ∧
      (∀ y, file = some y → (fs.filter (·.1 = p)).find? (fun v => bytesOf v.2.name = inp.take 64) = some (p, y) ∧ ∃ r, x.1 = filePub W (party p) y ++ r) ∧
      (file.isSome ↔ e = .batch ∨ e = .leave) ∧ (e = .keygen ∨ e = .join → Whole W w p.1) ∧ (e = .leave ∨ e = .join → Whole W w other) ∧
      (e = .join → ∃ v ∈ fs, bytesOf v.2.name = inp.take 64) := by
  have fd : ∀ y, (((w.files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = p)).map (·.2)) = some y → ∃ v,
      (fs.filter (·.1 = p)).find? (fun v => bytesOf v.2.name = inp.take 64) = some (p, v) ∧ y = (filePub W (party p) v, fileSec W (party p) v) := by
    intro y a
    rw [hf, List.filter_map, List.find?_map, List.find?_filter, Option.map_map, Option.map_eq_some_iff] at a
    obtain ⟨v, a1, rfl⟩ := a
    have a2 := List.find?_some a1
    simp only [Function.comp, st_take_filePub, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at a1 a2
    obtain ⟨q, v⟩ := v
    cases a2.2
    refine ⟨v, ?_, rfl⟩
    rw [List.find?_filter, ← a1]; congr 1; funext v; simp [Bool.and_comm]
  cases e <;> simp only [World.input] at h <;> try cases h
  · obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, h2⟩ := st_comDescr_eq z h1
    exact ⟨none, by rw [given, st_party_val hW hon.1], nofun, by simp, fun _ => h2, by simp, nofun⟩
  · obtain ⟨v, h1, rfl⟩ := fd x h
    exact ⟨some v, rfl, fun y a => by cases a; exact ⟨h1, [], (List.append_nil _).symm⟩, by simp, by simp, by simp, nofun⟩
  · obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v, h3, rfl⟩ := fd y h1
    obtain ⟨rfl, h4⟩ := st_comDescr_eq z h2
    exact ⟨some v, rfl, fun y a => by cases a; exact ⟨h3, _, rfl⟩, by simp, by simp, fun _ => h4, nofun⟩
  · split at h
    · cases h
    · next ne =>
      obtain ⟨r, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨r', h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, h3⟩ := st_comDescr_eq z h1
      obtain ⟨rfl, h4⟩ := st_comDescr_eq z h2
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
      rw [hf] at y1
      obtain ⟨v, v1, rfl⟩ := List.mem_map.1 y1
      exact ⟨none, by rw [given, st_party_val hW hon.1], nofun, by simp, fun _ => h3, fun _ => h4,
        fun _ => ⟨v, v1, by simpa [st_take_filePub] using y2⟩⟩
theorem st_task_read {q : Party} {y : File} (h : FileOk W q y) (r : Bytes) (me d d' : Nat) (c c' : Com) (z : Nat) :
    taskOf e me d d' c c' (readFile (filePub W q y ++ r)) inp z = taskOf e me d d' c c' (some y) inp z := by
  have k : y.key.t.length = 1536 ∧ bytesOf y.name ++ y.key.pk ++ encQ y.key.t = (filePub W q y ++ r).take 6624 := ⟨h.key, by
    rw [show filePub W q y ++ r = (bytesOf y.name ++ y.key.pk ++ encQ y.key.t) ++ (head W (Fin.ofNat _ q.1) ++ [q.2.val] ++ r) by
      simp only [filePub, List.append_assoc], List.take_left' (by simp [length_bytesOf, (Orc.pk_facts y.key).1, length_encQ, h.key])]⟩
  unfold readFile
  rw [dif_pos ⟨y, k⟩]
  have a := (choose_spec (⟨y, k⟩ : ∃ x : File, x.key.t.length = 1536 ∧ bytesOf x.name ++ x.key.pk ++ encQ x.key.t = _)).2.trans k.2.symm
  generalize choose _ = v at a
  rw [List.append_assoc, List.append_assoc] at a
  obtain ⟨a1, a2⟩ := y_pre a
  cases e <;> simp only [taskOf, Option.bind_some, a1, key_inj a2]
theorem st_find_zip {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} {y : β} (h1 : ∀ a c, R a c → p a → q c) (h2 : ∀ a, R a y → p a) :
    ∀ {l : List α} {m : List β}, l.length = m.length → (∀ x ∈ l.zip m, R x.1 x.2) → m.find? q = some y → ∃ a, l.find? p = some a ∧ R a y
  | a :: l, c :: m, hl, hr, hf => by
    have r := hr (a, c) List.mem_cons_self
    rw [List.find?_cons] at hf
    split at hf
    · cases hf; exact ⟨a, by rw [List.find?_cons, h2 a r], r⟩
    · next n =>
      obtain ⟨z, z1, z2⟩ := st_find_zip h1 h2 (Nat.succ.inj hl) (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hf
      refine ⟨z, ?_, z2⟩
      rw [List.find?_cons, show p a = false from Bool.eq_false_iff.2 fun k => by rw [h1 a c r k] at n; cases n]; exact z1
  | [], [], _, _, hf => nomatch hf

theorem st_com_at (d : Num) : (setup W hW).com d.val = cmtOf (W d) d := congrArg (cmtOf · _) (comAt_val W d)
theorem st_at_old {hd : E2E.Head} {d : Num} (h : hd.desc = d.val) {i : Fin 128} (hi : i.val < (W d).N) :
    partyAt hd (oldId i) = party (d, i.val) ∧ (((setup W hW).par hd).C (oldId i) = true ↔ ¬ Honest W (d, i.val)) := by
  have k : (oldId i).val < 128 := i.isLt
  refine ⟨by rw [partyAt, dif_pos k, h]; exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm), ?_⟩
  simp only [Setup.par, dif_pos k, h, st_com_at, Cmt.bad, cmtOf, Honest, oldId, hi]; simp
theorem st_at_new {hd : E2E.Head} {d : Num} (h : hd.newDesc = d.val) {i : Fin 128} (hi : i.val < (W d).N) :
    partyAt hd (newId i) = party (d, i.val) ∧ (((setup W hW).par hd).C (newId i) = true ↔ ¬ Honest W (d, i.val)) := by
  have k : ¬ (newId i).val < 128 := by simp [newId]
  refine ⟨by rw [partyAt, dif_neg k, h]; exact Prod.ext rfl (Fin.ext (by simp [newId, party, Nat.mod_eq_of_lt i.isLt])), ?_⟩
  simp only [Setup.par, dif_neg k, h, st_com_at, Cmt.bad, cmtOf, Honest, newId, Nat.add_sub_cancel_left, hi]
  simp [show ¬ 128 + i.val < 128 from k]
theorem st_mem_toFin {l : List Nat} {n : Nat} (hn : n ≤ 128) (h : ∀ i ∈ l, i < n) {i : Fin 128} (hi : i ∈ toFin l) : i.val < n := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  have := h j hj
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) this
theorem st_mem_parties {d : Num} {i : Fin 128} (h : i ∈ ((setup W hW).com d.val).parties) : i.val < (W d).N := by
  rw [st_com_at] at h; exact of_decide_eq_true (List.mem_filter.1 h).2
theorem st_set_fit {c : Com} (hc : c.Fit) (h : SetOk c inp) (d : Nat) : (toFin (setOf inp)).Pairwise (· < ·) ∧
    (∀ i ∈ toFin (setOf inp), i.val < (cmtOf c d).N) ∧ (cmtOf c d).T ≤ (toFin (setOf inp)).length ∧
    (cmtOf c d).t ≤ (toFin (setOf inp)).length := by
  have v := toFin_val fun i x => Nat.lt_of_lt_of_le (h.2.1 i x) hc.2.2.2.1
  exact ⟨(List.pairwise_map (f := fun x : Fin 128 => x.val) (R := (· < ·))).1 (by rw [v]; exact h.1), fun i x => st_mem_toFin hc.2.2.2.1 h.2.1 x,
    by rw [toFin, List.length_map]; exact ⟨Nat.le_trans (Nat.le_max_right ..) h.2.2.1, Nat.le_trans (Nat.le_max_left ..) h.2.2.1⟩⟩

/-- The task that a start accepts meets the tests of the model. -/
theorem st_admit (h : Rel (setup W hW) E W Ω Rep w s t b gs fs u) (hon : Honest W p) (bi : IsBytes inp) {file : Option File} {x : E2E.Head × Option Y}
    {bd : Nat} (ht : taskOf e p.2 p.1 other (W p.1) (W other) file inp bd = some x)
    (f1 : ∀ y, file = some y → (fs.filter (·.1 = p)).find? (fun v => bytesOf v.2.name = inp.take 64) = some (p, y))
    (f2 : file.isSome ↔ e = .batch ∨ e = .leave) (f3 : e = .keygen ∨ e = .join → Whole W w p.1) (f4 : e = .leave ∨ e = .join → Whole W w other)
    (f5 : e = .join → ∃ v ∈ fs, bytesOf v.2.name = inp.take 64) :
    RAdmit (setup W hW) t (party p) x.1 x.2 ∧ (x.1.kind ≠ .reshare → x.1.newDesc = x.1.desc) ∧ (x.1.kind ≠ .keygen → x.1.kh.isSome ∧ x.2.isSome) ∧
    (x.1.kind = .reshare ∧ (party p).1 = x.1.newDesc ↔ e = .join) ∧
    (match (if x.1.kind = .keygen then none else rloads t (party p) x.1 x.2), file with
      | none, none => True
      | some d, some y => DiskBox (setup W hW) b (party p) d y
      | _, _ => False) ∧
    ∀ j ∈ keyPlaces ((setup W hW).par x.1) (if e = .join then newId (party p).2 else oldId (party p).2), ∃ q : Id, q.2 < (W q.1).N ∧
      partyAt x.1 j = party q ∧ (((setup W hW).par x.1).C j = true ↔ ¬ Honest W q) ∧ ∀ z, w.ek q = some (keyAt e (ekD w z p.1) (ekD w z other) j) := by
  have some_ek : ∀ {d : Num} {j : Nat} (z : Bytes), (w.ek (d, j)).isSome → w.ek (d, j) = some (ekD w z d j) := fun z a => by
    unfold ekD; cases q : w.ek _ <;> rw [q] at a <;> first | rfl | cases a
  have loads : ∀ y (hd : E2E.Head), file = some y → hd.desc = p.1.val → (party p).2 ∈ hd.S → hd.kh = some y.key →
      ∃ d, rloads t (party p) hd (some y.name) = some d ∧ DiskBox (setup W hW) b (party p) d y := fun y hd a a1 a2 a3 => by
    have nm := List.find?_some (f1 y a)
    replace nm := of_decide_eq_true nm
    unfold rloads
    rw [if_pos ⟨a1.symm, a2⟩]
    exact st_find_zip (R := fun d (v : Id × File) => DiskBox (setup W hW) b (party p) d v.2) (y := (p, y))
      (fun d v r k => decide_eq_true (by rw [← r.same.1, Option.some.inj (of_decide_eq_true k).1]; exact nm))
      (fun d r => decide_eq_true ⟨congrArg some r.same.1, a3.trans (congrArg some r.same.2.1.symm)⟩) (h.disk p hon).1 (h.disk p hon).2 (f1 y a)
  have old : ∀ (i : Fin 128), (oldId i).val % 128 = i.val ∧ ¬ 128 ≤ (oldId i).val := fun i => ⟨Nat.mod_eq_of_lt i.isLt, Nat.not_le.2 i.isLt⟩
  have new : ∀ (i : Fin 128), (newId i).val % 128 = i.val ∧ 128 ≤ (newId i).val := fun i => by have := i.isLt; simp only [newId]; omega
  cases e <;> simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at ht
  · obtain ⟨-, ht⟩ := ht
    cases ht
    have nf : file = none := by cases file <;> simp_all
    have sm : toFin (List.range (W p.1).N) = ((setup W hW).com p.1.val).parties := by
      refine (List.map_inj_right fun _ _ => Fin.ext).1 ?_
      rw [toFin_val fun i x => Nat.lt_of_lt_of_le (List.mem_range.1 x) (hW _).2.2.2.1, st_com_at]
      exact (parties_val ⟨_, Nat.lt_succ_of_le (hW p.1).2.2.2.1⟩).symm
    refine ⟨⟨?_, fun i a => ?_, ?_, rfl, sm, rfl, rfl, rfl⟩, fun _ => rfl, by simp, by simp, by rw [nf]; simp, fun j a => ?_⟩
    · show (toFin _).Pairwise _
      rw [sm]; unfold Cmt.parties; exact (List.pairwise_lt_finRange 128).filter _
    · rw [st_com_at]; exact st_mem_parties (sm ▸ a)
    · have l : (toFin (List.range (W p.1).N)).length = (W p.1).N := by rw [toFin, List.length_map, List.length_range]
      rw [st_com_at]
      have z := Nat.le_trans (hW p.1).2.2.1 (Nat.le_of_eq l.symm)
      exact ⟨Nat.le_trans (Nat.le_max_right ..) z, Nat.le_trans (Nat.le_max_left ..) z, nofun⟩
    · obtain ⟨i, a1, rfl⟩ := List.mem_map.1 (List.mem_filter.1 a).1
      have lt : i.val < (W p.1).N := st_mem_parties (sm ▸ a1)
      exact ⟨(p.1, i.val), lt, (st_at_old (hW := hW) rfl lt).1, (st_at_old rfl lt).2, fun z => by
        rw [keyAt, if_pos (by simp [(old i).2]), (old i).1]; exact some_ek z (f3 (.inl rfl) _ lt)⟩
  · obtain ⟨y, rfl, ⟨c1, c2, -, c4, c5, c6, c8, c9⟩, ht⟩ := ht
    cases ht
    unfold Com.least at c8
    obtain ⟨d, d1, d2⟩ := loads y ⟨.batch, _, _, toFin (setOf inp), _, some y.key, _, _⟩ rfl rfl (List.mem_map_of_mem c2) rfl
    have sf := st_set_fit (hW _) c1 p.1.val
    refine ⟨⟨sf.1, st_com_at (hW := hW) p.1 ▸ sf.2.1, ?_, by rw [d1]; rfl, c4, fun k => by dsimp only at k; omega, fun k => ?_⟩, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩, by simp, by rw [if_neg nofun, d1]; exact d2, nofun⟩
    · rw [st_com_at]
      refine ⟨sf.2.2.1, sf.2.2.2, fun _ => ?_⟩
      unfold E2E.Head.W
      dsimp only
      rw [if_pos ⟨rfl, by omega⟩, List.length_take, toFin, List.length_map]
      simp only [cmtOf]
      omega
    rw [st_com_at, toFin, List.length_map]
    simp only [Cmt.f, cmtOf, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (show 0 < 2 by decide)]; omega
  · obtain ⟨y, rfl, ⟨c1, c2, -, -, -, c6, -⟩, ht⟩ := ht
    cases ht
    obtain ⟨d, d1, d2⟩ := loads y ⟨.reshare, 0, _, toFin (setOf inp), other, some y.key, 0, bd⟩ rfl rfl (List.mem_map_of_mem c2) rfl
    have sf := st_set_fit (hW _) c1 p.1.val
    refine ⟨⟨sf.1, st_com_at (hW := hW) p.1 ▸ sf.2.1, by rw [st_com_at]; exact ⟨sf.2.2.1, sf.2.2.2, nofun⟩, rfl, c6, .inl (by rw [d1]; rfl)⟩, fun a => absurd rfl a,
      fun _ => ⟨rfl, rfl⟩, by simp [party]; omega, by rw [if_neg nofun, d1]; exact d2, fun j a => ?_⟩
    have me : oldId (party p).2 ∈ ((setup W hW).par ⟨.reshare, 0, p.1, toFin (setOf inp), other, some y.key, 0, bd⟩).S :=
      List.mem_map_of_mem (List.mem_map_of_mem c2)
    rw [if_neg nofun, keyPlaces] at a
    simp only [Setup.par] at a me
    rw [if_pos me, if_pos trivial] at a
    obtain ⟨i, a1, rfl⟩ := List.mem_map.1 a
    have lt := st_mem_parties a1
    exact ⟨(other, i.val), lt, (st_at_new (hW := hW) rfl lt).1, (st_at_new rfl lt).2, fun z => by
      rw [keyAt, if_neg (by simp), (new i).1]; exact some_ek z (f4 (.inl rfl) _ lt)⟩
  · obtain ⟨k, -, ⟨c1, -, -, -, c6⟩, ht⟩ := ht
    cases ht
    have nf : file = none := by cases file <;> simp_all
    have sf := st_set_fit (hW _) c1 other.val
    obtain ⟨v, v1, v2⟩ := f5 rfl
    have nl : rloads t (party p) ⟨.reshare, 0, other, toFin (setOf inp), p.1, some k, 0, bd⟩ (some (yAt inp 0)) = none :=
      if_neg fun a => by have := a.1; simp only [party] at this; omega
    refine ⟨⟨sf.1, st_com_at (hW := hW) other ▸ sf.2.1, by rw [st_com_at]; exact ⟨sf.2.2.1, sf.2.2.2, nofun⟩, rfl, c6, .inr ⟨rfl, party v.1, ?_⟩⟩, fun a => absurd rfl a,
      fun _ => ⟨rfl, rfl⟩, by simp [party], by rw [if_neg nofun, nl, nf]; trivial, fun j a => ?_⟩
    · obtain ⟨k1, k2⟩ := h.disk v.1 (h.files.2 v v1).1
      obtain ⟨n, n1⟩ := List.getElem?_of_mem (List.mem_filter.2 ⟨v1, decide_eq_true rfl⟩ : v ∈ fs.filter (·.1 = v.1))
      have n2 := List.getElem?_eq_getElem (k1 ▸ st_lt_of_get n1 : n < (t.disk (party v.1)).length)
      have r := k2 (_, v) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨n2, n1⟩))
      exact ⟨_, List.mem_of_getElem? n2, congrArg some (r.same.1.trans (bytesOf_inj (v2.trans
        (bytes_yAt bi (Nat.le_trans (by decide) (c1.long (hW _)))).symm)))⟩
    · have me : newId (party p).2 ∉ ((setup W hW).par ⟨.reshare, 0, other, toFin (setOf inp), p.1, some k, 0, bd⟩).S := fun a => by
        obtain ⟨i, -, a⟩ := List.mem_map.1 a
        exact (old i).2 (a ▸ (new _).2)
      rw [if_pos rfl, keyPlaces] at a
      simp only [Setup.par] at a me
      rw [if_neg me] at a
      rcases List.mem_append.1 (List.mem_filter.1 a).1 with a | a
      · obtain ⟨i, a1, rfl⟩ := List.mem_map.1 a
        have lt : i.val < (W other).N := sf.2.1 i a1
        exact ⟨(other, i.val), lt, (st_at_old (hW := hW) rfl lt).1, (st_at_old rfl lt).2, fun z => by
          rw [keyAt, if_neg (by simp [(old i).2]), (old i).1]; exact some_ek z (f4 (.inr rfl) _ lt)⟩
      · obtain ⟨i, a1, rfl⟩ := List.mem_map.1 a
        have lt := st_mem_parties a1
        exact ⟨(p.1, i.val), lt, (st_at_new (hW := hW) rfl lt).1, (st_at_new rfl lt).2, fun z => by
          rw [keyAt, if_pos (by simp [(new i).2]), (new i).1]; exact some_ek z (f3 (.inr rfl) _ lt)⟩
end Threshold.Moulin
