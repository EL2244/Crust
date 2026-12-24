import Coordinator.GRead
import Coordinator.GFirst
import Coordinator.LRerun
/-! Forms and disclosures of honest places are not named. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem tf_calm {P : SP} {b : Place → Bytes} {y : Y} {w : Bool} (g : Ctx o x) (s : Speaks x.c.R n i) (a : x.hon i) (c : x.Calm o n b y w)
    (e : P.i = i ∧ P.pk = x.key o i) (l : (x.tags n b i).length = 64 * (x.mates n i).length) : CalmT o P y w (x.mates n i) (x.tags n b i) := by
  have c := c i a s l
  unfold CalmT CalmS sumKey at *
  rw [g.start (speaks_place s)] at c
  rw [e.1, e.2]
  exact c
theorem tf_keys {P : SP} (g : Ctx o x) (h : 2 ≤ n) (k : Sat o x n i P t) : ∀ z ∈ t.keys, z ∈ P.seeds := fun z m => by
  by_cases c : n ≤ 18
  · have l := (k.fit.2.1 z m).1
    rw [(k.more c).2.2.2.2.2] at m
    split at m
    · cases m
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 m
    rw [List.getD_eq_getElem?_getD] at l ⊢
    cases e : P.seeds[u]? with
    | none => rw [e] at l; cases l
    | some v => exact List.mem_of_getElem? e
  · have f := k.fit.1
    rw [g.form h, Lot.form, if_neg c, Hon.postForm] at f
    have : t.keys.length = 0 := by split at f <;> exact f
    rw [List.eq_nil_of_length_eq_zero this] at m
    cases m
theorem Sat.formed {P : SP} (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 20) (s : Speaks x.c.R n i) (b : x.hon i)
    (c : 3 ≤ n → x.Calm o n (x.msg o n) (x.rs o n).th false) (k : Sat o x n i P t) :
    ¬ Unformed o x.c (x.ledger o n) i false (x.msg o n i) (x.tags n (x.msg o n) i) (x.binds o i) := by
  have p := g.par.2.2.1
  have ft := g.form h.1 i ▸ k.fit
  have out := k.out
  have l1 := (k.bytes g s).2
  have hs := (g.speaks n i).1 s
  obtain ⟨s1, s2, s3⟩ := text_size p ft
  split at out
  · next e =>
    subst e
    intro u
    unfold Unformed at u
    dsimp only [Mixed.ledger] at u
    rw [if_neg Bool.false_ne_true, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at u
    have u := u.2.2
    have k0 : t.keys = [] := List.eq_nil_of_length_eq_zero (ft.1.trans (if_neg fun z => nomatch z.2.1))
    refine u.elim (· ?_) (· ?_)
    · rw [out, List.length_append, binds_len, k.run.2.1, k.run.1, List.length_map, s2]; rfl
    · rw [out, Text.enc, k0]; exact s3 _
  next e =>
  have o1 := out.1
  simp only [g.goes, k.th] at o1
  by_cases l : (x.tags n (x.msg o n) i).length = 64 * (x.mates n i).length
  · have cm := tf_calm g s b (c (by omega)) ⟨k.me, k.pk⟩ l
    have bd := k.binds
    have sl := k.run.2.1
    have sub := tf_keys g h.1 k
    obtain rfl := k.me
    generalize x.tags n (x.msg o n) P.i = tg at cm
    rw [o1]
    refine sealed_formed (B := x.ledger o n) p (show 3 ≤ n ∧ n ≤ 20 by omega) (fun z : 18 < n => by rwa [if_pos z] at hs) ft (fun w m => ?_) cm
    obtain ⟨u, hu⟩ := List.getElem?_of_mem (sub w m)
    have lt := (List.getElem?_eq_some_iff.1 hu).1
    refine ⟨u, by rw [Lot.seedNo] at sl; split at sl <;> omega, ?_⟩
    rw [bd, binds_cut _ _ hu]; rfl
  · intro u
    unfold Unformed at u
    dsimp only [Mixed.ledger] at u
    rw [if_neg Bool.false_ne_true, if_neg (by omega), if_neg (by omega), if_neg (fun z => z.elim (by omega) fun z => z.2 (by rwa [if_pos z.1] at hs)),
      if_neg e] at u
    refine u.2.2.elim (· ?_) (l ·.1)
    rw [o1, (sealed_parts ..).1, ← s2, plain, List.append_assoc, List.length_append, List.length_replicate, Text.enc,
      show peers x.c.U x.c.hd i n = x.mates n i from rfl]
    split
    · omega
    · rw [List.length_nil]; omega
theorem tf_close (g : Ctx o x) (b : x.hon i) (h : Sat o x n i (proc o x n i) t) : let P := proc o x n i; let G := x.mates 2 i
    x.told o n i = [] ∨ x.told o n i = outOf (sealed o P (x.rs o 2).rid true G G ({}, []) (P.seeds ++ P.rk.map (·.2))) := by
  intro P G
  have e : x.told o n i = outOf (call o x.c.U P .close [] []).1 := if_pos b
  replace h : Sat o x n i P t := h
  clear_value P
  have mt : x.c.R.places.filter (· ≠ i) = G := (g.mates 2 i).symm
  unfold call at e
  rw [if_neg (by rw [h.alive]; nofun)] at e
  cases z : P.cs with
  | some cs => simp only [h.rid, z] at e; exact .inl e
  | none =>
    simp only [h.rid, z, if_true, Spec.close, h.hd, h.me, show x.c.U.par x.c.hd = x.c.R from rfl, mt] at e
    split at e
    · exact .inl e
    · exact .inr e
theorem Sat.told (g : Ctx o x) (h : 2 ≤ n) (a : i ∈ x.c.R.places) (b : x.hon i) (c : x.Calm o 2 (x.told o n) (x.rs o 2).rid true)
    (k : Sat o x n i (proc o x n i) t) : let d := x.told o n; let v := tell o x.c (x.ledger o n) True i (d i) (x.tags 2 d i) (x.binds o i)
    v.1 = false ∧ ∀ Y, v.2 = some Y → Y.seeds = (proc o x n i).seeds ∧ Y.rk = (proc o x n i).rk := by
  intro d v
  have _ := h
  have cm := tf_calm g ((g.speaks 2 i).2 a) b c ⟨k.me, k.pk⟩
  rcases tf_close g b k with e | e
  · have w : v = (false, none) := if_pos fun u => u.2.2.2 e
    rw [w]; exact ⟨rfl, nofun⟩
  generalize proc o x n i = P at k e cm ⊢
  have mt : x.c.R.places.filter (· ≠ i) = x.mates 2 i := (g.mates 2 i).symm
  have k1 : P.rk.map (·.1) = x.mates 2 i := by rw [k.run.1, List.map_map]; exact List.map_id' _
  have k2 : ∀ z ∈ P.seeds ++ P.rk.map (·.2), Octs 64 z := fun z m => (List.mem_append.1 m).elim (k.run.2.2 z) fun m => by
    rw [k.run.1, List.map_map] at m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact octs_take _ _
  have ls := k.run.2.1
  have hb : x.binds o i = bindsOf o x.c (x.ledger o n) i P.seeds P.rk := k.binds
  have lr : P.rk.length = (x.mates 2 i).length := by rw [← k1, List.length_map]
  obtain ⟨p1, p2, -⟩ := sealed_parts (o := o) (P := P) (x.rs o 2).rid true (x.mates 2 i) (x.mates 2 i) ({}, []) (P.seeds ++ P.rk.map (·.2))
  have me := k.me
  have lk : (P.seeds ++ P.rk.map (·.2)).length = x.c.seedNo i + (x.mates 2 i).length := by rw [List.length_append, List.length_map, ls, lr]
  have lp : (plain ({}, []) (P.seeds ++ P.rk.map (·.2))).length = 64 + 64 * (x.c.seedNo i + (x.mates 2 i).length) := by
    rw [plain, List.length_append, List.length_append, List.length_replicate, fa_flat fun a m => (k2 a m).1, lk,
      show encM ({}, []) = [] by simp [encM, body, encP, encQ, Vec.nil]]; rfl
  have mz := fun l => (cm l).meets (m := ({}, [])) (keys := P.seeds ++ P.rk.map (·.2))
  rw [← e] at mz
  rw [← e, show 64 * (x.mates 2 i).length + 64 * (x.mates 2 i).length = 128 * (x.mates 2 i).length by omega] at p1 p2
  have hd := (plain_head ({}, []) (P.seeds ++ P.rk.map (·.2))).1
  have op := fun l => (cm l).1.opens hd
  rw [me] at p2 op mz
  have main : v = (false, none) ∨ v = (false, some ⟨i, P.seeds, P.rk, zeroOm, []⟩) := by
    unfold v d tell
    dsimp only
    rw [mt, p2, show (x.ledger o n).rid = (x.rs o 2).rid from rfl]
    split
    · exact .inl rfl
    rw [if_neg (not_not_intro (by omega))]
    split
    · exact .inl rfl
    next u =>
    have l := Classical.not_not.1 fun z => u (.inl z)
    by_cases s : tagSum (x.mates 2 i).length (x.tags 2 (x.told o n) i) = sumKey o P (x.rs o 2).rid true (x.mates 2 i)
    · rw [s, strip_strip, if_neg (not_not_intro hd)]
      have e1 : (tab (x.c.seedNo i) fun s => cut (plain ({}, []) (P.seeds ++ P.rk.map (·.2))) (64 + 64 * s) 64) = P.seeds :=
        List.ext_getElem (by rw [Hon.SF.ltab, ls]) fun u h1 h2 => by
          simp only [tab, List.getElem_map, List.getElem_range]
          exact (lr_cuts k2 _ (by omega)).trans (List.getElem_append_left h2)
      have e2 : ((x.mates 2 i).zipIdx.map fun j =>
          (j.1, cut (plain ({}, []) (P.seeds ++ P.rk.map (·.2))) (64 + 64 * (x.c.seedNo i + j.2)) 64)) = P.rk :=
        List.ext_getElem (by rw [List.length_map, List.length_zipIdx, lr]) fun u h1 h2 => by
          simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, ← k1]
          refine Prod.ext rfl ((lr_cuts k2 _ (by omega)).trans ?_)
          rw [List.getElem_append_right (by omega), List.getElem_map]
          simp only [ls, Nat.add_sub_cancel_left]
      rw [e1, e2, if_neg (not_not_intro hb)]
      exact .inr rfl
    · rw [if_pos fun u => s (op l u), decide_eq_false fun u => s (mz l u)]
      exact .inl rfl
  rcases main with w | w <;> rw [w]
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, fun _ u => by cases u; exact ⟨rfl, rfl⟩⟩
end Threshold.Moulin.Out.G
